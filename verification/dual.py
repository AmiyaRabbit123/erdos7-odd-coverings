"""Independent integer check by the positive-excess subset formula.

No imports from the other verifier. Enumerate profiles by a single DFS,
construct local multiplicities from divisor sizes, and maximize over subset
sizes instead of using the two-branch allocation DP.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt, prod


BOUND = 2 * 10**15
DEN = 5_000_000
P = [p for p in range(3, 50, 2) if all(p % i for i in range(2, isqrt(p) + 1))]
T = (0, 0, 1, 3, 5, 7, 7, 11, 15, 15, 19, 23)
assert prod(P[:len(T) + 1]) >= BOUND


def generate(n=1, exps=()):
    if 3 * n >= BOUND:
        yield n, exps
    p = P[len(exps)]
    e = 0
    while n * p < BOUND:
        n *= p
        e += 1
        yield from generate(n, exps + (e,))


def axes(es, ts, start):
    counts = {1: 1}
    for i in range(start, len(es)):
        p, e, t = P[i], es[i], ts[i]
        powers = [p**j for j in range(e)]
        a = sum(powers)
        keep = p**e - (t + 1) * a
        assert keep >= powers[-1] and keep > 0
        yield keep, a, t, counts
        nxt = Counter()
        cuts = [0] + powers + [keep]
        for k, weight in counts.items():
            for j in range(1, e + 2):
                nxt[k * j] += weight * (cuts[-j] - cuts[-j - 1])
        assert sum(nxt.values()) == keep * sum(counts.values())
        counts = nxt


def ordinary(es):
    remaining = 1
    for v, a, t, dist in axes(es, T, 0):
        remaining = remaining * v - a * sum(n * (k - t - 1)
                                            for k, n in dist.items() if k > t + 1)
    return remaining


def options(left, right):
    # For a positive-excess subset of masses x,y in the two branches, each
    # ternary depth contributes at most min(x,L_s) or min(y,R_s). Fixing the
    # branch choices gives a piecewise linear function with breakpoints at
    # the caps. Its maximum, even after maximizing choices, occurs on this grid.
    for x, y in product(set(left) | {0}, set(right) | {0}):
        pairs = [(min(x, a), min(y, b)) for a, b in zip(left[1:], right[1:])]
        yield x + y, sum(max(a, b) for a, b in pairs), pairs


def dual(layers, stages, h, anchored):
    # At each stage, one term per ternary depth has no 5 or tail restriction.
    # Its choice is shared across all layers. All other terms may take the
    # better branch independently. Without anchors even that term is relaxed.
    tables = []
    for left, right in layers:
        table = []
        for size, free, pairs in options(left, right):
            if anchored:
                bonus = [sum(xs) - free for xs in product(*pairs)]
            else:
                bonus = [0]
            table.append((size, free, bonus))
        tables.append(table)
    result = 0
    for keep, a, t, dist in stages:
        scores = [0] * (2**h if anchored else 1)
        for j, table in enumerate(tables, 1):
            for k, count in dist.items():
                m = k * j
                terms = [((m - 1 - t) * size + m * free, bonus)
                         for size, free, bonus in table]
                if m > t or not anchored:
                    # Dropping anchor constraints only increases this upper bound.
                    val = max(base for base, _ in terms)
                    scores = [x + val * count for x in scores]
                else:
                    for z in range(len(scores)):
                        scores[z] += count * max(base + bonus[z] for base, bonus in terms)
        result = result * keep + a * max(scores)
    return result


def check_cut(es, ts, period, trace=None):
    h, e = es[:2]
    R, L = 3**(h - 1), 3**(h - 2)
    u, v = (3**h + 1) // 2, (3 * 5**e + 1) // 4
    b = 5**e - v
    slices = [v - 5**(e - 1)] + [4 * 5**i for i in reversed(range(e - 1))] + [1]
    assert h >= 2 and u - R >= L and slices[0] >= 2 * b
    stages = list(axes(es, ts, 2))
    scale = prod(s[0] for s in stages)
    # Exhaust all row counts and both deletion budgets. The only breakpoint
    # argument is local to options(), for a fixed pair of cap arrays.
    amounts = {sum(5**i * b0 for i, b0 in enumerate(bits))
               for bits in product((0, 1), repeat=e)}
    marked = [z for z in amounts if z >= 5**(e - 1)]
    worst = None
    tested = anchors = 0
    for r, I, J in product(range(u - R, R + 1), marked, amounts):
        tested += 1
        layers = []
        for j, width in enumerate(slices):
            branches = []
            for m, first, second in [(r, I, J), (u - r, b - I, b - J)]:
                caps = []
                for s in range(h + 1):
                    x = min(m, 3**(h - s))
                    # An upper envelope has m-L rows with no second-level
                    # loss and L rows paying the whole second-level charge.
                    if j == 0:
                        count = min(x, m - L)
                        caps.append((width - first) * count +
                                    (width - first - second) * (x - count))
                    else:
                        caps.append(x * width)
                branches.append(caps)
            layers.append(branches)
        base = sum(row[0] for layer in layers for row in layer)
        base -= b * sum(3**i for i in range(h - 2))
        free = gap = base * scale - dual(layers, stages, h, False)
        if DEN * gap <= period:
            anchors += 1
            gap = base * scale - dual(layers, stages, h, True)
        if DEN * gap <= period:
            raise ValueError((es, r, I, J, gap))
        if trace is not None:
            trace[r, I, J] = (free, gap)
        case = (gap, r, I, J)
        worst = case if worst is None else min(worst, case)
    return worst, tested, anchors


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so that all assertions are active.')
    checked = special = total = refined = 0
    worst = None
    for n, es in generate():
        assert prod(p**e for p, e in zip(P, es)) == n
        checked += 1
        deficit = ordinary(es)
        if DEN * deficit <= n:
            special += 1
            ts = (0, 0, 1, 3, 4, 5, 8, 11, 15, 16) if n == 1421472473796375 else T
            (deficit, r, I, J), tests, hits = check_cut(es, ts, n)
            total += tests
            refined += hits
            print(n, es, deficit, (r, I, J), tests, hits, flush=True)
        if DEN * deficit <= n:
            raise ValueError((n, es, deficit))
        case = (Fraction(deficit, n), n, deficit)
        if worst is None or case < worst:
            worst = case
    assert (checked, special, total) == (12427, 24, 80520)
    print('Minimum (ratio, period, count):', worst)
    print(f'PASS: {checked=}, {special=}, {total=}, {refined=}; density > 1/{DEN}')
