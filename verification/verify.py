"""Exact fixed-branching CRT tree test, including a two-depth 3-by-5 cut.

For the reduction, convex comparison and shared anchors see Hexagon Math
2612.01077v1. Here we delete all mixed 3^s*5^j classes for s=1,2 together,
then optimize remaining ternary depths by a two-branch dynamic program.

Digit restriction: embed the digits of the i-th smallest odd prime into
those of the i-th actual prime, starting at the units digit. Pullback takes
a congruence to an empty set or one cylinder of exactly the same exponent
vector. Distinct vectors remain distinct. Extra high digits may be appended.
Average over translations in the target to transfer uncovered fractions.
Below a strict bound B, increasing the exponent of 3 until the period is
in [B/3,B) dominates the starting profile. The test includes that entire
interval, without assuming any previously established numerical bound.

Regular tree test. After removing the pure powers in coordinate i, retain
u=q-a leaves (notation as in tensor_prefix_bound). For each earlier prefix
choose v=u-t*a children, preferring those not hit by a new mixed class.
There are at most (Z-t*a)_+ bad choices, Z the sum of the new class sizes
over compatible prefixes. Count failures separately for each stage and
extend even failed prefixes to the same branching numbers. For the sum of
positive parts, compress the positive-excess subset and all compatible
cylinders from last coordinate to first. Each fibre intersection increases
or stays constant, while the threshold term depends only on subset size.
More precisely, sum (Z-ta)_+ = max_D (sum_{x in D} Z(x) - ta*|D|).
In the last coordinate of a prefix, replace D on each fibre by its first
|D_fibre| indices. Replace each compatible depth-j condition there by the
first q/p^j indices, the unrestricted condition by all v. The intersection
has size min(|D_fibre|, cap), hence can only increase. The caps no longer
depend on earlier digits: fix this last index and repeat in reverse order.
The prefix tree becomes a box since each fibre has the same v. Hence
the compressed sum uses Z = a*(K-1), where K is the product of the local
multiplicities including depth zero. The minus one excludes the all-zero
prefix exponent vector since pure powers have already been removed.

In the branch test stop before compressing the ternary rows. At a fixed
compressed tail position (multiplicity k) and 5-layer j, there are m=j*k
compatible exponent vectors per positive ternary depth, m-1 at depth zero.
For every positive depth exactly one of those m has all 5 and tail depths
zero. This term is present everywhere, so at a given new prime power its
choice of ternary branch cannot depend on the layer or tail position.
The first two primes have a nonrectangular surviving set, but every point
of that set has the same number of tail extensions. Thus each stage charge
scales by the product of all later branching numbers, including for the
remaining 3^s*5^j classes with s >= 3 counted on the initial set.
All counts below use integers, with no sampling or floating-point thresholds.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
THRESHOLDS = (0, 0, 1, 3, 5, 7, 7, 11, 15, 15, 19, 23)
TEN_AXIS = (0, 0, 1, 3, 4, 5, 8, 11, 15, 16)
TARGET = 2_000_000_000_000_000
DEN = 5_000_000


def axis(p, e):
    q = p**e
    a = (q - 1) // (p - 1)
    u = q - a
    tails = [u] + [p**j for j in reversed(range(e))] + [0]
    return u, a, tuple(x - y for x, y in zip(tails, tails[1:]))


def extend(hist, counts):
    out = Counter()
    for k, size in hist:
        for j, count in enumerate(counts, 1):
            out[k * j] += size * count
    return tuple(out.items())


def profiles(rank, es=(), n=1):
    i = len(es)
    if i == rank:
        if n * 3 >= TARGET:
            yield n, es
        return
    e = 1
    while n * prod(PRIMES[i:rank]) < TARGET:
        n *= PRIMES[i]
        yield from profiles(rank, es + (e,), n)
        e += 1


def charges(es, start, thresholds=THRESHOLDS):
    """Return number of leaves and stage charges scaled to final leaves."""
    hist, size, pay = ((1, 1),), 1, Counter()
    for i in range(start, len(es)):
        p, t = PRIMES[i], thresholds[i]
        u, a, counts = axis(p, es[i])
        v = u - a * t
        assert 0 < v and counts[0] >= a * t
        for state in pay:
            pay[state] *= v
        for k, n in hist:
            pay[k, t] += a * n
        hist = extend(hist, (counts[0] - a * t, *counts[1:]))
        size *= v
    return size, pay


def regular(es, thresholds=THRESHOLDS):
    size, pay = charges(es, 0, thresholds)
    return size - sum(n * max(0, k - 1 - t) for (k, t), n in pay.items())


@lru_cache(maxsize=16384)
def branch_cost(left, right, mult, t):
    """Maximize the excess integral over branch assignments by depth.

    At each positive ternary depth the available coefficient is mult. Within
    each branch superlevel sets can be nested by convexity (or compression
    of the positive-excess set). The sum is convex in the allocation of each
    coefficient, so we can send it all to one branch. Since cylinder caps are
    nonincreasing, the l-th depth in a branch earns the l-th increment of f
    times its cap. State l counts depths sent left among the first i depths.
    """
    if mult > t:
        return ((mult - 1 - t) * (left[0] + right[0]) +
                mult * sum(map(max, left[1:], right[1:])))
    f = [max(0, j * mult - 1 - t) for j in range(len(left) + 1)]
    diff = [b - a for a, b in zip(f, f[1:])]
    dp = [f[1] * (left[0] + right[0])]
    for i in range(1, len(left)):
        dp = [max(dp[l - 1] + diff[l] * left[i] if l else -1,
                  dp[l] + diff[i - l] * right[i] if l < i else -1)
              for l in range(i + 1)]
    return max(dp)


@lru_cache(maxsize=16384)
def anchored_cost(left, right, mult, t, anchor):
    """One unit per depth has a prescribed branch, shared across all layers.

    At a fixed depth of the new prime the term with all other exponents zero
    is present in every layer. Keep its ternary allocation fixed; the other
    mult-1 units may be relaxed to one endpoint by convexity. Different depths
    of the NEW prime can be treated separately by convexity with weights
    (q/p^j)/a, so the same maximum applies to their weighted average.
    """
    dp = [max(0, mult - 1 - t) * (left[0] + right[0])]
    fixed = 0
    for i, bit in enumerate(anchor, 1):
        nxt = [-1] * (i + 1)
        for l, val in enumerate(dp):
            used = fixed + (mult - 1) * l
            x = mult + used - 1 - t
            y = i * mult - used - 1 - t
            for side in (0, 1):
                w = bit + (mult - 1) * side
                gain = (left[i] * (max(0, x + w) - max(0, x)) +
                        right[i] * (max(0, y + mult - w) - max(0, y)))
                nxt[l + side] = max(nxt[l + side], val + gain)
        fixed += bit
        dp = nxt
    return max(dp)


def anchored_total(layers, stages, h):
    total = 0
    for size, t, hist in stages:
        linear, nonlinear = 0, []
        for j, (left, right) in enumerate(layers, 1):
            for k, n in hist:
                if j * k >= 1 + t:
                    linear += n * branch_cost(left, right, j * k, t)
                else:
                    nonlinear.append((n, left, right, j * k))
        total += size * (linear + max(
            sum(n * anchored_cost(left, right, m, t, bits)
                for n, left, right, m in nonlinear)
            for bits in product((0, 1), repeat=h)))
    return total


def branch(es, thresholds, period, trace=None):
    """Return the minimum certified deficit for any early class placement.

    In each of the two surviving mod-3 branches of m rows, a depth-1 class
    touches the entire branch; a depth-2 class touches <= L=3^(h-2) rows.
    Pad every such row mask to L rows within its branch. Pad the corresponding
    5-adic deletions in each row to the sum of their sizes, regardless of
    overlaps. Even 2*b deletions leave at least 5^(e-1) leaves. At depth 1
    send total size I to the branch tagged by 15 (I >= 5^(e-1)), and at
    depth 2 send J there. Missing classes may be added before the argument.

    Compress the tail axes and then each 5-row. The layers of multiplicity
    j>=2 are unaffected by padding; layer 1 loses exactly the padded sizes.
    A set of x rows meets each depth-2 mask in >= max(0,x+L-m) rows. This
    gives the caps below, exact for the branch total. Higher mixed depths
    are charged separately by a union bound. Test every integer row count
    and every attainable pair of subset sums I,J, including their endpoints.
    """
    h, e = es[:2]
    assert h >= 2 and e >= 1
    u, a, _ = axis(3, h)
    v, b, widths = axis(5, e)
    R, L, B = 3**(h - 1), 3**(h - 2), 5**(e - 1)
    assert u - R >= L and widths[0] >= 2 * b
    size, pay = charges(es, 2, thresholds)
    stages, hist, suffix = [], ((1, 1),), size
    for i in range(2, len(es)):
        t = thresholds[i]
        ui, ai, ci = axis(PRIMES[i], es[i])
        suffix //= ui - t * ai
        stages.append((suffix * ai, t, hist))
        hist = extend(hist, (ci[0] - t * ai, *ci[1:]))

    def caps(m, I, J, j, width):
        def cap(s):
            x = min(m, 3**(h - s))
            if j > 1:
                return x * width
            return x * (width - I) - max(0, x + L - m) * J
        return tuple(cap(s) for s in range(h + 1))

    def deficit(r, I, J):
        nonlocal anchored
        initial = u * v - r * I - (u - r) * (b - I) - L * b - (a - R - L) * b
        left_over = size * initial
        layers = []
        for j, width in enumerate(widths, 1):
            left = caps(r, I, J, j, width)
            right = caps(u - r, b - I, b - J, j, width)
            layers.append((left, right))
            for (k, t), n in pay.items():
                left_over -= n * branch_cost(left, right, j * k, t)
        free = left_over
        if DEN * free <= period:
            anchored += 1
            left_over = size * initial - anchored_total(layers, stages, h)
        if trace is not None:
            trace[r, I, J] = (free, left_over)
        return left_over

    sums = [0]
    for j in range(e):
        sums += [x + 5**j for x in sums]
    anchored = tested = 0
    worst = None
    for r, I, J in product(range(u - R, R + 1), sums, sums):
        if I < B:
            continue
        tested += 1
        candidate = (deficit(r, I, J), r, I, J)
        if worst is None or candidate < worst:
            worst = candidate
    assert tested == (2 * R - u + 1) * 2**(2 * e - 1)
    return worst, tested, anchored


def audit():
    assert prod(PRIMES) >= TARGET and len(THRESHOLDS) == len(PRIMES) - 1
    cases, cuts = Counter(), Counter()
    tests = anchors = 0
    worst = None
    for rank in range(1, len(PRIMES)):
        for n, es in profiles(rank):
            cases[rank] += 1
            gap = regular(es)
            if DEN * gap <= n:
                cuts[rank] += 1
                ts = TEN_AXIS if n == 1421472473796375 else THRESHOLDS
                (gap, r, I, J), count, hits = branch(es, ts, n)
                tests += count
                anchors += hits
                print(n, es, gap, (r, I, J), count, hits, flush=True)
            if DEN * gap <= n:
                raise ValueError(('uncertified', n, es, gap))
            case = (Fraction(gap, n), n, gap)
            if worst is None or case < worst:
                worst = case
    print('Profiles by rank:', dict(cases), 'special:', dict(cuts))
    print('Minimum (ratio, period, count):', worst)
    assert (sum(cases.values()), sum(cuts.values()), tests) == (12427, 24, 80520)
    print(f'PASS: {tests} triples, {anchors} anchor refinements; density > 1/{DEN}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so that all assertions are active.')
    audit()
