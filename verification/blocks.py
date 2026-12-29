"""Exact checks for the trimmed sieve, the ordered tail and the eighth box."""

from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt, prod


def widths(p, e, v):
    stops = [v] + [min(v, p**j) for j in reversed(range(e))] + [0]
    return tuple(x - y for x, y in zip(stops, stops[1:]))


h, e = 12, 8
u, v = (3**h + 1) // 2, (3 * 5**e + 1) // 4
R, L, W = 3**(h-1), 3**(h-2), 5**(e-1)
b = 5**e - v
width = widths(5, e, v)
w = width[0]
assert w == 214844 and W == sum(width[1:])


@cache
def envelope(m, t):
    total = 0
    for j, size in enumerate(width, 1):
        last = 0
        for s in range(h+1):
            rows = u if j > 1 and s == 0 else 3**(h-s)
            now = max(0, (s+1)*j*m - t)
            total += rows * size * (now - last)
            last = now
    return total


def start(heavy):
    # B is the excess bound at (1,2); G is the retained count at 3^12 5^8.
    G, B = (51898535156, 64873168946) if heavy else (56050417968, 70997196094)
    assert W * 2 >= b
    cost = R*b if heavy else u*b//2
    assert u*v - cost - b*sum(3**i for i in range(h-1)) >= G
    if heavy:
        assert u//2 >= 2*L and L*(w-b) >= (L//3)*w
        # The depth-one anchor is on the left or on the right, respectively.
        left = (L + L//3)*W
        coeff = sum(j*n for j, n in enumerate(width, 1) if j > 1)
        assert coeff == 175781 and coeff >= 2*W
        right = (2*R-u)*W
        assert envelope(1, 2) - min(left, right) <= B
    else:
        assert envelope(1, 2) <= B

    def H(m, t):
        return m*B + (2*m-t)*G if t <= 2*m else envelope(m, t)
    return G, H


def step(G, H, p, e, t, c):
    q = p**e
    a = (q-1)//(p-1)
    keep = q - (t+1)*a
    assert keep > 0
    bands = widths(p, e, keep)
    new = G*keep - a*H(1, t+1)
    assert new > 0

    @cache
    def trimmed(m, z):
        return (new*max(m*c-z, 0) + sum(n*H(j*m, max(z, m*c))
                for j, n in enumerate(bands, 1) if n))
    return new, trimmed


def run(plan, heavy):
    G, H = start(heavy)
    period = 3**h * 5**e
    for axis in plan:
        p, d, t, c = axis
        assert p > 2 and all(p % j for j in range(2, isqrt(p) + 1))
        assert d > 0 and t >= 0 and c >= 0 and gcd(period, p) == 1
        period *= p**d
        G, H = step(G, H, *axis)
    return G, H(1, 1)


def main():
    common = [(7, 7, 1, 2), (11, 5, 3, 4), (13, 5, 3, 4)]
    seven = common + [(17, 4, 7, 8), (19, 4, 7, 16)]
    eight = common + [(17, 1, 7, 8), (19, 1, 7, 12), (23, 1, 0, 0)]
    core = 3**h * 5**e * prod(p**d for p, d, _, _ in seven)
    C = [(3, h), (5, e)] + [(p, d) for p, d, _, _ in seven]
    ceiling = prod(F(p, p-1) for p, _ in C)
    exact = prod(F(p**(d+1)-1, (p-1)*p**d) for p, d in C)
    loss = F(29, 28)*(ceiling-exact)
    assert F(1, 40000) - loss > F(1, 70000)
    assert F(59, 58)**2 - 1 == F(117, 3364) < F(1, 28)
    box = prod(p**(28//p) for p in (3, 5, 7, 11, 13, 17, 19, 23))
    target = 3**h * 5**e * prod(p**d for p, d, _, _ in eight)
    assert box == 22435507995972946875 and target % box == 0
    print('Unrestricted E(1,2):', envelope(1, 2))
    print('Core:', core, 'maximal loss:', loss, 'eighth box:', box)
    for heavy in (True, False):
        G, H = run(seven, heavy)
        assert 40000*(27*G-H) > 28*core
        count, _ = run(eight, heavy)
        assert count == (1764856661765421443162627622 if heavy else
                         8811250321278913577589644446)
        print('heavy' if heavy else 'light', 'G:', G, 'H(1,1):', H,
              'target survivors:', count)
    print('PASS: both initial cases, tail mass at equality, lift loss, rank nine and eighth box.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so that all assertions are active.')
    main()
