"""Cross-check both complete traversals and reproduce the worked example."""

from collections import Counter
from fractions import Fraction
from math import prod

import dual
import verify


def example():
    es = (5, 3, 2, 1, 1, 1, 1, 1, 1, 1)
    layers = []
    for j, width in enumerate((69, 20, 4, 1)):
        layer = []
        for rows, first, second in [(81, 31, 31), (41, 0, 0)]:
            caps = []
            for depth in range(6):
                x = min(rows, 3**(5-depth))
                loss = first*x + second*max(0, x+27-rows) if j == 0 else 0
                caps.append(x*width - loss)
            layer.append(caps)
        layers.append(layer)
    initial = sum(l[0] + r[0] for l, r in layers)
    free = remaining = initial - 13*31
    assert (initial, remaining) == (8120, 7717)
    print('First-layer caps:', layers[0])
    assert layers[0] == [[2241, 2241, 1026, 342, 114, 38],
                         [2829, 2829, 1863, 621, 207, 69]]
    table = []
    print('prime t v unrestricted_loss shared_loss remaining')
    for p, stage in zip(dual.P[2:10], dual.axes(es, verify.TEN_AXIS, 2), strict=True):
        v, _, t, _ = stage
        a = dual.dual(layers, [stage], 5, False)
        b = dual.dual(layers, [stage], 5, True)
        free, remaining = v*free - a, v*remaining - b
        table.append((p, t, v, a, b, remaining))
        print(p, t, v, a, b, remaining)
    assert table == [
        (7, 1, 33, 82144, 82144, 172517),
        (11, 3, 7, 256466, 248146, 959473),
        (13, 4, 8, 2061236, 1923200, 5752584),
        (17, 5, 11, 17892658, 16861298, 46417126),
        (19, 8, 10, 154293738, 146831730, 317339530),
        (23, 11, 11, 1386610844, 1323991244, 2166743586),
        (29, 15, 13, 13568329736, 13355969096, 14811697522),
        (31, 16, 14, 211902716210, 207064883930, 298881378),
    ]
    assert (free, remaining) == (-99551665398, 298881378)


def compare():
    assert verify.TARGET == dual.BOUND == 2 * 10**15
    assert verify.DEN == dual.DEN == 5_000_000
    assert verify.PRIMES == tuple(dual.P[:13])
    assert prod(verify.PRIMES) == 6541380665835015 > verify.TARGET
    assert verify.THRESHOLDS == dual.T
    by_rank = [item for rank in range(1, len(verify.PRIMES))
               for item in verify.profiles(rank)]
    assert sorted(by_rank) == sorted(dual.generate())
    assert len(by_rank) == len(dict(by_rank)) == 12427
    ranks, cuts = Counter(), Counter()
    exceptional = triples = refinements = 0
    ratios = []
    for n, es in by_rank:
        assert n < verify.TARGET <= 3*n
        assert all(e > 0 for e in es)
        assert n == prod(p**e for p, e in zip(verify.PRIMES, es))
        ranks[len(es)] += 1
        gap = verify.regular(es)
        assert gap == dual.ordinary(es), (n, es)
        if verify.DEN * gap <= n:
            exceptional += 1
            cuts[len(es)] += 1
            a, b = {}, {}
            ts = verify.TEN_AXIS if n == 1421472473796375 else verify.THRESHOLDS
            other = (0, 0, 1, 3, 4, 5, 8, 11, 15, 16) if n == 1421472473796375 else dual.T
            left = verify.branch(es, ts, n, a)
            right = dual.check_cut(es, other, n, b)
            assert a.keys() == b.keys(), n
            for key, (raw, final) in a.items():
                assert (raw, final) == b[key], (n, key, a[key], b[key])
                assert raw <= final and verify.DEN * final > n, (n, key)
            assert left == right and len(a) == left[1], (n, left, right)
            if n == 1421472473796375:
                assert left[0] == (298881378, 81, 31, 31)
            assert left[2] == sum(verify.DEN * x <= n for x, _ in a.values())
            gap = left[0][0]
            triples += len(a)
            refinements += left[2]
            print('Matched', n, 'triples:', len(a), 'refinements:', left[2], flush=True)
        ratios.append((Fraction(gap, n), n, gap))
    assert (exceptional, triples, refinements) == (24, 80520, 105)
    assert [ranks[k] for k in range(1, 13)] == [
        1, 21, 166, 671, 1704, 2769, 3136, 2378, 1148, 364, 64, 5]
    assert cuts == {8: 6, 9: 13, 10: 5}
    print('Profiles by rank:', dict(ranks), 'two-level:', dict(cuts))
    assert min(ratios)[1:] == (1421472473796375, 298881378)
    assert min(ratios)[0] > Fraction(1, 5_000_000)
    assert 298881378 * verify.DEN - 1421472473796375 == 72934416203625
    print('Minimum:', min(ratios))
    example()
    print('PASS: all 12427 ordinary scores, 80520 triples and 105 refinements agree.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so that all assertions are active.')
    compare()
