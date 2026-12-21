"""Affine covers of real sign regions and exact count profiles on at most four bits.

An integer encodes a sign pattern. Bit j is one for a negative coordinate.
Every flat in the returned list contributes its index on the flat and zero
elsewhere. Repetitions are intentional. This is a small exact reference
implementation, with exhaustive tests of the finite cases in the proof.
"""

from __future__ import annotations

from collections import Counter
from functools import cache, reduce
from itertools import combinations, product
from operator import xor

Flat = frozenset[int]


def blank(k):
    return frozenset(range(1 << k))


def affine(points):
    if not points:
        return False
    a = min(points)
    return all((a ^ x ^ y) in points for x in points for y in points)


def span_size(points):
    if not points:
        return 0
    a = min(points)
    span = {0}
    for x in points:
        span |= {v ^ a ^ x for v in span}
    return len(span)


def rank(points):
    """Binary rank of the homogenized vectors."""
    return span_size(points).bit_length()


def planes(points):
    for x, y, z in combinations(sorted(points), 3):
        w = x ^ y ^ z
        if w > z and w in points:
            yield frozenset((x, y, z, w))


def flats(points):
    """Enumerate from one point and all translations of a current flat."""
    points = frozenset(points)
    level = {frozenset((p,)) for p in points}
    while level:
        yield from sorted(level, key=lambda a: tuple(sorted(a)))
        nxt = set()
        for a in level:
            x = min(a)
            for y in points - a:
                b = frozenset(t ^ x ^ y for t in a)
                if b <= points:
                    nxt.add(a | b)
        level = nxt


def profile(k, blocks):
    out = [0] * (1 << k)
    for f in blocks:
        assert f <= blank(k) and affine(f)
        value, rem = divmod(1 << k, len(f))
        assert not rem
        for i in f:
            out[i] += value
    return tuple(out)


def bill(k, blocks):
    return sum((1 << k) // len(f) for f in blocks)


def minimum(k, region):
    """Exact cover dynamic program allowing arbitrary overlaps."""
    region = frozenset(region)
    assert region <= blank(k)
    options = tuple(flats(region))

    @cache
    def rec(s):
        if not s:
            return 0, ()
        p = min(s)
        candidates = []
        for f in options:
            if p in f:
                other, ll = rec(s - f)
                candidates.append((other + (1 << k) // len(f), (f,) + ll))
        return min(candidates, key=lambda p: p[0])

    d, solution = rec(region)
    assert bill(k, solution) == d and frozenset().union(*solution) == region
    return d, solution


def price_check(k, region, prices):
    assert len(region) == len(prices) and min(prices) >= 0
    price = dict(zip(region, prices))
    for a in flats(region):
        assert sum(price[v] for v in a) * len(a) <= 1 << k
    return sum(prices)


def walsh(f):
    values = list(f)
    n = len(values)
    assert n and (n & (n - 1)) == 0
    t = 1
    while t < n:
        for b in range(0, n, 2 * t):
            for i in range(b, b + t):
                x, y = values[i], values[i + t]
                values[i], values[i + t] = x + y, x - y
        t *= 2
    return values


def pair_layer(k, counts):
    """For total mass even, pair single tokens. Repeated tokens use singletons."""
    tokens = [i for i, n in enumerate(counts) for _ in range(n)]
    assert len(tokens) % 2 == 0
    return [frozenset(pair) for pair in zip(tokens[::2], tokens[1::2])]


def tile_four(b):
    b = frozenset(b)
    assert len(b) % 4 == 0 and reduce(xor, b, 0) == 0
    while b:
        p = next(planes(b))
        yield p
        b -= p


def six_planes(b, p):
    assert len(b) == 6 and reduce(xor, b) == 0 and p not in b
    first = next(
        frozenset(t) for t in combinations(sorted(b), 3) if reduce(xor, t) == p
    )
    return first | {p}, (b - first) | {p}


def high_four(g):
    """Return atoms summing to 4g on the four-cube, or None if impossible."""
    b = frozenset(i for i, n in enumerate(g) if n % 2)
    v = [t // 2 for t in g]
    assert reduce(xor, b, 0) == 0 and sum(g) % 4 == 0
    ans = []
    if len(b) % 4 == 0:
        ans.extend(tile_four(b))
    else:
        assert len(b) in (6, 10)
        if len(b) == 6:
            p = next((i for i, c in enumerate(v) if c and i not in b), None)
            if p is None:
                return None
        else:
            p = next(i for i, c in enumerate(v) if c)
            a = next(a for a in planes(b) if p not in b or p in a)
            ans.append(a)
            b -= a
        v[p] -= 1
        ans.extend(six_planes(b, p))
    ans.extend(pair_layer(4, v))
    return ans


def realize(k, f):
    """Construct an exact profile, without minimizing the total sheet budget."""
    f = tuple(f)
    if not 0 <= k <= 4 or len(f) != 1 << k:
        raise ValueError("Expected a table on zero to four bits.")
    if any(type(v) is not int or v < 0 for v in f):
        raise ValueError("Counts must be nonnegative integers.")
    if any(x % len(f) for x in walsh(f)):
        return None
    a = f[0] % 2
    u = frozenset(i for i, c in enumerate(f) if (c // 2) % 2)
    result = [blank(k)] * a
    if u:
        assert affine(u) and len(u) * 2 >= len(f)
        result.extend([u] * (2 * len(u) // len(f)))
    g = [c // 4 for c in f]
    if k <= 2:
        for i, n in enumerate(g):
            result.extend([frozenset((i,))] * (n * (4 >> k)))
    elif k == 3:
        result.extend(pair_layer(k, g))
    else:
        high = high_four(g)
        if high is None:
            return None
        result.extend(high)
    assert profile(k, result) == f
    return result


def detect(k, f):
    """The four-bit test, independent of the constructive decomposition."""
    if not 0 <= k <= 4 or len(f) != 1 << k:
        raise ValueError("Expected a table on zero to four bits.")
    if any(type(v) is not int or v < 0 for v in f):
        raise ValueError("Counts must be nonnegative integers.")
    if any(x % (1 << k) for x in walsh(f)):
        return False
    if k < 4 or not any(t & 4 for t in f):
        return True
    return any(planes([i for i, t in enumerate(f) if t >= 4]))


def check_eight():
    first = (0, 1, 2, 3, 4, 8, 16, 28)
    second = first[:-1] + (29,)
    families = []
    for t, weights, target in [
        (first, [2] * 8, 16),
        (second, [2] * 4 + [8] * 4, 40),
    ]:
        assert rank(t) == 6
        for n in range(9):
            for s in combinations(t, n):
                assert 8 * rank(s) >= n * 6
        for i in range(4):
            assert rank(set(t) - {t[i], t[i + 4]}) == 6
        plane_ids = {tuple(sorted(t.index(i) for i in a)) for a in planes(t)}
        families.append(plane_ids)
        d, cover = minimum(5, t)
        assert d == target == price_check(5, t, weights)
        assert sum(bool(x) for x in profile(5, cover)) == len(t)
        print(
            "patterns",
            t,
            "full square",
            48,
            "degree",
            d,
            "cover",
            [sorted(s) for s in cover],
        )
    assert families[0] ^ families[1] == {(4, 5, 6, 7)}
    print("Only the last four labels change among restrictions through size four.")


def check_four():
    f = tuple(12 if i == 0 else 4 if i.bit_count() in (1, 4) else 0 for i in range(16))
    assert walsh(f) == [
        16 * (2 if i == 0 else int(i.bit_count() <= 2)) for i in range(16)
    ]
    assert realize(4, f) is None and not detect(4, f)
    assert realize(4, [2 * v for v in f])
    print("Nonnegative integral spectrum, unattainable profile", f)
    counter = Counter()
    tested = 0
    failures = 0
    cube = blank(4)
    for k in range(0, 17, 2):
        for points in combinations(range(16), k):
            if reduce(xor, points, 0):
                continue
            counter[k] += 1
            b = frozenset(points)
            # Only the location of one extra pair can matter. All other
            # pairs of pairs can be removed as line or singleton atoms.
            for p in cube if k % 4 else (None,):
                high = tuple(4 * int(i in b) + 8 * int(i == p) for i in range(16))
                assert all(v % 16 == 0 for v in walsh(high))
                ans = realize(4, high)
                assert (ans is not None) == detect(4, high)
                if ans is None:
                    assert k == 6 and p in b and not any(planes(b))
                    failures += 1
                tested += 1
    assert dict(counter) == {0: 1, 4: 140, 6: 448, 8: 870, 10: 448, 12: 140, 16: 1}
    assert failures == 2688 and tested == 15488
    flat_count = len(list(flats(cube)))
    assert flat_count == 307
    print("Parity supports", dict(counter), "minimal high tables checked", tested)
    print(
        "Affine generators",
        flat_count,
        "additional generators",
        failures,
        "total",
        failures + flat_count,
    )


def check_small():
    for k in range(4):
        tested = 0
        for f in product(range(5), repeat=1 << k):
            if any(v % (1 << k) for v in walsh(f)):
                continue
            assert realize(k, f) is not None
            tested += 1
        print(
            "Bits",
            k,
            "realized every integral-spectrum table with entries 0 to 4:",
            tested,
        )
    s = (0, 1, 2, 4)
    f = [4 * int(i in s) for i in range(8)]
    assert minimum(3, s)[0] == 8 and sum(map(abs, walsh(f))) == 48
    print("Three-bit example: minimum degree 8, spectral lower bound 6.")


def check_local():
    q = {0, 1, 2, 4, 8, 15}
    b = q | {v + 16 for v in q}
    c = {19, 5, 10, 12}
    f = tuple(4 * int(i in b) + 8 * int(i in c) + 16 * int(i == 19) for i in range(32))
    assert all(x % 32 == 0 for x in walsh(f))
    assert max(map(len, flats(b | c))) == 4 and min(f[i] for i in b) == 4
    # Choose free coordinates by dropping a pivot, with its bit fixed by the parity check.
    checks = 0
    for a in range(1, 32):
        pivot = 1 << (a.bit_length() - 1)
        for sign in (0, 1):
            labels = [
                i | (pivot if ((i & a).bit_count() + sign) % 2 else 0)
                for i in range(32)
                if not (i & pivot)
            ]
            assert affine(frozenset(labels))
            g = [f[i] for i in labels]
            assert realize(4, g) is not None
            checks += 1
    assert checks == 62
    twice = [frozenset((u, v, u + 16, v + 16)) for u, v in ((0, 1), (2, 4), (8, 15))]
    twice += [frozenset((19, 5)), frozenset((10, 12)), frozenset((19,))]
    assert profile(5, twice) == tuple(2 * v for v in f)
    print(
        "Five-bit table, all 62 hyperplanes realizable. Largest contained flat size 4."
    )
    for m in range(6, 11):
        cap = frozenset((0, 1, 2, 4, 8, 16, 32, 63))
        assert max(map(len, flats(cap))) == 2
        assert all(
            sum((s & a).bit_count() % 2 for s in cap) % 2 == 0 for a in range(1 << m)
        )
        assert all(
            x % (1 << m) == 0
            for x in walsh([int(i in cap) << (m - 2) for i in range(1 << m)])
        )
    print("Caps on 6 to 10 bits pass all hyperplane parity checks.")


def check_scaling():
    from math import prod

    for m in range(4, 15):
        for k in range(1, m.bit_length()):
            ell = 1 << k
            r = m // ell
            f = [
                prod(
                    (2 * (s.bit_count() - j * ell))
                    * (2 * (s.bit_count() - j * ell - 1))
                    for j in range(1, r + 1)
                )
                for s in range(1 << m)
            ]
            assert min(f) == 0 and f[0] > 0
            assert all(t % (1 << m) == 0 for t in walsh(f))
            v = (f[0] & -f[0]).bit_length() - 1
            assert v == (k + 2) * r + r - r.bit_count()
    print("Multiplier examples checked through 14 bits.")


if __name__ == "__main__":
    check_eight()
    check_four()
    check_small()
    check_local()
    check_scaling()
