"""Exact tests for the reciprocal equation with both end exponents variable."""

from __future__ import annotations

from collections import Counter
from math import comb, prod
from random import Random

from chains import graph_rank, schubert, witness
from placed import bits
from reciprocal import flats_of, solve_system, subsets
from sympy import Poly, Symbol


def weighted_basis(ranks, mask, price, *, extend=False, largest=False):
    """Greedy on a restriction or, if extend, on the corresponding contraction."""
    start = mask if extend else 0
    allowed = (len(ranks) - 1) ^ mask if extend else mask
    out = 1
    for i in sorted(bits(allowed), key=price.__getitem__, reverse=largest):
        t = start | (1 << i)
        if ranks[t] > ranks[start]:
            out *= price[i]
            start = t
    assert ranks[start] == (ranks[-1] if extend else ranks[mask])
    return out


def degree(ranks, low, high):
    return sum(
        (-1) ** (ranks[-1] + s.bit_count())
        * weighted_basis(ranks, s, high)
        * weighted_basis(ranks, s, low, extend=True)
        for s in range(len(ranks))
    )


def mobius(ranks, boundary, active):
    return sum(
        (-1) ** (s.bit_count() + ranks[active | boundary] - ranks[boundary])
        for s in subsets(active)
        if ranks[s | boundary] == ranks[active | boundary]
    )


def boundary_count(ranks, costs, floor, top, *, high):
    """Ordered flag recursion in the interval of flats [floor,top]."""
    if floor == top:
        return 1
    available = top ^ floor
    z = (max if high else min)(costs[i] for i in bits(available))
    layer = sum(1 << i for i in bits(available) if costs[i] == z)
    ans = 0
    for cut in subsets(available ^ layer):
        f = floor | cut
        if f not in flats_of(ranks) or ranks[f | layer] != ranks[top]:
            continue
        delta = ranks[top] - ranks[f]
        ans += (
            z**delta
            * mobius(ranks, f, layer)
            * boundary_count(ranks, costs, floor, f, high=high)
        )
    return ans


def leading(ranks, costs, floor, top, *, high):
    """Independent alternating sum over spanning subsets of a minor."""
    r = ranks[top] - ranks[floor]
    total = 0
    for s in subsets(top ^ floor):
        if ranks[floor | s] != ranks[top]:
            continue
        weights = [
            prod(costs[i] for i in bits(b))
            for b in subsets(s)
            if b.bit_count() == r and ranks[floor | b] == ranks[top]
        ]
        total += (-1) ** (s.bit_count() + r) * (min(weights) if high else max(weights))
    return total


def convolution(ranks, low, high):
    flats = sorted(flats_of(ranks))
    assert flats[0] == 0
    counts = {}
    for top in flats:
        target = boundary_count(ranks, high, 0, top, high=True)
        assert target == leading(ranks, high, 0, top, high=True)
        subtotal = 0
        for floor, value in counts.items():
            if top & floor == floor:
                limit = boundary_count(ranks, low, floor, top, high=False)
                assert limit == leading(ranks, low, floor, top, high=False)
                subtotal += value * limit
        counts[top] = target - subtotal
        assert counts[top] >= 0
    return counts[len(ranks) - 1]


def mixed(ranks, selected, t):
    """Closed form for powers (1,t) on A and (t,t+1) on E minus A."""
    r = ranks[-1]
    return sum(
        (-1) ** (r + s.bit_count())
        * t ** (ranks[s & selected] + r - ranks[s | selected])
        * (t + 1) ** (ranks[s] - ranks[s & selected])
        for s in range(len(ranks))
    )


def check_mixed(ranks, n):
    full, p = (1 << n) - 1, 257
    assert p > 2**n
    detected = set()
    for a in range(1 << n):
        expected = mobius(ranks, a, full ^ a) * (-1) ** ranks[a]
        for t in (0, 2, 5, p):
            val = mixed(ranks, a, t)
            if t == 0:
                assert val == expected
            else:
                low = [1 if a & (1 << i) else t for i in range(n)]
                high = [t if a & (1 << i) else t + 1 for i in range(n)]
                assert degree(ranks, low, high) == val
        assert val % p == expected % p
        if val % p:
            detected.add(a)
    assert detected == flats_of(ranks)


def local_mixed(word):
    """All local pairs A,S by the three ranks, signed by (-1)^|S|."""
    r = schubert(word)
    out = Counter()
    for a in range(len(r)):
        i = a.bit_count()
        for s, rs in enumerate(r):
            out[i, r[s & a], rs, r[s | a]] += (-1) ** s.bit_count()
    return [(i, b, s, t, v) for (i, b, s, t), v in out.items() if v]


def ninety():
    """Use block ranks and signed counts, independently of the word identity."""
    coeff, _ = witness(3)
    byword = {word: local_mixed(word) for word in coeff}
    tables = []
    for sign in (1, -1):
        blocks = [w for w, v in coeff.items() for _ in range(sign * v)]
        assert len(blocks) == 10
        dp = {(0, 0, 0, 0): 1}
        for word in blocks:
            nxt = Counter()
            for (i, b, s, t), u in dp.items():
                for j, bb, ss, tt, v in byword[word]:
                    nxt[i + j, min(b + bb, 6), min(s + ss, 6), min(t + tt, 6)] += u * v
            dp = {key: v for key, v in nxt.items() if v}
        table = Counter()
        for (i, b, s, t), u in dp.items():
            table[i] += u * 2 ** (b + 6 - t) * 3 ** (s - b)
        assert len(table) == 91 and all(table[i] >= comb(90, i) for i in range(91))
        tables.append(table)
    a, b = tables
    assert all(a[i] - b[i] == (16 if i == 6 else 0) for i in range(91))
    print("Mixed sums over six out of 90", a[6], b[6], "other 90 sizes identical")


def check_polar(ranks, n):
    t = Symbol("t")
    r = ranks[-1]
    chi = Poly(sum((-1) ** s.bit_count() * t ** (r - ranks[s]) for s in range(2**n)), t)
    # μ_j / 2^j from (-1-z)^(r-1) * reduced_chi(z/(1+z)).
    reduced = chi.exquo(Poly(t - 1, t))
    poly = Poly(
        (-1) ** (r - 1)
        * sum(c * t**i * (1 + t) ** (r - 1 - i) for (i,), c in reduced.terms()),
        t,
    )
    assert min(poly.all_coeffs()) >= 0
    for d, b in ((2, 1), (3, 2), (5, 3), (6, 4)):
        actual = degree(ranks, [b] * n, [d] * n)
        assert actual == sum(c * b**j * (d - b) ** (r - j) for (j,), c in poly.terms())


def check_ideals():
    mat = [[1, 0, 1], [0, 1, 1]]
    r = schubert("110")
    for low, high in [
        ((1, 1, 1), (2, 2, 2)),
        ((2, 2, 2), (3, 3, 3)),
        ((1, 1, 2), (2, 2, 3)),
        ((1, 2, 2), (2, 3, 3)),
        ((2, 3, 5), (2, 3, 5)),
        ((2, 3, 1), (4, 3, 5)),
        ((1, 3, 3), (3, 5, 4)),
        ((1, 2, 3), (1, 2, 3)),
    ]:
        weights = tuple(1 if b == 1 else c for b, c in zip(low, (1, 11, 23)))
        expected = degree(r, low, high)
        actual = solve_system(mat, high, (7, 17, 31), low, weights)
        assert actual == expected
        print("Low", low, "high", high, "exact length", actual)


def main():
    rng = Random(10791)
    families = [schubert(w) for w in ("", "1", "100", "111", "110", "1010", "110101")]
    families.append(graph_rank([(i, j) for j in range(4) for i in range(j)], 4))
    total = 0
    for r in families:
        n = (len(r) - 1).bit_length()
        check_mixed(r, n)
        if n:
            check_polar(r, n)
        for _ in range(20):
            low = [rng.randrange(1, 5) for _ in range(n)]
            high = [x + rng.randrange(4) for x in low]
            assert degree(r, low, high) == convolution(r, low, high)
            total += 1
    print(total, "flag recursions with both ends checked, mixed and polar tests passed")
    check_ideals()
    ninety()


if __name__ == "__main__":
    main()
