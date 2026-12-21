"""Exact tests of the Euler integral and the overlap hierarchy.

The finite Euler weights below are computed by Boolean inversion of
the intersections on generic linear flag cells. In the nonlinear example
the graph likelihood equations and the polar fibers are solved separately.
"""

from __future__ import annotations

from collections import Counter
from itertools import combinations, product
from math import prod

from genus import area
from reciprocal import subset_transform
from sympy import QQ, Poly, Rational, groebner, symbols


def rank_table(points):
    """Rank in the projective plane using homogeneous 3 by 3 minors."""
    assert len(set(points)) == len(points)
    bases = [
        2**i + 2**j + 2**k
        for i, j, k in combinations(range(len(points)), 3)
        if area(points[i], points[j], points[k])
    ]
    return [
        min(mask.bit_count(), 2) + any(mask & b == b for b in bases)
        for mask in range(1 << len(points))
    ]


def mask_product(zero_sets, n):
    """Multiplicities of the diagonal Smith orders, before adding flag markers."""
    orders = [0] * (1 << len(zero_sets))
    for i in range(n):
        pattern = sum(((s >> i) & 1) << j for j, s in enumerate(zero_sets))
        orders[pattern] += 1
    return tuple(orders)


def weights(ranks):
    """Exact signed Euler weights on all flag layers."""
    rows = []
    for layer in range(ranks[-1] + 1):
        row = [int(r <= layer) for r in ranks][::-1]
        subset_transform(row, -1)
        row.reverse()
        assert sum(row) == 1
        for f, r in enumerate(ranks):
            assert sum(a for s, a in enumerate(row) if s & f == f) == int(r <= layer)
        rows.append(row)
    return rows


def measure(ranks, k):
    """Exact signed coefficients of the marked radicals on a product of flags."""
    n = len(ranks).bit_length() - 1
    cells = [
        (p, s, a)
        for p, layer in enumerate(weights(ranks))
        for s, a in enumerate(layer)
        if a
    ]
    coefficients = Counter()
    for z in product(cells, repeat=k):
        layers, zeros, values = zip(*z)
        powers = mask_product(zeros, n)
        # The chosen layers contribute in disjoint slots above the pattern powers.
        coefficients[layers, powers] += prod(values)
    assert coefficients.total() == (ranks[-1] + 1) ** k
    return {x: y for x, y in coefficients.items() if y}


def monomial(vals, powers):
    return prod(a**p for a, p in zip(vals, powers) if p)


def test_integral(ranks, k):
    n, r = len(ranks).bit_length() - 1, ranks[-1]
    exact = measure(ranks, k)
    for xs, ds in [
        ([i * i + 3 for i in range(1 << k)], [2 + i for i in range(k)]),
        ([1 - 3 * i for i in range(1 << k)], [7, -2, 3][:k]),
    ]:
        ys = list(xs)
        subset_transform(ys, 1)
        steps = [
            [v**j - (v ** (j + 1) if j < r else 0) for j in range(r + 1)] for v in ds
        ]
        by_euler = sum(
            weight * monomial(ys, hist) * prod(steps[j][s] for j, s in enumerate(layer))
            for (layer, hist), weight in exact.items()
        )
        values = []
        for v in ds:
            arr = [(-1) ** s.bit_count() * v**u for s, u in enumerate(ranks)]
            subset_transform(arr, 1)
            values.append(arr)
        dual = xs[::-1]
        subset_transform(dual, 1)
        dual = [(-1) ** i.bit_count() * e for i, e in enumerate(reversed(dual))]
        direct = by_degrees = 0
        for sets in product(range(1 << n), repeat=k):
            hist = mask_product(sets, n)
            direct += monomial(xs, hist) * prod(
                ds[j] ** ranks[a] for j, a in enumerate(sets)
            )
            by_degrees += monomial(dual, hist) * prod(
                values[j][a] for j, a in enumerate(sets)
            )
        assert direct == by_euler == by_degrees
    return len(exact)


def bkk_test(parameter, mask, polar):
    """Saturate a projective polar fiber or a weighted log gradient."""
    x, y, z, v = symbols("x y z v")
    h = z + x + 2 * y
    extras = [x + y - 3 * z, x * y - parameter * z * z]
    factors = [x, y, z] + [a for i, a in enumerate(extras) if (mask >> i) & 1]
    f = prod(factors)
    if polar:
        eqs = [f.diff(x) - f.diff(z), f.diff(y) - 2 * f.diff(z)]
    else:
        # The graph coordinates are the homogeneous factors divided by h^degree.
        w = [3, 5, 7, 11, 13][: len(factors)]
        total = sum(a * Poly(p, x, y, z).total_degree() for p, a in zip(factors, w))
        eqs = [
            h
            * sum(
                a * p.diff(t) * prod(factors[:i] + factors[i + 1 :])
                for i, (p, a) in enumerate(zip(factors, w))
            )
            - f * h.diff(t) * total
            for t in [x, y]
        ]
    eqs = [p.subs(z, 1) for p in [*eqs, v * h * f - 1]]
    gb = groebner(eqs, v, x, y, order="grevlex", domain=QQ, method="f5b")
    assert gb.is_zero_dimensional
    lex = gb.fglm("lex")
    assert all(lex.reduce(g)[1] == 0 for g in eqs)
    assert len(lex) == 3
    for var, p in zip((v, x), list(lex)[:-1]):
        assert (p - var).free_symbols <= {y}
    q = Poly(lex[-1], y, domain=QQ)
    assert q.is_sqf
    return q.degree()


def plane_test():
    t = symbols("t")
    for u in [2, 4, Rational(9, 4)]:
        eliminant = Poly(t**2 - 3 * t + u, t, domain=QQ)
        reduced = eliminant.sqf_part()
        real = len(reduced.intervals())
        expected = [1, 3, 3, 5 + reduced.degree()]
        result = [bkk_test(u, mask, True) for mask in range(4)]
        likelihood = [bkk_test(u, mask, False) for mask in range(4)]
        assert result == likelihood == expected
        assert result[3] - result[2] - result[1] + result[0] == reduced.degree()
        print("parameter", u, "polar", result, "graph ML", likelihood, "real", real)


def binary_check():
    """Compare complete enumerators and the overlap evaluation coefficientwise."""
    # Entries of the binary columns are encoded from the low bit upward.
    columns = (1, 2, 3, 5, 5, 0)
    r, n = 3, len(columns)
    words = [
        sum(1 << i for i, a in enumerate(columns) if (m & a).bit_count() % 2 == 0)
        for m in range(1 << r)
    ]  # The sets of zeros of all codewords.
    assert len(set(words)) == 1 << r
    ranks = []
    for a in range(1 << n):
        available = sum((s & a) == a for s in words)
        rank = r + 1 - available.bit_length()
        assert available == 2 ** (r - rank)
        ranks.append(rank)
    for k in (1, 2, 3):
        expected = Counter()
        obtained = Counter()
        zeros = Counter(mask_product(t, n) for t in product(words, repeat=k))
        for t in product(range(1 << n), repeat=k):
            expected[mask_product(t, n)] += 2 ** (k * r - sum(ranks[a] for a in t))
        # Expand Y_J into the sum of x_T over T contained in J, one
        # coordinate at a time. This uses just the complete enumerator.
        for powers, multiplicity in zeros.items():
            hist = Counter({(0,) * (1 << k): multiplicity})
            for j, power in enumerate(powers):
                for _ in range(power):
                    nxt = Counter()
                    for exps, c in hist.items():
                        for atom in range(1 << k):
                            if atom & j == atom:
                                v = list(exps)
                                v[atom] += 1
                                nxt[tuple(v)] += c
                    hist = nxt
            obtained.update(hist)
        assert expected == obtained
        print("binary genus", k, "checked", len(obtained), "coefficients")


def tiny_averages():
    u = [0, 1, 1, 2, 1, 2, 2, 2]
    w = [0, 1, 1, 1, 1, 2, 2, 2]
    left = measure(u, 1)
    right = measure(w, 1)

    def table(h):
        return {(p[0], orders[1]): v for (p, orders), v in h.items()}

    assert table(left) == {(0, 0): 1, (1, 0): -2, (1, 1): 3, (2, 3): 1}
    assert table(right) == {(0, 0): 1, (1, 0): -1, (1, 1): 1, (1, 2): 1, (2, 3): 1}
    for i in range(3):
        for table_ in (left, right):
            assert sum(v * a[1] for (p, a), v in table_.items() if p == (i,)) == (
                0 if i == 0 else 3
            )


def main():
    plane_test()
    tiny_averages()
    binary_check()
    pts = [(0, 0), (1, 0), (2, 0), (0, 2), (2, 3)]
    ranks = rank_table(pts)
    for k in range(1, 4):
        print("n=5 k=", k, "nonzero signed records", test_integral(ranks, k))
    # A star and a triangle have equal two-input tables. Three sets
    # distinguish them because a common center differs from pairwise crossings.
    star = [(0, 0), (1, 4), (2, 8), (4, 20), (5, 25), (3, 18), (4, 24)]
    triangle = [(0, 0), (2, 0), (0, 2), (1, 0), (0, 1), (1, 1), (2, 3)]
    a, b = rank_table(star), rank_table(triangle)
    assert measure(a, 2) == measure(b, 2)
    assert measure(a, 3) != measure(b, 3)
    print("Seven outcomes, two observations agree and three distinguish.")


if __name__ == "__main__":
    main()
