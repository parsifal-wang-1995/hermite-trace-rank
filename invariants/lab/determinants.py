"""Exact determinant tests and the two-step invariant of seven points."""

from __future__ import annotations

from collections import Counter
from itertools import product
from math import comb, prod

from chains import bits, tutte
from reciprocal import flats_of, subsets
from sympy import Matrix, Poly, Rational, resultant, symbols
from two_sides import mobius


def seven(inside):
    if inside:
        base, p = [(0, 0), (1, 0), (2, 0), (0, 1), (2, 1)], (0, -1)
    else:
        base, p = [(i, i * i) for i in range(5)], (0, 0)
    return Matrix([[1, x, y, 0] for x, y in base] + [[1, *p, 1], [1, *p, 2]]).T


def table(mat):
    return [mat[:, list(bits(i))].rank() for i in range(2**mat.cols)]


def beta(rank, f):
    return sum((-1) ** (rank[f] + s.bit_count()) * rank[s] for s in subsets(f))


def exponents(rank):
    full = len(rank) - 1
    weights = Counter()
    for f in range(1, full + 1):
        mu = mobius(rank, f, full ^ f)
        b = beta(rank, f)
        assert mu >= 0 and b >= 0
        weights[f] = mu * b
    weights = +weights
    assert set(weights) <= flats_of(rank)
    assert weights.total() == rank[-1] * mobius(rank, 0, full)
    for i in bits(full):
        assert sum(v for f, v in weights.items() if (f >> i) & 1) == mobius(
            rank, 0, full
        )
    return weights


def polynomial_by_pairs(rank):
    total = Counter()
    for t, rt in enumerate(rank):
        if rt != rank[-1]:
            continue
        for b in subsets(t):
            lo, hi = b.bit_count(), t.bit_count()
            for j in range(lo, hi + 1):
                total[j] += (-1) ** (rt + lo + hi - j) * rank[b] * comb(hi - lo, j - lo)
    assert min(total.values()) >= 0
    return +total


def flag_matrix(rank):
    n = (len(rank) - 1).bit_length()
    bases = [b for b, r in enumerate(rank) if r == rank[-1] == b.bit_count()]
    flags = []
    for b in bases:
        selected, seen = 0, set()
        rows = []
        for i in bits(b):
            selected |= 1 << i
            closure = {
                j for j in range(n) if rank[selected | (1 << j)] == rank[selected]
            }
            layer = closure - seen
            if max(layer) > i:
                break
            rows.append([int(j in layer) for j in range(n)])
            seen = closure
        else:
            v = Matrix(rows)
            flags.append([v[:, list(bits(j))].det() for j in bases])
    h = Matrix(flags)
    assert h.rows == h.rank() == mobius(rank, 0, len(rank) - 1)
    return bases, h


def check_flags(rank):
    """On two affine lines in weight space, test every polynomial coefficient."""
    n = (len(rank) - 1).bit_length()
    bases, h = flag_matrix(rank)
    weights = exponents(rank)
    hist = Counter()
    for f, m in weights.items():
        hist[f.bit_count()] += m
    assert hist == polynomial_by_pairs(rank)

    def gram(z):
        gram = (
            Matrix(
                h.rows,
                h.cols,
                lambda i, j: h[i, j] * prod(z[k] for k in bits(bases[j])),
            )
            * h.T
        )
        return int(gram.det(method="domain-ge"))

    def expected(z):
        return prod(sum(z[j] for j in bits(f)) ** m for f, m in weights.items())

    ratio = Rational(gram([1] * n), expected([1] * n))
    assert ratio != 0
    for slope in (1, 2):
        for t in range(weights.total() + 1):
            z = [i**3 + 2 + (t - 1) * (i + 1) ** slope for i in range(n)]
            assert gram(z) == ratio * expected(z)
    return hist


def test_pair():
    a, b = (table(seven(side)) for side in (True, False))
    assert tutte(a) == tutte(b)
    for rank in (a, b):
        assert [tutte(rank)[s, r] for s, r in [(3, 2), (4, 3), (5, 3)]] == [1, 9, 1]
    for rank, expected in (
        (a, {1: 39, 3: 2, 4: 2, 5: 2, 7: 3}),
        (b, {1: 39, 3: 3, 5: 3, 7: 3}),
    ):
        hist = check_flags(rank)
        assert hist == expected
        print(
            "Seven-point determinant weights",
            sorted(hist.items()),
            "total",
            hist.total(),
        )
        flags = Counter(
            (rank[u], rank[v])
            for v in range(128)
            if v.bit_count() == 5
            for u in subsets(v)
            if u.bit_count() == 3
        )
        assert flags.total() == 210
        print("  (3,5)-flags", sorted(flags.items()))
    assert check_small_diagonal()


def check_small_diagonal():
    r = schubert_three()
    return check_flags(r) == {1: 3, 3: 1}


def schubert_three():
    return table(Matrix([[1, 0, 1], [0, 1, 1]]))


def positive_powers():
    """Compute the actual dual polynomial for x,y,x+y to powers 2..7."""
    u, a, b, c = symbols("u a b c")
    for k in range(1, 7):
        r = resultant(a * u**k + c * (u + 1) ** k, b + c * (u + 1) ** k, u)
        f = Poly(r, a, b, c)
        assert f.total_degree() == 2 * k and f.is_irreducible
        # A general normal at the parametrized point of power k+1.
        for t in (1, 3, 7):
            normal = {a: -((t + 1) ** k), b: -((t * (t + 1)) ** k), c: t**k}
            g = [r.diff(v).subs(normal) for v in (a, b, c)]
            assert r.subs(normal) == 0 and g[1] != 0
            assert g[0] == g[1] * t ** (k + 1)
            assert g[2] == g[1] * (t + 1) ** (k + 1)
    for rank, m in product(range(1, 12), range(1, 12)):
        polar = [
            comb(rank, j) * (m - 1) ** j * m ** (rank - 1 - j) for j in range(rank)
        ]
        assert sum(polar) * m == (2 * m - 1) ** rank - (m - 1) ** rank
    print(
        "Positive-power resultants, irreducibility, dual tangencies and polar sums passed"
    )


def main():
    test_pair()
    for mat in (
        Matrix([[1, 1, 0, 1], [0, 0, 1, 1]]),
        Matrix([[1, 1, 0, 0], [0, 0, 1, 1]]),
        Matrix([[1, 0, 1, 0], [0, 1, 1, 0], [0, 0, 0, 1]]),
    ):
        check_flags(table(mat))
    positive_powers()


if __name__ == "__main__":
    main()
