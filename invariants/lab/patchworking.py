"""Cell, trace and inertia tests for the cyclic quadratic systems."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product
from math import lcm, prod

from sympy import Matrix, Poly, expand, symbols


def rank2(rows):
    pivots = {}
    for row in rows:
        b = sum((x % 2) << i for i, x in enumerate(row))
        while b:
            i = b.bit_length() - 1
            if i not in pivots:
                pivots[i] = b
                break
            b ^= pivots[i]
    return len(pivots)


def cell(rows, dimension):
    D = []
    for costs in rows:
        active = [ex for cost, ex in costs if cost == min(c[0] for c in costs)]
        assert len(active) == 2
        D.append(tuple(a - b for a, b in zip(*active, strict=True)))
    assert len(D) == dimension
    d = abs(int(Matrix(D).det()))
    assert d
    return d, 1 << (dimension - rank2(D))


def special_lift(r):
    n = 3 * r
    units = [tuple(int(j == i) for j in range(n)) for i in range(n)]

    def twice(v):
        return tuple(2 * a for a in v)

    def plus(v, w):
        return tuple(a + b for a, b in zip(v, w, strict=True))

    zero = (0,) * n
    volume = real = 0
    # Double every height and weight, avoiding fractions.
    for word in [(0,) * r] + list(product((1, 2), repeat=r)):
        rows = []
        for i, s in enumerate(word):
            x, z, y = units[3 * i : 3 * i + 3]
            y1 = units[(3 * i + 5) % n]
            X, Z, Y1 = [(0, 0, 0), (2, 2, 4), (5, 3, 8)][s]
            Y = [0, 4, 8][word[i - 1]]
            rows.extend(
                [
                    ((2 * X, twice(x)), (8, zero), (Y1, y1)),
                    ((2 * Z, twice(z)), (6, zero), (Y1, y1)),
                    ((2 * Y, twice(y)), (X + Z, plus(x, z)), (2 + X, x), (4 + Z, z)),
                ]
            )
        d, upper = cell(rows, n)
        assert d == (8**r - 4**r if not any(word) else 2**r)
        assert upper == 2**r
        # Explicit sign solutions using one independent free sign per block.
        for signs in product((-1, 1), repeat=r):
            for s, w in zip(signs, word, strict=True):
                x, z, y1 = [(s, s, 1), (s, -1, 1), (-s, s, -1)][w]
                if w == 0:
                    assert x * x == z * z == y1 and x * z == 1
                elif w == 1:
                    assert x * x == z * z == y1 and x * z + x == 0
                else:
                    assert 1 + y1 == 0 and z * z == 1 and x + z == 0
        volume += d
        real += upper
    assert volume == 8**r and real == 4**r + 2**r
    return real


def primary(r):
    choices = list(product((0, 1), (0, 1), ((1, 0), (0, 1), (1, 1))))
    best = 0
    for word in product(choices, repeat=r):
        n = 3 * r
        M = [[2 * int(i == j) for j in range(n)] for i in range(n)]
        k = 1
        for i, (a, b, (p, q)) in enumerate(word):
            j = 3 * i
            M[j][(j + 5) % n] = -a
            M[j + 1][(j + 5) % n] = -b
            M[j + 2][j] = -p
            M[j + 2][j + 1] = -q
            k *= p * a + q * b
        d = abs(int(Matrix(M).det()))
        assert d == 8**r - 2**r * k
        rank = rank2(M)
        assert rank >= (2 * r if k else r)
        best = max(best, 2 ** (n - rank) + 8**r - d)
    assert best == 4**r + 2**r


def single():
    x, y, z, e, f, g, a, b, c, d = symbols("x y z e f g a b c d")
    P = expand(
        prod(
            y**2 - e * i * x - f * j * z - g * i * j * x * z
            for i, j in product((-1, 1), repeat=2)
        )
    )
    P = Poly(P.subs({x**2: a + b * y, z**2: c + d * y}), y)
    assert P.nth(8) == 1 and P.nth(7) == 0 and P.nth(6) == -2 * b * d * g**2
    H = Poly(P.as_expr().subs({b: 1, d: 1, g: 1}), y)
    s = [8]
    for k in range(1, 5):
        s.append(
            expand(
                -sum(H.nth(8 - j) * s[k - j] for j in range(1, k)) - k * H.nth(8 - k)
            )
        )
    assert s == [
        8,
        0,
        4,
        6 * (a + c + e**2 + f**2),
        4 + 8 * (a * e**2 + c * f**2 + a * c) + 32 * e * f,
    ]
    # Strict contraction. Use rational lower bounds for the three square roots.
    dx, dz = F(2, 100), F(4, 100)
    assert dx + dz + dx * (1 + dz) + dz < F(13, 100)
    assert (
        F(98, 100) ** 2 < 1 - dx
        and F(96, 100) ** 2 < 1 - dz
        and F(93, 100) ** 2 < 1 - F(13, 100)
    )
    df = (2 + dz) / (200 * F(98, 100)) + (2 + dx) / (100 * F(96, 100))
    assert df / (2 * F(93, 100)) < F(3, 100)


def balanced(a, b):
    """Necessary conditions for a contribution to trace in a cycle."""
    r = len(a)
    for w in product(range(5), repeat=r):
        for i, (j, k) in enumerate(zip(a, b, strict=True)):
            x, z, _y = [((j >> d) & 1) + ((k >> d) & 1) for d in range(3)]
            p, q = w[i] - (w[i] - x) % 2, w[i] - (w[i] - z) % 2
            if min(p, q) < 0 or p + q < w[i]:
                break
            h = 2 * w[(i + 1) % r] - (
                ((a[(i + 1) % r] >> 2) & 1) + ((b[(i + 1) % r] >> 2) & 1)
            )
            if not 0 <= 2 * h <= x + p + z + q:
                break
        else:
            return True
    return False


def trace_obstructions():
    for words in [
        [(4, 0), (6, 1), (2, 4), (0, 5)],
        list(product((0, 2), (0, 2), (4,))),
    ]:
        for a, b in combinations_with_replacement(words, 2):
            assert not balanced(a, b)


def hermite_matrix(coeffs):
    """Construct the actual multiplication trace form in the squarefree basis."""
    r = len(coeffs)
    n = 3 * r
    basis = list(product((0, 1), repeat=n))

    def plus(x, y):
        return tuple(a + b for a, b in zip(x, y, strict=True))

    @cache
    def reduce_word(alpha):
        if max(alpha) <= 1:
            return {alpha: 1}
        j = next(k for k, v in enumerate(alpha) if v >= 2)
        i, kind = divmod(j, 3)
        gamma = list(alpha)
        gamma[j] -= 2
        c = coeffs[i]
        if kind < 2:
            choices = [(c[2 * kind], ()), (c[2 * kind + 1], ((3 * i + 5) % n,))]
        else:
            choices = [
                (c[4], (3 * i,)),
                (c[5], (3 * i + 1,)),
                (c[6], (3 * i, 3 * i + 1)),
            ]
        ans = Counter()
        for factor, indices in choices:
            m = gamma.copy()
            for k in indices:
                m[k] += 1
            for k, v in reduce_word(tuple(m)).items():
                ans[k] += v * factor
        return dict(ans)

    tr = {a: sum(reduce_word(plus(a, b)).get(b, 0) for b in basis) for a in basis}

    @cache
    def entry(alpha):
        return sum(v * tr[k] for k, v in reduce_word(alpha).items())

    return [[entry(plus(a, b)) for b in basis] for a in basis]


def inertia(matrix):
    """Symmetric Bareiss elimination with a common positive denominator."""
    divisor = lcm(*(c.denominator for row in matrix for c in row))
    A = [[int(c * divisor) for c in row] for row in matrix]
    prev = 1
    counts = Counter()
    for k in range(len(A)):
        i = next(i for i in range(k, len(A)) if A[i][i])
        if k != i:
            A[k], A[i] = A[i], A[k]
            for row in A:
                row[i], row[k] = row[k], row[i]
        pivot = A[k][k]
        counts[pivot * prev > 0] += 1
        for i in range(k + 1, len(A)):
            for j in range(k + 1, i + 1):
                q, rem = divmod(pivot * A[i][j] - A[i][k] * A[k][j], prev)
                assert rem == 0
                A[j][i] = A[i][j] = q
        prev = pivot
    return counts[True], counts[False]


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    single()
    trace_obstructions()
    for r in range(1, 4):
        primary(r)
        best = special_lift(r)
        print(
            f"r={r}, degree {8**r}, sharp fine bound {best}, explicit real count {6**r}"
        )
    t = F(1, 100)
    for r in (1, 2):
        for coeff, target in [
            ((1, F(1, 100), 1, F(1, 50), -1, -1, -1), 6**r),
            ((t**4, 1, t**3, 1, t, t**2, 1), 4**r + 2**r),
        ]:
            pos, neg = inertia(hermite_matrix([coeff] * r))
            assert pos + neg == 8**r and pos - neg == target
            print(
                f"r={r}, inertia ({pos},{neg}), signature {pos - neg}, real multiplication rank {8**r + neg}"
            )


if __name__ == "__main__":
    main()
