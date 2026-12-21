"""Exact tests of conductor reciprocity, pair loss and the sharp examples.

In the nodal family compute the filtered ranks from the evaluated
coordinates. In the odd family certify a leading full minor for each
restriction after clearing the last rational row. Check actual Jacobians,
not only the conductor identities.
"""

from fractions import Fraction as F
from itertools import combinations, pairwise
from math import comb, factorial, prod

import adaptive_queries
from odd_queries import isolated_table, reconstruct
from placed import bits, mask_of, midpoint, subsets
from sympy import Matrix, Poly, cancel, diff, expand, symbols


def conductor(delta, n):
    E = (1 << n) - 1
    return [delta[E] - delta[E ^ (1 << i)] for i in range(n)]


def profiles(delta, n):
    """Unlabelled orders, one per size."""
    levels = [
        min(d for s, d in delta.items() if s.bit_count() == k) for k in range(n + 1)
    ]
    return [b - a for a, b in pairwise(levels)]


def defect(delta, s):
    return 2 * delta[s] - sum(delta[s] - delta[s ^ (1 << i)] for i in bits(s))


def check_defects(delta, n):
    E = (1 << n) - 1
    b = conductor(delta, n)
    assert all(d == 0 for s, d in delta.items() if s.bit_count() < 2)
    gap = {
        s: d + delta[E] - delta[E ^ s] - sum(b[i] for i in bits(s))
        for s, d in delta.items()
    }
    defects = {s: defect(delta, s) for s in delta}
    for s, d in delta.items():
        assert defects[s] >= 0
        for i in bits(s):
            assert 0 <= gap[s ^ (1 << i)] <= gap[s]
        m = s.bit_count()
        if m < 2:
            continue
        loss = sum(delta[mask_of(p)] for p in combinations(bits(s), 2)) - d
        assert factorial(m - 2) * loss == sum(
            factorial(t.bit_count() - 3) * factorial(m - t.bit_count()) * defects[t]
            for t in subsets(s)
            if t.bit_count() >= 3
        )
    if defects[E] == 0:
        assert sum(b) == 2 * delta[E]
        assert all(x == 0 for x in gap.values())
    return b


def weighted_rows(rows, weights, n):
    """Exact row echelon over Q in ascending weight on each restriction."""
    data = {}
    for s in range(1 << n):
        labels = list(bits(s))
        pivots = {}
        chosen = []
        for i in sorted(range(len(rows)), key=weights.__getitem__):
            if len(chosen) == len(labels):
                break
            line = [F(rows[i][j]) for j in labels]
            for k, q in pivots.items():
                v = line[k]
                if v:
                    line = [x - v * y for x, y in zip(line, q)]
            if any(line):
                k = next(j for j, x in enumerate(line) if x)
                pivots[k] = [x / line[k] for x in line]
                chosen.append(weights[i])
        assert len(chosen) == len(labels)
        data[s] = chosen
    return data


def group(k):
    u = list(range(1, k))
    return [*u, -sum(u)]


def nodal(n, size=None):
    k = n // 2
    exps = group(n)
    if size is not None:
        first = group(size)
        exps = first + [(1 - first[-1]) * z for z in group(n - size)]
    w = [F(2) ** a for a in exps]
    roots = [(1 + z) / (1 - z) for z in w]
    assert len(set(roots)) == n and sum(exps) == 0
    x = [u * u - 1 for u in roots]
    y = [a * u for a, u in zip(x, roots)]
    assert all(b * b == a * a * (a + 1) for a, b in zip(x, y))
    U, X, Y = symbols("U X Y")
    P = Poly(prod(U - u for u in roots), U)
    assert P.eval(1) == P.eval(-1)
    A = expand(sum(P.nth(2 * i) * (1 + X) ** i for i in range(k + 1)))
    odd = expand(sum(P.nth(2 * i + 1) * (1 + X) ** i for i in range(k + n % 2)))
    assert odd.subs(X, 0) == 0
    B = cancel(odd / X)
    if n % 2:
        assert Poly(A, X).degree() <= k and Poly(B, X).degree() == k - 1
    else:
        assert Poly(A, X).degree() == k and Poly(B, X).degree() <= k - 2
    f = Y**2 - X**2 * (X + 1)
    g = A + Y * B
    J = diff(f, X) * diff(g, Y) - diff(f, Y) * diff(g, X)
    for a, b in zip(x, y):
        assert g.subs({X: a, Y: b}) == 0
        assert J.subs({X: a, Y: b}) != 0
    weights = [0, *range(2, n), n + 1]
    rows = [
        [a ** ((r - 3 * (r % 2)) // 2) * b ** (r % 2) for a, b in zip(x, y)]
        for r in weights
    ]
    data = weighted_rows(rows, weights, n)
    delta = {s: sum(row) for s, row in data.items()}
    b = check_defects(delta, n)
    assert b == [n + 1] * n
    E = (1 << n) - 1
    for s, row in data.items():
        m = s.bit_count()
        zero = sum(exps[i] for i in bits(s)) == 0
        if m:
            assert delta[s] == comb(m + 1, 2) - 1 + int(zero)
        for d in range(n + 2):
            r = sum(t <= d for t in row)
            if d:
                assert r == min(d, m) - int(d == m and zero)
        # A stronger check for all pairs of restrictions. The exponents
        # retained by a subset have average at most the smallest new one.
        for t in subsets(s):
            if s == t:
                continue
            kept = data[t]
            assert set(kept) < set(row)
            assert sum(kept) <= len(kept) * min(set(row) - set(kept))
    return delta, data[E]


def check_nodal(n):
    d, p = nodal(n)
    E = (1 << n) - 1
    for k in range(2, n // 2 + 1):
        e, q = nodal(n, k)
        assert p == q
        A = (1 << k) - 1
        assert [s for s in d if d[s] != e[s]] == [A, E ^ A]
        if n <= 6:
            for discount in (F(1, 3), F(7, 8)):
                for s in subsets(E):
                    same = (
                        midpoint(d, s, discount).value == midpoint(e, s, discount).value
                    )
                    assert same == (s not in (A, E ^ A))
    return len(d) * (n // 2)


def valuation(expr, t):
    top, bottom = cancel(expr).as_numer_denom()

    def least(q):
        return min(i for (i,), v in Poly(q, t).terms() if v)

    return least(top) - least(bottom)


def odd_matrix(k, j):
    n = 2 * k + 1
    list(range(n))

    # The scaled X_i/t^3 are positive. Multiply column i by t+i-j,
    # then divide the row weights out. The bottom row is now one.
    # A bottom-row minor at weight minimum uses the first m-1 powers.
    def minor(s):
        m = s.bit_count()
        if not m:
            return 0
        cols = list(bits(s))
        V = Matrix([[(i + 1) ** l for i in cols] for l in range(m)])
        assert V.det() != 0
        R = Matrix(
            [[(i - j) * (i + 1) ** l for i in cols] for l in range(m - 1)] + [[1] * m]
        )
        assert abs(R.det()) == abs(V.det())
        plain = 3 * comb(m, 2)
        bottom = 3 * comb(m - 1, 2) + 3 * k - 1 - int(j in cols)
        return bottom if m == n else min(plain, bottom)

    return {s: minor(s) for s in range(1 << n)}


def odd_jacobian(k, j):
    n = 2 * k + 1
    t, X, Y = symbols("t X Y")
    R = [(i + 1) * t**3 for i in range(n)]
    P = Poly(prod(X - a for a in R), X)
    C = R[j] - t**4
    T = t ** (3 * k + 2)
    Q, _ = P.div(Poly((X - C) ** 2, X))
    a = cancel(P.diff().eval(C) / T)
    b = cancel(P.eval(C) / T**2)
    assert valuation(a, t) > 0 and valuation(b, t) == 0
    f = (X - C) * Y - T
    g = Q.as_expr() + a * Y + b * Y**2
    J = diff(f, X) * diff(g, Y) - diff(f, Y) * diff(g, X)
    charges = []
    for i, x in enumerate(R):
        y = cancel(T / (x - C))
        assert cancel(g.subs({X: x, Y: y})) == 0
        charges.append(valuation(J.subs({X: x, Y: y}), t))
    return charges


def check_odd(k):
    n = 2 * k + 1
    E = (1 << n) - 1
    profile = None
    selected = []
    for j in range(n):
        d = isolated_table(n, j)
        if k <= 2 or j in (0, n - 1):
            delta = odd_matrix(k, j)
            assert all(d(s) == v for s, v in delta.items())
            b = check_defects(delta, n)
            if j == 0:
                assert b == odd_jacobian(k, j)
            if profile is None:
                profile = profiles(delta, n)
            assert profiles(delta, n) == profile

        def lower(s, d=d):
            assert s.bit_count() <= k
            return d(s)

        def query(s, d=d):
            assert s.bit_count() == k + 1
            return d(s)

        for decoder in (reconstruct, adaptive_queries.reconstruct):
            result, queries = decoder(n, lower, query)
            assert result == [d(E) - d(E ^ (1 << i)) for i in range(n)]
            assert max(queries) <= E
        selected.append(tuple(d(mask_of(p)) for p in combinations(range(n), k + 1)))
    assert len(set(selected)) == n


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    total = sum(check_nodal(n) for n in range(4, 9))
    print("Checked all complementary sizes on", total, "nodal-cubic restrictions.")
    for k in (1, 2, 3, 4):
        check_odd(k)
    print("Odd plane intersections on 3, 5, 7 and 9 sheets pass both decoders.")
    # A non-Gorenstein example: constants plus t times each coordinate.
    for n in range(2, 10):
        table = {s: max(s.bit_count() - 1, 0) for s in range(1 << n)}
        assert check_defects(table, n) == [1] * n
        assert defect(table, (1 << n) - 1) == n - 2
    print("Checked the factorial-weighted loss formula through nine sheets.")


if __name__ == "__main__":
    main()
