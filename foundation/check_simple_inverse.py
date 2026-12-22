"""Check the graded inverse order by counting and two independent finite presentations."""

from math import gcd

import sympy as sp
from simple_inverse import profile


def expected(name):
    l, n = name[0], int(name[1:])
    if name in ("A2", "A3", "D4", "E6", "E7", "E8"):
        return {
            "A2": (1, 0, 0, 1),
            "A3": (4, 2, 0, 1),
            "D4": (9, 4, 1, 2),
            "E6": (3456, 2016, 6, 8),
            "E7": (118098, 67797, 1, 11),
            "E8": (2531250, 1434375, 11, 57),
        }[name]
    if l == "A":
        return (
            (n + 1) ** (n - 2),
            (n + 2) * (n + 1) ** (n - 3) // 2,
            n + 2 if n % 2 == 0 else (n + 3) // 2,
            None,
        )
    return (
        (n - 1) ** (n - 1),
        (n - 2) * (n + 1) * (n - 1) ** (n - 3) // 2,
        2 * (n - 2) if n % 2 == 0 else n - 3,
        None,
    )


def verify(name):
    x = profile(name)
    N, r, d, socle = expected(name)
    m = x.modulus
    W = x.multiplicities
    n = x.mu
    assert N == sum(W.values()) == x.rank
    assert x.normalized_rank % x.rank == 0
    assert r == x.discriminant_power
    assert 2 * sum(j * v for j, v in W.items()) == N * x.top == r * x.degree * n * (n - 1)
    assert d == x.least_weight == x.top - max(W)
    assert d == min(sum(x.variables[i][0] for i in row) for row in x.dual_monomials())
    assert all(
        gcd(m, *(c for h, (b, c) in enumerate(x.variables) if h != i)) == 1 for i in range(n)
    )
    T = x.character_table
    for j, row in enumerate(T):
        for k, mult in enumerate(row):
            assert mult >= 0 and mult == T[-1 - j][(x.target - k) % m]
    assert all(sum(row[i] for row in T) == N for i in range(m))
    rows = list(x.dual_monomials())
    if socle:
        assert len(rows) == socle
    assert len(rows) == len(set(rows)) and (len(rows) == 1) == (n < 4)
    for row in rows:
        assert len(row) < m
        chars = [x.variables[i][1] for i in row]
        assert sum(chars) % m == x.target
        attainable = {0}
        for a in chars:
            sums = {(j + a) % m for j in attainable}
            assert 0 not in sums
            attainable |= sums
    print(name, "rank", N, "discriminant power", r, "socle", len(rows), "least weight", d)
    return W


def cubic():
    """D4. Recover the weights directly from the two-coordinate basis."""
    from collections import Counter

    from inverse_algebra import BASIS, a, b

    assert (
        Counter(3 * (int(mon.subs({a: 2, b: 4})).bit_length() - 1) for mon in BASIS)
        == profile("D4").multiplicities
    )
    t, p, q, h, z = sp.symbols("t p q h z")
    S = t**4 + 16 * p + 24 * t * (z - h)
    Q = (z - h) ** 2 + 5 * t**3 * (z - h) / 6 + t**2 * p - t**6 / 72 + 4 * q / 9
    P = sp.Poly(sp.expand(Q**2 - S**3 / 72**2), z)
    J = sp.factor(sp.Matrix(P.all_coeffs()[1:]).jacobian([t, p, q, h]).det())
    v, r = sp.symbols("v r")
    H = sp.Matrix([t, v * r, v**3 + r**3, h]).jacobian([t, v, r, h]).det()
    assert sp.factor(H - 3 * (r**3 - v**3)) == 0
    assert all(
        sum(e * b for e, b in zip(exp, (1, 4, 6, 3), strict=True)) == 16
        and (exp[0] + exp[1]) % 3 == 1
        for exp in sp.Poly(J, t, p, q, h).monoms()
    )
    # The complete value Jacobian is the critical evaluation determinant times
    # the height Vandermonde. Square and check without adjoining any roots.
    for T, V, R in [(1, 2, 3), (0, 1, 3), (2, 4, 5)]:
        state = {t: T, p: V * R, q: V**3 + R**3, h: 0}
        X = sp.Matrix([[0, -V, 0, T * R], [1, 0, 0, T * T], [0, -T, 0, -V], [0, 0, 1, 0]])
        Y = sp.Matrix([[0, 0, -R, T * V], [0, 0, -T, -R], [1, 0, 0, T * T], [0, 1, 0, 0]])
        U = [sp.eye(4), X, Y, X * Y]
        det = sp.Matrix([[(i * j).trace() for i in U] for j in U]).det()
        left = J.subs(state) ** 2 * H.subs({v: V, r: R}) ** 2
        assert left == det * sp.discriminant(P.as_expr().subs(state), z) and left != 0


def quartic():
    """A3. Construct its rank-four inverse as a monic equation in p^2."""
    p, q, w, u, v, z = sp.symbols("p q w u v z")
    X = sp.Matrix([[0, 0, -q], [1, 0, -p], [0, 1, 0]])
    g = X**4 / 4 + p * X**2 / 2 + q * X
    _, a, b, c = sp.Poly(g.charpoly(w).as_expr(), w).all_coeffs()
    assert a == p**2 / 2
    assert b == p**4 / 16 + 9 * p * q**2 / 8
    assert c == p**3 * q**2 / 32 + 27 * q**4 / 64
    # Center by the three heights. u,v are the last two coefficients.
    B = sp.expand(b - a * a / 3)
    C = sp.expand(c - a * b / 3 + 2 * a**3 / 27)
    T = sp.expand(sp.solve(sp.Eq(B, u), q**2)[0])
    R = sp.cancel((C - v).subs(q**4, T**2).subs(q**2, T) * p * p)
    F = sp.Poly(R.subs(p**8, z**4).subs(p**6, z**3).subs(p**4, z**2).subs(p**2, z), z).monic()
    assert F.degree() == 4 and sp.factor(F.discriminant() / (-4 * u**3 - 27 * v**2) ** 2).is_number
    assert profile("A3").multiplicities == {0: 1, 4: 1, 8: 1, 12: 1}
    print("A3 relation", F.as_expr())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions.")
    for l, n0, n1 in (("A", 2, 15), ("D", 4, 15), ("E", 6, 8)):
        for n in range(n0, n1 + 1):
            verify(l + str(n))
    cubic()
    quartic()
