"""Exact checks for "When a sparse multiple root splits".

The proof of the general interpolation lemma is in the paper. Here we
verify its key linear algebra on the twenty-point system and independently
check the counterexample to simultaneous Newton nondegeneracy.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod

from sympy import (
    QQ,
    Matrix,
    Poly,
    Rational,
    cancel,
    chebyshevt,
    expand,
    factor,
    groebner,
    oo,
    resultant,
    symbols,
)
from twenty_boxes import certify


def gaussian(n, m):
    q = symbols("q")
    weights = Counter(map(sum, combinations_with_replacement(range(m + 1), n)))
    series = sum(count * q**d for d, count in weights.items())
    quotient = prod((1 - q ** (i + m)) / (1 - q**i) for i in range(1, n + 1))
    assert cancel(series - quotient) == 0
    assert sum(weights.values()) == comb(n + m, n)
    assert 2 * sum(d * c for d, c in weights.items()) == n * m * comb(n + m, n)
    return tuple(weights[d] for d in range(n * m + 1))


def recurrence(n, N):
    v = symbols(f"v1:{n + 1}")
    h = [1]
    for d in range(1, N + 1):
        h.append(
            expand(sum(j * v[j - 1] * h[d - j] for j in range(1, min(d, n) + 1)) / d)
        )
    return v, h


def homogeneous_quotient():
    v, h = recurrence(3, 6)
    polys = groebner(h[4:], *v, order="grevlex", domain=QQ)
    assert polys.is_zero_dimensional

    def reduce(p):
        return Poly(polys.reduce(expand(p))[1], *v, domain=QQ)

    basis = [
        reduce(prod(h[j] for j in p))
        for p in combinations_with_replacement(range(4), 3)
    ]
    mono = sorted({a for b in basis for a in b.monoms()})
    assert len(mono) == 20
    assert Matrix([[b.coeff_monomial(a) for a in mono] for b in basis]).rank() == 20
    # The determinant in Theorem D should be nonsingular after reduction
    # in the two copies of the quotient, even at the singular fiber.
    w = symbols("w1:4")
    t = symbols("t")
    z = [b + t ** (i + 1) * (a - b) for i, (a, b) in enumerate(zip(v, w, strict=True))]

    def integral(p):
        return sum(c / (k + 1) for (k,), c in Poly(p, t).terms())

    B = Matrix(
        3,
        3,
        lambda i, j: integral(
            (j + 1)
            * t**j
            * h[i + 4].diff(v[j]).subs(dict(zip(v, z, strict=True)), simultaneous=True)
        ),
    )
    assert (
        B * (Matrix(v) - Matrix(w))
        - Matrix(h[4:])
        + Matrix(h[4:]).subs(dict(zip(v, w, strict=True)))
    ).applyfunc(expand) == Matrix.zeros(3, 1)
    determinant = Poly(B.det(), *v, *w)

    def col(alpha):
        b = reduce(prod(x**k for x, k in zip(v, alpha, strict=True)))
        return Matrix([b.coeff_monomial(a) for a in mono])

    cols = {a: col(a) for e in determinant.monoms() for a in (e[:3], e[3:])}
    pairing = Matrix.zeros(20, 20)
    for e, c in determinant.terms():
        pairing += c * cols[e[:3]] * cols[e[3:]].T
    assert pairing.rank() == 20
    print(
        "Singular fiber. Rank of both the product basis and the reduced determinant is 20."
    )


def section():
    x, y, z, u = symbols("x y z u")
    v, h = recurrence(3, 6)
    change = {v[0]: x, v[1]: y - x**2 / 2, v[2]: z - x * y + x**3 / 3}
    w = 5 - 6 * y - u**2 / 4 + u * y - y**2 / 2
    F = u**3 / 20 - u * y**2 / 2 + (y + 13) * w + 27 * u
    G = (
        u * (-(u**3) / 30 + u**2 * y / 4 - u * y**2 / 2 + y**3 / 6 + 2 - 3 * y)
        + w**2 / 2
    )
    f, g, j = (
        h[4].subs(change) - 5 + 6 * y,
        h[5].subs(change) + 27 * x + 13 * z,
        h[6].subs(change) + 2 - 3 * y,
    )
    lift = w.subs(u, x * x) / x
    assert cancel(f.subs(z, lift)) == 0
    assert cancel(x * g.subs(z, lift) - F.subs(u, x * x)) == 0
    assert cancel(x * x * j.subs(z, lift) - G.subs(u, x * x)) == 0
    P = Poly.from_list(
        [
            1,
            -420,
            61620,
            -4097800,
            133737450,
            -2155431600,
            15529708000,
            -36758148000,
            33899340000,
            -11201680000,
            399600000,
        ],
        u,
        domain=QQ,
    )
    assert expand(resultant(F, G, y) * 69120000 - u**2 * P.as_expr()) == 0
    cuts = [0, Rational(1, 10), Rational(4, 5), 1, 2, 15, 24, 25, 60, 101, 200]
    assert all(P.eval(a) * (-1) ** i > 0 for i, a in enumerate(cuts))
    assert P.count_roots(0, oo) == 10
    a = (
        -21 * u**6
        + 1974 * u**5
        - 50380 * u**4
        + 354470 * u**3
        + 304400 * u**2
        - 481400 * u
        + 39600
    )
    b = -56 * u**5 + 5110 * u**4 - 128110 * u**3 + 947100 * u**2 - 699800 * u + 25200

    def ring(p):
        return Poly(p, u, domain=QQ) % P

    assert ring(b).gcd(P).degree() == 0
    Y = ring(a) * ring(b).invert(P) % P
    assert all(ring(e.subs(y, Y.as_expr())).is_zero for e in (F, G))
    # In Q[u,x]/(P(u),x²-u), the section coordinates are x, Y and x Z.
    Z = ring(w.subs(y, Y.as_expr())) * ring(u).invert(P) % P
    rows = []
    for lam in combinations_with_replacement(range(4), 3):
        deg = lam.count(1) + lam.count(3)
        p = ring(u ** (deg // 2)) * Y ** lam.count(2) * Z ** lam.count(3) % P
        rows.append(
            [p.nth(i) if d == deg % 2 else 0 for d in range(2) for i in range(10)]
        )
    M = Matrix(rows)
    # A nonsingular reduction at a good prime proves nonsingularity over Q.
    assert (
        M.applyfunc(lambda e: int(e.p) * pow(int(e.q), -1, 1009) % 1009).det() % 1009
        != 0
    )
    print(
        "Simple section. Resultant, ten positive roots, lifts and twenty independent products verified."
    )


def duality():
    A = Matrix([[1] * 5, list(range(5)), [0, 0, 1, 1, 4]])
    C = Matrix([[-5, 12, -9, 2, 0], [-2, 5, -3, -1, 1]])
    Bt = Matrix([[1, -1, -1, 1, 0], [-2, 5, -3, -1, 1]])
    Dt = Matrix([[1] * 5, list(range(5)), [0, 3, 4, 0, -3]])
    assert A * Bt.T == Matrix.zeros(3, 2) and C * Dt.T == Matrix.zeros(2, 3)
    for M in (A, C, Bt, Dt):
        assert all(M[:, j].det() for j in combinations(range(5), M.rows))
    X, Y, u, v = symbols("X Y u v")
    f, g = C * Matrix([X**k * Y**j for k, j in zip(A.row(1), A.row(2), strict=True)])
    value = (5 - 12 * X) / (X**2 * (2 * X - 9))
    assert cancel(f.subs(Y, value)) == 0 and f.diff(Y).subs(X, 1) != 0
    residual = factor(g.subs(Y, value) / (X - 1) ** 4)
    assert residual.subs(X, 1) == Rational(75, 49)

    def principal(M, H):
        terms = Matrix(
            [
                sum((k * u + j * v) ** d / factorial(d) for d in range(4))
                for k, j in zip(H.row(1), H.row(2), strict=True)
            ]
        )
        initials = []
        for p in M * terms:
            pp = Poly(p, u, v)
            height = min(i + 2 * j for i, j in pp.monoms())
            initials.append(
                sum(c * u**i * v**j for (i, j), c in pp.terms() if i + 2 * j == height)
            )
        return initials

    assert principal(C, A) == [-7 * v - 3 * u**2, 7 * u * v + 3 * u**3]
    assert principal(Bt, Dt) == [-7 * v + 2 * u**2, -21 * u * v + 3 * u**3]
    print(
        "H-duality. Bases, all maximal minors, local leading terms and lengths 4 and 3 verified."
    )


def two_parameters():
    a, b, t = symbols("a b t")
    S = 1 - 4 * a * b * t + (4 * (a * a + b * b) - 2) * t * t - 4 * a * b * t**3 + t**4
    for n in range(1, 13):
        # Compare coefficients in S' = S(log S)'.
        rhs = -4 * sum(
            chebyshevt(k, a) * chebyshevt(k, b) * t ** (k - 1) for k in range(1, n + 3)
        )
        assert Poly(S.diff(t) - S * rhs, t).nth(n + 1).expand() == 0
        assert (
            Poly(chebyshevt(n + 1, a), a).gcd(Poly(chebyshevt(n + 2, a), a)).degree()
            == 0
        )


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    for i in range(1, 9):
        for j in range(1, 9):
            gaussian(i, j)
    assert gaussian(3, 3) == (1, 1, 2, 3, 3, 3, 3, 2, 1, 1)
    two_parameters()
    homogeneous_quotient()
    section()
    duality()
    assert len(certify()) == 20
    print("20 certified disjoint boxes for the actual perturbation at t=1/1000.")


if __name__ == "__main__":
    main()
