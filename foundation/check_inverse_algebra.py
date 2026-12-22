"""Exact checks for the plane cubic inverse, its flexes and the signed limits."""

from itertools import combinations_with_replacement, product
from math import prod

import sympy as sp
from inverse_algebra import (
    BASIS,
    InverseAlgebra,
    limiting_quadratics,
    signs,
    solve_real,
    ternary_invariants,
    w,
    z,
)

x, y, Z = sp.symbols("x y Z")


def universal():
    """Check Hessian, characteristic polynomial and the critical specializations symbolically."""
    u, v, r, d, q = sp.symbols("u v r d q")
    # k is absorbed in d = w-k.
    F = (x**3 + y**3) / 3 + u * x * y * Z + (v * x + r * y) * Z**2 - d * Z**3
    H = sp.hessian(F, (x, y, Z)).det()
    S, T = ternary_invariants(F, (x, y, Z))
    assert sp.expand(S - 24 * u * d - 16 * v * r - u**4) == 0
    Q = d * d + 5 * u**3 * d / 6 + u**2 * v * r - u**6 / 72 + 4 * (v**3 + r**3) / 9
    assert sp.expand(T + 72 * Q) == 0
    mixed = (
        H + 12 * q * S * F + q**2 * (48 * T * F - 12 * S * H) + q**3 * (48 * S**2 * F - 16 * T * H)
    )
    assert sp.expand(mixed - sp.hessian(F + q * H, (x, y, Z)).det()) == 0
    J = 4 * x * y - u**2
    point = {v: -(x**2) - u * y, r: -(y**2) - u * x, d: -2 * (x**3 + y**3) / 3 - u * x * y}
    assert sp.expand(S.subs(point) - J**2) == 0
    assert sp.expand(T.subs(point) + J**3) == 0
    X = sp.Matrix([[0, -v, 0, u * r], [1, 0, 0, u * u], [0, -u, 0, -v], [0, 0, 1, 0]])
    Y = sp.Matrix([[0, 0, -r, u * v], [0, 0, -u, -r], [1, 0, 0, u * u], [0, 1, 0, 0]])
    I = sp.eye(4)
    assert X * Y == Y * X and X * X + u * Y + v * I == Y * Y + u * X + r * I == sp.zeros(4)
    g = (u * X * Y + 2 * v * X + 2 * r * Y) / 3
    assert sp.expand((d * I - g).det(method="berkowitz") - Q**2 + S**3 / 72**2) == 0
    p, a, b = sp.symbols("p a b")
    cubic = 2 * p**3 + 9 * (a + b) * p**2 + 54 * a * b * p + 27 * (a + b) * a * b
    assert sp.factor(sp.discriminant(cubic, p) + 78732 * a * b * (a - b) ** 4) == 0
    print(
        "Universal Hessian pencil, affine critical relations and two characteristic polynomials checked."
    )


def finite(P, lengths):
    R = InverseAlgebra(P)
    X, Y = R.linear, R.constant
    I = sp.eye(9)
    _, p1, p2, p3, p4 = R.P.all_coeffs()
    A, B, C, D = (
        2 * X - p1 * I,
        (X**2 + 2 * Y - p2 * I) / 3,
        (2 * X * Y - p3 * I) / 3,
        Y**2 - p4 * I,
    )
    assert X * Y == Y * X and A * C == B * B and A * D == B * C and B * D == C * C
    assert sp.Matrix.hstack(*[(X**i * Y**j)[:, 0] for j in range(3) for i in range(4 - j)]) == I
    assert R.trace.det() == -(2**4) * 3**21 * R.P.discriminant() ** 4
    actual = sorted(t.length for t in R.components for _ in range(t.factor.degree()))
    assert actual == sorted(lengths)
    for t in R.components:
        A = (2 * t.linear - p1) % t.factor
        B = ((t.linear**2 + 2 * t.constant - p2).mul_ground(sp.Rational(1, 3))) % t.factor
        C = ((2 * t.linear * t.constant - p3).mul_ground(sp.Rational(1, 3))) % t.factor
        D = (t.constant**2 - p4) % t.factor
        for m in (A * C - B * B, A * D - B * C, B * D - C * C):
            assert (m % t.factor).is_zero
    return R


def examples():
    for P in [
        w**4 - 1,
        w**4 + w + 1,
        w**4 + 2 * w**3 + 3 * w**2 + w + 7,
        prod(w - h for h in (-5, -3, 1, 10)),
    ]:
        finite(P, [1] * 9)
    for r, s in [(1, 2), (-1, 2), (-2, 3), (5, 7)]:
        finite(w**2 * (w - r) * (w - s), [1, 1, 1, 3, 3])
    A = finite(w**2 * (w - 1) ** 2, [3, 3, 3])
    X, Y = A.linear, A.constant
    kernel = (X + sp.eye(9)) ** 3
    L = sp.Matrix.hstack(*kernel.nullspace())
    assert L.cols == 3
    assert (X + sp.eye(9)) ** 2 * L == Y**2 * L == (X + sp.eye(9)) * Y * L == sp.zeros(9, 3)
    assert sp.Matrix.hstack((X + sp.eye(9)) * L, Y * L).rank() == 2
    finite(w**3 * (w - 1), [1, 8])
    B = finite(w**4, [9])
    X, Y = B.linear, B.constant
    assert X**4 == 8 * X**2 * Y - 4 * Y**2 and X**3 * Y == 7 * X * Y**2
    assert X**2 * Y**2 == Y**3 == sp.zeros(9)
    print("Verified basis", BASIS, "and the trace determinant and lengths on all five strata.")


def validate_cubic(p, hs):
    f = p.factor
    A, B, c, X, Y = p.A, p.B, p.c, p.x4, p.y4
    assert (A * X * (X - 1) + c * Y * (2 * X + Y - 1)) % f == 0
    assert (B * Y * (Y - 1) + c * X * (X + 2 * Y - 1)) % f == 0
    assert (
        A * (2 * X**3 - 3 * X**2)
        + B * (2 * Y**3 - 3 * Y**2)
        + 6 * c * X * Y * (X + Y - 1)
        - 6 * (hs[-1] - hs[0])
    ) % f == 0
    J = A * B - c**2
    K = A * (2 * c - B) - c**2
    M = B * (2 * c - A) - c**2
    D = (J * K + J * M + K * M) % f
    assert D and (D * X - J * M) % f == 0 and (D * Y - J * K) % f == 0
    J4 = (-J * K * M * sp.invert(D, f)) % f
    for h, det in zip(hs, (J, K, M, J4), strict=True):
        assert (72 * D * (p.constant + p.linear * h + h * h) + det**3) % f == 0
    _, sgn = signs(f, p.interval, [J, K, M, J4, D])
    assert (
        sgn
        == {"Lower": (1, -1, -1, -1, 1), "Upper": (-1, -1, -1, 1, 1), "Both": (1, -1, -1, 1, -1)}[
            p.name
        ]
    )
    assert sp.expand(p.polynomial(x, y).subs({x: 0, y: 1}) - hs[2]) == 0


def enclosure(pair, at):
    """Rational enclosures, including the singular limits with a square root."""
    U, p = pair
    val = sp.expand(U.subs(w, at))
    if p is None:
        if val.is_Rational:
            return val, val
        # In these examples the irrational part has a rational square.
        c, r = val.as_coeff_Add()
        assert (r * r).is_Rational
        n = 10**20
        l = sp.floor(n * abs(r)) / n
        assert l * l <= r * r < (l + 1 / sp.Integer(n)) ** 2
        return (c + l, c + l + 1 / sp.Integer(n)) if r > 0 else (c - l - 1 / sp.Integer(n), c - l)
    lo, hi = p.interval
    if lo != hi:
        lo, hi = p.factor.refine_root(lo, hi, eps=sp.Rational(1, 10**80))
    a = b = 0
    for c in sp.Poly(val, z).all_coeffs():
        values = [i * j + c for i in (lo, hi) for j in (a, b)]
        a, b = min(values), max(values)
    return a, b


def real_examples():
    orders = list(combinations_with_replacement(range(-5, 0), 4))
    orders += [tuple(-sp.Rational(1, i * i) for i in (1, 2, 3, 5)), (-40, -17, -17, -3)]
    count = 0
    for hs in orders:
        limit = limiting_quadratics(hs)
        assert set(limit) == {"Lower", "Upper", "Both"}
        for name, (U, c) in limit.items():
            simple = (name == "Upper" or hs[0] < hs[1]) and (name == "Lower" or hs[-2] < hs[-1])
            assert (c is not None) == simple
            if c is None:
                s = sp.Poly(sp.expand(U**2 - prod(w - h for h in hs)), w)
                assert s.is_zero or sp.gcd(s, s.diff()).degree() == 2
            else:
                validate_cubic(c, hs)
                count += 1
        for at in (0, 1):
            (l, L), (u, U), (_b, B) = [enclosure(limit[n], at) for n in ("Lower", "Upper", "Both")]
            assert B < u
            if hs[-1] != hs[0]:
                assert U < l
            else:
                assert l == L == u == U
    assert len(solve_real([0, 1, 2, 3])) == 3
    print(
        "Reconstructed",
        count,
        "affine classes and ordered the three central invariants for",
        len(orders),
        "tuples.",
    )


def fixed_limit():
    g = x**2 * y - 3 * y**2 + 2 * x - 7 * y - 20
    limit = sp.expand(Z**3 * g.subs({x: x / Z, y: y / Z}))
    S, T = ternary_invariants(limit, (x, y, Z))
    assert T**2 - S**3 > 0
    M = sp.Matrix([[1, 1, 2], [3, 2, 1], [1, 0, 2]])
    assert M.det() != 0
    changed = limit.subs(
        dict(zip((x, y, Z), M * sp.Matrix([x, y, Z]), strict=True)), simultaneous=True
    )
    assert ternary_invariants(changed, (x, y, Z)) == (M.det() ** 4 * S, M.det() ** 6 * T)
    reps = [sp.Matrix([0, 1, 0])]
    for X in (-3, 2, 1):
        args = {x: X, y: sp.Rational(X * X - 7, 6)}
        assert g.diff(x).subs(args) == g.diff(y).subs(args) == 0
        l = sp.sqrt(-1 / g.subs(args))
        reps.append(l * sp.Matrix([X, args[y], 1]))
    F = Z + limit / 3
    for v in reps:
        at = dict(zip((x, y, Z), v, strict=True))
        assert all(F.diff(i).subs(at) == 0 for i in at)
        assert sp.hessian(F, tuple(at)).det().subs(at) != 0
    for eps in product([-1, 1], repeat=4):
        M = sp.Matrix.hstack(*[s * v for s, v in zip(eps, reps, strict=True)])
        assert M.col_join(sp.ones(1, 4)).det().equals(0) is False
    print("Verified all choices of representatives at the common central cubic.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    universal()
    examples()
    real_examples()
    fixed_limit()
