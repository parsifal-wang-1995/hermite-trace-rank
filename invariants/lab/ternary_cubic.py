"""Certify the eight-variance model and locate the center for a real Hesse cubic.

Use --hesse k for a rational parameter k != 1. The exact answer is the
unique root in the displayed rational interval of the printed polynomial.
Rational functions in the center give all weights. Optionally export
numerical representatives with --csv. No optimizer or numerical root
finder is used in the certificates.
"""

import csv
from argparse import ArgumentParser
from functools import cache

import sympy as sp

U = sp.Symbol("u")
LOW = sp.Rational(49, 100)
HIGH = sp.Rational(11, 20)
SLOPES = (-sp.S.Half, sp.S.Half, -sp.S.One, sp.S.One)
RADII = (0, 0, 1, -2)
SIZES = (1, 1, 3, 3)
PROB = tuple(sp.Rational(n, 8) for n in SIZES)


def nodes(i):
    a, b = SLOPES[i], RADII[i]
    if b == 0:
        return [(a, 0, 0)]
    return [(a, -2 * b, 0), (a, b, b), (a, b, -b)]


@cache
def path():
    """The four group masses, central cubic coefficients and two rank tests."""
    d = [1 + U * x for x in SLOPES]
    z = [RADII[i] / d[i] for i in range(4)]
    v = [SLOPES[i] / d[i] for i in range(4)]
    mean = sp.factor(sum(m * x for m, x in zip(PROB, v, strict=True)))
    X = [sp.factor(x - mean) for x in v]
    M = sp.Matrix([[1] * 4, X, [x * x for x in X], [w * w for w in z]])
    assert sp.factor(M.det()) == sp.factor(36 / ((4 - U**2) * (1 - U**2)) ** 2)
    L = list(map(sp.factor, M.inv()[:, 0]))
    assert (M * sp.Matrix(L)).applyfunc(sp.cancel) == sp.Matrix([1, 0, 0, 0])
    W = [sp.factor((p + l) / 2) for p, l in zip(PROB, L, strict=True)]

    def moment(i, j):
        return sp.factor(sum((PROB[k] + 3 * L[k]) * X[k] ** i * z[k] ** j for k in range(4)))

    A, B, C = moment(3, 0), 6 * moment(1, 2), -2 * moment(0, 3)
    E = sp.factor(3 * C * (X[3] - X[2]) + B * (z[3] - z[2]))
    J = sp.factor(3 * A * C * B.diff(U) - B * (C * A.diff(U) + 2 * A * C.diff(U)))
    return W, A, B, C, E, J


def signs(f):
    """Coefficients after u=(49+55t)/(100+100t), positive denominator."""
    t = sp.Symbol("t")
    num, den = (sp.Poly(p, U) for p in sp.cancel(f).as_numer_denom())
    scale = sp.sign(den.eval(LOW))

    def transform(p):
        n = p.degree()
        return sp.Poly(
            sum(
                scale * c * (49 + 55 * t) ** j * (100 + 100 * t) ** (n - j) for (j,), c in p.terms()
            ),
            t,
        )

    assert all(c > 0 for c in transform(den).all_coeffs())
    return "".join(
        {1: "+", -1: "-", 0: "0"}[sp.sign(c)] for c in reversed(transform(num).all_coeffs())
    )


def certify():
    W, A, B, C, E, J = path()
    profiles = [signs(w - sp.Rational(n, 64)) for w, n in zip(W, SIZES, strict=True)]
    assert all(set(s) == {"+"} for s in profiles)
    assert [signs(h) for h in (A, B, C, E, J)] == ["++++++-", "++---", "+-----", "------", "+" * 16]
    assert A.subs(U, sp.Rational(13, 25)) > 0 > B.subs(U, sp.Rational(13, 25))
    assert B.subs(U, sp.S.Half) > 0 > C.subs(U, sp.S.Half)
    print("Individual masses above 1/64:", profiles)
    print("A B C E J:", *[signs(h) for h in (A, B, C, E, J)])


def jets():
    # Independently expand the profiled log likelihood in rational state
    # coordinates at two centers. No radicals are needed in these coordinates.
    W, A, B, C, _, _ = path()
    x, y, z = sp.symbols("x y z")
    for u in [sp.S.Half, sp.Rational(13, 25)]:
        forms = []
        weights = []
        for i in range(4):
            for a, b, c in nodes(i):
                forms.append((a * x + b * y + c * z) / (1 + a * u))
                weights.append(W[i].subs(U, u) / SIZES[i])
        m = sum(forms) / 8
        # Move the common x component to the positive scale of the model.
        forms = [r - m for r in forms]
        S = [sum(w * q**i for w, q in zip(weights, forms, strict=True)) for i in range(4)]
        assert S[0] == 1 and sp.expand(S[1]) == 0 and sp.expand(sum(forms)) == 0
        assert sp.expand(S[2] - sum(r**2 for r in forms) / 16) == 0
        cubic = sp.expand(-S[3] + sum(r**3 for r in forms) / 24)
        target = A * x**3 + B * x * (y * y + z * z / 3) + C * (y**3 - y * z * z)
        assert sp.expand(6 * cubic + target.subs(U, u)) == 0
        fourth = (
            sum(w * q**4 for w, q in zip(weights, forms, strict=True))
            - S[2] ** 2 / 2
            - sum(q**4 for q in forms) / 32
        )
        assert quotient_rank(forms, (x, y, z), cubic, fourth) == 20
    # Conversion from the Hesse pencil in the same rational coordinates.
    k = sp.Symbol("k")
    v = [x - 2 * y, x + y + z, x + y - z]
    assert (
        sp.expand(
            sum(a**3 for a in v)
            - 3 * k * sp.prod(v)
            - (
                3 * (1 - k) * x**3
                + 9 * (2 + k) * x * (y * y + z * z / 3)
                - 6 * (1 - k) * (y**3 - y * z * z)
            )
        )
        == 0
    )
    print("Direct logarithm expansions and two 20-dimensional jet ranks checked.")


def quotient_rank(forms, coordinates, cubic, fourth):
    """Check all sample directions and the state gradient ideal modulo degree four."""
    powers = [(i, j, k) for i in range(4) for j in range(4 - i) for k in range(4 - i - j)]
    # Multiply the sample derivatives and constant by the common unit S.
    vectors = [1 - v + v**2 - v**3 for v in forms]
    for x in coordinates:
        vectors.append((cubic + fourth).diff(x))
        vectors.extend(y * cubic.diff(x) for y in coordinates)
    polys = [sp.Poly(v, *coordinates) for v in vectors]
    return sp.Matrix([[p.coeff_monomial(e) for e in powers] for p in polys]).rank()


def center(k, bits=72):
    """Return polynomial and rational isolating interval for the requested class."""
    k = sp.Rational(k)
    if k == 1:
        raise ValueError("The cubic with Hesse parameter 1 is singular.")
    _, A, B, C, _, _ = path()
    target = sp.Rational(27, 4) * (2 + k) ** 3 / (1 - k) ** 3
    f = sp.cancel(B**3 - target * A * C**2)
    polynomial = sp.Poly(f.as_numer_denom()[0], U).sqf_part()
    # On C<0<A the requested ratio decreases from positive to negative
    # infinity. Clearing denominators in the rational test is harmless.
    orient = sp.sign(f.as_numer_denom()[1].subs(U, LOW))
    test = sp.Poly(orient * f.as_numer_denom()[0], U)
    lo, hi = LOW, HIGH
    while hi - lo > sp.Rational(1, 2**bits) or C.subs(U, lo) >= 0 or A.subs(U, hi) <= 0:
        mid = (lo + hi) / 2
        if C.subs(U, mid) >= 0:
            lo = mid
        elif A.subs(U, mid) <= 0:
            hi = mid
        elif test.eval(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert test.eval(lo) >= 0 >= test.eval(hi)
    return polynomial, lo, hi


def samples(u):
    """Eight rational expressions, evaluable at an exact center or an approximation."""
    W = path()[0]
    for i in range(4):
        for a, b, c in nodes(i):
            variance = 1 + u * a
            mass = W[i].subs(U, u) / SIZES[i]
            yield a, b, c, variance, mass, 8 * variance * mass


def display(k, filename=None):
    p, lo, hi = center(k)
    print(f"Hesse parameter {k}, center polynomial {p.as_expr()}")
    print(f"Unique root in [{lo}, {hi}], approximately {sp.N((lo + hi) / 2, 17)}.")
    if filename:
        with open(filename, "w", encoding="utf-8", newline="") as f:
            out = csv.writer(f)
            out.writerow(["k", "a", "b", "c", "variance_approx", "mass_approx", "sample_approx"])
            for a, b, c, v, w, s in samples((lo + hi) / 2):
                out.writerow([k, a, b, c, sp.N(v, 17), sp.N(w, 17), sp.N(s, 17)])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--hesse", type=sp.Rational, help="a rational parameter, e.g. -2 or 3/4")
    parser.add_argument("--csv", help="output file for the eight nodes and approximate samples")
    args = parser.parse_args()
    if args.csv and args.hesse is None:
        parser.error("--csv requires --hesse")
    certify()
    if args.hesse is None:
        jets()
        for k in [-2, 0, 2]:
            _, lo, hi = center(k)
            print("k", k, "center", sp.N((lo + hi) / 2, 16))
    else:
        display(args.hesse, args.csv)
