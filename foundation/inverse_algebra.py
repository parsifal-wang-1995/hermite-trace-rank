"""The finite inverse of four critical values of a plane cubic.

Use InverseAlgebra(P) for an arbitrary monic rational quartic in w. Columns
of the two multiplication matrices give coordinates in BASIS. The trace
decomposition retains lengths on nonreduced fibers. solve_real() also
recovers every normalized plane cubic with four simple real points, in
the affine coordinates (0,0), (1,0), (0,1), (x4,y4). All numbers are
rational polynomials in an isolated real root of degree at most nine.

Examples
    python3 -B foundation/inverse_algebra.py 0 1 2 3
    python3 -B foundation/inverse_algebra.py 1 2 3 5 --opposite --csv odd.csv

With --opposite the positive magnitudes are 2*a_i/3. Homogenize the
returned plane cubic with a coordinate Z and add Z to a third of the
homogenization to obtain the odd ternary problem.
"""

import argparse
import csv
from dataclasses import dataclass
from functools import cached_property
from math import prod
from pathlib import Path

import sympy as sp

a, b, w, z = sp.symbols("a b w z")
BASIS = tuple(a**i * b**j for j in range(3) for i in range(4 - j))
ONE = sp.Poly(1, z, domain=sp.QQ)


def relations(P):
    """Three minor equations for (w^2 + aw + b)^2 - P being a pure cube."""
    p = sp.Poly(P, w, domain=sp.QQ)
    if p.degree() != 4 or p.LC() != 1:
        raise ValueError("Use a monic quartic in w.")
    _, p1, p2, p3, p4 = p.all_coeffs()
    A, B, C, D = 2 * a - p1, (a**2 + 2 * b - p2) / 3, (2 * a * b - p3) / 3, b * b - p4
    return (A * C - B * B, A * D - B * C, B * D - C * C)


@dataclass(frozen=True)
class Component:
    """Over each root of factor the local algebra has the same length."""

    factor: sp.Poly
    length: int
    linear: sp.Poly
    constant: sp.Poly


@dataclass(frozen=True)
class RealCubic:
    """All formulas in z are taken modulo factor, with z in the given interval."""

    name: str
    factor: sp.Poly
    interval: tuple
    linear: sp.Poly
    constant: sp.Poly
    height: sp.Rational
    A: sp.Rational
    B: sp.Rational
    c: sp.Poly
    x4: sp.Poly
    y4: sp.Poly

    def polynomial(self, x, y):
        return (
            self.height
            + self.A * x**2 * (x / 3 - sp.Rational(1, 2))
            + self.B * y**2 * (y / 3 - sp.Rational(1, 2))
            + self.c.as_expr() * x * y * (x + y - 1)
        )

    def signed_quadratic(self, value):
        """Numerator U(value) in the real central invariant U/sqrt(P)."""
        sign = -1 if self.name == "Both" else 1
        return sign * (self.constant + self.linear * value + ONE * value**2)


class InverseAlgebra:
    def __init__(self, P):
        self.P = sp.Poly(P, w, domain=sp.QQ)

        def weight(e):
            return (e[0] + 2 * e[1], e[0])

        G = sp.groebner(relations(self.P), a, b, order=weight, domain=sp.QQ)

        def column(f):
            R = sp.Poly(G.reduce(f)[1], a, b)
            return [R.coeff_monomial(h) for h in BASIS]

        self.linear, self.constant = (sp.Matrix([column(x * h) for h in BASIS]).T for x in (a, b))

    @cached_property
    def trace(self):
        X, Y = self.linear, self.constant
        matrices = [X**i * Y**j for j in range(3) for i in range(4 - j)]
        return sp.Matrix([[(u * v).trace() for u in matrices] for v in matrices])

    @cached_property
    def separating_parameter(self):
        """A small integer d with z=a+d*b separating the geometric points."""
        n = self.trace.rank()
        for d in range(n * (n - 1) // 2 + 1):
            T = self.linear + d * self.constant
            cp = sp.Poly(T.charpoly(z).as_expr(), z, domain=sp.QQ)
            if cp.sqf_part().degree() == n:
                return d, T, cp
        raise ArithmeticError("No separating parameter. Check trace rank.")

    @cached_property
    def components(self):
        """Recover a and b on the support by the trace pairing in powers of z."""
        _, T, f = self.separating_parameter
        n = f.sqf_part().degree()
        powers = [sp.eye(9)]
        for _ in range(2 * n - 2):
            powers.append(powers[-1] * T)
        moments = [p.trace() for p in powers]
        trace = sp.Matrix(n, n, lambda i, j: moments[i + j])
        pair = sp.Matrix(
            [[(v * u).trace() for u in (self.linear, self.constant)] for v in powers[:n]]
        )
        coefficients = trace.inv() * pair
        X, Y = [
            sp.Poly.from_list(list(reversed(coefficients[:, i])), z, domain=sp.QQ) for i in range(2)
        ]
        return tuple(Component(h.monic(), m, X % h, Y % h) for h, m in f.factor_list()[1])


def signs(factor, interval, entries):
    """Refine until the sign of every nonzero residue is constant on the interval."""
    lo, hi = interval
    tests = [p % factor for p in entries]
    while hi > lo and any(p and p.count_roots(lo, hi) for p in tests):
        lo, hi = factor.refine_root(lo, hi, steps=3)
    return (lo, hi), tuple(int(sp.sign(p.eval(lo))) for p in tests)


def affine_parameters(component, heights):
    """Use the linear relation from the flex line and the final height equation."""
    f, X, Y = component.factor, component.linear, component.constant

    def div(num, den):
        return num * sp.invert(den, f) % f

    A = (2 * X + sum(heights) * ONE) % f
    p2 = sum(u * v for i, u in enumerate(heights) for v in heights[i + 1 :])
    B = (X**2 + 2 * Y - p2) % f
    # A*w+B/3 is proportional to the cube root unless the cube is constant.
    q = [(ONE * h * h + X * h + Y) % f for h in heights]
    if any(p.is_zero for p in q):
        return None
    rho = [div(3 * A * h + B if A else ONE, v) for h, v in zip(heights, q, strict=True)]
    x = div(-rho[1], rho[3])
    y = div(-rho[2], rho[3])
    h0, h1, h2, h3 = heights
    U, V = 6 * (h0 - h1), 6 * (h0 - h2)

    def vertex(t):
        return (2 * t**3 - 3 * t**2) % f

    c = div(6 * (h3 - h0) * ONE - U * vertex(x) - V * vertex(y), 6 * x * y * (x + y - ONE))
    return q, U, V, c, x, y


def change_generator(f, x, entries):
    """Rewrite the residue field in powers of x, which separates the normalized cubics."""
    n = f.degree()

    def coords(r):
        return sp.Matrix([r.nth(i) for i in range(n)])

    columns = []
    power = ONE
    for _ in range(n):
        columns.append(coords(power))
        power = power * x % f
    back = sp.Matrix.hstack(*columns).inv()

    def rewrite(r):
        coefficients = back * coords(r)
        return sp.Poly.from_list(list(reversed(coefficients)), z, domain=sp.QQ)

    return sp.Poly(z**n, z, domain=sp.QQ) - rewrite(power), [rewrite(r) for r in entries]


def ternary_invariants(F, variables):
    """Return S,T for a nonzero ternary cubic, in the Hessian normalization."""
    if len(variables) != 3:
        raise ValueError("Use three state variables.")
    poly = sp.Poly(F, *variables)
    if poly.is_zero or not poly.is_homogeneous or poly.total_degree() != 3:
        raise ValueError("Use a nonzero homogeneous ternary cubic.")
    q = sp.Dummy("q")
    H = sp.hessian(F, variables).det()
    mixed = sp.Poly(sp.hessian(F + q * H, variables).det(), q)
    term, coefficient = poly.terms()[0]
    S = sp.cancel(sp.Poly(mixed.nth(1), *variables).coeff_monomial(term) / (12 * coefficient))
    T = sp.cancel(
        sp.Poly(mixed.nth(2) + 12 * S * H, *variables).coeff_monomial(term) / (48 * coefficient)
    )
    return S, T


def limiting_quadratics(heights):
    """Three signed U polynomials, including all scaled limits at repeated values.

    A simple answer is represented by U and a RealCubic for its root z.
    A singular limit returns U in radicals and None. In either case the
    invariant at a height t beyond the interval is U(t)/sqrt(P(t)).
    """
    h = tuple(sp.Rational(v) for v in heights)
    values = {
        p.name: (
            (w**2 + p.linear.as_expr() * w + p.constant.as_expr())
            * (-1 if p.name == "Both" else 1),
            p,
        )
        for p in solve_real(h)
    }
    if h[0] == h[1]:
        d = w - h[0]
        e = sp.sqrt((h[2] - h[0]) * (h[3] - h[0]))
        values["Lower"] = (d * (d + e), None)
        values["Both"] = (-d * (d - e), None)
    if h[2] == h[3]:
        d = w - h[3]
        e = sp.sqrt((h[3] - h[0]) * (h[3] - h[1]))
        values["Upper"] = (d * (d - e), None)
        values["Both"] = (-d * (d + e), None)
    return values


def solve_real(heights):
    """Return real classes on four simple points. Repeated heights are allowed."""
    hs = tuple(sp.Rational(h) for h in heights)
    if len(hs) != 4 or list(hs) != sorted(hs):
        raise ValueError("Use four ordered rational heights.")
    R = InverseAlgebra(prod(w - h for h in hs))
    out = []
    for p in R.components:
        if p.length != 1:
            continue
        if p.factor.count_roots(-sp.oo, sp.oo) == 0:
            continue
        data = affine_parameters(p, hs)
        if data is None:
            continue
        q, A, B, c, x4, y4 = data
        f, (c, x4, y4, X, Y, *q) = change_generator(
            p.factor, c, [c, x4, y4, p.linear, p.constant, *q]
        )
        for interval, _ in f.intervals(eps=sp.Rational(1, 10**8)):
            cut, sign = signs(f, interval, q)
            ends = (sign[0] != sign[1], sign[3] != sign[1])
            name = {(True, False): "Lower", (False, True): "Upper", (True, True): "Both"}[ends]
            out.append(RealCubic(name, f, cut, X, Y, hs[0], A, B, c, x4, y4))
    return sorted(out, key=lambda c: ("Lower", "Upper", "Both").index(c.name))


def write_csv(cases, path):
    with Path(path).open("w", newline="", encoding="utf-8") as stream:
        table = csv.writer(stream)
        table.writerow(
            [
                "class",
                "polynomial in z",
                "left",
                "right",
                "a",
                "b",
                "g1",
                "A",
                "B",
                "c",
                "x4",
                "y4",
                "U(0)",
            ]
        )
        for p in cases:
            table.writerow(
                [
                    p.name,
                    p.factor.as_expr(),
                    *p.interval,
                    p.linear.as_expr(),
                    p.constant.as_expr(),
                    p.height,
                    p.A,
                    p.B,
                    p.c.as_expr(),
                    p.x4.as_expr(),
                    p.y4.as_expr(),
                    p.signed_quadratic(0).as_expr(),
                ]
            )


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("heights", nargs=4, type=sp.Rational)
    parser.add_argument(
        "--opposite", action="store_true", help="read positive a_i, using plane values -1/a_i^2"
    )
    parser.add_argument(
        "--csv", type=Path, help="export rational formulas in an isolated real root"
    )
    args = parser.parse_args()
    hs = args.heights
    if hs != sorted(hs) or (args.opposite and hs[0] <= 0):
        parser.error("Heights must be ordered, and positive with --opposite.")
    if args.opposite:
        hs = [-1 / x**2 for x in hs]
    cases = solve_real(hs)
    print("Plane values", hs)
    print("Real classes on four simple points", len(cases))
    print("g = g1 + A*(X^3/3-X^2/2) + B*(Y^3/3-Y^2/2) + c*X*Y*(X+Y-1)")
    for p in cases:
        print(
            p.name,
            "z is a root of",
            p.factor.clear_denoms(convert=True)[1].as_expr(),
            "in",
            p.interval,
        )
        print("g1, A, B, c =", p.height, p.A, p.B, p.c.as_expr())
    if args.csv:
        write_csv(cases, args.csv)


if __name__ == "__main__":
    main()
