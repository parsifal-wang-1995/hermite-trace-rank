"""Reproduce the examples in both notes with Python 3.10+ and SymPy 1.14.

From this directory run python check_examples.py. Use --quick to skip
the interval proof and large eliminants. Certificates use exact arithmetic.
The last table illustrates convergence numerically.
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isclose, log

import sympy as sp

from degree_tensors import (
    boundary_matrix,
    dilation,
    full_row_rank_by_pivots,
    graph_matrix,
    hull,
    lattice,
    minkowski,
    mixed_lattice,
    placed_value,
    smith_factors,
    smith_orders_mod,
    word_counts,
)
from escape import (
    certified_interval,
    degree_profile,
    descartes_count,
    escape_groups,
    packets,
    plane_eliminant,
    real_roots_of_simple_projection,
    space_eliminant,
)
from real_cells import certify


def eq(actual, expected, label):
    if actual != expected:
        raise AssertionError(f"{label} gave {actual!r}, expected {expected!r}")


def bkk():
    print("1. Exponent sums and BKK")
    X = ((0, 0), (4, 0))
    Y = ((0, 0), (0, 3))
    R = minkowski(X, Y)
    sizes = [len(lattice(minkowski(R, *more))) for more in ((), (X,), (Y,), (X, Y))]
    eq(sizes, [20, 36, 35, 63], "anchored ranks")
    eq(mixed_lattice(X, Y), 12, "box mixed volume")
    print(
        "  Ranks",
        sizes,
        "   mixed difference",
        sizes[3] - sizes[2] - sizes[1] + sizes[0],
    )


def signs():
    print("2. Coupled sparse equations at fixed coefficient magnitudes")
    e = Q(1, 16)
    system = [
        {(0, 0): -1, (2, 0): 1, (0, 1): e},
        {(0, 0): e, (0, 1): -1, (0, 3): 1, (1, 0): e**2},
    ]
    cert = certify(system)
    eq((cert.mixed_volume, cert.covered, cert.counts()), (6, 6, (6, 2)), "fixed test")
    eq(cert.mean_variance(), (2, 6), "expectation and variance")
    eq([cert.moment(k) for k in range(4)], [1, 2, 10, 56], "moments")
    eq(cert.fully_real_signs(), 32, "all-real sign assignments")
    y = sp.Symbol("y")
    spectrum = cert.walsh()
    census = Counter()
    for mask in range(1 << len(cert.labels)):
        value, positive = cert.counts(mask)
        eq(
            sum(c * (-1) ** ((s & mask).bit_count()) for s, c in spectrum.items()),
            value,
            "Fourier inversion",
        )
        signs_at = [{}, {}]
        for j, (i, a) in enumerate(cert.labels):
            signs_at[i][a] = abs(system[i][a]) * (-1 if mask >> j & 1 else 1)
        F, G = signs_at
        # Solve the second equation for x. The univariate degree is six.
        x_of_y = -(G[0, 3] * y**3 + G[0, 1] * y + G[0, 0]) / G[1, 0]
        P = sp.Poly(F[2, 0] * x_of_y**2 + F[0, 1] * y + F[0, 0], y, domain=sp.QQ)
        eq(P.degree(), 6, "eliminant degree")
        eq(P.gcd(sp.Poly(x_of_y * y, y, domain=sp.QQ)).degree(), 0, "torus")
        eq(P.is_sqf, True, "separability")
        eq(int(P.count_roots(-sp.oo, sp.oo)), value, "Sturm count")
        # On a rational isolating interval detect the sign of x and y.
        pos = 0
        for (lo, hi), multiplicity in P.intervals(eps=sp.Rational(1, 10**10)):
            eq(multiplicity, 1, "simple projected root")
            if lo <= 0 <= hi or sp.Poly(x_of_y, y).count_roots(lo, hi):
                raise ArithmeticError("Refine isolation before reading signs")
            pos += int(bool(lo > 0 and x_of_y.subs(y, lo) > 0))
        eq(pos, positive, "positive signs")
        census[value] += 1
    eq(census, Counter({0: 64, 2: 32, 6: 32}), "sign law")
    print("  Cell volumes", [c.volume for c in cert.cells])
    print("  All 128 sign assignments checked independently by elimination")
    print("  Number of real roots -> frequency", dict(sorted(census.items())))
    print("  Mean 2, variance 6, third moment 56")
    # A multiple root and a positive-dimensional system must remain undecided.
    eq(certify([{(0,): 1, (1,): 2, (2,): 1}]).counts(), None, "multiple root guard")
    eq(certify([{(0, 0): 1, (1, 0): 1}] * 2).counts(), None, "dimension guard")


def plane_length(f, g, x, y):
    """Colength via the standard monomials of a two-variable Groebner basis."""
    G = sp.groebner([f, g], x, y, order="grevlex", domain=sp.QQ)
    if not G.is_zero_dimensional:
        raise ValueError("A finite nonempty intersection is required")
    lt = [p.LM(order=G.order).exponents for p in G.polys]
    u = min(i for i, j in lt if j == 0)
    v = min(j for i, j in lt if i == 0)
    return sum(
        not any(i >= a and j >= b for a, b in lt)
        for i, j in product(range(u), range(v))
    )


def graph():
    print("3. Likelihood, distance and cubic optimization on one surface")
    unit = {(0, 0): 1}
    spaces = [
        [unit, {(2, 0): 1}, {(0, 3): 1}],
        [unit, {(3, 0): 2, (1, 0): -64}, {(0, 5): 3, (0, 2): -64, (0, 1): 1}],
        [unit, {(5, 0): 1}, {(0, 8): 1}],
    ]
    P = [hull(a for f in V for a in f) for V in spaces]
    R = dilation(minkowski(*P), 2)
    r = full_row_rank_by_pivots(graph_matrix(R))
    first = [full_row_rank_by_pivots(graph_matrix(R, V)) for V in spaces]
    eq([r] + first, [356, 426, 468, 545], "first ranks")
    x, y = sp.symbols("x y")
    polynomials = [
        [sum(c * x**i * y**j for (i, j), c in f.items()) for f in V] for V in spaces
    ]
    slices = [(2, 3, 5), (11, 13, 17)]
    intersections = [[0] * 3 for _ in spaces]
    for i in range(3):
        for j in range(i, 3):
            M = graph_matrix(R, spaces[i], spaces[j])
            mixed = full_row_rank_by_pivots(M) - first[i] - first[j] + r
            eq(mixed, mixed_lattice(P[i], P[j]), "mixed volume")
            f, g = [
                sum(a * b for a, b in zip(row, polynomials[k]))
                for row, k in zip(slices, (i, j))
            ]
            eq(mixed, plane_length(f, g, x, y), "independent slice length")
            intersections[i][j] = intersections[j][i] = mixed
    eq(intersections, [[6, 10, 16], [10, 15, 25], [16, 25, 40]], "mixed table")
    print("  Base rank", r, "  first ranks", first)
    print("  Mixed counts", intersections, "checked by three methods")
    for V, target, expected in zip(
        spaces,
        [(Q(1, 4), Q(1, 8)), (Q(1, 64), Q(1, 4096)), (Q(1, 32), Q(1, 256))],
        [(6, 2, 1), (15, 9, 3), (40, 2, 1)],
    ):
        S = [f | {(0, 0): -a} for f, a in zip(V[1:], target)]
        c = certify(S)
        eq((c.mixed_volume, *c.counts()), expected, "critical counts")
        fact = 1
        for v, p in zip((x, y), S):
            P1 = sp.Poly(sum(d * x**i * y**j for (i, j), d in p.items()), v)
            eq(P1.is_sqf, True, "regular fiber")
            fact *= int(P1.count_roots(-sp.oo, sp.oo))
        eq(fact, expected[1], "independent real count")
        print("  Complex, real, positive in (x,y)", expected)

    print("4. Affine and projective conormal slices")
    f = 2 + 3 * x + 5 * y + 7 * x**2 + 11 * y**3
    g = 13 + 17 * x + 19 * y + 23 * x**2 + 29 * y**3
    A = (x + 2) * (y**2 + 5) - (x + 3) * (3 * y**2 + 1)
    B = (1 - x**2) * (y**2 + 5) - (x + 3) * (1 - 2 * y**3)
    t = sp.Symbol("t")
    q = sp.Poly(t * (6 - 4 * t**2) ** 2 - 4 * (t + 2) ** 3, t)
    eq(q.is_sqf, True, "dual quintic")
    u = plane_length(f, g, x, y)
    affine = [plane_length(x - 1, y**2 - 2, x, y), plane_length(f, A, x, y), u]
    projective = [q.degree(), plane_length(f, B, x, y), u]
    eq((affine, projective), ([2, 7, 6], [5, 10, 6]), "conormal counts")
    print("  Affine", affine, "  projective", projective)


def boundary():
    print("5. Toric boundary and Smith factors")
    Q2 = [(0, 0), (3, 0), (0, 3)]
    lines = [{(0, 0): -1, (1, 0): 1, (0, 1): 1}, {(0, 0): -12, (1, 0): 2, (0, 1): 5}]
    C = boundary_matrix(lines, Q2, (1, 1))
    eq(C.shape, (15, 30), "two lines")
    eq(smith_factors(C), (1,) * 14 + (210,), "two-line Smith factors")
    print("  Lines", C.shape, "   Smith factors 1 (14 times), 210")
    F = [{(0,): 4, (1,): 2, (2,): 1}]
    for j, jac, expected in (
        (1, False, (1, 4)),
        (2, False, (1, 1, 2, 8)),
        (1, True, (1,) * 5 + (4, 48)),
    ):
        M = boundary_matrix(F, [(0,), (2,)], (1,), j=j, jacobian=jac)
        eq(smith_factors(M), expected, "quadratic Smith factors")
        print(
            "  Quadratic",
            M.shape,
            " smoothness test" if jac else f" boundary j={j}",
            expected,
        )
    H = 29
    F = {(0, 0): 1, (2, 0): 2 + H, (0, 3): 3 + H, (2, 3): H * (H + 5)}
    G = {(0, 0): 11, (1, 0): -64, (3, 0): 2, (0, 5): 3, (0, 2): -64, (0, 1): 1}
    for j in (1, 2, 3):
        M = boundary_matrix([F, G], list(product((0, 2), repeat=2)), (1, 1), j=j)
        smith = smith_orders_mod(M, 29, j + 1)
        q, r = divmod(8 * j, 9)
        orders = (0,) * (M.rows - 9) + (q,) * (9 - r) + (q + 1,) * r
        eq(smith, orders, "ramification orders")
        print(
            "  Mixed system, j",
            j,
            M.shape,
            "  29-adic orders -> frequencies",
            dict(Counter(smith)),
        )


def newton(points, prime):
    """Lower hull in the reversed coefficient order."""
    poly = points.clear_denoms(convert=True)[1].primitive()[1]
    out = []
    for j, coeff in enumerate(poly.all_coeffs()):
        if coeff == 0:
            continue
        h = 0
        a = int(coeff)
        while a % prime == 0:
            h += 1
            a //= prime
        while len(out) >= 2:
            x, y = out[-2]
            u, v = out[-1]
            if (v - y) * (j - u) < (u - x) * (h - v):
                break
            out.pop()
        out.append((j, h))
    return out


def mixed_checks(quick=False):
    print("6. Escape under a change of likelihood coordinates")
    values = degree_profile([2, 3], [3, 5])
    eq(values, [(15, 15, 1), (19, 10, 1), (6, 6, 0)], "operator data")
    eq(degree_profile([2, 3], [3, 5], k=2)[1], (181, 10, 1), "second power")
    print("  (trace, spectral radius, rank mod 2) by m", values)
    # Check the second iterates by direct elimination, using the power
    # maps of degrees 3 and 5 as the polynomial group.
    x, y = sp.symbols("x y")
    for h, target in ((1, 181), (0, 100)):
        U = (1 + h * x**2) ** 2 + h * x**4
        V = (1 + h * y**3) ** 3 + h * y**9
        f = U * V + 2 * x**4 * V + 3 * y**9 * U
        g = x**9 + y**25 - 7
        P = sp.Poly(sp.resultant(f, g, y), x)
        eq(P.degree(), target, "degree of iterated slice")
        eq(P.gcd(sp.Poly(U, x)).degree(), 0, "common poles")
        red = P.set_modulus(1000003)
        eq((red.degree(), red.is_sqf), (target, True), "separable iterated slice")
    print("  Second iterates by resultants    separate poles 181, shared poles 100")
    odds = packets(
        (3, 5, 7), (5, 9, 13), [[1, 1, 1], [1, 2, 4]], [[1, 1, 1]], [3, 5, 7]
    )
    eq(degree_profile([3, 5, 7], [5, 9, 13])[2], (559, 195, 3), "odd operators")
    eq((odds[0], odds[1]), (559, 195), "odd mixed count")
    eq(
        [sum(g[tag] for g in odds[2]) for tag in ("positive_side", "negative_side")],
        [2, 2],
        "real odd branches",
    )
    print("  Powers 3,5,7 with m=2    complex escaping 364, real escaping 2 per side")
    if not quick:
        a, b = certified_interval()
        print("  Uniform plane certificate for |h| <= 1/10000 excluding 0")
        print(
            f"  Maximum relative tail {float(a):.8f} < 1/8, circle at 30 gives {float(b):.8f} < 3/10"
        )
    two = packets((2, 3), (3, 5), [[2, 3]], [[1, 1]], [2, 3])
    three = packets(
        (2, 3, 4), (3, 5, 7), [[1, 1, 1], [1, 2, 4]], [[1, 1, 1]], [2, 3, 4]
    )
    for data, expect in ((two, (19, 10, 1, 1)), (three, (118, 42, 2, 4))):
        full, center, groups = data
        sides = [
            sum(G[tag] for G in groups) for tag in ("positive_side", "negative_side")
        ]
        eq((full, center, *sides), expect, "escaping branches")
        print("  Full, central, real escaping (+), real escaping (-)", expect)
        for G in groups:
            print(
                "    I",
                G["subset"],
                "weight",
                G["weight"],
                "rates",
                tuple(map(str, G["rates"])),
            )
    for name, get, cases, expected_hull in (
        (
            "plane",
            plane_eliminant,
            [(0, 10, 2), (29, 19, 3), (Q(29, 10**6), 19, 3), (-Q(29, 10**6), 19, 3)],
            [(0, 5), (9, 0), (19, 0)],
        ),
        (
            "space",
            space_eliminant,
            [
                (0, 42, 4),
                (-Q(29, 10**6), 118, 4),
                (Q(29, 10**14), 118, 6),
                (-Q(29, 10**14), 118, 8),
            ],
            [(0, 76), (76, 0), (118, 0)],
        ),
    ):
        if quick and name == "space":
            print("  Skipping space eliminants in quick mode")
            continue
        for h, degree, real in cases:
            poly = get(h)
            eq(poly.degree(), degree, "eliminant degree")
            eq(real_roots_of_simple_projection(poly), real, "continued fractions")
            eq(descartes_count(poly), real, "independent Descartes bisection")
            if h:
                eq(newton(poly, 29), expected_hull, "lower hull at 29")
            else:
                mod = poly.set_modulus(29)
                eq(
                    (mod.degree(), mod.gcd(mod.diff()).degree()),
                    (degree, 0),
                    "residual separability",
                )
            print(f"  {name} h={h!s:>19}   complex {degree:3}    real {real}")
        print("  Reversed Newton polygon at 29", expected_hull)


def tied_checks(quick):
    print("7. Equal escape rates")
    cases = [
        ((2, 2), (3, 3), 1, (12, 6, [6]), [(0, 0), (Q(1, 100), 0), (-Q(1, 100), 2)]),
        (
            (2, 3, 3),
            (3, 5, 5),
            2,
            (87, 30, [27, 30]),
            [(0, 2), (Q(29, 10**14), 5), (-Q(29, 10**14), 3)],
        ),
    ]
    for a, c, m, expected, points in cases:
        D, d, groups = escape_groups(a, c, m)
        weights = sorted(entry[1] for entry in groups.values())
        eq((D, d, weights), expected, "multiplicity per tied group")
        print("  Powers", a, "total", D, "central", d, "escape groups", weights)
        if quick and len(a) == 3:
            continue
        for h, count in points:
            P = plane_eliminant(h, tied=True) if len(a) == 2 else space_eliminant(h, a)
            eq(P.degree(), D if h else d, "tied degree")
            eq(real_roots_of_simple_projection(P), count, "real tied count")
            eq(descartes_count(P), count, "tied bisection")
            print(f"    h={h!s:>19}   complex {P.degree():3}    real {count}")


def word_test():
    print("8. Three sites and a limit, numerical illustration only")
    A = {(0,): 1, (1,): 0, (2,): 1}
    for n in (1, 8, 32, 64):
        counts = word_counts([A], [n])
        eq(sum(counts.values()), 3**n, "word count")
        eq(int(placed_value(counts, 0)), 2 * n + 1, "summed exponents")
        eq(isclose(placed_value(counts, 1), 3**n, rel_tol=1e-12), True, "full width")
        P = placed_value(counts, 0, log(2) / n)
        eq(
            isclose(P, 1 + 2 * sum(2 ** (-j / n) for j in range(1, n + 1))),
            True,
            "local formula",
        )
        print(f"  N={n:2}   local mass / N = {P / n:.8f}")
    print(f"  Limit 1/log(2) = {1 / log(2):.8f}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()
    bkk()
    signs()
    graph()
    boundary()
    mixed_checks(args.quick)
    tied_checks(args.quick)
    word_test()
    print("All requested checks passed.")
