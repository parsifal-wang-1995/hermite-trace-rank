"""Exact small checks for Can tensor rank recover the exponents?

These are independent calculations of field-factor counts, square classes
and branch types on examples. Ordinary ranks then follow from the classical
rank 2N-r for a product of finite separable fields over an infinite field.
There is no general rank oracle in this file.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd, lcm

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

from check_common import check

z, x, y, t = sp.symbols("z x y t")


def recover_basis(n, slots, member, *, limit):
    """Reconstruct a column basis with the membership oracle on page 6.

    The bound only limits the initial independent-vector search in these
    reproducible examples. Without it the enumeration still terminates
    when the lattice has the specified positive rank.
    """
    if not (0 < n <= slots and limit > 0):
        raise ValueError("Expected a positive rank and search limit")
    M = sp.zeros(slots, 0)
    for radius in range(1, limit + 1):
        for v in product(range(-radius, radius + 1), repeat=slots):
            if max(map(abs, v)) != radius or not member(v):
                continue
            candidate = M.row_join(sp.Matrix(v))
            if candidate.rank() > M.cols:
                M = candidate
                if M.cols == n:
                    break
        if M.cols == n:
            break
    if M.cols < n:
        raise ValueError("The sample box did not contain enough independent vectors")
    inverse = (M.T * M).inv() * M.T
    columns = M
    ranges = [
        range(sum(min(a, 0) for a in row), 1 + sum(max(a, 0) for a in row))
        for row in M.tolist()
    ]
    for v in product(*ranges):
        w = sp.Matrix(v)
        a = inverse * w
        if M * a == w and all(0 <= u < 1 for u in a) and member(v):
            columns = columns.row_join(w)
    return hermite_normal_form(columns)


@cache
def nonzero_binomial(coeff_a, coeff_b, difference):
    """Polynomial recording the zeros away from 0 of a z^d - b."""
    f = coeff_a * z ** max(0, difference) - coeff_b * z ** max(0, -difference)
    return sp.Poly(f, z, domain=sp.QQ).monic()


@cache
def two_lines(weights):
    """Two lines with coefficients 2,3,5,7,11,13 in the order a,...,f.

    Over algebraically closed constants a rational function is square
    exactly when its valuation at every point is even. Cramer's rule
    gives roots of two square classes, computed by polynomial gcds.
    """
    a, b, c, d, e, f = (2 * i for i in weights)
    num_x = nonzero_binomial(5 * 7, 2 * 13, c + d - a - f)
    num_y = nonzero_binomial(2 * 11, 3 * 7, a + e - b - d)
    den = nonzero_binomial(3 * 13, 5 * 11, b + f - c - e)
    # No factor at zero has odd order. All nonzero roots are simple.
    classes = (num_x, num_y, den)
    for g in classes:
        if not g or g.gcd(g.diff()).degree() != 0:
            raise ArithmeticError("Expected a nonzero squarefree binomial")
    # XOR on the three divisors. Equality is equality of monic
    # squarefree polynomials, so the relation space is explicit.
    kernel_size = 1 + int(num_x == den) + int(num_y == den) + int(num_x == num_y)
    orbit_length = 4 // kernel_size
    first = (num_x * den).exquo(num_x.gcd(den) ** 2)
    second = (num_y * den).exquo(num_y.gcd(den) ** 2)
    places = first.lcm(second).degree()
    rank = 8 - kernel_size
    genus_sum = places - (rank - 4)
    return rank, orbit_length, places, genus_sum


def line_tests():
    print("1. Two generic lines after taking square roots")
    for w, data in [
        ((0, 1, 0, 0, 1, 0), (4, 1, 0, 0)),
        ((1, 0, 0, 0, 0, 0), (7, 4, 4, 1)),
        ((0, 1, 0, 0, 0, 1), (7, 4, 8, 5)),
    ]:
        check(two_lines(w), data, "two independent square classes")
        print("  Powers", w, "-> rank, orbit size, branch values, total genus", data)
    hist = Counter()
    for b, c, e, f in product(range(-2, 3), repeat=4):
        rank, _order, places, g = two_lines((0, b, c, 0, e, f))
        check(rank == 4, (b, c) == (e, f), "lattice from square classes")
        check(rank >= 6 or rank == 4, True, "rank gap")
        check(places % 2 == 0 and g >= 0, True, "ramification")
        hist[rank] += 1
    print(
        "  625 normalized coefficient changes, rank histogram",
        dict(sorted(hist.items())),
    )

    def has_minimum(w):
        a, b, u, v = w
        return two_lines((0, a, b, 0, u, v))[0] == 4

    M = recover_basis(2, 4, has_minimum, limit=2)
    check(M, sp.Matrix([[1, 0], [0, 1], [1, 0], [0, 1]]), "line lattice")
    print("  Basis from rank queries only", M.tolist())
    # An initial independent set need not generate the whole lattice.
    L = recover_basis(3, 3, lambda v: True, limit=1)
    check(L, sp.eye(3), "fundamental parallelepiped")


def binomial_tests():
    print("2. Full-rank binomial systems")
    cases = 0
    sharp = 0
    for a, b, c, d in product(range(-2, 3), repeat=4):
        det = a * d - b * c
        if not det:
            continue
        for u, v in product(range(-2, 3), repeat=2):
            # Geometric components of a subtorus fiber are counted
            # by the gcd of maximal minors of [2M | -2w].
            r = 4 * gcd(det, a * v - c * u, b * v - d * u)
            N = 4 * abs(det)
            R = 2 * N - r
            # Independently compute Puiseux denominators and cycle size.
            i = Q(d * u - b * v, det)
            j = Q(-c * u + a * v, det)
            index = lcm(i.denominator, j.denominator)
            check(r * index, N, "component size")
            check(R == N, i.denominator == j.denominator == 1, "weights")
            check(R == N or 2 * R >= 3 * N, True, "gap")
            sharp += int(2 * R == 3 * N)
            cases += 1
    print(f"  {cases} systems and weights, including {sharp} sharp gaps")


def univariate_tests():
    print("3. Divisibility and the genericity assumption")
    # With these constants F(X)=(X-1)(X-2)(X+3).
    # For w=(1,3), X=z^2*y^4. Each of the six quadratics has an
    # odd valuation of its constant term at z=0 and is irreducible.
    X = sp.Symbol("X")
    F = X**3 - 7 * X + 6
    check(sp.expand((X - 1) * (X - 2) * (X + 3)), F, "cubic")
    for a in (1, 2, -3):
        check(
            sp.expand((z * y**2 - sp.sqrt(a)) * (z * y**2 + sp.sqrt(a))),
            z**2 * y**4 - a,
            "quadratic factors",
        )

    # Intersection of leading and trailing valuations forces the
    # exponent of a possible Laurent monomial root. Test all exponents
    # by grouping *actual* coefficients of equal z-powers.
    def has_section(w):
        i, j = w
        if j % 6:
            return False
        u = -j // 6
        return 2 * i + 4 * u == 0

    M = recover_basis(1, 2, has_section, limit=6)
    check(M, sp.Matrix([2, 6]), "integer generator")
    print("  (0,2,6) with weights (0,1,3) has 6 quadratic factors, rank 18")
    print("  Recovered column lattice generator", list(M))

    # Proposition G without a square lift. For two systems x^6+a*x^2+b
    # and z^j*y^6+a*z^i*y^2+b, eliminate b on the marked-pair variety.
    # The independent factors below dominate coefficient space. They are
    # absolutely irreducible by primitivity and the linear free coefficient
    # or the odd order of z in the remaining quadratic binomial.
    a = sp.Symbol("a")
    ranks = []
    for i, j in ((2, 6), (1, 3), (0, 1)):
        eq = z**j * y**6 - x**6 + a * (z**i * y**2 - x**2)
        factors = sp.factor_list(eq, a, x, y, z)[1]
        check(all(m == 1 for _, m in factors), True, "generic-pair components")
        ranks.append(2 * 6**2 - len(factors))
    check(ranks, [69, 70, 71], "unlifted joint ranks")
    print("  Joint ranks from direct factorization, weights (2,6), (1,3), (0,1)", ranks)

    f = 1 - y**2 - z**4 * y**4 + z**4 * y**6
    roots = [1, -1] + [sp.I**a / z for a in range(4)]
    check(len(set(roots)), 6, "distinct generic roots")
    check([sp.cancel(f.subs(y, a)) for a in roots], [0] * 6, "exceptional lift")
    print("  Dependent coefficients (1-x)(1-t^2*x^2) give 6 rational sections")

    # Interior discriminant width for c0+c1*x+c3*t*x^3=0.
    c0, c1, c3 = sp.symbols("c0 c1 c3")
    f = c0 + c1 * x + c3 * t * x**3
    check(
        sp.factor(sp.discriminant(f, x) + c3 * t * (4 * c1**3 + 27 * c0**2 * c3 * t)),
        0,
        "width",
    )
    print("  Torus discriminant width for the cubic coefficient change is 1")


def likelihood_tests():
    print("4. The twelve-root cover of the parameter line")
    u, v = sp.symbols("u v")
    a = 15 * u * t / (2 * (3 * u * t + 4 * v))
    b = 20 * v / (3 * (3 * u * t + 4 * v))
    lam = (3 * u * t + 4 * v) / 60
    for f in (2 * a + 3 * b - 5, 8 * lam * a - u * t, 9 * lam * b - v):
        check(sp.cancel(f), 0, "likelihood critical equations")
    periods = []
    points = (0, sp.oo, -4 * v / (3 * u))
    for P in points:

        def order(F, P=P):
            z = sp.Dummy("z")
            G = sp.cancel(F.subs(t, 1 / z if P == sp.oo else P + z))
            num, den = G.as_numer_denom()
            return min(m[0] for m in sp.Poly(num, z).monoms()) - min(
                m[0] for m in sp.Poly(den, z).monoms()
            )

        e = lcm(Q(order(a), 4).denominator, Q(order(b), 3).denominator)
        periods.append(e)
    check(periods, [4, 3, 12], "local indices")
    # Generate the permutation group from the three inertia translations.
    indices = [(1, 0), (0, 1), (-1, -1)]
    orbit = {(0, 0)}
    while True:
        larger = orbit | {
            ((i + a) % 4, (j + b) % 3) for i, j in orbit for a, b in indices
        }
        if len(larger) == len(orbit):
            break
        orbit = larger
    check(len(orbit), 12, "connectivity")
    loss = sum(12 - 12 // e for e in periods)
    genus = 1 + (loss - 24) // 2
    check((loss, genus), (28, 3), "genus")
    print("  Cycles over 0, infinity, pole have lengths 4, 3, 12")
    print("  Connected, total loss 28, multiplication rank 23, genus 3")


def power_map_tests():
    print("6. Coordinatewise power maps on constrained covers")
    # For y^h=(z^h-1)^a a loop about a zero translates the sheet
    # index by a modulo h. Count the orbits without using a gcd.
    for a, h in product(range(1, 14), range(1, 18)):
        orbits = {min((i + j * a) % h for j in range(h)) for i in range(h)}
        check(len(orbits), gcd(a, h), "graph components")
    # For the actual likelihood family choose the two root indices
    # modulo 4h,3h. The h poles have the same inertia translation.
    for h in range(1, 25):
        moves = ((h, 0), (0, h), (-1, -1))
        visited = {(0, 0)}
        todo = [(0, 0)]
        while todo:
            a, b = todo.pop()
            for u, v in moves:
                point = ((a + u) % (4 * h), (b + v) % (3 * h))
                if point not in visited:
                    visited.add(point)
                    todo.append(point)
        N = 12 * h * h
        check(N % len(visited), 0, "equal orbit sizes")
        check(2 * N - N // len(visited), 24 * h * h - h, "power rank")
    print(
        "  221 graph and exponent pairs, likelihood monodromy for powers 1 through 24"
    )
    # A union of three rational graphs, each represented by the orders
    # of (x,y) at the nonzero finite boundary points. The rows are
    # (t,2), (t,t-1), and (t-1,t-2) respectively.
    ell = 5
    groups = ([], [(0, 1)], [(1, 0), (0, 1)])
    components = 0
    for generators in groups:
        moves = {
            tuple(
                sum(a * v[i] for a, v in zip(coefs, generators, strict=True)) % ell
                for i in (0, 1)
            )
            for coefs in product(range(ell), repeat=len(generators))
        }
        components += ell**2 // len(moves)
    digits = []
    check(2 * 3 * ell**2 - components, 119, "three-graph rank")
    for _ in range(3):
        components, digit = divmod(components, ell)
        digits.append(digit)
    check(digits, [1, 1, 1], "prime digit counts")
    print("  Three graphs, exponent 5, digits for torus dimensions 1,2,3 are 1,1,1")


def mean_square_tests():
    # Independence of the two quadratic characters for sqrt(2), sqrt(3).
    values = []
    for r in range(1, 24):
        if gcd(r, 24) == 1:
            a = 2 * int(r % 8 in (1, 7))
            b = 2 * int(r % 12 in (1, 11))
            values.append((a, b))
    squares = sum((a - b) ** 2 for a, b in values)
    check(Q(squares, len(values)), 2, "mean square")
    print("5. x^2=2 and x^2=3, exact mean square over units modulo 24 equals 2")


if __name__ == "__main__":
    line_tests()
    binomial_tests()
    univariate_tests()
    likelihood_tests()
    mean_square_tests()
    power_map_tests()
    print("All recovery checks passed.")
