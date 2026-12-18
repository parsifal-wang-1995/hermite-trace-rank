"""Additional tests of the inverse-support and three-site arguments."""

from __future__ import annotations

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, pairwise, product
from math import gcd, prod

import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

from check_common import (
    check,
    normalization_orders,
    partitions,
    print_fractions,
    product_cycles,
    recover_cycles,
    recover_depths,
    tame_slopes,
)

t = sp.Symbol("t")


@cache
def simple_finite_zero(k):
    """The nonzero terms 2 ± t^k have simple roots away from zero."""
    if k < 1:
        raise ValueError("The binomial must be nonconstant")
    for sign in (-1, 1):
        f = sp.Poly(2 + sign * t**k, t, domain=sp.QQ)
        check(f.gcd(f.diff()).degree(), 0, "simple finite zeros")
        check(f.nth(0) != 0, True, "nonzero roots")


def triangular():
    """Compute components by taking x first, then compare to Corollary K.

    x^(2h) = z^(-hu), y^(dh) = z^(-hw) (2 + z^(hv) x^h).
    The degree is 2*d*h^2. Each component for x is parameterized by
    z=t^q. In the moving case the new binomial has a simple zero, so
    Eisenstein at that point makes the entire y extension a field.
    """
    print("1. A proper tight subsystem and a full one")
    cases = 0
    for h, d, u, v, w in product(range(1, 6), range(1, 6), *([range(-3, 4)] * 3)):
        x_count = gcd(2 * h, h * u)
        q = 2 * h // x_count
        k = abs(h * q * v - h * (q * u // 2))
        if k:
            simple_finite_zero(k)
            y_count = 1
            # Only the first lifted row is tight. Its degree is 2.
            expected = 2 * h // (2 // gcd(2, u))
        else:
            # The parenthesis is 2 ± 1. Each y equation is binomial.
            y_count = gcd(d * h, h * w)
            expected = 2 * d * h**2 // (d // gcd(d, w))
        factors = x_count * y_count
        check(factors, expected, "component formula")
        n = 2 * d * h**2
        if h > 1:
            check(factors == n, u == 2 * v and w % d == 0, "integral rescaling")
            check(factors == n or 2 * factors <= n, True, "gap")
        elif d == 1 and not u % 2 and u != 2 * v:
            check(factors, n, "exceptional unlifted splitting")
        cases += 1
    print(f"  {cases} degree, weight and power choices with h from 1 to 5")


def orbit_wires():
    """Construct the threshold decoders over the localization at 5.

    Residues 1,2,4,3 form one orbit under multiplication by 2 mod 5.
    Row i has order i. The low-row minors of every translate of a
    residue basis are units. We verify both the scaled maps and the
    auxiliary labels returned to each column in the output.
    """
    print("2. Integral decoders for every translate of a column basis")
    points = [1, 2, 4, 3]
    count = 0
    for power in (1, 2):
        columns = list(product(range(4), repeat=power))
        for bound in range(power + 1):
            rows = [r for r in product(range(2), repeat=power) if sum(r) <= bound]
            r = len(rows)
            U = sp.Matrix(
                [
                    [
                        prod(points[x] ** a for x, a in zip(j, i, strict=True))
                        for j in columns
                    ]
                    for i in rows
                ]
            )
            basis = next(
                b for b in combinations(range(len(columns)), r) if U[:, b].det() % 5
            )
            V = sp.diag(*(5 ** sum(i) for i in rows)) * U
            scale = sp.diag(*(5 ** (bound - sum(i)) for i in rows))
            incidences = [[] for _ in columns]
            # Each g has its own input copy. Only labels (j,g) with
            # j in its translated basis survive at the middle site.
            for g in columns:
                chosen = [
                    columns.index(
                        tuple((x + y) % 4 for x, y in zip(columns[b], g, strict=True))
                    )
                    for b in basis
                ]
                minor = U[:, chosen]
                check(minor.det() % 5 != 0, True, "unit minor")
                left = minor.inv() * scale
                check(all(a.q % 5 for a in left), True, "integral entries at 5")
                check(left * V[:, chosen], 5**bound * sp.eye(r), "decoded columns")
                for j in chosen:
                    incidences[j].append(g)
                count += 1
            # Here |G| equals the number of columns, so m = r_b.
            check([len(set(x)) for x in incidences], [r] * len(columns), "wire size")
            labels = {
                (j, ell) for j, gs in enumerate(incidences) for ell, _ in enumerate(gs)
            }
            check(len(labels), len(columns) * r, "all output labels occur once")
    print(f"  {count} unit minors, integral maps and all returned label multiplicities")


def tame_inclusions():
    print("5. Index of a tensor power inside its normalization")
    for a in range(1, 9):
        for cyc in partitions(a):
            check(recover_cycles(tame_slopes(cyc)), tuple(sorted(cyc)), "tame inverse")
            r = len(cyc)
            product_type = (1,)
            for k in range(1, 6):
                product_type = product_cycles(product_type, cyc)
                histogram = normalization_orders(cyc, k)
                check(sum(histogram.values()), a**k, "matrix size")
                length = sum(key * v for key, v in histogram.items())
                check(
                    2 * length,
                    k * a ** (k - 1) * (a - r) - (a**k - len(product_type)),
                    "index",
                )
    for cyc in [(3, 1), (2, 2)]:
        print(
            "  Cycles",
            cyc,
            "second-power Smith orders -> counts",
            normalization_orders(cyc, 2),
        )
    # Actual normalization matrix for x^2=t and y^3=t: x=u^3,y=u^2.
    images = []
    for i, j in product(range(2), range(3)):
        q, r = divmod(3 * i + 2 * j, 6)
        images.append(t**q * sp.eye(6)[:, r])
    matrix = sp.Matrix.hstack(*images)
    diag = smith_normal_form(matrix, domain=sp.QQ[t])
    check(
        [sp.degree(diag[i, i], t) for i in range(6)], [0, 0, 0, 0, 0, 1], "cusp Smith"
    )
    print("  Verified index formula for all partitions through 8, powers 1 through 5")


def wild():
    # V[j,k] = 2^(j/4) * i^(jk), j,k=0,...,3. The valuation of
    # a nonzero Gaussian integer z is v_2(z*conjugate(z))/2.
    F = sp.Matrix(4, 4, lambda i, j: sp.I ** (i * j))
    totals = [Q(0)]
    for k in range(1, 5):
        vals = []
        for rows in combinations(range(4), k):
            for cols in combinations(range(4), k):
                z = sp.expand(F.extract(rows, cols).det())
                if z:
                    norm = int(sp.expand(z * sp.conjugate(z)))
                    vals.append(Q(sum(rows), 4) + Q(int(sp.multiplicity(2, norm)), 2))
        totals.append(min(vals))
    slopes = [v - u for u, v in pairwise(totals)]
    check(slopes, [0, Q(3, 4), 2, Q(11, 4)], "wild slopes")
    check(recover_depths(slopes), [(1, Q(3, 4)), (2, Q(5, 4))], "wild contacts")
    print("6. x^4-2 at 2, by exact minors")
    print("  Evaluation orders", print_fractions(slopes), "contact depths 3/4 and 5/4")


def sign_eliminant(terms):
    """Multiply over sign choices without ever adjoining a square root.

    A key is one distinct block polynomial, represented by its exponents.
    Its value is the signed multiplicity after cancellation. Eliminate
    the auxiliary variable a by multiplying F(z+a) and F(z-a) and then
    substituting a^2. This computes a necessary condition for a collision.
    """
    z, a = sp.symbols("z a")
    f = z
    for block, multiplicity in terms.items():
        if not block or block[0] != 0 or tuple(sorted(set(block))) != block:
            raise ValueError("Expected distinct increasing exponents starting at zero")
        if not multiplicity:
            raise ValueError("Cancel matching multiplicities first")
        q = multiplicity**2 * len(block) * sum(t**k for k in block)
        pair = sp.Poly(f.subs(z, z + a) * f.subs(z, z - a), a)
        check(all(i[0] % 2 == 0 for i, _ in pair.terms()), True, "sign symmetry")
        f = sp.expand(sum(c * q ** (i[0] // 2) for i, c in pair.terms()))
    return sp.Poly(f.subs(z, 0), t, domain=sp.ZZ)


def prime_scale():
    print("3. The exceptional 2-adic scale and the large-prime obstruction")
    # Two quadratic blocks of orders (0, 3/2), versus three singletons.
    # With x=1/2 the quadratic contribution is 3/2, exactly.
    square = 2 * (1 + Q(1, 2) ** 3)
    check(square, Q(3, 2) ** 2, "quadratic at the standard scale")
    collision = sign_eliminant({(0, 3): 2, (0,): -3})
    check(collision.as_expr(), sp.expand((1 - 8 * t**3) ** 2), "signed product")
    check(collision.eval(sp.Rational(1, 2)), 0, "collision at 2")
    check(collision.LC() % 2, 0, "prime divides leading coefficient")
    print("  2 copies of (0,3/2) and 3 singleton blocks both give 3")
    print("  Sign product", sp.factor(collision.as_expr()))

    blocks = [(0,), (0, 1), (0, 2), (0, 1, 3), (0, 1, 2, 4)]
    seen = 0
    for n in range(1, 4):
        for choice in combinations(blocks, n):
            terms = dict(zip(choice, [2, -1, 3], strict=False))
            bound = sum(abs(c) * len(b) for b, c in terms.items()) ** (2**n)
            R = sign_eliminant(terms)
            check(R.is_zero, False, "nonzero sign product")
            check(
                sum(abs(x) for x in R.all_coeffs()) <= bound, True, "coefficient bound"
            )
            # The exact root x=p^(-1/d) satisfies this primitive irreducible
            # polynomial. Its reciprocal is Eisenstein at p.
            for p, d in product((2, 3, 5, 7, 11), range(1, 5)):
                if R.rem(sp.Poly(p * t**d - 1, t)).is_zero:
                    check(R.LC() % p, 0, "prime obstruction")
                seen += 1
    print(f"  {seen} polynomial divisibility tests at five primes")


def exceptional_scale():
    print("4. Equal-degree collision at a positive scale")
    # t=exp(-2s). Squaring twice introduces no extra root in (0,1):
    # 2-t+4t^2-t^4 is positive there. Sturm counts distinct roots.
    a = 2 - t + 4 * t**2 - t**4
    R = sp.Poly(a**2 - 4 * (1 + t) * (1 + t**4), t)
    H = R.exquo(sp.Poly(t * (t - 1), t))
    check(H.count_roots(0, 1), 1, "unique interior collision")
    check(H.count_roots(sp.Rational(57, 100), sp.Rational(58, 100)), 1, "bracket")
    # Check the original radicals on either side by rational intervals.
    from check_evaluation import sqrt_interval

    def difference_interval(x):
        lo1, hi1 = sqrt_interval(2 + 2 * x)
        lo2, hi2 = sqrt_interval(2 + 2 * x**2)
        lo4, hi4 = sqrt_interval(2 + 2 * x**4)
        return lo1 + lo4 - 2 * hi2, hi1 + hi4 - 2 * lo2

    check(difference_interval(Q(57, 100))[0] > 0, True, "left sign")
    check(difference_interval(Q(58, 100))[1] < 0, True, "right sign")
    print("  Q1 x Q4 and Q2 x Q2 agree once with 57/100 < exp(-2s) < 58/100")


if __name__ == "__main__":
    triangular()
    orbit_wires()
    prime_scale()
    exceptional_scale()
    tame_inclusions()
    wild()
    print("All additional checks passed.")
