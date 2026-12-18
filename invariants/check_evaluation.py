"""Small independent checks for Evaluation tensors at three sites.

No floating-point comparisons. This script checks explicit inputs,
the arithmetic ingredients of the proofs, and consequences of the
formulas. It does not implement an oracle for an ATG functional.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, pairwise
from math import comb, factorial, gcd, isqrt

import sympy as sp

from check_common import check, recover_depths

X = sp.Symbol("X")


def newton_contacts(degree, c, ramification):
    """Contacts for T^degree + pi^c*T + pi when all are equal.

    The shifted polynomial divided by its argument has coefficients
    binom(degree,j)*theta^(degree-j), plus pi^c for j=1. Here pi is a
    uniformizer and theta an Eisenstein root. The residue prime is 2.
    """
    vals = []
    for j in range(1, degree + 1):
        m = comb(degree, j)
        v2 = (m & -m).bit_length() - 1
        v = ramification * v2 + F(degree - j, degree)
        if j == 1:
            if v == c:
                raise ValueError("Tied constant terms require another calculation")
            v = min(v, F(c))
        vals.append(v)
    radius = vals[0] / (degree - 1)
    if any(v < (degree - 1 - j) * radius for j, v in enumerate(vals)):
        raise ValueError("Newton polygon has more than one segment")
    # Every minor is divisible by the Vandermonde on its columns.
    # The first k power rows attain this lower bound.
    mins = [comb(k, 2) * radius for k in range(degree + 1)]
    return tuple(b - a for a, b in pairwise(mins))


def rational_bounds_exp():
    """Bracket exp(-2) by the alternating series after its decreasing tail."""
    terms = [F((-2) ** k, factorial(k)) for k in range(33)]
    return sum(terms[:-1]), sum(terms)


def sqrt_interval(x, precision=12):
    scale = 10**precision
    z = isqrt((scale * scale * x.numerator) // x.denominator)
    return F(z, scale), F(z + 1, scale)


def midpoint(blocks):
    """Certified rational lower and upper endpoints for the formula at s=1."""
    result = []
    for i, x in enumerate(rational_bounds_exp()):
        total = F(0)
        for block in blocks:
            if any(F(a).denominator != 1 for a in block):
                raise ValueError("The example uses integral orders")
            radicand = len(block) * sum(x ** int(a) for a in block)
            total += sqrt_interval(radicand)[i]
        result.append(total)
    return tuple(result)


def separation():
    print("1. An example at the prime 2 with base ramification 6")

    def quartic(r):
        return newton_contacts(4, 3 * r, 6)

    def quadratic(r):
        return newton_contacts(2, r, 6)

    A = (quartic(1), quadratic(4), quadratic(6))
    B = (quartic(2), quadratic(1), quadratic(3))
    pool = [0, 0, 0, 1, 2, 3, 4, 6]
    for blocks in [A, B]:
        check(sorted(u for block in blocks for u in block), pool, "pooled Smith list")
        check([len(v) for v in blocks], [4, 2, 2], "block sizes")
    lo, hi = midpoint(A)
    other_lo, other_hi = midpoint(B)
    check(lo > other_hi, True, "disjoint midpoint intervals")
    print("  Pooled evaluation orders", pool)
    for name, left, right in (("A", lo, hi), ("B", other_lo, other_hi)):
        print(f"  {name} midpoint rigorous bounds [{left}, {right}]")


def square_classes():
    print("2. Distinct square classes")
    seen = set()
    for mask in range(1 << 7):
        p = 1 + sum(X**i for i in range(1, 8) if mask >> (i - 1) & 1)
        key = sp.prod(g for g, v in sp.factor_list(p, X)[1] if v % 2)
        seen.add(sp.expand(key))
    check(len(seen), 128, "square classes of 0-1 polynomials")
    print(
        "  All 128 polynomials through degree 7 with binary coefficients and constant 1"
    )


def contact_checks():
    print("3. Balanced Vandermonde minors")
    # The minimum over k columns of the valuation of their Vandermonde
    # is the k-th determinantal valuation. Compute it by enumeration.
    for n, levels in [
        (6, [(1, F(1, 6))]),
        (4, [(1, F(3, 4)), (2, F(5, 4))]),
        (8, [(1, F(1, 8)), (2, F(1, 2)), (4, F(3, 4))]),
        (12, [(1, F(1, 12)), (3, F(1, 6)), (6, F(2, 3))]),
    ]:
        v = {
            (i, j): max(depth for m, depth in levels if (j - i) % m == 0)
            for i, j in combinations(range(n), 2)
        }
        mins = [
            min(
                sum(v[i, j] for i, j in combinations(J, 2))
                for J in combinations(range(n), k)
            )
            for k in range(n + 1)
        ]
        orders = [b - a for a, b in pairwise(mins)]
        check(recover_depths(orders), levels, "reconstruct contact classes")
        check(all(a < b for a, b in pairwise(orders)), True, "strict increase")
    print("  All minors needed for one-, two- and three-level patterns up to size 12")


def configurations():
    print("4. Two configurations of five points")
    for points, expected in [
        ([(j, j * j) for j in range(5)], [F(3, 5)] * 5),
        ([(j, 0) for j in range(4)] + [(0, 1)], [F(1, 2)] * 4 + [F(1)]),
    ]:
        V = sp.Matrix([[1, x, y] for x, y in points]).T
        bases = [B for B in combinations(range(5), 3) if V[:, list(B)].det()]
        frequencies = Counter(i for B in bases for i in B)
        avg = [F(frequencies[i], len(bases)) for i in range(5)]
        check(avg, expected, "feasible vector by averaging")
        print(
            f"  Rank {V.rank()}, {len(bases)} bases, average indicator",
            tuple(map(str, avg)),
        )
    # A nontransitive example V=(e1,e1,e2). The exact midpoint is
    # 1+sqrt(2) from the direct sum. In each type (a,b,c) the matrix
    # rank is binom(k,c), as only the positions of e2 matter.
    for k in range(1, 25):
        peak = 0
        for c in range(k + 1):
            for a in range(k - c + 1):
                value = comb(k, c) ** 2 * comb(k - c, a)
                peak = max(peak, value)
        p, q = 1, 0
        for _ in range(k):
            p, q = 3 * p + 4 * q, 2 * p + 3 * q
        # p+q*sqrt(2)=(1+sqrt(2))^(2k)
        top = comb(k + 2, 2) ** 2 * peak
        check(peak <= p or (peak - p) ** 2 <= 2 * q * q, True, "type lower bound")
        check(top >= p and (top - p) ** 2 >= 2 * q * q, True, "type upper bound")
    print("  Type estimates checked at powers 1 through 24 for (e1,e1,e2)")


def odd_characteristic():
    print("5. Powers divisible by the characteristic")
    # b=c=e=a=d=1, f=2 in the two-line example over odd prime fields.
    # Only a moves, with weight p. The initial derivative vanishes.
    # The two disjoint numerator zero sets each have order p, so the
    # lifted square classes remain independent for every odd p.
    for p in [3, 5, 7, 11, 17]:
        a = sp.Poly(1 - 2 * X ** (2 * p), X, modulus=p)
        b = sp.Poly(X ** (2 * p) - 1, X, modulus=p)
        check(a.gcd(b).degree(), 0, "disjoint zeros")
        for f in (a, b):
            check(f.diff().is_zero, True, "Frobenius derivative")
            q = sp.Poly(f.nth(0) + f.nth(2 * p) * X**2, X, modulus=p)
            check(q**p, f, "p-fold zeros")
            check(q.gcd(q.diff()).degree(), 0, "simple before Frobenius")
    # For p=2 and lift 3, use the n=1 system c0+c1*x^3.
    # With w=2 the lifted equation is y^9=constant*z^(-6).
    components = gcd(9, 6)
    check((components, 18 - components), (3, 15), "cubing in characteristic 2")
    print("  Two-line square classes at 3,5,7,11,17 and a cubic lift at 2")


if __name__ == "__main__":
    separation()
    square_classes()
    contact_checks()
    configurations()
    odd_characteristic()
    print("All evaluation checks passed.")
