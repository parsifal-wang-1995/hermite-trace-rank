"""Check explicit decompositions of a cubic trace tensor by exact arithmetic.

Run with Python 3.10+ and SymPy 1.14.0. The rank lower bounds are proved in
the note. This script constructs the upper bounds and checks every entry.
"""

from collections import Counter
from itertools import product
from math import gcd, prod

from sympy import GF, QQ, I, Matrix, groebner, sqrt, symbols
from sympy.polys.rings import ring


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def regular_trace(a, modulus):
    """Trace of multiplication by a in K[z]/modulus, in the power basis."""
    z = modulus.ring.gens[0]
    zero = modulus.ring.domain.zero
    return sum(
        ((a * z**i % modulus).get((i,), zero) for i in range(modulus.degree())),
        zero,
    )


def terms_for_factor(g, size, weight=1):
    """Yield u,u,v so the block trace equals sum u(a) u(b) v(c).

    The first two inputs have degree < m after reduction modulo g. Their
    product has degree <= 2*m-2. Interpolate it BEFORE reducing it modulo g.
    The third input is paired with each Lagrange basis polynomial by trace.
    """
    K = g.ring.domain
    z = g.ring.gens[0]
    basis = [z**i % g for i in range(size)]
    nodes = [K(i) for i in range(2 * g.degree() - 1)]
    check(len(set(nodes)) == len(nodes), "field too small for these nodes")
    for t in nodes:
        lagrange = g.ring.one
        for b in nodes:
            if b != t:
                lagrange *= (z - b) * K.exquo(K.one, t - b)
        u = [p.evaluate(0, t) for p in basis]
        v = [K(weight) * regular_trace(lagrange * p % g, g) for p in basis]
        yield u, u, v


def verify(f, expected_moments):
    """Use distinct factors with their multiplicities as trace weights."""
    n = f.degree()
    K = f.ring.domain
    z = f.ring.gens[0]
    unit, factors = f.factor_list()
    check(unit == K.one and prod(g**m for g, m in factors) == f, "factorization")
    moments = [regular_trace(z**i % f, f) for i in range(3 * n - 2)]
    check(moments == [K(a) for a in expected_moments], "power traces")
    terms = [
        term for g, m in factors if K(m) != K.zero for term in terms_for_factor(g, n, m)
    ]
    for i, j, k in product(range(n), repeat=3):
        actual = sum((a[i] * b[j] * c[k] for a, b, c in terms), K.zero)
        check(actual == moments[i + j + k], f"entry {(i, j, k)} over {K}")
    return sorted(g.degree() for g, _ in factors), terms


def inertia(moments, size):
    """Independently check the Hermite slice in these rational examples."""
    matrix = Matrix(size, size, lambda i, j: moments[i + j])
    counts = Counter()
    for value, multiplicity in matrix.eigenvals().items():
        if value == 0:
            counts["zero"] += multiplicity
        elif value.is_positive:
            counts["positive"] += multiplicity
        elif value.is_negative:
            counts["negative"] += multiplicity
        else:
            raise ArithmeticError(f"undecided sign for {value}")
    return counts["positive"], counts["negative"], counts["zero"]


def cyclic_characters(terms, field, n):
    """Read real roots from the first factors of an optimal real decomposition."""
    roots = []
    for u, _, _ in terms:
        if u[0] == field.zero:
            continue
        # In the power basis, z^i * z^j = z^((i+j) mod n).
        if all(
            u[0] * u[(i + j) % n] == u[i] * u[j] for i, j in product(range(n), repeat=2)
        ):
            roots.append(field.to_sympy(field.exquo(u[1], u[0])))
    return sorted(roots)


def cyclic_example():
    # Equality of reduced Groebner bases checks the change of coordinates
    # directly from the likelihood system, including the multiplier m.
    x, y, m, t = symbols("x y m t")
    ml = [2 * x**4 + 3 * y**3 - 5, 8 - 8 * m * x**4, 9 - 9 * m * y**3, t - x * y]
    cyclic = [x - t**9, y - t**4, m - 1, t**12 - 1]
    check(
        groebner(ml, x, y, m, t, domain=QQ) == groebner(cyclic, x, y, m, t, domain=QQ),
        "likelihood ideal",
    )
    print("Likelihood ideal verified over Q with z = xy")

    # Q(sqrt(3)) contains all real coefficients of the quadratic blocks.
    # Adjoining i splits all the blocks. No floating-point roots are used.
    real = QQ.algebraic_field(sqrt(3))
    complex_field = QQ.algebraic_field(sqrt(3), I)
    n = 12
    moments = [n if i % n == 0 else 0 for i in range(3 * n - 2)]
    expected = [
        ("C", complex_field, [1] * 12),
        ("R", real, [1] * 2 + [2] * 5),
        ("Q", QQ, [1, 1, 2, 2, 2, 4]),
    ]
    for p in (5, 7, 11, 13):
        linear = gcd(p - 1, n)
        expected.append((f"F_{p}", GF(p), [1] * linear + [2] * ((n - linear) // 2)))

    print("z^12 - 1  |  1728 entries checked per field")
    lengths = {}
    for label, field, predicted in expected:
        _, z = ring("z", field)
        degrees, terms = verify(z**n - 1, moments)
        check(degrees == predicted, "unexpected factor degrees")
        check(len(terms) == 2 * n - len(degrees), "length vs. lower bound")
        lengths[label] = len(terms)
        print(f"  {label:4}   {len(terms):2} terms    factor degrees {degrees}")
        if label == "R":
            roots = cyclic_characters(terms, real, n)
            points = [(t**9, t**4) for t in roots]
            check(points == [(-1, 1), (1, 1)], "characters in real decomposition")

    for p in (2, 3):
        _, z = ring("z", GF(p))
        _, terms = verify(z**n - 1, moments)
        check(not terms, "trace should vanish")
        print(f"  F_{p}     0 terms    zero tensor")

    pos, neg, zero = inertia(moments, n)
    check((pos, neg, zero) == (7, 5, 0), "cyclic inertia")
    check(pos - neg == 3 * lengths["C"] - 2 * lengths["R"] == 2, "signature")
    print(f"  Inertia {(pos, neg, zero)}    signature {pos - neg}    3*12 - 2*17 = 2")
    print(f"  Real points from the 17-term decomposition    {points}")


def repeated_root_example():
    # A double real point at 1 and two simple points at i and -i.
    # The trace of z^k is 2 + i^k + (-i)^k, including k = 0.
    moments = [2 + (2, 0, -2, 0)[k % 4] for k in range(10)]
    print("(z - 1)^2 (z^2 + 1)  |  64 entries checked per field")
    for label, field, length in (("C", QQ.algebraic_field(I), 3), ("R", QQ, 4)):
        _, z = ring("z", field)
        degrees, terms = verify((z - 1) ** 2 * (z**2 + 1), moments)
        check(len(terms) == length == 2 * sum(degrees) - len(degrees), "length")
        print(f"  {label:4}   {length:2} terms    distinct factor degrees {degrees}")
    indices = inertia(moments, 4)
    check(indices == (2, 1, 1), "repeated-root inertia")
    check(indices[0] - indices[1] == 3 * 3 - 2 * 4 == 1, "signature")
    print(f"  Inertia {indices}    signature 1    3*3 - 2*4 = 1")


def equal_ranks_example():
    # z^4 = z - 1 gives the recurrence after the first four Newton sums.
    moments = [4, 0, 0, 3]
    for k in range(4, 10):
        moments.append(moments[k - 3] - moments[k - 4])
    print("z^4 - z + 1  |  64 entries checked per field")
    for p, predicted in ((5, [1, 3]), (37, [2, 2])):
        _, z = ring("z", GF(p))
        degrees, terms = verify(z**4 - z + 1, moments)
        check(degrees == predicted and len(terms) == 6, "equal ranks")
        print(f"  F_{p:<2}    6 terms    factor degrees {degrees}")


if __name__ == "__main__":
    cyclic_example()
    repeated_root_example()
    equal_ranks_example()
