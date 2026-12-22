"""Finite, exact tests for Arithmetic tensor geometry on a line (SymPy 1.14)."""

from itertools import combinations, combinations_with_replacement, permutations, product
from sympy import Matrix, Poly, QQ, Rational, Symbol, oo

t = Symbol("t")


def order(poly):
    """t-adic valuation of a polynomial over Q, including zero."""
    return min((m for (m,) in Poly(poly, t, domain=QQ).monoms()
                if poly != 0), default=oo)


def minors(v):
    """Minimum valuations from determinants, without using Vandermonde."""
    result = {(): 0}
    for size in range(1, v.cols + 1):
        for columns in combinations(range(v.cols), size):
            result[columns] = min(
                (order(v.extract(rows, columns).det())
                 for rows in combinations(range(v.rows), size)), default=oo
            )
    return result


def uniform_squared(v):
    """Page 104 at a=1/2, exp(-2s)=1/2. Require the size symmetry first."""
    table = minors(v)
    groups = [{val for subset, val in table.items() if len(subset) == j}
              for j in range(v.cols + 1)]
    assert all(len(group) == 1 and oo not in group for group in groups)
    d = [group.pop() for group in groups]
    return v.cols * sum(Rational(1, 2)**(b-a) for a, b in zip(d, d[1:]))


def basis(x):
    return Matrix([[(t * u)**k for u in x] for k in range(len(x))])


def contained(source, target):
    """Test row-lattice containment by a rational change of generators."""
    q = source * target.inv()
    for f in q:
        num, den = f.cancel().as_numer_denom()
        if order(num) < order(den):
            return False
    return True


def main():
    x, y = (0, 1, 2), (0, 1, 3)
    a, b = basis(x), basis(y)
    for c in (a, b):
        assert all(contained(c.row(i).multiply_elementwise(c.row(j)), c)
                   for i, j in product(range(3), repeat=2))
        assert {s: len(s)*(len(s)-1)//2 for s in minors(c)} == minors(c)
        assert uniform_squared(c) == Rational(21, 4)
    for perm in permutations(range(3)):
        reordered = b.extract(range(3), perm)
        assert not contained(a, reordered) and not contained(reordered, a)
    print("The two orders are incomparable under all six permutations.")
    for size in range(1, 5):
        for labels in combinations_with_replacement(range(3), size):
            assert minors(a.extract(range(3), labels)) == minors(b.extract(range(3), labels))
    print("All nonempty multisets of at most four sheets give identical minor tables.")
    row = a.row(1)
    assert contained(row, a) and not contained(row, b)
    assert contained(t*row, b)
    values = [uniform_squared(c.col_join(row)) for c in (a, b)]
    assert values == [Rational(21, 4), 6]
    print("After appending t(0,1,2), squared midpoint readings are", *values)
    # Verify the affine criterion independently for all triples from a small grid.
    for u in combinations(range(6), 3):
        for v in combinations(range(6), 3):
            affine = (v[2]-v[0])*(u[1]-u[0]) == (v[1]-v[0])*(u[2]-u[0])
            assert contained(basis(v), basis(u)) == affine
    print("400 ordered comparisons of triples agree with the affine criterion.")


if __name__ == "__main__":
    main()
