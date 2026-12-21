"""Two real critical germs in one fixed product of variance hyperplanes.

Check the fold, the two different affine relations and every projected
colength using independent, polynomial representatives of the local orders.
"""
from itertools import combinations, combinations_with_replacement

from sympy import Matrix, Rational as Q, cancel, sqrt, symbols

from placed import minor_table
from variance_modes import center, score


def fold():
    x, tau = symbols("x tau")
    large, small = 1+x, 1+1/x
    total = large + 2*small
    sample = 7+2*x+6/x
    lam = x/(1+x)**2
    for val in (large, small):
        assert cancel(val-lam*val**2-1) == 0
    assert cancel(total+lam*total**2-sample) == 0
    assert cancel(sample.subs(x, 3/x)-sample) == 0
    assert cancel(sample.subs(x, sqrt(3)+tau)-7-4*sqrt(3)-2*tau**2/(sqrt(3)+tau)) == 0

    def h(y, s):
        return cancel((2*s-y)/y**3)

    u, v, w = h(large, 1), h(small, 1), h(total, sample)
    # Determinant lemma for diag(u,v,v) + w 11^T.
    det = u*v*v+w*(v*v+2*u*v)
    formula = 2*x**4*(x-1)**2*(x**2-3)/((x+1)**8*(x+2)**2)
    assert cancel(det-formula) == 0
    assert score(3, 1, Q(14), center(3, 1, Q(14))) == 0
    print("Fold equation, two analytic lifts, Hessian determinant and regular minimum verified.")


def compare():
    t = symbols("t")
    directions = Matrix([[1, 1, 1], [-1, 1, 1], [1, -1, 1], [1, 1, -1]])
    # The first-order normalizing factor is 1 / sum(sigma).
    a = Matrix(
        [[c/sum(row) for c in row] for row in directions.tolist()])
    b = Matrix([[1, 1], [1, -1], [-1, 1], [-1, -1]])
    for pts, circuit in ((a, [-3, 1, 1, 1]), (b, [1, -1, -1, 1])):
        linear = Matrix.ones(4, 1).row_join(pts)
        assert linear.rank() == 3 and linear.T*Matrix(circuit) == Matrix.zeros(linear.cols, 1)
        quadratics = Matrix([[pts[i, j]*pts[i, k]
                              for j, k in combinations_with_replacement(range(pts.cols), 2)]
                             for i in range(4)])
        assert linear.row_join(quadratics).rank() == 4
        assert abs(sum(1 if x > 0 else -1 for x in circuit)) == (2 if pts == a else 0)
        for subset in combinations(range(4), 3):
            assert linear[list(subset), :].rank() == 3
    # For both configurations the degree-two monomials complete interpolation.
    # Representatives modulo t^2 suffice because the order contains t^2 O^4.
    tables = []
    for pts in (a, b):
        rows = [[1]*4, *[[t*c for c in row] for row in pts.T.tolist()]]
        rows.extend((t**2*Matrix.eye(4)).tolist())
        delta = minor_table(rows, t)
        assert all(val == (0, 0, 1, 2, 4)[mask.bit_count()] for mask, val in delta.items())
        assert all(delta[15]-delta[15 ^ (1 << i)] == 2 for i in range(4))
        tables.append(delta)
    assert tables[0] == tables[1]
    print("Two distinct affine relations, identical colengths on all 16 subsets.")


if __name__ == "__main__":
    fold()
    compare()
