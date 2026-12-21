"""Exact checks of the centered germ, Hilbert integral and signature bound."""

from fractions import Fraction as F
from math import ceil, gcd

from sympy import Matrix, Poly, cosh, diff, prod, simplify, symbols

from placed import certify, minor_table, pivot_orders

t = symbols("t")


def three_branches(roots):
    """Compute Jacobian orders, center the Vandermonde matrix and clear poles."""
    v = Matrix([[x**i for x in roots] for i in range(3)])
    table = minor_table(v, t)
    b = []
    for i, x in enumerate(roots):
        jac = prod(x - y for y in roots if x != y)
        order = min(e for (e,) in Poly(jac, t).monoms())
        assert table[7] - table[7 ^ (1 << i)] == order
        b.append(order)
    assert sum(b) == 2 * table[7]
    assert max(b) == 4 and all(i % 2 == 0 for i in b)
    v = v * Matrix.diag(*(t**(2-i//2) for i in b))
    cleared = minor_table(v, t)
    centered = {mask: order-2*mask.bit_count() for mask, order in cleared.items()}
    assert all(centered[s] == centered[7 ^ s] for s in centered)
    pivots = {tuple(p[i]-2 for i in range(3)) for p in pivot_orders(cleared, 7)}
    assert all(tuple(-x for x in h) in pivots for h in pivots)
    best = {h for h in pivots if sum(x*x for x in h) == 8}
    assert all(sorted(h) == [-2, 0, 2] for h in best)
    assert max(sum(x*x for x in h) for h in pivots) == 8
    return cleared, best


def fourth_order():
    one, h1 = three_branches([0, t**2, 2*t**2])
    two, h2 = three_branches([0, t**3, t])
    assert len(h1) == 6 and h2 == {(2, -2, 0), (-2, 2, 0)}
    for q in (F(9, 10), F(99, 100), F(999, 1000)):
        # Clearing adds 2 to each order in both examples.
        m = (1 + q**2 + q**4)/3
        c = (1 + q**4)/2
        a = certify(one, 7, q, {0: m, 1: m, 2: m})
        b = certify(two, 7, q, {0: c, 1: c, 2: q**2})
        assert a and b and (a.value - b.value).sign() > 0
    s, a = symbols("s a", positive=True)
    c = cosh(2*s/a)
    gap = 3*((1+2*c)/3)**a - (1+2*c**a)
    assert all(simplify(diff(gap, s, j).subs(s, 0)) == 0 for j in range(4))
    assert simplify(diff(gap, s, 4).subs(s, 0)/24 - 4*(1-a)/(3*a**3)) == 0
    print("Three sheets: two centered Smith lists agree, fourth derivatives differ.")


def integral(m, d):
    """Critical equation x^m=t^d. Use the basis t^i x^j (0 <= j < m).

    Equal branch precisions retain independent jets of these monomials.
    At a shared order their distinct powers of the root of unity separate
    them on the gcd(m,d) branches.
    """
    r = gcd(m, d)
    e = m//r
    jac = (m-1)*d//r
    conductor = jac-e+1
    assert conductor >= 0
    beta = [F(d*(2*j-m+1), 2*m) for j in range(m)]
    assert beta == [-x for x in reversed(beta)]
    assert sum(beta) == 0
    assert sum(x**2 for x in beta) == F(d*d*(m*m-1), 12*m)
    assert (m-1)*d == (m-1)*(d-1) + m - 1
    # The signed count for a fixed side is +1 in odd degree and 0 in
    # even degree (two opposite signs or no real root).
    assert beta.count(0) == m % 2

    def hilbert(x):
        precision = ceil(F(conductor+e-1, 2)-e*x)
        return sum(max(0, ceil(F(precision-j*(d//r), e))) for j in range(m))

    total = F(0)
    step = F(1, 2*e)
    for i in range(jac+1):
        x = i*step
        assert hilbert(x)-hilbert(x+1) == sum(b < -x for b in beta)
        total += hilbert(x)*step*min(1, x+step/2)
    assert 4*total == sum(x**2 for x in beta)


if __name__ == "__main__":
    fourth_order()
    for degree in range(2, 10):
        for power in range(1, 12):
            integral(degree, power)
    print("88 binomial critical curves: Hilbert integral and centered orders agree.")
