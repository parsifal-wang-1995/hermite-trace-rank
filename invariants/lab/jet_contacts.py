"""Exact tests for stationary contacts, jet lengths and the first sharp constants."""
from fractions import Fraction
from itertools import product
from math import comb

import sympy as sp


def constant(m, real):
    d = 2*m+1
    if real:
        return Fraction(2*d+3, 9)
    return Fraction(d, 3)*min(Fraction(m, (3*m+1)//2-1), Fraction(m+1, (3*m+2)//2))


def test_lengths():
    for k, m in product(range(1, 13), range(1, 21)):
        def jets(l):
            return sum(comb(k+j-1, j)*(1+Fraction(2*j, k)) for j in range(l+1))
        assert sum((-1)**i*comb(k, i)*jets(m-i)
                   for i in range(min(k, m)+1)) == 2*m+1
    for a in range(2, 15):
        for b in range(2, a+1):
            for m in range(1, 9):
                d = a*b*(a+b-2)//2
                orders = [i+j+m*max(a if i else 0, b if j else 0)
                          for i in range(a) for j in range(b)]
                assert (2*m+1)*d-sum(orders) == m*b*(a-1)*(b-1)
    print("Checked the alternating lengths in 12 dimensions and 728 plane grids.")


def coefficients(m, real):
    """Solve the constraints exactly on X=0,1,3 or X^3=1, with Y=X^2."""
    d = 2*m+1
    h, cost = (3, 3*d+1) if real else (4, 4*d)
    mon = [(i, j) for i in range(d+2) for j in range(d+2)
           if h*i+(h+1)*j <= cost and i+j > 0]
    X, Y = sp.symbols("X Y")
    relation = sp.Poly(X*(X-1)*(X-3) if real else X**3-1, X)

    def vector(poly):
        val = sp.Poly(poly.subs(Y, X**2), X).rem(relation)
        return [val.nth(i) for i in range(3)]

    cols = []
    for i, j in mon:
        v = []
        for a in range(m+1):
            for b in range(m+1-a):
                if a+b:
                    v.extend(vector(sp.diff(X**i*Y**j, X, a, Y, b)))
        cols.append(v)
    kernel = sp.Matrix(cols).T.nullspace()
    assert len(kernel) == 1
    entries = list(kernel[0])
    assert entries[mon.index((d, 0))]
    f = sum(c*X**i*Y**j for (i, j), c in zip(mon, entries))
    f = sp.expand(f/entries[mon.index((d, 0))])
    a, b, c = vector(f)
    for i in range(m+1):
        for j in range(m+1-i):
            if i+j:
                assert vector(sp.diff(f, X, i, Y, j)) == [0, 0, 0]
    if real:
        heights = (a, a+b+c, a+3*b+9*c)
        assert len(set(heights)) == 3
    else:
        assert a == 0 and ((b != 0) != (c != 0))
        heights = a+b*X+c*X**2
    assert Fraction(3*cost-d*(2*h+1), 3*h) == constant(m, real)
    print("real" if real else "complex", m, "heights", heights, "polynomial", f)


def test_bounds():
    # The bounds are piecewise linear. Check all intersections and endpoints.
    for m in range(1, 201):
        d = 2*m+1
        for real in (False, True):
            lines = [(0, 0), (m, -((3*m+1)//2-1)), (m+1, -((3*m+2)//2))]
            if real:
                lines.append((1, -1))
            xs = {Fraction(0), Fraction(1)}
            xs.update(Fraction(a-b, q-p) for a, p in lines for b, q in lines if p != q)

            def objective(x):
                a, b, c, *extras = (f+g*x for f, g in lines)
                return Fraction(d, 3)*x+max(a, min(b, c), *extras)
            assert min(objective(x) for x in xs if 0 <= x <= 1) == constant(m, real)
    print("Both piecewise-linear optimization formulas checked through jet order 200.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    test_lengths()
    test_bounds()
    for order in (1, 2, 3):
        coefficients(order, True)
    for order in (2, 3):
        coefficients(order, False)
