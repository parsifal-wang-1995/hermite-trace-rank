"""Exact checks of the five- and six-variance D4, D5 and D6 constructions.

Everything here is over Q or Q(u). We certify parameter intervals by exact
root counts. The argument for the normal forms and the lower bounds is in
the statistics chapter.
"""
from math import prod
from sympy import (Matrix, Poly, Rational as Q, S, cancel, factor, fraction, symbols)

u, x, y = symbols("u x y")


def positive_on(f, left, right):
    """No roots or poles on the closed rational interval, sign positive."""
    top, bottom = fraction(cancel(f))
    for p in (Poly(top, u), Poly(bottom, u)):
        assert p.count_roots(left, right) == 0 and p.eval(left) and p.eval(right)
    assert cancel(f).subs(u, left) > 0


def simple_zero(f, left, right):
    top, bottom = map(lambda p: Poly(p, u), fraction(cancel(f)))
    assert bottom.count_roots(left, right) == 0
    assert top.count_roots(left, right) == 1
    assert top.gcd(top.diff()).count_roots(left, right) == 0
    assert top.eval(left)*top.eval(right) < 0


def family(axis):
    """Off-axis pair has common slope c and opposite second coordinates."""
    axis = list(map(S, axis))
    n = len(axis)+2
    c0 = -sum(axis)/2
    base = axis+[c0, c0]
    assert not sum(base)
    moved = [a/(1+u*a) for a in base]
    nodes = [factor(a-sum(moved)/n) for a in moved]
    axis, c = nodes[:-2], nodes[-1]
    assert not cancel(sum(nodes))

    def moment(j):
        return cancel(sum(z**j for z in nodes)/n)

    # Evaluation at zero on line polynomials through degree two. For four
    # line nodes add the third moment forcing a double cubic root.
    lam = []
    for a in axis:
        others = [b for b in axis if b != a]
        assert len(others) == len(axis)-1
        val = prod(-b for b in others)
        if n == 6:
            val -= moment(3)/3
        lam.append(factor(val/prod(a-b for b in others)))
    lam += [S.Zero, S.Zero]
    weights = [factor((Q(1, n)+l)/2) for l in lam]
    forms = [a*x for a in axis]+[c*x+y, c*x-y]
    for j in range(3):
        actual = sum(l*z**j for l, z in zip(lam, forms))
        assert cancel(actual-int(j == 0)) == 0

    def correction(j):
        return cancel(sum(l*z**j for z, l in zip(nodes, lam)))

    cubic = factor(-moment(3)/6-correction(3)/2)
    mixed = factor(-c/n)
    quartic = factor(moment(4)/4+correction(4)/2-moment(2)**2/8)
    quintic = factor(-3*moment(5)/10-correction(5)/2+moment(2)*moment(3)/6)
    # Independent expansion of log(S) + average log(1+v.x) along the axis.
    m = {j: cancel(sum(w*z**j for z, w in zip(nodes, weights)))
         for j in range(1, 6)}
    assert not m[1] and not cancel(m[2]-moment(2)/2)
    assert not cancel(-m[3]+moment(3)/3-cubic)
    assert not cancel(m[4]-m[2]**2/2-moment(4)/4-quartic)
    if n == 6:
        assert not cancel(-m[5]+m[2]*m[3]+moment(5)/5-quintic)
    check_xy = sum((Q(1, 3*n)-w)*z**3 for z, w in zip(forms, weights))
    assert not cancel(check_xy-cubic*x**3-mixed*x*y**2)

    def interval(left, right):
        for f in [1+u*z for z in base]+weights+[mixed]:
            positive_on(f, left, right)
        # Nonconstant line moments of orders 1..n-3 vary independently.
        for a, b in zip(axis, axis[1:]):
            positive_on(b-a, left, right)

    return nodes, lam, cubic, mixed, quartic, quintic, interval


def five():
    nodes, lam, a, b, d, _, check = family([-1, 0, 2])
    check(S.Zero, Q(1, 3))
    assert a.subs(u, 0) < 0 and a.subs(u, Q(1, 3)) > 0
    assert [z.subs(u, Q(1, 3)) for z in nodes] == [
        -Q(6, 5), Q(3, 10), Q(3, 2), -Q(3, 10), -Q(3, 10)]
    assert [z.subs(u, Q(1, 3)) for z in lam] == [Q(1, 9), 1, -Q(1, 9), 0, 0]
    simple_zero(a, Q(1, 8), Q(1, 6))
    positive_on(d, Q(1, 8), Q(1, 6))
    print("Five variances: both real D4 types, simple transition to positive D5.")


def six():
    nodes, lam, a, b, d, e, check = family([-2, -1, 1, 3])
    assert not a
    assert [z.subs(u, 0) for z in lam] == [
        -Q(47, 360), Q(119, 192), Q(169, 288), -Q(73, 960), 0, 0]
    assert d.subs(u, 0) == -Q(259, 1152)
    assert d.subs(u, -Q(1, 36)) > 0
    # A zero of c is outside both intervals below.
    for lo, hi, sign in [(-Q(1, 36), S.Zero, -1), (Q(7, 36), Q(21, 100), 1)]:
        check(lo, hi)
        simple_zero(d, lo, hi)
        positive_on(sign*e, lo, hi)
    axis = nodes[:4]
    central = [v.subs(u, 0) for v in axis]
    # Hold the first three moments fixed and move the third-degree moment.
    variation = Matrix([[w**j for w in central] for j in range(4)]).inv()[:, 3]
    for a in (-Q(1, 100), Q(1, 100)):
        assert min(l.subs(u, 0)+a*v+Q(1, 6) for l, v in zip(lam, variation)) > 0
    print("Six variances: both D4 types at identity, both D5 signs, both D6 signs.")


def five_sheets():
    # The two normal forms differing by sign give the same five-sheet action.
    root = 4*S(2)**Q(1, 2)
    nodes = [(1, 0), (2, 0), (4, 0), (0, root), (0, -root)]
    polynomial = x*y**2+(4*(x-1)*(x-2)*(x-4)).integrate(x)
    grad = Matrix([polynomial.diff(z) for z in [x, y]])
    hess = grad.jacobian([x, y])
    values, determinants = [], []
    for a, b in nodes:
        sub = {x: a, y: b}
        assert grad.subs(sub) == Matrix.zeros(2, 1)
        values.append(polynomial.subs(sub))
        determinants.append(hess.subs(sub).det())
    assert determinants == [24, -32, 192, -128, -128]
    assert values == [-Q(37, 3), -Q(32, 3), -Q(64, 3), 0, 0]
    assert Matrix([[1, a, b, a**2, a**3] for a, b in nodes]).det() != 0
    print("Five sheets: the two signs preserve every determinant and exchange both extrema.")


if __name__ == "__main__":
    five_sheets()
    five()
    six()
