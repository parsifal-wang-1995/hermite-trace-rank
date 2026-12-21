"""Independent algebraic checks for the four-value inverse and descent rules."""
from collections import Counter
from functools import cmp_to_key
from itertools import combinations, product
from math import inf

from sympy import Matrix, Poly, QQ, Rational as Q, factor, field, oo, symbols

from four_heights import classify, inverse_polynomial

K, t = field("t", QQ)


def v(x):
    if not x:
        return inf
    return min(i for i, in x.numer)-min(i for i, in x.denom)


def sign(x):
    if not x:
        return 0
    leading = x.numer[min(x.numer)]*x.denom[min(x.denom)]
    return 1 if leading > 0 else -1


def check_circuit():
    """Check the cubic and relation identities symbolically over Q(a,b)."""
    a, b, x, y = symbols("a b x y")
    rho = Matrix([a+b-1, -a, -b, 1])
    nodes = [(0, 0), (1, 0), (0, 1), (a, b)]
    assert Matrix([[1, u, w] for u, w in nodes]).T*rho == Matrix.zeros(3, 1)
    c = -b*(2*a+b-1)/(a*(a-1))
    d = -a*(a+2*b-1)/(b*(b-1))
    f = c*(x**3/3-x**2/2)+d*(y**3/3-y**2/2)+x*y*(x+y-1)
    ratio = a*b*(a+b-1)**2/(6*(a-1)*(b-1))
    grad = Matrix([f.diff(z) for z in [x, y]])
    det = grad.jacobian([x, y]).det()
    for r, (u, w) in zip(rho, nodes):
        sub = {x: u, y: w}
        assert all(not factor(z.subs(sub)) for z in grad)
        assert not factor(f.subs(sub)-ratio*(1/r**2-1/rho[0]**2))
        assert not factor(det.subs(sub)*r-rho[0]*(c*d-1))
    print("Affine cubic, gradient, Hessian and reciprocal-square identities verified.")


def check_polynomials():
    # Translate and scale the gap triples to keep integer polynomial arithmetic.
    count = 0
    for a, b, c in product(range(1, 6), repeat=3):
        h = [0, 4*a, 4*(a+b), 4*(a+b+c)]
        mean = sum(h)//4
        f = inverse_polynomial(h)
        assert f.degree() == (9 if a != c else 8)
        assert f.gcd(f.diff()).degree() == 0
        assert f.count_roots(-oo, -mean) == 1+(a < c)
        assert f.count_roots(h[3]-mean, oo) == 1+(a > c)
        assert f.count_roots(-mean, h[3]-mean) == 0
        count += 1
    print(f"{count} degree-nine projective fibers certified by gcds and Sturm counts.")


def check_negative_side(limit=10):
    """Recompute the class on the opposite side from the Hessian signs."""
    checked = 0
    for gaps in product(range(1, limit+1), repeat=3):
        cases = classify(gaps)
        assert len(cases) == 3
        r = min(gaps)
        distinct = len({tuple(x.table().values()) for x in cases})
        assert distinct == 1+int(gaps[0] > r)+int(gaps[2] > r)
        for case in cases:
            power = case.sheet_ramification
            assert 12 % power == 0 and power == case.potential_ramification

            def height_order(i, j):
                lo, hi = sorted((i, j))
                return min(gaps[lo-1:hi-1])

            def compare(i, j):
                if i == j:
                    return 0
                return (i-j)*(-1)**(power*height_order(i, j))

            order = sorted([1, 2, 3, 4], key=cmp_to_key(compare))
            assert all(compare(i, j) < 0 for i, j in combinations(order, 2))
            reverse = [power*height_order(i, j) for i, j in zip(order, order[1:])]
            ex = []
            for i, (idx, jac) in enumerate(zip(case.indices(), case.jacobian_orders()), 1):
                assert (power*jac).denominator == 1
                if not (idx+int(power*jac)) % 2:
                    ex.append(order.index(i)+1)
            other, = [z for z in classify(reverse) if z.extrema == tuple(sorted(ex))]
            assert other.sheet_ramification == 1
            for labels, delta in other.table().items():
                assert delta == power*case.colength(order[i-1] for i in labels)
            checked += 1
    assert classify((None, 2, None)) == []
    assert classify((None, None, None)) == []
    assert len(classify((1, None, None))) == 1
    assert len(classify((None, 2, 3))) == 1
    assert len(classify((2, None, 4))) == 3
    assert [(x.potential_ramification, x.sheet_ramification)
            for x in classify((5, None, 3))] == [(1, 2), (1, 1), (1, 2)]
    print(f"{checked} real classes checked under parameter reversal, plus tied cases.")


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j*x*determinant([r[:j]+r[j+1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]) if x)


def direct(which, u, w, flip):
    """Prescribe the three slopes from a fourth critical point at the origin.

    For x^3/3 + y^3/3, the product of the three slopes is 1.
    For x^3/3 - x*y^2, the product equals the sum.
    This generates rational functions directly without using critical heights.
    """
    if not u or not w or (which and u*w == 1):
        return
    z = (u+w)/(u*w-1) if which else 1/(u*w)
    if not z or u == z or u == w or w == z:
        return
    sigma, pairs = u+w+z, u*w+u*z+w*z
    if which:
        a, b, c = -(1+pairs)/2, sigma, K.one
    else:
        a, b, c = -sigma, K.one, -pairs
    points = [(K.zero, K.zero)]
    for slope in (u, w, z):
        x = (b+slope)/(2*slope) if which else -(a+slope)
        if not x:
            return
        points.append((x, x*slope))
    shift = 1-min([0]+[v(q) for q in [a, b, c]+[s for pair in points for s in pair]])
    a, b, c = [t**shift*q for q in [a, b, c]]
    rows = []
    for x, y in points:
        x, y = x*t**shift, y*t**shift
        if which:
            assert not (x*x-y*y+a*x+b*y) and not (-2*x*y+b*x+c*y)
            aa, bb, cc = 2*x+a, -2*y+b, -2*x+c
            quad = x*x+y*y
        else:
            assert not (x*x+a*x+b*y) and not (y*y+b*x+c*y)
            aa, bb, cc = 2*x+a, b, 2*y+c
            quad = x*y
        det = aa*cc-bb**2
        assert det
        idx = 1 if sign(det) < 0 else (0 if sign(aa)*flip > 0 else 2)
        h = flip*(a*x*x+2*b*x*y+c*y*y)/6
        rows.append((h, idx, det, [K.one, x, y, quad]))
    rows.sort(key=cmp_to_key(lambda r, s: sign(r[0]-s[0])))
    heights, indices, jac, basis = zip(*rows)
    gaps = tuple(v(y-x) if x != y else None for x, y in zip(heights, heights[1:]))
    case, = [z for z in classify(gaps) if z.indices() == indices]
    assert case.sheet_ramification == 1, (gaps, indices)
    assert case.jacobian_orders() == tuple(v(j) for j in jac)
    for labels, predicted in case.table().items():
        orders = [v(determinant([[basis[i-1][j] for j in coords] for i in labels]))
                  for coords in combinations(range(4), len(labels))]
        assert min(orders) == predicted, (labels, predicted, orders)
    return indices, len({r for r in gaps if r is not None}), None in gaps


def direct_tests():
    counts = Counter()
    for kind, x, y, depth in product((0, 1), range(-2, 3), range(-2, 3), [1, 3]):
        for shift in (K(x), K(x)+t**depth):
            result = direct(kind, shift, K(y)+2*t**(depth+1), (-1)**(x+y))
            if result:
                counts[result] += 1
    # Leading symmetries with exact equalities or higher contacts.
    for j in (1, 2, 5):
        for kind in (0, 1):
            for x, y in [(K.one+t**j, K.one-t**j), (t**j, -t**j+2*t**(3*j)),
                         (K.one, K(2)+t**j), (K(2), K(-1)-t**j)]:
                result = direct(kind, x, y, 1)
                if result:
                    counts[result] += 1
    assert len({x[0] for x in counts}) == 3
    assert max(x[1] for x in counts) == 3
    print(f"{sum(counts.values())} rational cubic families, all Jacobians and "
          "all 15 projected colengths checked by minors.")


if __name__ == "__main__":
    check_circuit()
    check_polynomials()
    check_negative_side()
    direct_tests()
