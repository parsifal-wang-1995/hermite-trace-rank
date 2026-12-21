"""Exact sign certificate for the five-variance quartic inequality.

SymPy 1.14, no floating point arithmetic. The two-dimensional calculation
uses projection and lifting for an OPEN counterexample set. A separate
argument in the paper treats singular parameterizations and line pairs.
"""
from itertools import combinations
from time import monotonic

from sympy import (Poly, QQ, Rational as Q, cancel, discriminant, expand,
                   factor_list, intervals, resultant, sqrt, symbols)

x, s, t, r, l = symbols("x s t r l")


def identities():
    """Power sums for the five coordinates x and 1/x with both means one."""
    p = x**5-5*x**4+(10-5*s/2)*x**3-r*(10-5*t/2)*x**2+5*r*x-r
    shifted = Poly(p.subs(x, x+1), x)
    second = -Q(2, 5)*shifted.nth(3)
    third = -Q(3, 5)*shifted.nth(2)
    fourth = 5*s**2/2-Q(4, 5)*shifted.nth(1)
    # The signed interpolation functional has the first three moments
    # 1,0,0 on x-1. For a function f it evaluates the remainder of x^2 f at 1.
    lam = [Poly(x**2*(x-1)**i, x).rem(Poly(p, x)).eval(1) for i in range(5)]
    assert not cancel(second-s)
    assert lam[:3] == [1, 0, 0] and not cancel(lam[4]-2*lam[3])
    assert not cancel(lam[3]+p.subs(x, 1))

    def swap(f):
        return f.subs({s: t, t: s, r: 1/r}, simultaneous=True)

    assert not cancel(x**5*p.subs(x, 1/x)+r*swap(p))
    a, d = third+3*lam[3], swap(third+3*lam[3])
    first = expand(a-2*l*s-l**2*t)
    last = cancel(r*(d*l**2-s-2*l*t))
    den = 3*l**4+8*l**3*r-22*l**2*r+8*l*r+3*r**2
    ns = -8*l*(r-1)*(l**3-3*l*r+2*r)
    nt = 8*(r-1)*(2*l**3-3*l**2+r)
    assert not expand(first.diff(s)*last.diff(t)-last.diff(s)*first.diff(t)+3*den)
    for eq in (first, last):
        assert not cancel(eq.subs({s: ns/den, t: nt/den}))

    # XY=-X-Y with X=x-1, Y=1/x-1. Here m4 is the uniform fourth
    # moment and b4 is its signed interpolation analogue.
    m4 = (fourth+4*l*(s-third)+6*l**2*(s+t)+4*l**3*(t-swap(third))
          +l**4*swap(fourth))
    b4 = 2*(1-2*l)*lam[3]+2*l**3*(l-2)*swap(lam[3])
    # Target 8*(2*m4+4*b4-(s+t*l^2)^2) >= (s+t*l^2)^2.
    diff = expand(16*m4+32*b4-9*(s+t*l**2)**2)
    assert not cancel(diff.subs({l: -1, r: -1, s: Q(24, 11), t: Q(24, 11)}))
    return p, den, ns, nt, diff


def sign_factors(expr):
    return {Poly(f, r, l, domain=QQ).monic() for f, _ in factor_list(expr, r, l)[1]}


def project(factors):
    """Univariate polynomials outside whose zero sets root ordering persists."""
    output = set()

    def include(f):
        poly = Poly(f, l, domain=QQ)
        assert poly
        output.update(h.monic() for h, _ in poly.factor_list()[1])

    for f in factors:
        include(Poly(f.as_expr(), r).LC())
        if f.degree(r):
            include(discriminant(f.as_expr(), r))
    for f, g in combinations(factors, 2):
        if f.degree(r) and g.degree(r):
            include(resultant(f.as_expr(), g.as_expr(), r))
    include(l*(l-1)*(l+1))
    return output


def samples(polys):
    """One rational in every complementary interval, including unbounded ones."""
    polys = list(polys)
    boxes = [b for b, _ in intervals([p.as_expr() for p in polys], strict=True)]
    assert boxes and all(e < c for (_, e), (c, _) in zip(boxes, boxes[1:]))
    # The factors are squarefree and mutually coprime on each generic fiber.
    # Check coverage by counting all distinct roots again using Sturm sequences.
    assert sum(p.count_roots() for p in polys) == len(boxes)
    roots = [0]*len(boxes)
    for p in polys:
        for i, (a, b) in enumerate(boxes):
            if p.eval(a)*p.eval(b) <= 0:
                roots[i] += 1
    assert all(v == 1 for v in roots)
    return ([boxes[0][0]-1]+[(e+c)/2 for (_, e), (c, _) in zip(boxes, boxes[1:])]
            +[boxes[-1][1]+1])


def evaluate(expr, variables):
    """Compile a rational polynomial as a list of monomials over QQ."""
    terms = Poly(expr, *variables, domain=QQ).terms()

    def value(*point):
        result = Q(0)
        for exponents, coefficient in terms:
            for z, n in zip(point, exponents):
                coefficient *= z**n
            result += coefficient
        assert result.is_Rational
        return result
    return value


def open_cells():
    p, den, ns, nt, diff = identities()
    # Clear denominators before taking discriminants. All excluded poles and
    # zeros are added to the projection set. No choice of numerical tolerance.
    poly = cancel(2*den*p.subs({s: ns/den, t: nt/den}))
    obstruction = cancel(r*den**2*diff.subs({s: ns/den, t: nt/den}))
    assert poly.is_polynomial(x, r, l) and obstruction.is_polynomial(r, l)
    factors = (sign_factors(den*r*(r-1)) | sign_factors(discriminant(poly, x))
               | sign_factors(obstruction))
    univariate = project(factors)
    slopes = samples(univariate)
    print("Factors (degrees in r,l)", sorted((f.degree(r), f.degree(l)) for f in factors))
    print("Projection degrees", sorted(p.degree() for p in univariate))

    denominator, left, right = (evaluate(expr, (l, r)) for expr in (den, ns, nt))
    target = evaluate(expand(r*diff), (l, r, s, t))
    quintic = Poly(p, x)
    total = bad_sign = real = 0
    for slope in slopes:
        vertical = samples(f.eval(l, slope) for f in factors if f.degree(r))
        for root_product in vertical:
            total += 1
            z = slope, root_product
            ss, tt = left(*z)/denominator(*z), right(*z)/denominator(*z)
            test = target(*z, ss, tt)/root_product
            assert test
            spec = Poly(quintic.as_expr().subs({s: ss, t: tt, r: root_product}), x, domain=QQ)
            assert spec.discriminant()
            count = spec.count_roots()
            real += int(count == 5)
            bad_sign += int(bool(test < 0))
            assert test > 0 or count < 5, (z, ss, tt, count)
    print(f"{len(slopes)} intervals, {total} open cells, {real} with five real roots, "
          f"{bad_sign} with negative target. No overlap.")


def exceptional():
    # The rank-deficient chart is obtained by continuity away from l=1.
    den = 3*l**4+8*l**3*r-22*l**2*r+8*l*r+3*r**2
    assert not expand(den.subs(r, 1)-(l-1)**2*(3*l**2+14*l+3))
    assert not expand((l**3-3*l*r+2*r).subs(r, 3*l*l-2*l**3)-6*l**2*(l-1)**2)
    assert not expand(2*l**3-3*l**2+1-(l-1)**2*(2*l+1))
    # Two nodes on a line through the origin, the other three on x=1.
    z = symbols("z")
    h = z/(4+z)
    m, n = (12-2*z)/5, 24*(1-z)/5
    w = -2*n/(Q(3, 5)+3*h)
    discr = 4*(5*n/2)**3-27*w**2
    assert not cancel(discr+1728*z*(z-1)**2*(36*z*z+13*z-24)/(3*z+2)**2)
    m4 = (84-36*z+2*z**2)/5+6*n+12*w/5+5*n**2/2
    b4 = -2*z+4*h*w
    normal = (2*m4+4*b4)/(m+n)**2-1
    assert not cancel(normal-Q(1, 8)-3*(4279*z**3-5682*z**2-348*z+2376)/
                      (8*(3*z+2)*(13*z-18)**2))
    for v0 in samples([Poly(p, z) for p in
                       [z, z-1, z+4, 3*z+2, 13*z-18, 36*z*z+13*z-24,
                        4279*z**3-5682*z**2-348*z+2376]]):
        if v0 < 1 and discr.subs(z, v0) > 0:
            assert normal.subs(z, v0) > Q(1, 8)
    # Three nodes on the line through zero, the other two on x=1.
    fourth = (18*z**2+4*z+3)/25
    second = (4+6*z)/5
    assert not cancel(25*(8*fourth-second**2)-(108*z**2-16*z+8))
    # Equality in the smooth chart. Nodes -1 and two reciprocal pairs.
    lo, hi = 3-sqrt(Q(5, 11)), 3+sqrt(Q(5, 11))
    a, b, c = Q(1, 45), (11+2*sqrt(55))/45, (11-2*sqrt(55))/45
    assert lo > 2 and c > -Q(1, 5)
    assert a+2*b+2*c == 1
    assert not expand(-2*a+(lo-2)*b+(hi-2)*c)
    assert not expand(4*a+(lo**2-2*lo)*b+(hi**2-2*hi)*c)
    print("Singular chart, line pairs and positive equality case checked.")


if __name__ == "__main__":
    start = monotonic()
    exceptional()
    open_cells()
    print(f"Exact checks completed in {monotonic()-start:.1f}s.")
