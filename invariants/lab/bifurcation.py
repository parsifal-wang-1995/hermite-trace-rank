"""Exact checks for the two projections in the caustic and Maxwell formulas.

No critical points are found numerically. All eliminations are over Q. The
family is f = x^p / p + x y^m / m. For the polar check the letter t is
reused as the plane coordinate 2*x+3*y, not the original loading parameter.
"""
from math import comb

import sympy as sp


y, z, t = sp.symbols("y z t")
A, B = 2, 3
CASES = ((3, 2), (4, 2), (8, 2), (3, 3), (3, 4), (4, 3), (5, 3),
         (6, 3), (4, 4), (5, 4), (6, 4), (3, 5), (4, 5), (5, 5), (6, 5))


def order(value):
    """t-adic order of a nonzero rational function."""
    def lowest(poly):
        assert poly != 0
        return min(e for (e,), _ in sp.Poly(poly, t).terms())

    num, den = sp.fraction(sp.cancel(value))
    return lowest(num) - lowest(den)


def formulas(p, m):
    mu = p*(m-1)+1
    if p <= m+1:
        c = 2*(m-1)*(p-1)
        extra = (m-1)*comb(p-2, 2)
    else:
        c = 2*p*m-3*p-m+3
        extra = (m-2)*(p*m-3*p+4)//2
    return mu, c, comb(mu-1, 2) + extra


def inverse_line(p, m):
    """Compute the Hessian norm and both discriminants from f - t*(A*x+B*y)."""
    mu, c, maxwell = formulas(p, m)
    x = t*B/y**(m-1)
    equation = y**mu-m*A*t*y**((p-1)*(m-1))+m*(B*t)**(p-1)
    jacobian = (p-1)*(m-1)*x**(p-1)*y**(m-2)-y**(2*m-2)
    coordinate = A*x+B*y
    height = x**p/p + x*y**m/m - t*coordinate

    def norm(f):
        num, den = sp.fraction(sp.cancel(f))
        return sp.cancel(sp.resultant(equation, num, y)/sp.resultant(equation, den, y))

    def discriminant(f):
        char = norm(z-f)
        assert sp.degree(char, z) == mu
        return order(sp.discriminant(char, z))

    det = order(norm(jacobian))
    positions = discriminant(coordinate)
    values = discriminant(height)
    assert det == c
    assert values == 2*comb(mu, 2) + positions == 3*c + 2*maxwell
    assert comb(mu, 2) - c <= maxwell
    assert 2*maxwell <= 3*(comb(mu, 2) - c)
    assert (2*mu - c)**2 >= 4*mu and c < 2*mu
    assert ((2*mu - c)**2 == 4*mu) == (p == m + 1)
    return mu, c, maxwell


def polar_line(p, m):
    """Compute the three discriminants with parameter t = A*x+B*y."""
    mu, c, maxwell = formulas(p, m)
    d = min(p-1, m)
    x = (t-B*y)/A
    f = x**p/p+x*y**m/m
    equation = sp.diff(f, y)
    assert order(equation.subs({t: 0, y: t}, simultaneous=True)) == d
    # Here |p-1-m| <= 1. Any one extra root at t=0 is simple, nonzero
    # and separated from the local values of both f and df/dt.
    assert sp.degree(equation, y) in (d, d+1)
    assert not sp.Poly(equation, y).LC().has(t)

    def discriminant(g):
        poly = sp.resultant(equation, z-g, y)
        assert sp.degree(poly, z) == sp.degree(equation, y)
        if sp.degree(poly, z) > d:
            assert sp.Poly(poly.subs(t, 0), z).nth(d) != 0
        return order(sp.discriminant(poly, z))

    twice_d = order(sp.discriminant(equation, y))
    twice_h = discriminant(f)
    twice_s = discriminant(sp.diff(f, t))
    assert c - mu == twice_d - d
    assert twice_h - twice_s == d*(d-1)
    assert twice_h - 3*twice_d - (d-1)*(d-2) == 2*(maxwell - comb(mu-1, 2))
    if d >= 3:
        assert twice_h - 3*twice_d >= d*(d-1)
    else:
        assert twice_h - 3*twice_d == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    count = 0
    for p, m in CASES:
        mu, c, maxwell = inverse_line(p, m)
        if abs(p-1-m) <= 1:
            polar_line(p, m)
            count += 1
        print(f"p={p}, m={m}, mu={mu}, C={c}, M={maxwell}, surplus={maxwell-comb(mu-1, 2)}")
    print(f"Verified {len(CASES)} gradient lines and {count} independent polar projections.")
