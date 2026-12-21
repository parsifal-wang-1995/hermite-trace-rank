"""Fixed covariance pencils. Real root counts, gap contacts and invisible sheets.

The seven-slope example uses the exact monic Chebyshev polynomials in the
reciprocal variable. No algebraic approximations to their roots are needed.
"""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb

import sympy as sp

from pencil_inverse import forward, recover


x, t = sp.symbols("x t")


def max_real(m, mu):
    if m < 2 or not 1 <= mu <= 2*m-3:
        raise ValueError("Expected m >= 2 and 1 <= mu <= 2*m-3.")
    r = min(m-1, mu)
    return r+(mu-r) % 2


def contacts(m, mu, gaps, mean=None):
    """Recover the real contacts and the common order involving nonreal points.

    'mean' is the order of the signed mean displacement from the collision.
    Use None for an identically zero mean or where no mean is required.
    """
    k = max_real(m, mu)
    if k == 1 or len(gaps) != k-1 or min(gaps) <= 0:
        raise ValueError("Need one positive order per real gap, with at least two roots.")
    radius = Fraction(min(gaps), mu+1)
    if k == min(m-1, mu) and mean is not None:
        if mean <= 0:
            raise ValueError("The mean must tend to zero.")
        radius = min(radius, Fraction(mean))
    real = recover(tuple(h-(mu-k)*radius for h in gaps))
    return real, radius


def residual(mu, positions):
    """Monic quotient of X^mu by the real factor. The remainder is discarded."""
    return sp.div(x**mu, sp.prod(x-p for p in positions), x)[0]


def test_contacts():
    count = 0
    for m in range(3, 10):
        for mu in range(2, 2*m-2):
            k = max_real(m, mu)
            for edges in product((1, 2, 4), repeat=k-1):
                for mean in ((1, 3, None) if k == min(mu, m-1) else (None,)):
                    baseline = min(min(edges), mean) if mean else min(edges)
                    heights = tuple(h+(mu-k)*baseline for h in forward(edges))
                    got, radius = contacts(m, mu, heights, mean)
                    assert got == edges and radius == baseline
                    count += 1
    print(count, "fixed-pencil contact inversions verified.")


def test_residuals():
    count = 0
    for k in range(2, 7):
        for points in combinations_with_replacement((-2, -1, 0, 1, 2), k):
            if not any(points):
                continue
            for extra in (2, 4, 6):
                poly = sp.Poly(residual(k+extra, points), x)
                assert poly.is_sqf and not poly.count_roots()
                count += 1
    print(count, "residual polynomials checked on open and repeated-root configurations.")


def reciprocal_chebyshev(m):
    return sp.expand(sp.chebyshevt(m, 1/x)*x**m/2**(m-1))


def positive_weights(m, d, c):
    """A rational positive definiteness check for the actual group masses."""
    moments = sp.series(c/d, x, 0, 2*m-1).removeO().expand()
    mat = sp.Matrix(m, m, lambda i, j: moments.coeff(x, i+j))
    assert mat[0, 0] == 1
    # Congruent by the slope Vandermonde to the diagonal of the masses.
    for i in range(1, m+1):
        assert mat[:i, :i].det(method="domain-ge") > 0


def lower_edge(poly, weight):
    """Terms minimizing the order after x = t^weight X, returning the X-polynomial."""
    coeffs = sp.Poly(sp.fraction(sp.cancel(poly))[0], x, t).terms()
    initial = min(i*weight+j for (i, j), _ in coeffs)
    p = sum(v*x**i for (i, j), v in coeffs if i*weight+j == initial)
    return sp.Poly(p, x, domain=sp.QQ).monic().as_expr()


def seven_slopes():
    m, mu = 7, 11
    d = reciprocal_chebyshev(m)
    c0 = reciprocal_chebyshev(m-1)

    def score(c):
        return sp.expand(m*d*sp.diff(c, x)-(m-1)*sp.diff(d, x)*c)

    scale = score(c0).coeff(x, mu)
    assert score(c0) == scale*x**mu and scale > 0
    a = t**6
    phi1, phi3 = score(x**2/(2*m)), score(x**4/(4*m))
    gamma = sp.cancel(-(a**mu + t**16*phi3.subs(x, a))/phi1.subs(x, a))
    first = c0 + scale*(t**16*x**4/(4*m)+gamma*x**2/(2*m))
    second = first + scale*t**6*(x*(x**2-a**2))**2/(6*m)
    p, q = score(first), score(second)
    for position in (-a, 0, a):
        assert sp.cancel(p.subs(x, position)) == sp.cancel(q.subs(x, position)) == 0
        assert sp.cancel((first-second).subs(x, position)) == 0
    assert lower_edge(p, 2) == x**11+x**3
    assert lower_edge(q, 1) == x**11+x**5
    assert lower_edge(q, 5) == x**5+x**3
    assert lower_edge(p, 6) == lower_edge(q, 6) == x**3-x
    for c in (c0, first.subs(t, sp.Rational(1, 4)), second.subs(t, sp.Rational(1, 4))):
        positive_weights(m, d, c)
        h = sp.Poly(score(c), x)
        if c != c0:
            assert h.degree() == 11 and h.is_sqf and h.count_roots() == 3
    first_delta = 2*(comb(11, 2)-3)+6*3
    second_delta = comb(11, 2)-comb(5, 2)+5*(comb(5, 2)-3)+6*3
    assert (first_delta, second_delta) == (122, 98)
    assert 6*2+8*2 == 6*2+2*5+6 == 28
    print("Seven slopes, three matched real points, colengths 122 and 98.")
    print("Both rational-function samples have positive masses at t=1/4.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    seven_slopes()
    test_residuals()
    test_contacts()
