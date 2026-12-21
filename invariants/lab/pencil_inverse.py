"""Certificates for the pencil location map, ordered gap inversion and descent.

The contact functions use Fraction throughout. For the independent check
we multiply polynomials on each gap and integrate exactly. Increasing roots
are built by adding consecutive gaps t^c, with t positive infinitesimal.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from sympy import Matrix, Poly, Rational, chebyshevt, expand, prod, symbols


def recover(gaps):
    """Return orders of consecutive root differences from height orders."""
    if not gaps:
        return ()
    n = len(gaps)+1
    low = min(gaps)
    depth = F(low, n+1)
    out = []
    start = 0
    for j in range(n):
        if j < n-1 and gaps[j] > low:
            continue
        if start:
            out.append(depth)
        sub = recover(tuple(x-low for x in gaps[start:j]))
        out.extend(depth+x for x in sub)
        start = j+1
    return tuple(out)


def forward(contacts):
    """Compute the orders from the valuation of each factor."""
    n = len(contacts)+1
    return tuple(c + sum(min(contacts[min(i, j):max(i+1, j)])
                         for j in range(n)) for i, c in enumerate(contacts))


def leading_integrals(contacts):
    """Compute first terms directly after substituting x=r_i+u*t^c.

    For consecutive gaps t^c, each difference is a sum of monomials
    with known signs. Here no contact-tree recursion is used.
    """
    n = len(contacts)+1
    roots = [Counter(contacts[:i]) for i in range(n)]
    orders = []
    for i, c in enumerate(contacts):
        value = c
        poly = [1]
        for r in roots:
            coeff = roots[i].copy()
            coeff.subtract(r)
            degree = min([h for h in coeff if coeff[h]] + [c])
            value += degree
            a, b = coeff[degree], int(degree == c)
            poly = [a*x + b*y for x, y in zip(poly+[0], [0]+poly)]
        integral = sum(F(v, j+1) for j, v in enumerate(poly))
        assert integral*(-1)**(n-i-1) > 0
        orders.append(value)
    return tuple(orders)


def reversal(contacts):
    """Increasing label order after replacing sqrt(t) by -sqrt(t)."""
    if not contacts:
        return (0,)
    low = min(contacts)
    assert (2*low).denominator == 1
    children = []
    start = 0
    for j in range(len(contacts)+1):
        if j < len(contacts) and contacts[j] > low:
            continue
        children.append(tuple(start+i for i in reversal(contacts[start:j])))
        start = j+1
    if (2*low) % 2:
        children.reverse()
    return sum(children, ())


def descends(heights):
    """Test ordinary analytic height gaps given as exact polynomials."""
    order = tuple(min(i for i, x in enumerate(row) if x) for row in heights)
    contacts = recover(order)
    if any(x.denominator > 2 for x in contacts):
        return False
    critical = [(0,)*len(heights[0])]
    for i, row in enumerate(heights):
        critical.append(tuple(x + (-1)**i*y for x, y in zip(critical[-1], row)))
    return all(critical[i] == critical[j] for i, j in enumerate(reversal(contacts)))


def gap_checks():
    total = 0
    for n in (3, 5, 7):
        for raw in product(range(3), repeat=n-1):
            x = tuple(F(i, 2) for i in raw)
            orders = forward(x)
            assert orders == leading_integrals(x)
            assert recover(orders) == x
            assert forward(recover(x)) == x
            # Lexicographically sort coefficients of the reflected root series.
            roots = [tuple((-1)**j*raw[:i].count(j) for j in range(3)) for i in range(n)]
            assert tuple(sorted(range(n), key=roots.__getitem__)) == reversal(x)
            total += 1
    assert descends([(0, 0, 1), (0, 0, 1)])
    assert not descends([(0, 0, 1), (0, 0, 2)])
    assert not descends([(0, 1), (0, 1)])
    assert descends([(0, 0, 0, 0, 1), (0, 0, 0, 0, 2)])
    print(f"{total} contact patterns, integral leading terms, inverse and reflected orders checked.")


def locations():
    X = symbols("X")
    for m in range(2, 25):
        D, C = chebyshevt(m, X), chebyshevt(m-1, X)
        assert expand((m-1)*D.diff(X)*C-m*C.diff(X)*D) == m*(m-1)
    # A one-parameter rational family with critical directions -h,0,h.
    h = symbols("h")
    D = X**3-X
    C = X**2-2/(3-h**2)
    numerator = expand(2*D.diff(X)*C-3*C.diff(X)*D)
    assert (numerator - 4*(1-h**2*X**2)/(3-h**2)).cancel() == 0
    print("23 Chebyshev identities and the rational three-direction inverse checked.")


def barycentric():
    # At fixed Q an interior infinitesimal motion is tested by derivatives
    # of a basis for rational functions modulo constants. Check nonsingularity.
    X = symbols("X")
    trials = 0
    for m in range(2, 6):
        d = 2*m-3
        z = [Rational(i, d+1) for i in range(d+2)]
        for h in range(4):
            q = Poly(sum((1+(h*j)%5)*X**j*(1-X)**(d-j) for j in range(d+1)), X)
            p = prod(X-u for u in z)
            weights = [q.eval(u)/p.diff(X).subs(X, u) for u in z]
            assert all(sum(w*u**j/q.eval(u) for u, w in zip(z, weights)) == 0
                       for j in range(d+1))
            jac = Matrix([[(w*u**(j-1)*(j*q.eval(u)-u*q.diff().eval(u))/q.eval(u)**2)
                           for u, w in zip(z[1:-1], weights[1:-1])] for j in range(d+1)])
            assert jac.rank() == d
            assert sum(weights) == 0
            trials += 1
    print(f"{trials} independent barycentric systems and derivative ranks checked.")


if __name__ == "__main__":
    locations()
    barycentric()
    gap_checks()
