"""Exact positive witnesses and unfolding tests for E6, E7 and E8.

Each tuple (a,b,l) gives a shape row and the signed coefficient l. The
probability is (1/n + l)/2. At the last two nodes the coordinates may
lie in a quadratic extension. Every rank test is over the rationals.
"""

from sympy import Matrix, Poly, QQ, Rational as Q, expand, factor, sqrt, symbols

x, y = symbols("x y")


def line_group(a, offsets, mass, moment):
    """Group at first coordinate a with signed y moments mass, 0, moment."""
    if len(offsets) == 2:
        assert offsets == (1, -1) and mass == moment
        return [(a, j, mass/2) for j in offsets]
    half = sum(j*j for j in offsets)/Q(2)
    assert sum(offsets) == 0 and len(offsets) == 3
    return [(a, j, (moment+(j*j-half)*mass)/(3*j*j-half)) for j in offsets]


def nodes(case):
    if case == "E6+":
        return [(1, 1, 0), (1, -1, 0), (-Q(1, 4), 2, 0), (-Q(1, 4), -2, 0),
                (-Q(3, 2), 0, 0), (0, 0, 1)]
    if case == "E6-":
        return [(1, 1, Q(21, 64)), (1, -1, Q(21, 64)),
                (Q(17, 7), Q(7, 4), -Q(3, 28)), (Q(17, 7), -Q(7, 4), -Q(3, 28)),
                (-Q(237, 35), 0, Q(115, 8736)), (-Q(3, 35), 0, Q(85, 156))]
    if case == "E7":
        z, b, u = (1, -1), Q(45, 157), -Q(143, 147)
        left, right = -Q(1, 7), Q(143, 147)
    elif case == "E8":
        z, b, u = (2, 3, -5), Q(763, 347), Q(217, 64)
        left, right = Q(1665, 3328), -Q(4161, 16640)
    else:
        raise ValueError(case)
    pairs = (line_group(1, (1, 2, -3), left, u)
             + line_group(b, z, right, -u))
    sigma = -3-len(z)*b
    mass = 1-left-right
    first, second = -left-b*right, -left-b*b*right
    discriminant = sigma**2-4*(sigma*first-second)/mass
    assert discriminant > 0
    c, d = (sigma-sqrt(discriminant))/2, (sigma+sqrt(discriminant))/2
    value = (first-d*mass)/(c-d)
    return pairs+[(c, 0, factor(value)), (d, 0, factor(mass-value))]


def exponents(n):
    return [(j-i, i) for j in range(n+1) for i in range(j+1)]


def vector(poly):
    p = Poly(poly, x, y, domain=QQ)
    return Matrix([p.nth(i, j) for i, j in exponents(4)])


def verify(case):
    data = nodes(case)
    n = len(data)
    assert n == int(case[1])
    weights = [(Q(1, n)+l)/2 for a, b, l in data]
    assert all(w > 0 for w in weights)
    forms = [a*x+b*y for a, b, _ in data]

    def mean(j):
        return expand(sum(z**j for z in forms)/n)

    def weighted(j):
        return expand(sum(w*z**j for w, z in zip(weights, forms)))

    assert not mean(1) and not weighted(1) and weighted(0) == 1
    assert not expand(weighted(2)-mean(2)/2)
    f3 = expand(mean(3)/3-weighted(3))
    f4 = expand(weighted(4)-weighted(2)**2/2-mean(4)/4)
    f5 = expand(mean(5)/5-weighted(5)+weighted(2)*weighted(3))
    assert f3 == f3.coeff(x, 3)*x**3 and f3.coeff(x, 3) > 0
    leading = {
        "E6+": (4, 3, 12, Q(77, 72)*y**4),
        "E6-": (4, 3, 12, -Q(757, 18432)*y**4),
        "E7": (3, 2, 9, -Q(6, 7)*x*y**3),
        "E8": (5, 3, 15, -Q(1101, 832)*y**5),
    }
    a, b, bound, expected = leading[case]
    f = f3+f4+f5
    terms = Poly(f, x, y, domain=QQ).terms()
    assert sum(c*x**i*y**j for (i, j), c in terms if a*i+b*j <= bound) == f3+expected

    # Multipliers through degree two give the full gradient ideal modulo
    # (x,y)^5. Multiplying every weight derivative by S removes a common unit.
    partials = Matrix.hstack(*[vector(x**i*y**j*f.diff(z))
                               for z in (x, y) for i, j in exponents(2)])
    reciprocals = [sum((-z)**j for j in range(5)) for z in forms]
    left, right = reciprocals[-2:]
    c, d = data[-2][0], data[-1][0]
    columns = (reciprocals[:-2]+[expand(left+right), expand((left-right)/(c-d))])
    samples = Matrix.hstack(*(vector(z) for z in columns))
    # A specific nonzero minor, in addition to the rank computation.
    keep = [0, 1, 2, 3, 4, 5, 6]+({6: [7, 8], 7: [8], 8: []}[n])
    det = partials[:, keep].row_join(samples).det(method="domain-ge")
    assert partials.rank() == 15-n and det
    print(f"{case}: positive masses, leading part {f3+expected}, "
          f"gradient rank {15-n}, joint rank 15.")
    return det


if __name__ == "__main__":
    for name in ["E6+", "E6-", "E7", "E8"]:
        verify(name)
