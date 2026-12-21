"""Rational positive rules on hyperbolic crosses and one scaled quotient.

Signs are independent on each orbit. Integer nodes below have a common
denominator 4096. We remove this denominator from homogeneous moment rows.
All rank, matching and positivity checks use rational arithmetic.
"""
from fractions import Fraction
from itertools import product
from math import comb, prod

import sympy as sp


DEN = 4096


def cross(k, bound):
    if k == 0:
        yield ()
    else:
        for i in range(bound):
            for a in cross(k-1, bound//(i+1)):
                yield (i,)+a


def multinomial(a):
    degree, value = sum(a), 1
    for i in a:
        value *= comb(degree, i)
        degree -= i
    return value


def radical_inverse(j, base):
    value = Fraction(0)
    weight = Fraction(1)
    while j:
        j, digit = divmod(j, base)
        weight /= base
        value += weight*digit
    return value


def node(i, k):
    result = []
    for p in (2, 3, 5, 7)[:k]:
        t = radical_inverse(i, p)
        value = round(DEN*(1-t*t)/(1+t*t))
        result.append(max(1, min(DEN-1, value)))
    assert len(result) == k
    return tuple(result)


def monomial_matrix(box, points):
    return sp.Matrix([[prod(x**i for x, i in zip(v, a)) for v in points] for a in box])


def moments(box, matrix, perturbation=None):
    """Moments representing B*exp(perturbation), in the chosen coordinate units."""
    perturbation = perturbation or {}
    factors = [(-1)**sum(a)*multinomial(a) for a in box]
    logarithm = [sp.S.Zero]
    for i, a in enumerate(box[1:], 1):
        logarithm.append(factors[i]*sp.Rational(sum(matrix[i, :]), matrix.cols)
                         + sum(a)*perturbation.get(a, 0))
    # 'logarithm' contains the Euler derivative of the log. Missing odd
    # terms are zero when the sign symmetry has already been used.
    target = {box[0]: sp.S.One}
    for i, a in enumerate(box[1:], 1):
        total = 0
        for j, b in enumerate(box[1:i+1], 1):
            if all(x >= y for x, y in zip(a, b)):
                diff = tuple(x-y for x, y in zip(a, b))
                total += logarithm[j]*target[diff]
        target[a] = total/sum(a)
    return sp.Matrix([target[a]/f for a, f in zip(box, factors)])


def solve(matrix, target):
    num, den = matrix.to_DM().inv_den()
    assert den
    return (num.to_Matrix()*target)/int(den)


def design(k, bound, n):
    indices = sorted(cross(k, bound), key=sum)
    even = [a for a in indices if all(j % 2 == 0 for j in a)]
    points = [node(i+1, k) for i in range(n)]
    matrix = monomial_matrix(even, points)
    target = moments(even, matrix)
    scaling = [(DEN**2-max(v)**2)**2 for v in points]
    weighted = sp.Matrix(n, len(even), lambda i, j: scaling[i]*matrix[j, i])
    weights = weighted*solve(matrix*weighted, target)
    assert min(weights) > 0 and sum(weights) == 1
    assert matrix*weights == target
    # Every other parity block, after division by its nonzero sign
    # character and coordinate product, uses a subset of these rows.
    assert all(tuple(v-v % 2 for v in a) in even for a in indices)
    print(f"k={k}, N={bound}, {len(indices)} moments, {n*2**k} positive nodes", flush=True)
    return points, weights


def scaled_example(points, weights):
    """Use the 21-dimensional matching quotient for a rotated D6 germ."""
    x, y = sp.symbols("x y")
    g, h = x**4 + y**2/2, x*y
    generators = [a*b for a in (x, y) for b in (g**2, g*h, h**2)]
    ideal = sp.groebner(generators, x, y)
    assert all(len(p.terms()) == 1 for p in ideal.polys)
    leading = [p.monoms()[0] for p in ideal.polys]
    box = sorted([(i, j) for i in range(10) for j in range(6)
                  if not any(i >= a and j >= b for a, b in leading)], key=sum)
    assert len(box) == 21 and set(box) <= set(cross(2, 21))

    # Original f(X,Y)=X^5/5 + X*(X+Y)^2/2. Substitute X=e^2*x, Y=e*y.
    # In the quotient use u=x and v=y+e*x. The state scaling in u,v
    # preserves the monomial ideal above. The model itself stays fixed.
    scale = 2**24
    e = sp.Rational(1, scale)
    actual, initial = [], []
    for (a, b), w in zip(points, weights):
        for s, t in product((1, -1), repeat=2):
            actual.append((scale*s*a-t*b, scale*t*b))
            initial.append(w/4)
    unit = scale*DEN
    matrix = monomial_matrix(box, actual)
    extra = {(5, 0): e**10*unit**5/5, (1, 2): e**4*unit**3/2}
    target = moments(box, matrix, extra)
    initial = sp.Matrix(initial)
    change = matrix.T*solve(matrix*matrix.T, target-matrix*initial)
    result = initial+change
    assert min(result) > 0 and sum(result) == 1
    assert matrix*result == target
    print("All 21 scaled quotient equations and strict positivity verified for D6.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    design(2, 18, 72)
    scaled_example(*design(2, 21, 96))
    design(3, 18, 192)
    design(4, 15, 512)
