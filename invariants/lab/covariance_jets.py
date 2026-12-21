"""Exact examples for local realization in linear Gaussian covariance models.

P is the rational simplex grid {v>=0: sum v <= d}. Only nonnegative
integers occur in this example. A sample is recorded as probabilities:
multiply each entry by len(P) to obtain the observed diagonal covariance.
"""
from itertools import combinations, product
from math import factorial, prod

from sympy import Matrix, Poly, Rational as Q, expand, factor, symbols


def indices(k, d):
    return sorted((a for a in product(range(d+1), repeat=k) if sum(a) <= d), key=sum)


def multinomial(a):
    return factorial(sum(a)) // prod(factorial(i) for i in a)


def moment_system(points, k, degree):
    """Form target moments by the Euler derivative of the exponential."""
    powers = indices(k, degree)
    values = {a: [prod(x**j for x, j in zip(v, a)) for v in points] for a in powers}
    # b(z) = product_v (1+v.z)^(-1/n). Compute b(-z) to avoid alternating signs.
    logs = {a: Q(multinomial(a)*sum(values[a]), len(points)) for a in powers}
    b = {(0,)*k: Q(1)}
    for a in powers[1:]:
        b[a] = sum(logs[r]*b[tuple(i-j for i, j in zip(a, r))]
                   for r in powers[1:] if all(i >= j for i, j in zip(a, r)))/sum(a)
    return Matrix([values[a] for a in powers]), Matrix([b[a]/multinomial(a) for a in powers])


def simplex(k, d):
    points = indices(k, d)
    mat, moments = moment_system(points, k, d)
    weights = mat.inv()*moments
    assert mat*weights == moments and sum(weights) == 1
    return weights


def four_sheets():
    """Recover the desired cubic by direct expansion of the profile logarithm."""
    c, t, x, y = symbols("c t x y")
    lam = c*(1-c)
    p = x**3/3 + lam*x*y**2 - t*(x**2/2 + lam*c*y**2)
    nodes = indices(2, 3)
    mat, moments = moment_system(nodes, 2, 3)
    base = mat.inv()*moments
    epsilon = Q(1, 1000)
    # Modulo degree four, exp(epsilon*p) = 1 + epsilon*p.
    # Only the constant and linear terms of b(z) multiply the correction.
    correction = expand((1-x-y)*p)
    shifts = mat.inv()*Matrix([
        (-1)**(i+j)*correction.coeff(x, i).coeff(y, j)/multinomial((i, j))
        for i, j in nodes
    ])
    weights = base + epsilon*shifts
    bound = Q(0)
    for (i, j), b, delta in zip(nodes, base, shifts):
        shape = tuple(sorted((i, j, 3-i-j)))
        assert b == {(0, 0, 3): Q(1, 30), (0, 1, 2): Q(3, 40), (1, 1, 1): Q(9, 20)}[shape]
        # For 0<=c<=2 and |t|<=1 use the coefficient triangle inequality.
        bound = max(bound, sum(abs(v)*2**a for (a, _), v in Poly(delta, c, t).terms()))
    assert bound <= 23 and min(base) > epsilon*bound
    assert expand(sum(weights)-1) == 0
    # Independent forward evaluation using log(1+u) through degree three.
    forms = [i*x+j*y for i, j in nodes]
    s1, s2, s3 = [expand(sum(w*(-l)**j for w, l in zip(weights, forms)))
                  for j in (1, 2, 3)]
    profile = s1+s2+s3 - s1**2/2 - s1*s2 + s1**3/3
    profile += sum(l - l**2/2 + l**3/3 for l in forms)/10
    assert expand(profile - epsilon*p) == 0
    print(f"Ten nodes: exact cubic, shift norm <= {bound}, positive weights.")

    # Leading critical equations and oriented circuit.
    f = p.subs(t, 1)
    roots = [(0, 0), (1, 0), (c, 1), (c, -1)]
    hess = Matrix([f.diff(x), f.diff(y)]).jacobian([x, y])
    det = []
    for u, v in roots:
        sub = {x:u, y:v}
        assert all(expand(f.diff(z).subs(sub)) == 0 for z in [x, y])
        det.append(factor(hess.det().subs(sub)))
    circuit = Matrix([-2*(1-c), -2*c, 1, 1])
    M = Matrix([[1, u, v] for u, v in roots])
    assert all(expand(v) == 0 for v in M.T*circuit)
    assert all(expand(d*r + 4*lam**2) == 0 for d, r in zip(det, circuit))
    for sample, degree in [(Q(1, 2), 0), (Q(3, 2), -2)]:
        assert sum(1 if j.subs(c, sample)>0 else -1 for j in det) == degree
        assert all(M[list(s), :].det().subs(c, sample) != 0
                   for s in combinations(range(4), 3))
    print("Two chambers: identical colengths, signed counts 0 and -2.")


if __name__ == "__main__":
    for k, r in [(2, 3), (2, 4), (2, 5), (3, 3)]:
        w = simplex(k, r)
        assert min(w) > 0
        print(f"{k} variables, degree {r}: {len(w)} nodes, minimum {min(w)}")
    # Full rank alone is insufficient for a positive jet neighborhood.
    assert min(simplex(3, 2)) == -Q(1, 80)
    four_sheets()
