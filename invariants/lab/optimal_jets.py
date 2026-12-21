"""Dimension-optimal positive moment designs for quadratic and cubic jets."""
from itertools import combinations, combinations_with_replacement
from math import comb

from sympy import Matrix, Rational as Q
from covariance_jets import moment_system


def axis(k, i, a):
    return tuple(a if j == i else 0 for j in range(k))


def quadratic(k):
    """Node evaluations separate the constant, pure powers and cross terms."""
    pts = [(0,)*k]
    for i in range(k):
        pts.extend([axis(k, i, 1), axis(k, i, -k)])
    for i, j in combinations(range(k), 2):
        pts.append(tuple(int(a in (i, j)) for a in range(k)))
    n = len(pts)
    return pts, [Q(n+1, 2*n)] + [Q(1, 2*n)]*(n-1)


def cubic(k):
    """A centered cloud of diagonal covariance plus k pairs and the origin."""
    if k == 1:
        return [(i,) for i in range(4)], [Q(v, 32) for v in (3, 13, 13, 3)]
    points = []
    scale = k+1
    for i, j, l in combinations(range(k), 3):
        points.append(tuple(int(a in (i, j, l)) for a in range(k)))
    for i, j in combinations(range(k), 2):
        for x, y in [(1, 1), (2, 1), (scale, -1)]:
            points.append(tuple(x if a == i else y if a == j else 0 for a in range(k)))
    for i in range(k):
        z = -sum(v[i] for v in points)
        assert z < 0
        points.append(axis(k, i, z))
    diagonal = [sum(v[i]**2 for v in points) for i in range(k)]
    for i, j in combinations(range(k), 2):
        assert sum(v[i]*v[j] for v in points) == 0
    n = comb(k+3, 3)
    weights = [Q(1, 3*n)]*len(points)
    for i, v in enumerate(diagonal):
        radius = v+1
        points.extend([axis(k, i, radius), axis(k, i, -radius)])
        weights.extend([Q(1, 3*n) + (2+Q(v, radius**2))/(12*n)]*2)
    points.append((0,)*k)
    weights.append(1-sum(weights))
    return points, weights


def direct_check(k, d):
    pts, w = (quadratic if d == 2 else cubic)(k)
    assert sum(w) == 1 and min(w) > 0
    assert len(set(pts)) == len(pts) == comb(k+d, d)
    v, b = moment_system(pts, k, d)
    assert v.det(method="domain-ge") != 0 and v*Matrix(w) == b
    print(f"k={k}, d={d}, n={len(pts)}: full rank, positive and exact")


def sparse_check(k):
    pts, w = cubic(k)
    n = len(pts)
    assert n == comb(k+3, 3) and len(set(pts)) == n
    assert min(w) > 0 and sum(w) == 1
    # With mean zero the three target moments are the empirical moments
    # divided by the degree. Accumulate only the nonzero monomials.
    sums = {}
    for v, mass in zip(pts, w):
        support = [i for i, t in enumerate(v) if t]
        for d in (1, 2, 3):
            for power in combinations_with_replacement(support, d):
                u = 1
                for i in power:
                    u *= v[i]
                sums[power] = sums.get(power, 0) + u*(mass - Q(1, n*d))
    assert len(sums) == n-1 and not any(sums.values())
    assert all(sum(row) == 0 for row in zip(*pts))
    print(f"k={k}, d=3, n={n}: sparse moments and positivity verified")


if __name__ == "__main__":
    for degree in (2, 3):
        for dimension in range(1, 7):
            direct_check(dimension, degree)
    for dimension in (8, 12, 20, 32):
        sparse_check(dimension)
