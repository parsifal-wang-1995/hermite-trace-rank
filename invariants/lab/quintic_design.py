"""Exact checks and rational examples for the sharp quintic jet design.

The rank tests in local_blocks() concern the proof in all dimensions.
The finite examples use high precision to propose nodes, round those nodes
to rationals and recompute all the weights from scratch over Q. No floating
point residual or asymptotic estimate is used to accept an example.
"""
from argparse import ArgumentParser
from itertools import combinations, combinations_with_replacement
from math import comb, prod

from mpmath import mp
import sympy as sp

from cross_design import moments, monomial_matrix, solve


TRIPLE = ((1, 1, 1), (1, -1, 3), (-1, 1, 3), (-1, -1, 1), (-2, -2, -1),
          (-1, -2, -2), (-2, 1, -1), (-2, -3, 1), (1, 2, 1), (1, -2, -1))


def hexagon(root):
    return ((root+1, root-1), (root-1, root+1), (-2, 2))


def local_blocks():
    v = sp.Matrix([[1, x, y, z, x*x, x*y, x*z, y*y, y*z, z*z] for x, y, z in TRIPLE])
    assert v.det() == 591552
    assert v[:, :4].T*sp.Matrix([prod(pt) for pt in TRIPLE]) == sp.zeros(4, 1)
    jac = sp.Matrix([[x*y, x*x*y, x*y*y, 2*x*y*z] for x, y, z in TRIPLE[:4]])
    assert jac.det() == 32
    q = [(4, 1, 1, 1)]+[tuple(1-2*(i == j) for i in range(4)) for j in range(4)]
    assert sp.Matrix([[1, *pt] for pt in q]).det() and sum(map(prod, q)) == 0

    # Check a nonzero coefficient of the pair determinant polynomial in h.
    t, h = sp.symbols("t h")
    moving = [(sign*h*x+c*t, sign*h*y+c*t)
              for (x, y), c in zip(hexagon(sp.sqrt(3)), (1, 1, 4)) for sign in (1, -1)]
    for i, j, target, velocity in [(1, 0, 0, 12), (3, 0, 0, 144*h**2), (1, 1, 0, 0),
                                    (2, 1, 0, 0), (1, 2, 0, 0), (3, 1, 0, 0),
                                    (2, 0, 24*h**2, 0), (4, 0, 144*h**4, 0),
                                    (2, 2, 48*h**4, 0)]:
        val = sp.expand(sum(x**i*y**j for x, y in moving))
        assert val.subs(t, 0) == target and val.coeff(t, 1) == velocity
    points = [(a, b) for a in (1, -1) for b in (1, -1)]+moving
    mat = sp.Matrix([[x**i*y**(d-i) for x, y in points] for d in range(4) for i in range(d+1)])
    fixed = {t: 0, h: sp.Rational(1, 10)}
    a, b = mat.subs(fixed), mat.diff(t).subs(fixed)
    assert not a.det(method="domain-ge")
    slope = 0
    for j in range(4, 10):
        trial = a.copy()
        trial[:, j] = b[:, j]
        slope += trial.det(method="domain-ge")
    assert sp.simplify(slope) == sp.Rational(-760430592, 30517578125)
    k = sp.Symbol("k")
    n = sp.prod(k+j for j in range(1, 6))/120
    for f in (n-10*(k-1), 3*n/10-k**2, n-2*k*(k+1)):
        assert min(sp.Poly(f.subs(k, k+2), k).all_coeffs()) > 0
    print("Triple, quadruple, pair derivative and uniform size inequalities verified.", flush=True)


def proposal(k, h, delta, eta):
    """Approximate the support blocks, in descending order of support size."""
    n = comb(k+5, 5)
    r = mp.mpf(k)/2
    big = mp.mpf(n)/2-(2*k-1)*r-12*(k-1)*h**2
    s, outer = mp.sqrt(r), mp.sqrt(big)
    correction = ((4*r**2+48*h**4)/(20*n)+mp.mpf(1)/24)/(4*r**2)
    second = mp.mpf(3)/10-4*(k-1)*r*correction
    fourth = (2*big**2+2*r**2+(k-1)*(4*r**2+144*h**4))/(20*n)
    fourth += mp.mpf(1)/8-4*(k-1)*r**2*correction
    a = (fourth-r*second)/(big*(big-r))
    b = (second-big*a)/r
    change = 144*h**2*(k-1)
    va = -b*change/(3*big*(a+b))
    vb = -a*change/(3*r*(a+b))
    z = -12*(k-1)-va-vb
    points = {}

    def supersets(support):
        return [tuple(pt[group.index(j)] for j in support)
                for group, pts in points.items() if set(support) < set(group) for pt in pts]

    for group in combinations(range(k), 5):
        points[group] = [(eta**3,)*5]
    for group in combinations(range(k), 4):
        units = [(4-(k-4)*eta**4, 1, 1, 1)]
        units += [tuple(1-2*(i == j) for i in range(4)) for j in range(4)]
        points[group] = [tuple(eta**2*x for x in v) for v in units]
    for group in combinations(range(k), 3):
        extra = [tuple(x/eta for x in v) for v in supersets(group)]

        def triples(*d):
            return [(x, y, u+(d[i] if i < 4 else 0)) for i, (x, y, u) in enumerate(TRIPLE)]

        def triple_equations(*d):
            allv = triples(*d)+extra
            return tuple(sum(prod(v)*((1,)+v)[i] for v in allv) for i in range(4))

        changes = mp.findroot(triple_equations, (0, 0, 0, 0))
        points[group] = [tuple(x*eta for x in pt) for pt in triples(*changes)]
    for group in combinations(range(k), 2):
        extra = supersets(group)

        def pairs(a, b, c):
            corners = [(s+a, s), (s, -s), (-s, s), (-s, -s)]
            return corners+[(sg*h*x+(delta if j < 2 else b+4*delta),
                             sg*h*y+(delta if j < 2 else c+4*delta))
                            for j, (x, y) in enumerate(hexagon(mp.sqrt(3))) for sg in (1, -1)]

        def pair_equations(*d):
            return tuple(sum(x**i*y**j for x, y in pairs(*d)+extra)
                         for i, j in ((1, 1), (2, 1), (1, 2)))

        points[group] = pairs(*mp.findroot(pair_equations, (0, 0, 0)))
    for group in combinations(range(k), 1):
        extra = supersets(group)

        def axes(u, v):
            return [(outer+u,), (-outer+u,), (s+v,), (-s+v,), (delta*z,)]

        def axis_equations(u, v):
            return tuple(sum(x**d for x, in axes(u, v)+extra) for d in (1, 3))

        points[group] = axes(*mp.findroot(axis_equations, (delta*va/2, delta*vb/2)))
    points[()] = [()]
    return [tuple(v[group.index(i)] if i in group else mp.mpf(0) for i in range(k))
            for group, pts in points.items() for v in pts]


def support(point):
    return tuple(i for i, x in enumerate(point) if x)


def rational_design(k, digits=110, step=5):
    if k < 2 or digits < 1 or step < 1:
        raise ValueError("Use k >= 2 and positive precision and step exponents.")
    with mp.workdps(digits+20):
        nodes = proposal(k, mp.mpf(1)/8, mp.mpf(10)**(-step), mp.mpf(10)**(-2*step))
        points = [tuple(int(mp.nint(v*10**digits)) for v in pt) for pt in nodes]
    box = [tuple(t.count(i) for i in range(k))
           for d in range(6) for t in combinations_with_replacement(range(k), d)]
    assert len(points) == len(box) == comb(k+5, 5)
    # Homogeneous rescaling by 10**digits cancels from the moment equations.
    matrix = monomial_matrix(box, points)
    target = moments(box, matrix)
    weights = sp.zeros(len(box), 1)
    for size in range(5, -1, -1):
        for group in combinations(range(k), size):
            rows = [i for i, v in enumerate(box) if support(v) == group]
            cols = [j for j, v in enumerate(points) if support(v) == group]
            assert len(rows) == len(cols) == comb(5, size)
            block = matrix[rows, :]
            rhs = target[rows, :]-block*weights
            for j, c in zip(cols, solve(block[:, cols], rhs)):
                weights[j, 0] = c
    assert matrix*weights == target and sum(weights) == 1 and min(weights) > 0
    print(f"k={k}, {len(points)} rational nodes, minimum mass {float(min(weights)):.7g}",
          flush=True)
    return [tuple(sp.Rational(x, 10**digits) for x in row) for row in points], list(weights)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("dimensions", nargs="*", type=int)
    args = parser.parse_args()
    local_blocks()
    for dimension in args.dimensions or range(2, 7):
        rational_design(dimension)
