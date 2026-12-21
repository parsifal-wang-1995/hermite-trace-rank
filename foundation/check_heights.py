"""Exact tests of stationary jets, conductors and Morse indices.

The one-variable computation uses two separate algorithms over Q(t).
The cone tests evaluate multivariate jets directly at rational directions.
"""
from itertools import product
from math import comb, prod

from sympy import Matrix, QQ, Rational as Q, diag, field, symbols

K, t = field("t", QQ)


def val(c):
    if not c:
        return float("inf")
    return min(i for i, in c.numer)-min(i for i, in c.denom)


def mul(a, b, degree):
    result = [K.zero]*(degree+1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b[:degree+1-i]):
                if v:
                    result[i+j] += u*v
    return result


def hermite(roots, i, m):
    """Lagrange polynomial to power m+1 times the reciprocal jet at root i."""
    degree = len(roots)*(m+1)-1
    # Use x-r_i as the polynomial variable. Translation preserves integrality.
    u = [K.one]
    for j, r in enumerate(roots):
        if j != i:
            for _ in range(m+1):
                u = mul(u, [roots[i]-r, K.one], degree)
    v = [1/u[0]]
    for j in range(1, m+1):
        v.append(-sum(u[k]*v[j-k] for k in range(1, j+1))/u[0])
    p = mul(u, v, degree)
    assert p[0] == 1 and not any(p[1:m+1])
    return max(-val(a) for a in p)


def inverse(roots, i, m):
    """Formal inverse W(z) of G(x+r_i). Its derivative is 1/G'(W+r_i)."""
    factors = [roots[i]-r for j, r in enumerate(roots) if j != i]
    w = [K.zero]*(m+2)
    for j in range(1, m+2):
        g = w[:j+1]
        for d in factors:
            g = mul(g, [d]+w[1:j+1], j)
        w[j] = (K(int(j == 1))-g[j])/prod(factors)
    b = sum(val(x) for x in factors)
    assert val(w[1]) == -b
    reciprocal = [K(i+1)*c for i, c in enumerate(w[1:])]
    orders = []
    for _ in range(m+1):
        orders.append(max(-val(a) for a in reciprocal))
        reciprocal = mul(reciprocal, w, m)
    return max(orders)


def univariate():
    count = 0
    for roots in ([t, -t], [-t, K.zero, t], [K.zero, t, t+t**2],
                  [K.zero, t, -2*t, 3*t], [t+t**3, t, t-t**3, t**2]):
        for i, r in enumerate(roots):
            differences = [r-y for j, y in enumerate(roots) if i != j]
            b = sum(val(z) for z in differences)
            for m in range(4):
                d = hermite(roots, i, m)
                assert inverse(roots, i, m) == d
                assert (m+1)*b <= d <= (2*m+1)*b
                if m == 1:
                    assert d == 2*b+max(0, -val(sum(1/z for z in differences)))
                if len(roots) == 2:
                    assert d == (2*m+1)*b
                count += 1
    print(f"{count} conductors by independent Hermite interpolation and inverse series.")


def powers(k, d):
    if k == 1:
        yield (d,)
    else:
        for i in range(d+1):
            for tail in powers(k-1, d-i):
                yield (i,)+tail


def jet_matrix(nodes, m):
    """Column j is the Taylor vector of a monomial at every direction."""
    k = len(nodes[0])
    jets = [beta for d in range(m+1) for beta in powers(k, d)]
    # For the quadratic complete intersections tested below it is enough
    # to multiply products of squarefree basis elements by m equations.
    degrees = [a for d in range(k+2*m+1) for a in powers(k, d)]
    mat = Matrix([
        [prod(comb(i, j)*x**(i-j) if i >= j else 0 for x, i, j in zip(node, a, beta))
         for a in degrees]
        for beta in jets for node in nodes
    ])
    return mat, degrees, jets


def cone(nodes, expected, m=1):
    # The actual points are t times the listed directions. Scale each
    # derivative beta by t^|beta|, so every column has a single degree.
    mat, degrees, jets = jet_matrix(nodes, m)
    n, k = len(nodes), len(nodes[0])
    pivots = list(mat.rref()[1])
    assert len(pivots) == mat.rows
    basis = mat[:, pivots]
    weights = [sum(degrees[j]) for j in pivots]
    inverse = basis.inv()
    for i in range(n):
        # Only the value coordinate on i is prescribed to be one.
        d = max(w for w, a in zip(weights, inverse[:, i]) if a)
        assert d == expected[i], (nodes, i, d, expected[i])
        # Direct column deletion in the transpose computes the same cost.
        rows = [j for j in range(mat.rows) if j != i]
        omitted = basis[rows, :].rref()[1]
        assert sum(weights)-sum(weights[r] for r in omitted) == d
    if m == 1:
        delta = n*k//2
        assert sum(weights)-n*k == (k+3)*delta
        # At each degree compute the subspace whose first derivatives vanish.
        defect = 0
        for j in range(max(weights)+1):
            cols = [i for i, w in enumerate(weights) if w <= j]
            kernel_dimension = len(cols)-basis[n:, cols].rank()
            defect += n-kernel_dimension
        assert defect <= 3*delta-comb(k, 2)
    else:
        defect = None
    print(f"{n} cone directions, jet degree {m}, conductor {expected}, "
          f"stationary colength {defect if defect is not None else 'not tested'}.")


def cones():
    # Coordinate y scaled by sqrt(3)/2 gives rational directions in the
    # potential x^3/3-xy^2+(x^2+y^2)/2 of the four-sheet boundary example.
    pts = [(0, 0), (-1, 0), (Q(1, 2), 1), (Q(1, 2), -1)]
    cone(pts, [3, 4, 4, 4])
    for c in [Q(9, 14), Q(9, 7)]:
        cone([(0, 0), (1, 0), (c, 1), (c, -1)], [4]*4)
    for k in (2, 3, 4):
        nodes = list(product([-1, 1], repeat=k))
        cone(nodes, [k+2]*len(nodes))
        if k <= 3:
            cone(nodes, [k+4]*len(nodes), m=2)


def mixed_smith():
    """Nontrivial left and right bases, mixed exponents and both real sides."""
    t = symbols("t")
    powers = [1, 1, 3, 4]
    smith = diag(*(t**e for e in powers))
    u = Matrix([[1, 1, t, 0], [0, 1, 0, t], [0, 0, 1, 1], [0, 0, 0, 1]])
    v = Matrix([[1, 0, 0, 0], [1, 1, 0, 0], [t, 2, 1, 0], [0, t, 1, 1]])
    jacobian = u.inv()*smith*v.inv()
    for a, b in product([-1, 1], repeat=2):
        block = Matrix([[2, 1, 1, 2], [1, -2, 3, -1],
                        [t**2, 3*t**2, a, 2], [2*t**3, -t**3, 2*t, b]])
        assert block*smith == smith*block.T
        change = v.inv().T*block*u
        constant = v.subs(t, 0).T*change.subs(t, 0)*u.subs(t, 0).inv()
        assert constant == block.subs(t, 0)
        for sign in (-1, 1):
            hessian = (change*jacobian).subs(t, Q(sign, 1000))
            assert hessian == hessian.T and hessian.det()
            target = 1+int(sign*a < 0)+int(b < 0)
            assert hessian.charpoly().as_poly().count_roots(-100, 0) == target
    print("Mixed Smith blocks agree with eight exact Sturm counts.")


if __name__ == "__main__":
    univariate()
    cones()
    mixed_smith()
