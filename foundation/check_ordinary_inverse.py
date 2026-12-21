"""Direct checks of the reconstruction and first invisible changes in Part XV."""

from itertools import product
from math import prod

from flint import fmpq_mat, fmpq_poly
from ordinary_inverse import constraints, index, reconstruct

t = fmpq_poly([0, 1])


def oracle(U):
    calls = []

    def independent(S):
        assert len(S) <= len(U[0]) + 1
        return fmpq_mat([[1, *U[i]] for i in S]).rank() == len(S)

    def coefficient(J, i, j):
        calls.append((J, i, j))
        S = (*sorted(J), i, j)
        assert len(S) == len(U[0]) + 2
        M = fmpq_mat([[1, *U[v]] for v in S])
        # Compute the coefficient directly from a relation on the points.
        Z, rank = M.transpose().rref()
        assert rank == len(S) - 1 and Z[rank - 1, rank - 1] == 1
        return Z[rank - 1, rank]

    return independent, coefficient, calls


def actual(k, d, s):
    """A grid of simple roots, with a moving off-diagonal quadratic perturbation."""
    L = k * (d - 2)
    n = (d - 1) ** k
    R = (L - 1) * s
    nodes = [0, *[i * i for i in range(1, d - 1)]]
    U = list(product(nodes, repeat=k))
    # Give the labels a non-cartesian ordering.
    U = U[::2] + U[1::2]
    assert len(U) == n
    g = prod(t - i for i in nodes)
    p = g.integral()
    h = []
    points = []
    indices = []
    for u in U:
        v = [fmpq_poly(a) for a in u]
        diag = [(i + 1) * g.derivative()(a) for i, a in enumerate(u)]
        indices.append(sum(b < 0 for b in diag))

        def gradient(v):
            return [(i + 1) * g(x) + t * (v[(i - 1) % k] + v[(i + 1) % k]) for i, x in enumerate(v)]

        for q in range(1, R):
            residual = gradient(v)
            v = [x - t**q * f[q] / a for x, f, a in zip(v, residual, diag)]
        assert not any(z.truncate(R) for z in gradient(v))
        H = sum((i + 1) * p(x) + t * x * v[(i + 1) % k] for i, x in enumerate(v))
        h.append(t ** (d * s) * H.truncate(R))
        points.append(v)
    return U, h, points, indices


def membership(k, d, s, pts, trial, dropped=None):
    """Independently eliminate the target coordinate rows one digit at a time."""
    n = len(pts)
    L = k * (d - 2)
    S = [i for i in range(n) if i != dropped]
    powers = [a for a in product(range(d - 1), repeat=k) if dropped is None or sum(a) != L]
    M = [[prod(x**i for x, i in zip(pts[j], m)) for m in powers] for j in S]
    V = fmpq_mat([[x[0] for x in row] for row in M])
    inverse = V.inv()
    # V is a tensor of ordinary Vandermonde matrices in the full case.
    for column in zip(*trial):
        target = [column[i] for i in S]
        for h in range(s * L):
            coeff = (inverse * fmpq_mat(len(S), 1, [x[h] for x in target])).entries()
            if any(c and s * sum(m) > h for c, m in zip(coeff, powers)):
                return False
            terms = [(m, c) for m, c in enumerate(coeff) if c]
            target = [x - t**h * sum(c * row[m] for m, c in terms) for x, row in zip(target, M)]
    return True


def case(k, d, s):
    U, h, pts, indices = actual(k, d, s)
    independent, ratio, calls = oracle(U)
    R = reconstruct(k, d, s, h, independent, ratio)
    assert R.indices == indices
    assert len(calls) == R.queries <= k * (len(U) - k - 1)
    assert membership(k, d, s, pts, R.positions)
    if R.precision - 1 > d * s:
        # The corner of this grid has nonzero gradient of the Hessian determinant.
        pert = list(h)
        pert[0] += t ** (R.precision - 1)
        B = reconstruct(k, d, s, pert, independent, ratio)
        assert not membership(k, d, s, pts, B.positions)
        assert all(membership(k, d, s, pts, B.positions, i) for i in range(len(U)))
    expected = sum(max(0, (sum(j) - d) * s - 1) for j in product(range(d - 1), repeat=k))
    assert sum(constraints(k, d, s).values()) == expected
    obstruction = 0
    if (k * (d - 2) - d) * s > 1:
        invalid = list(h)
        invalid[0] += t ** (d * s + 1)
        try:
            reconstruct(k, d, s, invalid, independent, ratio)
        except ValueError as e:
            assert "Interpolation obstruction" in str(e)
            obstruction = 1
        else:
            raise AssertionError("Accepted incompatible first correction.")
    return R.queries, obstruction


def coplanar():
    # The four planar columns on page 182 and their two quartic supplements.
    import sympy as sp

    x, y, r, u, h = sp.symbols("x y r u h")
    cols = [x * (x - 1) * y, x * y * y, y * y, y**3, x * y**3, x * y * y * (y - 1)]
    M = sp.Matrix(
        [[f.diff(z).subs({x: a, y: b}) for f in cols] for z in (x, y) for a, b in ((r, 1), (u, h))]
    )
    assert sp.factor(M[:, :4].det()) == sp.factor(
        6 * h**2 * (h - 1) * (h * (2 * r - 1) - (2 * u - 1))
    )
    assert sp.factor(M[:, [1, 4, 2, 3]].det()) == sp.factor(6 * h**3 * (h - 1) ** 2)
    assert sp.factor(M[:, [0, 1, 2, 5]].subs(h, 1).det()) == -4 * (r - u) ** 2


def inertia():
    # A symmetric block with all zero diagonals.
    for k in range(2, 10):
        assert index(fmpq_mat([[int(i != j) for i in range(k)] for j in range(k)])) == k - 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    inertia()
    coplanar()
    total = 0
    for k, d, s in [(2, 3, 1), (2, 3, 3), (2, 4, 2), (2, 5, 2), (3, 3, 2), (4, 3, 2), (3, 4, 1)]:
        cost, fails = case(k, d, s)
        total += fails
        print(k, d, s, cost, flush=True)
    print(total, "incompatible height jets rejected.")
