"""Check optimal plane jets, the matrix blocks and simultaneous diagonal compression."""

from itertools import combinations_with_replacement
from math import comb, prod

import sympy as sp
from diagonal_samples import PRIME, find_frame
from flint import nmod_mat
from symmetric_jets import coefficients, fit, plane, positive
from tree_jets import block, design, tree


def line_profile(M, W, d):
    """Independent check by the full characteristic polynomial and logarithmic derivative."""
    n = M.rows
    det = [(-1) ** j * c for j, c in enumerate(M.charpoly().all_coeffs())]
    tr = []
    P = sp.eye(n)
    for _ in range(d + 1):
        tr.append((W * P).trace())
        P = -M * P

    def log(C):
        v = [0]
        for j in range(1, d + 1):
            v.append((j * C[j] - sum(i * v[i] * C[j - i] for i in range(1, j))) / j)
        return sp.Matrix(v)

    return log(tr) + log(det) / n


def jet_rank(A, B):
    """Direct proof of independent Taylor rows using only a finite field."""
    n = A.rows
    p = PRIME
    X, Y = [nmod_mat(n, n, [(-int(t.p) * pow(int(t.q), -1, p)) % p for t in M], p) for M in (A, B)]
    rows = []
    old = [nmod_mat(n, n, [int(i == j) for i in range(n) for j in range(n)], p)]
    for _ in range(n):
        for H in old:
            rows.append([int(H[i, j]) for i in range(n) for j in range(i, n)])
        v = [nmod_mat(n, n, p) for _ in range(len(old) + 1)]
        for i, H in enumerate(old):
            v[i] += X * H
            v[i + 1] += Y * H
        old = v
    assert len(rows) == n * (n + 1) // 2
    return nmod_mat(rows, p).det() != 0


def planar():
    x, y = sp.symbols("x y")
    for n, den in enumerate([3, 11, 17, 30, 37, 300, 80, 100], 2):
        model = plane(n - 1)
        A, B = model.shapes
        assert min(model.weights) > sp.Rational(1, den)
        assert jet_rank(A, B)
        for j in range(n):
            assert line_profile(A + j * B, model.sample / n, n - 1).is_zero_matrix
    model = plane(3)
    A, B = model.shapes
    assert (
        sp.expand(
            (sp.eye(4) + x * A + y * B).det() - (1 - 6 * (x * x + y * y) + (x * x + y * y) ** 2)
        )
        == 0
    )
    cols = coefficients(A, B, 3)
    V = sp.Matrix(
        [[(1 + (i != j)) * C[i, j] for i in range(4) for j in range(i, 4)] for C in cols.values()]
    )
    assert abs(V.det()) == 2**24
    scale, S = fit(model, x**3 - 3 * x * y**2, x, y)
    assert scale == 1 and S - model.sample == sp.diag(-1, 1, 0, 0)
    for d, P in [
        (3, x**3 - 3 * x * y**2),
        (4, x + y + x * y + y**4),
        (5, x**3 + y**5 + x**2 * y**3),
    ]:
        model = plane(d)
        scale, S = fit(model, P, x, y)
        M, L = model.shapes
        assert S.trace() == d + 1 and positive(S)
        for j in range(d + 1):
            profile = line_profile(M + j * L, S / (d + 1), d)
            target = sp.Poly(P.subs(y, j * x), x)
            assert all(profile[i] == scale * target.nth(i) for i in range(d + 1))
    print("Certified 8 integer input lists and 3 prescribed rational profiles.")
    for n in range(10, 19):
        model = plane(n - 1)
        assert model.sample.trace() == n and min(model.weights) > 0
        assert jet_rank(*model.shapes)
    print("Verified full plane jet rank at every size from 2 through 18.")


def verify_blocks():
    for k in range(2, 7):
        q = 2**k
        for label in range(k):
            for side in (1, -1):
                C = [block(k, label, side, j) for j in range(k)]
                for i, j in combinations_with_replacement(range(k), 2):
                    H = C[i].T * C[j]
                    if i == j:
                        assert H == 625 * sp.eye(q)
                    else:
                        assert H + H.T == sp.zeros(q)
                for i, H in enumerate(C):
                    reduced = {(u, v): int(w) % 5 for (u, v), w in H.todok().items() if int(w) % 5}
                    r = q // 2
                    assert reduced == (
                        {(0, 0): 3, (r, r): 3, (r, 0): 4 * side % 5, (0, r): -4 * side % 5}
                        if i == label
                        else {}
                    )
    print("Verified all edge norm identities and the modular projector for 2 to 6 variables.")


def paths(g):
    assert len(g.long_path()) == g.degree
    assert len(set(g.witnesses.values())) == len(g.witnesses)
    if not g.cross:
        assert len(g.witnesses) == comb(g.k + g.degree, g.k)
    for a, (v, w) in g.witnesses.items():
        if g.cross:
            assert prod(i + 1 for i in a) <= g.degree + 1
        else:
            assert sum(a) <= g.degree
        counts = [0] * g.k
        for root, sign in ((v, 1), (w, -1)):
            while root:
                root, i, b = g.edges[root - 1]
                assert b == sign
                counts[i] += 1
        assert tuple(counts) == a


def radial():
    for k, d in [(2, 6), (3, 8), (4, 6), (5, 4), (6, 3)]:
        for cross in (False, True):
            g = tree(k, d, cross)
            paths(g)
            M = design(g)
            assert min(M.mass) > 0 and sum(M.mass) == 1
            A = sp.zeros(g.vertices)
            for j, (i, _, _) in enumerate(g.edges, 1):
                A[i, j] = A[j, i] = sp.Rational(M.strength[j - 1])
            assert line_profile(A, sp.diag(*map(sp.Rational, M.mass)), d).is_zero_matrix
    for k, d, count in [(2, 12, 101), (3, 9, 500), (4, 6, 307)]:
        g = tree(k, d, True, True)
        paths(g)
        M = design(g)
        vectors, num = find_frame(M)
        assert num == count and len(vectors) == d + 1
        print(
            "Diagonal differences",
            k,
            "variables",
            g.size,
            "coordinates",
            num,
            "lower sets of size",
            d + 1,
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions.")
    planar()
    verify_blocks()
    radial()
