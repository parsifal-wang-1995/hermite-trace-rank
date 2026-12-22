"""Small projections to the full labelled evaluation order, Part XVIII.

Use rational height polynomials in the splitting parameter (known modulo
t^T, T=(k(d-2)+d-1)s). Inputs to the two-entry oracle are J,i,j as in
signed_lattice.py, but the answer is the actual successful coefficient.
The returned coordinate rows together with the unit generate the order
as an algebra. A module presentation uses the returned monomial rows plus
t^conductor O^n. Only the requested height jet enters the reconstruction.

The reconstruction assumes an ordinary homogeneous tangent cone of the
stated degree, smooth projectively, and a common pair depth. It also tests the
finite interpolation constraints on proposed data in the recovered frame.
It does not check consistency of unused answers of the two oracles.
"""

from dataclasses import dataclass
from itertools import combinations
from math import prod

from flint import fmpq, fmpq_mat, fmpq_poly


def constraints(k, d, s):
    """Codimension by positive order of the scaled height correction."""
    if k < 2 or d < 3 or s < 1:
        raise ValueError("Use k>=2, d>=3 and positive integral depth.")
    hilbert = fmpq_poly([1] * (d - 1)) ** k
    return {
        q: int(sum(hilbert[j] for j in range(d + q // s + 1, hilbert.degree() + 1)))
        for q in range(1, (hilbert.degree() - d) * s)
    }


def powers(k, d):
    """All exponent tuples of degree at most d, in degree order."""

    def homogeneous(n, j):
        if n == 1:
            yield (j,)
        else:
            for i in range(j + 1):
                for rest in homogeneous(n - 1, j - i):
                    yield (i, *rest)

    for j in range(d + 1):
        yield from homogeneous(k, j)


def coordinates(k, n, independent, coefficient):
    """Use independent(S) for delta(S)=(|S|-1)s. Return points and query count."""
    base = []
    for i in range(n):
        if independent(frozenset([*base, i])):
            base.append(i)
            if len(base) == k + 1:
                break
    if len(base) != k + 1:
        raise ValueError("No affine frame.")
    U = []
    queries = 0
    for i in range(n):
        if i in base:
            U.append(tuple(fmpq(int(j == i)) for j in base[1:]))
            continue
        row = []
        for j in base[1:]:
            J = frozenset(base) - {j}
            if independent(J | {i}):
                row.append(fmpq(coefficient(J, j, i)))
                queries += 1
            else:
                row.append(fmpq(0))
        U.append(tuple(row))
    if len(set(U)) != n:
        raise ValueError("First positions must be distinct.")
    return U, queries


def monomial(exp, point, diff=()):
    """Evaluation of an arbitrary monomial derivative at a field or polynomial point."""
    e = list(exp)
    factor = 1
    for j in diff:
        factor *= e[j]
        if not factor:
            return 0
        e[j] -= 1
    return factor * prod(x**a for x, a in zip(point, e))


def evaluate(F, point, diff=(), cap=None):
    r = fmpq_poly(0)
    for exp, a in F.items():
        m = monomial(exp, point, diff)
        if m:
            r += a * m if cap is None else a.mul_low(m, cap)
    return r


def leading(U, h, d):
    k = len(U[0])
    terms = list(powers(k, d))
    rows = []
    for x, y in zip(U, h):
        rows.append([monomial(m, x) for m in terms] + [y])
        for i in range(k):
            rows.append([monomial(m, x, (i,)) for m in terms] + [0])
    M, rank = fmpq_mat(rows).rref()
    if rank != len(terms) or any(M[i, i] != 1 for i in range(rank)):
        raise ValueError("No unique polynomial of the required degree.")
    return {m: fmpq_poly(M[i, rank]) for i, m in enumerate(terms) if M[i, rank]}


def index(A):
    """Inertia of an invertible symmetric rational matrix by congruence."""
    a = A.tolist()
    neg = 0
    while a:
        n = len(a)
        pivot = next((j for j in range(n) if a[j][j]), None)
        if pivot is None:
            pair = next(((i, j) for i, j in combinations(range(n), 2) if a[i][j]), None)
            if pair is None:
                raise ValueError("A first Hessian is singular.")
            pivot, j = pair
            a[pivot] = [u + v for u, v in zip(a[pivot], a[j])]
            for row in a:
                row[pivot] += row[j]
        b = a[pivot][pivot]
        neg += int(b < 0)
        remaining = [i for i in range(n) if i != pivot]
        a = [[a[i][j] - a[i][pivot] * a[pivot][j] / b for j in remaining] for i in remaining]
    return neg


def evaluation_basis(U, L):
    """First independent monomials on the labelled points, with evaluation inverse."""
    n = len(U)
    terms = list(powers(len(U[0]), L))
    R = fmpq_mat([[monomial(m, x) for m in terms] for x in U])
    E, rank = R.rref()
    if rank != n:
        raise ValueError("Leading positions fail the interpolation rank test.")
    pivots = []
    for i in range(n):
        pivot = next(j for j in range(len(terms)) if E[i, j])
        pivots.append(pivot)
    inverse = fmpq_mat([[R[i, j] for j in pivots] for i in range(n)]).inv()
    return [terms[j] for j in pivots], inverse


@dataclass
class Reconstruction:
    positions: list
    indices: list
    potential: dict
    basis: list
    conductor: int
    precision: int
    queries: int


def reconstruct(k, d, s, heights, independent, coefficient):
    """Compute a polynomial representative with the required labelled action.

    independent only has to answer the affine test on <=k+1 labels.
    The input heights are fmpq_poly rows in label order and are centered here.
    The potential is in scaled coordinates. The positions are on the original
    disk in the chosen frame, accurate modulo the ordinary conductor.
    """
    n = (d - 1) ** k
    L = k * (d - 2)
    c = s * L
    T = (L + d - 1) * s
    if k < 2 or d < 3 or s < 1 or len(heights) != n:
        raise ValueError("Use k>=2, d>=3, s>=1 and (d-1)^k heights.")
    h = [(z - heights[0]).truncate(T) for z in heights]
    if any(z.truncate(d * s) for z in h) or not any(z[d * s] for z in h):
        raise ValueError("Wrong first height separation.")
    U, queries = coordinates(k, n, independent, coefficient)
    F = leading(U, [z[d * s] for z in h], d)
    basis, M = evaluation_basis(U, L)
    I = []
    inv = []
    for x in U:
        A = fmpq_mat([[evaluate(F, x, (i, j))[0] for j in range(k)] for i in range(k)])
        I.append(index(A))
        inv.append(A.inv())
    points = [[fmpq_poly(x) for x in u] for u in U]
    t = fmpq_poly([0, 1])
    for q in range(1, (L - 1) * s):
        residual = [z[d * s + q] - evaluate(F, x, (), q + 1)[q] for z, x in zip(h, points)]
        delta = (M * fmpq_mat(n, 1, residual)).entries()
        for m, a in zip(basis, delta):
            if a:
                if sum(m) > d + q // s:
                    raise ValueError(f"Interpolation obstruction at scaled order {q}.")
                F[m] = F.get(m, fmpq_poly(0)) + a * t**q
        for i, x in enumerate(points):
            gradient = [evaluate(F, x, (j,), q + 1)[q] for j in range(k)]
            step = (inv[i] * fmpq_mat(k, 1, gradient)).entries()
            points[i] = [xi - zi * t**q for xi, zi in zip(x, step)]
    points = [[v * t**s for v in x] for x in points]
    rows = [[monomial(m, x).truncate(c) for x in points] for m in basis]
    return Reconstruction(points, I, F, rows, c, T, queries)
