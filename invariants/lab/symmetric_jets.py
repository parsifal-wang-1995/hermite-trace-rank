"""Positive samples for optimal two-variable Taylor jets on symmetric matrices.

The central shape is I+x*A+y*B with two rational real symmetric n by n
matrices. A positive diagonal trace-one matrix W gives the sample n*W.
A degree target d uses n=d+1. The rational model and all assertions
returned by plane() are checked exactly. Newton iterations only propose
edge lengths for the final exact linear system.
"""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cached_property
from itertools import pairwise
from math import prod
from pathlib import Path

import mpmath as mp
import sympy as sp


def quadrature(gamma, zero):
    """Positive reciprocal rule on squared slopes, including zero if requested.

    Fit r positive nodes ending in 1 to exponents gamma summing to less
    than one. The number of exact nonconstant moments is 2r-2+int(zero).
    All operations here are numerical and use the caller's precision.
    """
    p = [mp.mpf(v.numerator) / v.denominator for v in gamma]
    if not p or min(p) <= 0 or sum(p) >= 1:
        raise ValueError("Use positive powers of sum below one.")
    coeff = [sum(p) if zero else sum(p) - 1]
    for i, weight in enumerate(p):
        if zero or i:
            coeff.append(mp.mpf(-1))
        coeff.append(1 - weight)
    h = len(coeff) - 2
    t = [mp.sin(mp.pi * j / (2 * (h + 1))) ** 2 for j in range(h + 2)]
    t[-1] = mp.mpf(1)
    # The starting residues are the signed interpolation weights at cosine extrema.
    lam = [
        (-1) ** (j + int(not zero)) * mp.mpf(".5" if j in (0, h + 1) else "1") for j in range(h + 2)
    ]
    tol = mp.sqrt(mp.eps)

    def moment(z, a):
        return mp.matrix(
            [sum(l * x**k for l, x in zip(a, z, strict=True)) for k in range(1, h + 1)]
        )

    def refine(z, a):
        if h == 0:
            return z
        for _ in range(60):
            F = moment(z, a)
            size = mp.norm(F, mp.inf)
            if size < tol:
                return z
            J = mp.matrix(
                [[k * a[j] * z[j] ** (k - 1) for j in range(1, h + 1)] for k in range(1, h + 1)]
            )
            direction = mp.lu_solve(J, F)
            step = mp.mpf(1)
            for _ in range(25):
                next_z = [z[0]] + [z[j + 1] - step * direction[j] for j in range(h)] + [z[-1]]
                if (
                    all(x < y for x, y in pairwise(next_z))
                    and mp.norm(moment(next_z, a), mp.inf) < size
                ):
                    z = next_z
                    break
                step /= 2
            else:
                return None
        return None

    at, step = mp.mpf(0), mp.mpf(1)
    while at < 1:
        target = min(at + step, 1)
        a = [(1 - target) * u + target * v for u, v in zip(lam, coeff, strict=True)]
        result = refine(t, a)
        if result is None:
            step /= 2
            if step < mp.mpf(2) ** -18:
                raise ArithmeticError("Reduce the radial continuation step.")
        else:
            t = result
            at = target
            step *= 2
    i = 2 if zero else 1
    X, Y = t[i::2], t[3 - i :: 2]
    W = [prod(1 - y / x for y in Y) / prod(1 - v / x for v in X if v != x) for x in X]
    return X, W


def shape_matrix(n, edges):
    """Use the fixed real subspace of coordinate reversal and conjugation."""
    U, V = sp.zeros(n), sp.zeros(n)
    odd = n % 2
    center = n // 2
    sq = sp.sqrt(2)
    for i in range(n + odd - 1):
        j = (i + 1) % n
        s = edges[min(i, n - 2 - i) if not odd else min(i, n - 1 - i)]
        if odd and i in (0, n - 1):
            s = s / sq
        U[i, j] = U[j, i] = s
        V[i, j], V[j, i] = sp.I * s, -sp.I * s
    basis = sp.zeros(n)
    if odd:
        basis[0, 0] = 1
    for i in range(center):
        a, b = i + odd, n - 1 - i
        c = 2 * i + odd
        basis[a, c] = basis[b, c] = 1 / sq
        basis[a, c + 1], basis[b, c + 1] = sp.I / sq, -sp.I / sq
    A, B = ((basis.conjugate().T * M * basis).applyfunc(sp.expand) for M in (U, V))
    if not all(m.is_symmetric() and all(v.is_Rational for v in m) for m in (A, B)):
        raise ArithmeticError("Rational real form failed.")
    return A, B


def graph(n):
    """Return the groups of edges, position of the separating bond and radial charges."""
    l = n // 2
    if n % 2 == 0:
        active = [*range(0, l - 2, 2), l - 1]
        charges = [Q(2, n)] * (len(active) - 1) + [Q(1, n)]
        return active, None, charges, n % 4 == 0
    if n % 4 == 3:
        active = [*range(1, l, 2), l]
        return active, 0, [Q(2, n)] * (len(active) - 1) + [Q(1, n)], True
    active = [0, *range(2, l, 2), l]
    return active, 1, [Q(1, n)] + [Q(2, n)] * (len(active) - 2) + [Q(1, n)], False


def _skeleton(n, z, small):
    active, break_at, _, zero = graph(n)
    odd = n % 2
    size = n // 2 + odd
    r = len(active)
    coeff = list(z[: r - 1]) + [mp.mpf(1)]
    masses = list(z[r - 1 :])
    single = small if n % 4 == 1 else mp.mpf(0)
    if zero:
        single = 1 - sum(masses)
    else:
        masses.append(1 - single - sum(masses))
    edges = [small] * size
    if break_at is not None:
        edges[break_at] = small * small
    W = [None] * n

    def reflect(i):
        return (-i) % n if odd else n - 1 - i

    for j, t, mass in zip(active, coeff, masses, strict=True):
        edges[j] = t
        if n % 4 == 1 and j == 0:
            W[1] = W[-1] = single
            W[0] = mass - single
            continue
        members = {j, j + 1, reflect(j), reflect(j + 1)}
        for i in members:
            W[i] = mass / len(members)
    left = W.count(None)
    if left:
        W = [w if w is not None else single / left for w in W]
    return edges, W


def continuant(e, W, h):
    """Matching polynomial and the weighted sum of diagonal cofactors on a path."""
    a, b = [mp.mpf(1)] + [mp.mpf(0)] * h, [mp.mpf(0)] * (h + 1)
    if len(W) == 0:
        return a, b
    c, d = list(a), [W[0]] + [mp.mpf(0)] * h
    for x, s in zip(e, W[1:], strict=True):
        a, b, c, d = (
            c,
            d,
            [c[0]] + [c[j] - x * a[j - 1] for j in range(1, h + 1)],
            [d[0] + s * c[0]] + [d[j] + s * c[j] - x * b[j - 1] for j in range(1, h + 1)],
        )
    return c, d


def _equations(n, z, small):
    h = (n - 1) // 2
    edges, W = _skeleton(n, z, small)
    e = [t * t for t in edges]
    if n % 2:
        e[0] /= 2
    full = e + e[-2::-1]
    D, C = continuant(full[: n - 1], W, h)
    if n % 2:
        P, Q0 = continuant(full[1 : n - 2], W[1:-1], h)
        for j in range(1, h + 1):
            D[j] -= full[-1] * P[j - 1]
            C[j] -= full[-1] * Q0[j - 1]
    target = [1]
    for j in range(1, h + 1):
        target.append(
            sum(((2 - mp.mpf(1) / n) * i - j) * D[i] * target[j - i] for i in range(1, j + 1)) / j
        )
    return tuple(C[i] - target[i] for i in range(1, h + 1))


def propose(n, digits, small):
    """Numerical proposal. It is never used as the positivity certificate."""
    with mp.workdps(digits + 40):
        _, _, gamma, zero = graph(n)
        slopes, masses = quadrature(gamma, zero)
        z = [mp.sqrt(t) for t in slopes[:-1]] + (masses if zero else masses[:-1])
        epsilon = mp.mpf(small)
        if z:
            z = mp.findroot(
                lambda *v: _equations(n, v, epsilon),
                tuple(z),
                tol=mp.mpf(10) ** (-digits - 10),
                maxsteps=25,
            )
        edges, _ = _skeleton(n, z, epsilon)
        return tuple(sp.Rational(mp.nstr(v, digits)) for v in edges)


@dataclass(frozen=True)
class PlaneModel:
    n: int
    edges: tuple
    weights: tuple

    @cached_property
    def shapes(self):
        return shape_matrix(self.n, self.edges)

    @property
    def sample(self):
        return sp.diag(*(self.n * w for w in self.weights))

    def write(self, path):
        A, B = self.shapes
        M = {
            "degree": self.n - 1,
            "A": [list(map(str, r)) for r in A.tolist()],
            "B": [list(map(str, r)) for r in B.tolist()],
            "normalized_weights": list(map(str, self.weights)),
        }
        Path(path).write_text(json.dumps(M, indent=2) + "\n", encoding="utf-8")


def exact_model(n, edges):
    """Certify a rational model by a trace recurrence and a simple spectrum."""
    if n < 2 or len(edges) != (n + 1) // 2:
        raise ValueError("Check matrix size and number of independent edges.")
    edges = tuple(sp.Rational(v) for v in edges)
    if min(edges) <= 0:
        raise ValueError("Use positive edge strengths.")
    A, _ = shape_matrix(n, edges)
    f = A.charpoly()
    if sp.gcd(f.as_poly(), f.as_poly().diff()).degree() > 0:
        raise ArithmeticError("Repeated eigenvalues.")
    h = (n - 1) // 2
    coeff = [sp.Integer(1)]
    lengths = [1] * (n % 2) + [2] * (n // 2)
    powers = sp.eye(n)
    rows = []
    traces = [n]
    square = A * A
    for j in range(h + 1):
        if j:
            powers = powers * square
            traces.append(powers.trace())
            coeff.append(sum(traces[i] * coeff[j - i] for i in range(1, j + 1)) / (2 * j * n))
        diag = powers.diagonal().tolist()[0]
        row = []
        for k in lengths:
            row.append(sum(diag[:k]) / k)
            diag = diag[k:]
        rows.append(row)
    V = sp.Matrix(rows)
    mass = V.inv() * sp.Matrix(coeff)
    if min(mass) <= 0 or sum(mass) != 1 or V * mass != sp.Matrix(coeff):
        raise ArithmeticError("Exact positive moment solution failed.")
    weights = tuple(v / k for v, k in zip(mass, lengths, strict=True) for _ in range(k))
    return PlaneModel(n, edges, weights)


def coefficients(A, B, degree):
    """Matrix coefficients of (I+x*A+y*B)^-1 keyed by bidegree."""
    powers = {(0, 0): sp.eye(A.rows)}
    for h in range(1, degree + 1):
        for i in range(h + 1):
            j = h - i
            C = sp.zeros(A.rows)
            if i:
                C -= A * powers[i - 1, j]
            if j:
                C -= B * powers[i, j - 1]
            powers[i, j] = C
    return powers


def positive(W):
    """Exact Sylvester test."""
    return W.is_symmetric() and all(W[:i, :i].det() > 0 for i in range(1, W.rows + 1))


def fit(model, P, x, y):
    """Return lambda and a rational SPD sample for the jet lambda*P.

    P must be a rational polynomial without constant term, of degree
    strictly below the matrix size. lambda is a positive power of 1/2.
    """
    p = sp.Poly(P, x, y, domain=sp.QQ)
    if p.TC() != 0 or p.total_degree() >= model.n:
        raise ValueError("Use a zero-constant polynomial of degree below n.")
    n = model.n
    powers = coefficients(*model.shapes, n - 1)
    indices = list(powers)
    slots = [(i, j) for i in range(n) for j in range(i, n)]
    V = sp.Matrix([[(1 + (i != j)) * m[i, j] for i, j in slots] for m in powers.values()])
    solve = V.inv()
    base = V * sp.Matrix([model.weights[i] if i == j else 0 for i, j in slots])
    factors = {m: v for m, v in p.terms() if v}
    scale = sp.Integer(1)
    while True:
        # The total Euler derivative of exp(scale*P) gives this triangular recurrence.
        G = {(0, 0): sp.Integer(1)}
        for i, j in indices[1:]:
            G[i, j] = (
                scale
                * sum(
                    (a + b) * v * G[i - a, j - b]
                    for (a, b), v in factors.items()
                    if i >= a and j >= b
                )
                / (i + j)
            )
        series = dict(zip(indices, base, strict=True))
        target = sp.Matrix(
            [
                sum(G[a, b] * series[i - a, j - b] for a, b in indices if a <= i and b <= j)
                for i, j in indices
            ]
        )
        W = sp.zeros(n)
        for (i, j), v in zip(slots, solve * target, strict=True):
            W[i, j] = W[j, i] = v
        if positive(W):
            return scale, n * W
        scale /= 2


SMALL = {
    2: (1,),
    3: (1, 2),
    4: (1, 2),
    5: (2, 1, 4),
    6: (1, 1, 2),
    7: (3, 2, 1, 5),
    8: (1, 5, 2, 8),
    9: (8, 4, 1, 5, 10),
}


def plane(degree):
    """Find a certified rational model at the sharp size, using small integers first."""
    n = degree + 1
    if n < 2:
        raise ValueError("Use degree at least one.")
    if n in SMALL:
        return exact_model(n, SMALL[n])
    for exponent in (2, 3, 4, 6, 8):
        digits = 2 * exponent * n + 28
        try:
            e = propose(n, digits, "1e-" + str(exponent))
        except (ArithmeticError, ValueError):
            continue
        for precision in (n, 2 * n, digits):
            try:
                return exact_model(
                    n, [sp.Rational(round(v * 10**precision), 10**precision) for v in e]
                )
            except (ArithmeticError, ValueError):
                continue
    raise ArithmeticError(
        "No proposal passed exact certification. Try higher precision or smaller coupling."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degree", type=int)
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    model = plane(args.degree)
    print("Symmetric size", model.n, "minimum normalized weight", float(min(model.weights)))
    if args.json:
        model.write(args.json)
