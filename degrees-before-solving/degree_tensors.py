"""Small exact instances of the tensor constructions in the note.

The polygon routines use lattice intervals and plane polygons, including
points and segments. A polynomial is a dictionary {exponent_tuple: integer}.
Matrices use the monomial basis. Coefficients may be negative.
"""

from __future__ import annotations

from collections import Counter
from itertools import combinations, product
from math import exp, log
from operator import index

import sympy as sp
from sympy.matrices.normalforms import smith_normal_form


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def cross(a, b, p):
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def hull(points):
    """Vertices in counterclockwise order in dimension two."""
    vertices = sorted({tuple(index(i) for i in a) for a in points})
    if not vertices or len({len(a) for a in vertices}) != 1:
        raise ValueError("Supply a nonempty set of exponents of a common dimension")
    if len(vertices[0]) not in (1, 2):
        raise ValueError("This lattice point implementation uses one or two variables")
    if len(vertices) < 3:
        return tuple(vertices)
    if len(vertices[0]) == 1:
        return vertices[0], vertices[-1]

    def half(path):
        chain = []
        for v in path:
            while len(chain) > 1 and cross(chain[-2], chain[-1], v) <= 0:
                chain.pop()
            chain.append(v)
        return chain[:-1]

    return tuple(half(vertices) + half(reversed(vertices)))


def lattice(points, interior=False):
    """All lattice points. Interior means ambient interior."""
    v = hull(points)
    box = [range(min(row), max(row) + 1) for row in zip(*v)]
    if len(box) == 1:
        return tuple(t for t in product(*box) if not interior or t not in v)
    if len(v) == 1:
        return () if interior else v
    edges = list(zip(v, v[1:] + v[:1]))
    return tuple(
        p
        for p in product(*box)
        if all(cross(a, b, p) >= int(interior) for a, b in edges)
    )


def minkowski(*polytopes):
    if not polytopes:
        raise ValueError("For the empty sum supply the singleton origin")
    out = hull(polytopes[0])
    for P in polytopes[1:]:
        out = hull(add(a, b) for a, b in product(out, hull(P)))
    return out


def dilation(P, k):
    return hull(tuple(index(k) * x for x in a) for a in P)


def mixed_lattice(*polytopes):
    """The alternating lattice-point formula for normalized mixed volume."""
    n = len(polytopes)
    if n not in (1, 2):
        raise ValueError("Supply one interval or two polygons")
    origin = ((0,) * n,)
    return sum(
        (-1) ** (n - k) * len(lattice(minkowski(origin, *family)))
        for k in range(n + 1)
        for family in combinations(polytopes, k)
    )


def multiply(f, g):
    out = Counter()
    for (a, c), (b, d) in product(f.items(), g.items()):
        out[add(a, b)] += c * d
    return {a: c for a, c in out.items() if c}


def _columns(rows, blocks):
    """Assemble columns x^b f in a prescribed subset of the target rows."""
    location = {r: i for i, r in enumerate(rows)}
    entries = {}
    j = 0
    for f, translations in blocks:
        for b in translations:
            for a, c in f.items():
                r = location.get(add(a, b))
                if r is not None and c:
                    entries[r, j] = index(c)
            j += 1
    return sp.MutableSparseMatrix(len(rows), j, entries)


def boundary_matrix(forms, Q, u, j=1, polytopes=None, jacobian=False):
    """Matrix for loss at the toric boundary, or the combined smoothness test.

    The default uses powers j of a monomial supported in the interior of Q.
    For jacobian=True use the product of that monomial with the logarithmic
    Jacobian, retaining all the target rows. Build over Z before reducing.
    """
    n = len(forms)
    if n not in (1, 2) or index(j) < 1:
        raise ValueError("Use one or two equations and a positive integer j")
    P = tuple(map(hull, forms if polytopes is None else polytopes))
    if len(P) != n or len(u) != n or u not in lattice(Q, interior=True):
        raise ValueError(
            "A full-dimensional auxiliary polytope and interior point are required"
        )
    if any(not set(f).issubset(lattice(B)) for f, B in zip(forms, P)):
        raise ValueError(
            "Each prescribed polytope must contain the corresponding support"
        )
    D = minkowski(*P)
    extra = dilation(Q, j)
    if jacobian:
        if j != 1:
            raise ValueError("The combined test uses j=1")
        extra = minkowski(Q, D)
    rows = lattice(minkowski(D, extra))
    blocks = [
        (f, lattice(minkowski(extra, *P[:i], *P[i + 1 :]))) for i, f in enumerate(forms)
    ]
    if jacobian:
        # Coefficients of x^u det(x_j df_i/dx_j), by multilinearity in rows.
        jac = Counter()
        for terms in product(*[f.items() for f in forms]):
            powers, coeffs = zip(*terms)
            a = u
            for b in powers:
                a = add(a, b)
            jac[a] += int(sp.Matrix(powers).det()) * int(sp.prod(coeffs))
        blocks.append((jac, lattice(D)))
    else:
        # Eliminate the coordinate columns supplied by (x^u)^j L(D).
        removed = {add(tuple(j * t for t in u), b) for b in lattice(D)}
        rows = tuple(a for a in rows if a not in removed)
    return _columns(rows, blocks)


def smith_factors(matrix):
    """Positive nonzero Smith factors. Their count is the geometric rank."""
    diag = smith_normal_form(matrix, domain=sp.ZZ)
    return tuple(abs(int(diag[i, i])) for i in range(min(diag.shape)) if diag[i, i])


def residue_rank(factors, prime):
    if not sp.isprime(prime):
        raise ValueError("A prime is required")
    return sum(a % prime != 0 for a in factors)


def smith_orders_mod(M, prime, precision):
    """Smith orders truncated at precision, computed over Z / prime**precision.

    A returned value equal to precision is a lower bound, including the
    possibility of a zero invariant factor. All smaller values are exact.
    """
    p, k = index(prime), index(precision)
    if not sp.isprime(p) or k <= 0:
        raise ValueError("Use a prime and a positive precision")
    h = p**k
    A = [[index(c) % h for c in row] for row in M.tolist()]
    r, c = M.shape
    orders = []
    for level in range(k):
        while A and A[0]:
            pos = next(
                ((i, j) for i, row in enumerate(A) for j, z in enumerate(row) if z % p),
                None,
            )
            if pos is None:
                break
            i, j = pos
            pivot = A.pop(i)
            inv = pow(pivot.pop(j), -1, h)
            for row in A:
                multiple = (row.pop(j) * inv) % h
                if multiple:
                    row[:] = [(u - multiple * v) % h for u, v in zip(row, pivot)]
            orders.append(level)
        A = [[v // p for v in row] for row in A]
        h //= p
    return tuple(orders + [k] * (min(r, c) - len(orders)))


def graph_matrix(anchor, *spaces):
    """Multiply the lattice monomials in anchor by one generator per space."""
    columns = []
    for forms in product(*spaces):
        f = {(0,) * len(anchor[0]): 1}
        for g in forms:
            f = multiply(f, g)
        columns.append((f, lattice(anchor)))
    target = minkowski(anchor, *[hull(a for f in V for a in f) for V in spaces])
    rows = lattice(target)
    return _columns(rows, columns)


def full_row_rank_by_pivots(M):
    """Return a rank proof if the distinct leading row indices cover every row."""
    top = {}
    for (i, j), c in M.todok().items():
        if c:
            top[j] = max(top.get(j, -1), i)
    if len(set(top.values())) == M.rows:
        return M.rows
    return M.rank()


def word_counts(supports, repetitions):
    """Exact counts of words grouped by summed exponent and by additive cost.

    supports[i] maps exponent tuples to integral costs, such as p-adic orders.
    Repetitions are the individual word lengths, not just the scale N.
    """
    zero = (0,) * len(next(iter(supports[0])))
    counts = Counter({(zero, 0): 1})
    for A, r in zip(supports, repetitions, strict=True):
        if r < 0:
            raise ValueError("Use nonnegative repetitions")
        for _ in range(index(r)):
            new = Counter()
            for (b, h), m in counts.items():
                for a, cost in A.items():
                    new[add(b, a), h + index(cost)] += m
            counts = new
    return counts


def placed_value(counts, inner_width, price=0.0):
    """Compute exp(Pi) numerically from a finite integer word table.

    The outer width is 1. For p-adic orders as costs use price=lambda*log(p).
    This numerical routine is separate from the exact certificates.
    """
    if not 0 <= inner_width <= 1 or price < 0:
        raise ValueError("Use a width in [0,1] and a nonnegative price")
    blocks = {}
    for (point, cost), count in counts.items():
        blocks.setdefault(point, []).append((cost, count))
    result = 0.0
    for block in blocks.values():
        if inner_width == 0:
            result += exp(-price * min(v for v, _ in block))
        else:
            logs = [inner_width * log(c) - price * v for v, c in block]
            largest = max(logs)
            result += exp(
                largest
                + inner_width * log(sum(exp((v - largest) / inner_width) for v in logs))
            )
    return result
