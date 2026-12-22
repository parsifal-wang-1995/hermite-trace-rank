"""Rational symmetric covariance models on trees for two families of Taylor coefficients.

tree(k,d) covers every monomial of degree at most d.
tree(k,d,cross=True) covers product(1+alpha_i) <= d+1.
All materialized shape matrices are symmetric. The baseline sample is n*W,
where W is diagonal with trace one. Use the compact tree format to avoid
allocating a matrix of dimension 2^k times the number of vertices.
"""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache, cached_property
from math import isqrt
from pathlib import Path

import mpmath as mp
import sympy as sp
from symmetric_jets import quadrature


def support(k, d, cross):
    """Generate all desired exponent vectors."""
    if not k:
        yield ()
        return
    for j in range(d + 1):
        q = (d + 1) // (j + 1) - 1 if cross else d - j
        yield from ((j, *rest) for rest in support(k - 1, q, cross))


def split(alpha, d, cross):
    k = len(alpha)
    if cross:
        mask = sum(1 << j for j in range(0, d.bit_length(), 2))
        left = tuple(x & mask for x in alpha)
    else:
        r = k // 2
        q = 1 + isqrt(d)
        left = (*alpha[:r], *(0 for _ in range(r)))
        if k % 2:
            left = (*left, alpha[-1] // q * q)
    right = tuple(x - y for x, y in zip(alpha, left, strict=True))
    return left, right


@cache
def alphabet(k):
    """Signed permutations I and exterior multiplication minus contraction."""
    size = 2 ** (k - 1)
    G = [sp.SparseMatrix.eye(size)]
    for i in range(k - 1):
        bit = 1 << i
        entries = {
            (m ^ bit, m): (-1) ** ((m & (bit - 1)).bit_count() + int(bool(m & bit)))
            for m in range(size)
        }
        G.append(sp.SparseMatrix(size, size, entries))
    return G


@cache
def block(k, label, side, j):
    """The coefficient of x_j in an integral edge block of norm 25*|x|."""
    gamma = alphabet(k)
    g = gamma[label].T * gamma[j]
    r = g.rows
    D = 5 * sp.SparseMatrix.eye(2 * r)
    D[0, 0] = D[r, r] = 3
    D[0, r], D[r, 0] = -4 * side, 4 * side
    return sp.ImmutableSparseMatrix(D * sp.diag(g, g, cls=sp.SparseMatrix) * D)


@dataclass(frozen=True)
class Tree:
    k: int
    degree: int
    cross: bool
    reserve: bool
    edges: tuple
    witnesses: dict

    @property
    def vertices(self):
        return len(self.edges) + 1

    @property
    def size(self):
        return self.vertices * (1 << self.k)

    def long_path(self):
        left, right = self.witnesses[(self.degree,) + (0,) * (self.k - 1)]

        def up(v):
            while v:
                yield v
                v = self.edges[v - 1][0]

        return (*up(left), *reversed(tuple(up(right))))

    def matching(self):
        """Edge numbers are child vertex numbers starting at one."""
        h = self.degree // 2
        if self.reserve:
            return tuple(range(self.vertices - 2 * h + 1, self.vertices, 2))
        return self.long_path()[: 2 * h : 2]

    @property
    def core(self):
        """Number of scalar coordinates before the optional final arm."""
        return (self.vertices - (self.degree // 2 * 2 if self.reserve else 0)) * (1 << self.k)


def tree(k, d, cross=False, reserve=False):
    """Prefix trees, joined at vertex zero. Labels and coordinates start at zero."""
    if k < 2 or d < 1:
        raise ValueError("Use k>=2 and d>=1.")
    order = list(range(k))
    if k % 2 and not cross:
        order = [k - 1, *range(k - 1)]
    edges = []
    lookup = {}

    def insert(side, counts):
        v = 0
        for j in order:
            for _ in range(counts[j]):
                key = v, j, side
                if key not in lookup:
                    edges.append(key)
                    lookup[key] = len(edges)
                v = lookup[key]
        return v

    witnesses = {}
    for alpha in support(k, d, cross):
        left, right = split(alpha, d, cross)
        witnesses[alpha] = (insert(1, left), insert(-1, right))
    if reserve:
        v = 0
        for _ in range(2 * (d // 2)):
            edges.append((v, 0, 1))
            v = len(edges)
    return Tree(k, d, cross, reserve, tuple(edges), witnesses)


def radial_rows(graph, strength):
    """Diagonal resolvent coefficients by two passes of the rooted tree.

    Each row is a power series in t=|x|^2. Messages exclude the edge
    along which they are sent. Leaf messages are the series 1.
    """
    n, h = graph.vertices, graph.degree // 2

    def inverse(s):
        out = [Q(1)]
        for j in range(1, h + 1):
            out.append(sum(v * r for v, r in zip(s[:j], reversed(out), strict=True)))
        return out

    subtotal = [[Q(0)] * h for _ in range(n)]

    def change(v, u, c):
        for j in range(h):
            v[j] += c * u[j]

    for v in range(n - 1, 0, -1):
        p = graph.edges[v - 1][0]
        change(subtotal[p], inverse(subtotal[v]), strength[v - 1] ** 2)
    rows = [inverse(subtotal[0])]
    for v, (p, _, _) in enumerate(graph.edges, 1):
        c = strength[v - 1] ** 2
        rest = subtotal[p].copy()
        change(rest, inverse(subtotal[v]), -c)
        change(subtotal[v], inverse(rest), c)
        rows.append(inverse(subtotal[v]))
    return rows


def target(rows):
    """The normalized inverse determinant, from the ordinary trace."""
    n = len(rows)
    tr = [sum(v) for v in zip(*rows, strict=True)]
    B = [Q(1)]
    for j in range(1, len(tr)):
        B.append(sum(tr[i] * B[j - i] for i in range(1, j + 1)) / (2 * j * n))
    return B


@dataclass(frozen=True)
class TreeModel:
    graph: Tree
    strength: tuple
    mass: tuple

    @cached_property
    def shapes(self):
        """Materialize the k rational symmetric matrices, omitting the identity."""
        out = []
        k, n = self.graph.k, self.graph.size
        q = 1 << k
        for j in range(k):
            entries = {}
            for i, (v, label, side) in enumerate(self.graph.edges, 1):
                factor = sp.Rational(self.strength[i - 1]) / 25
                for (a, b), c in block(k, label, side, j).todok().items():
                    u, w = v * q + a, i * q + b
                    entries[u, w] = entries[w, u] = factor * c
            out.append(sp.ImmutableSparseMatrix(n, n, entries))
        return tuple(out)

    @property
    def sample_diagonal(self):
        return tuple(self.graph.vertices * p for p in self.mass for _ in range(1 << self.graph.k))

    def write(self, path):
        data = {
            "k": self.graph.k,
            "degree": self.graph.degree,
            "cross": self.graph.cross,
            "reserve": self.graph.reserve,
            "size": self.graph.size,
            "edges": self.graph.edges,
            "strength": list(map(str, self.strength)),
            "vertex_mass": list(map(str, self.mass)),
        }
        Path(path).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def exact_model(graph, strength):
    """Check radial matching and solve for the positive weights exactly."""
    n = graph.vertices
    if len(strength) + 1 != n or min(strength) <= 0:
        raise ValueError("One positive strength per edge.")
    strength = tuple(map(Q, strength))
    pairs = [(graph.edges[i - 1][0], i) for i in graph.matching()]
    used = {i for S in pairs for i in S}
    rest = tuple(i for i in range(n) if i not in used)
    if len(used) != 2 * len(pairs) or not rest:
        raise ArithmeticError("Not a partial matching.")
    groups = [*pairs, rest]
    rows = radial_rows(graph, strength)
    B = target(rows)
    V = sp.Matrix(
        [[sum(rows[i][j] for i in group) / len(group) for group in groups] for j in range(len(B))]
    )
    mass = V.inv() * sp.Matrix(B)
    if min(mass) <= 0 or sum(mass) != 1:
        raise ArithmeticError("Nonpositive sample.")
    weights = [None] * n
    for group, value in zip(groups, mass, strict=True):
        for i in group:
            weights[i] = Q(int(value.p), int(value.q)) / len(group)
    if [
        sum(w * y for w, y in zip(weights, col, strict=True)) for col in zip(*rows, strict=True)
    ] != B:
        raise ArithmeticError("Failed exact moment test.")
    return TreeModel(graph, strength, tuple(weights))


def design(graph):
    edges = graph.matching()
    if not edges:
        return exact_model(graph, [Q(1)] * len(graph.edges))
    with mp.workdps(40 + graph.degree * 3):
        x, _ = quadrature([Q(1, graph.vertices)] * len(edges), True)
        for digits in (3, 6, 12, 25, 40 + graph.degree):
            strength = [Q(1, 10**digits)] * len(graph.edges)
            for i, p in zip(edges, x, strict=True):
                strength[i - 1] = Q(int(mp.nint(mp.sqrt(p) * 10**digits)), 10**digits)
            try:
                return exact_model(graph, strength)
            except (ArithmeticError, ValueError):
                continue
    raise ArithmeticError("Increase radial precision or decrease the coupling.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("degree", type=int)
    parser.add_argument("--cross", action="store_true")
    parser.add_argument(
        "--reserve",
        action="store_true",
        help="keep the sample scalar on all original vertices for diagonal compression",
    )
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    graph = tree(args.k, args.degree, args.cross, args.reserve)
    model = design(graph)
    print(
        "Vertices",
        graph.vertices,
        "matrix size",
        graph.size,
        "monomials",
        len(graph.witnesses),
        "minimum vertex mass",
        float(min(model.mass)),
    )
    if args.json:
        model.write(args.json)
