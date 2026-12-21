"""Exact tropical intersections, leading matrices and inverse lattice queries.

Matrices of lattice generators use columns. Class arithmetic uses
rational coordinates in that basis modulo one. Test routines consume
only aggregate answers in each inversion.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, lcm, prod
from random import Random

from placed import Radical
from sparse_images import difference, mixed_volume
from sympy import I, Matrix, diag, expand, sqrt
from sympy.matrices.normalforms import hermite_normal_form


def mixed_points(terms):
    """List every transverse point and its active pairs, in the min convention."""
    n = len(terms)
    found = {}
    for edges in product(*(combinations(range(len(s)), 2) for s in terms)):
        A = Matrix(
            [
                difference(row[j][0], row[i][0])
                for row, (i, j) in zip(terms, edges, strict=True)
            ]
        )
        if A.det() == 0:
            continue
        p = A.inv() * Matrix(
            [row[i][1] - row[j][1] for row, (i, j) in zip(terms, edges, strict=True)]
        )
        for s, pair in zip(terms, edges, strict=True):
            costs = [t + Matrix(a).dot(p) for a, t in s]
            if tuple(i for i, c in enumerate(costs) if c == min(costs)) != pair:
                break
        else:
            assert tuple(p) not in found
            found[tuple(p)] = (edges, A.T)
    s = len({a for row in terms for a, _ in row})
    assert len(found) <= min(comb(s - 1, n), prod(len(row) - 1 for row in terms))
    return found


def pivot(terms, points):
    """Exhibit the triangular unit minor of the tensor of edge differences."""
    n = len(terms)
    if not points:
        return
    for t in range(1, len(points) * n * n + 3):
        v = Matrix([t**k for k in range(n)])
        c = {p: L.inv() * v for p, (_, L) in points.items()}
        if all(all(x != 0 for x in y) for y in c.values()):
            break
    else:
        raise ArithmeticError("A generic direction was not found")
    roots = sorted(points, key=lambda p: v.dot(Matrix(p)))
    words = [
        tuple(
            pair[int(bool(q < 0))] for pair, q in zip(points[p][0], c[p], strict=True)
        )
        for p in roots
    ]

    def sign(p, w):
        return prod(
            int(i == a) - int(i == b) for i, (a, b) in zip(w, points[p][0], strict=True)
        )

    A = Matrix([[sign(p, w) for w in words] for p in roots])
    assert A.is_lower and abs(A.det()) == 1
    return A


def inertia(G):
    """Rational congruence reduction of a symmetric matrix."""
    seq = []
    G = Matrix(G)
    assert G == G.T
    while not G.is_zero_matrix:
        h = next((j for j in range(G.rows) if G[j, j]), None)
        if h is None:
            i, j = next((i, j) for i in range(G.rows) for j in range(i) if G[i, j])
            G.row_op(i, lambda x, k, G=G, j=j: x + G[j, k])
            G.col_op(i, lambda x, k, G=G, j=j: x + G[k, j])
            h = i
        G.row_swap(0, h)
        G.col_swap(0, h)
        d = G[0, 0]
        assert d.is_Rational
        seq.append(1 if d > 0 else -1)
        G = G[1:, 1:] - G[1:, 0] * G[0, 1:] / d
    return sum(seq)


def content(M):
    return tuple(tuple(map(int, row)) for row in M.tolist())


def matrix_class(M):
    return content(hermite_normal_form(M))


def as_cols(A):
    return tuple(tuple(map(int, row)) for row in A.T.tolist())


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def mul(n, x):
    return tuple(n * a for a in x)


@lru_cache(maxsize=65536)
def _residue(inverse, b):
    return tuple(sum(s * t for s, t in zip(row, b, strict=True)) % 1 for row in inverse)


@dataclass(frozen=True)
class Block:
    """Right side sign bits use zero for positive, one for negative."""

    lattice: tuple
    signs: tuple

    def __post_init__(self):
        H = Matrix(self.lattice)
        assert H.is_square and H.rows == len(self.signs)
        Hinv = H.inv()
        object.__setattr__(self, "index", abs(int(H.det())))
        inverse = tuple(tuple(map(Fraction, row)) for row in Hinv.tolist())
        object.__setattr__(self, "inverse", inverse)
        object.__setattr__(
            self, "exponent", lcm(*(a.denominator for row in inverse for a in row))
        )

    def cls(self, b):
        return _residue(self.inverse, b)

    def signed(self, c):
        if any(v.denominator > 2 for v in c):
            return 0
        return (-1) ** sum(int(2 * v) * w for v, w in zip(c, self.signs, strict=True))

    def scores(self, B):
        classes = {self.cls(tuple(w)) for w in B}
        return len(classes), sum(map(self.signed, classes))


class Readings:
    def __init__(self, blocks):
        self.blocks = blocks

    def rank(self, B):
        return sum(L.scores(B)[0] for L in self.blocks)

    def signature(self, B):
        return sum(L.scores(B)[1] for L in self.blocks)

    def placed(self, B):
        """Trace coefficients of a site 1/q with 2^q > max(index)^2."""
        ans = Counter()
        for L in self.blocks:
            n = L.scores(B)[0]
            if n:
                ans[Fraction(n, L.index)] += L.index
        return ans


def grid_example():
    terms = [
        [((0, 0), 0), ((1, 0), 0), ((3, 0), 2)],
        [((0, 0), 0), ((0, 2), 0), ((0, 5), 3)],
    ]
    points = mixed_points(terms)
    assert len(points) == 4
    assert sorted(abs(int(L.det())) for _, L in points.values()) == [2, 3, 4, 6]
    assert mixed_volume([[a for a, _ in s] for s in terms]) == 15
    minor = pivot(terms, points)
    assert abs(minor.det()) == 1
    # Construct the actual leading columns, using cube roots of unity.
    z = (-1 + I * sqrt(3)) / 2
    roots = {1: [1], 2: [1, -1], 3: [1, z, z.conjugate()]}
    grids = {(1, 1): (4, 4), (2, 1): (6, 6), (2, 2): (12, 9), (2, 3): (15, 9)}
    for sign in [0, 1]:
        data = Readings(
            [
                Block(content(diag(i, j)), (0, sign * int(j == 2)))
                for i, j in product((1, 2), (2, 3))
            ]
        )
        for (a, b), (rk, sig) in grids.items():
            B = list(product(range(a), range(b)))
            cols = []
            for u, v in ((1, 2), (1, 3), (2, 2), (2, 3)):
                beta = [I, -I] if sign and v == 2 else roots[v]
                a0 = Matrix([1, -1, 0] if u == 1 else [0, 1, -1])
                b0 = Matrix([1, -1, 0] if v == 2 else [0, 1, -1])
                for x, y in product(roots[u], beta):
                    cols.append(
                        [r * s * (x**i * y**j) for r, s, (i, j) in product(a0, b0, B)]
                    )
            M = Matrix(cols).T.applyfunc(expand)
            assert M.rank() == rk == data.rank(B)
            T = (M * M.T).applyfunc(expand)
            assert inertia(T) == data.signature(B)
            if not sign:
                assert data.signature(B) == sig
            if a == 2 and b == 3:
                assert data.signature(B) == (3 if sign else 9)
    print(
        "four cell tensors, one unit triangular minor, ranks 4/6/12/15, real counts 9 and 3 OK"
    )


def candidates(D):
    for a in range(1, D + 1):
        for d in range(1, D // a + 1):
            for b in range(a):
                yield Block(((a, b), (0, d)), (0, 0))


def contained(L, T):
    return all(not any(L.cls(b)) for b in as_cols(Matrix(T.lattice)))


def subsets(A):
    return (S for k in range(len(A) + 1) for S in combinations(A, k))


def gain_sum(b, U, read):
    ans = 0
    for S in subsets(U):
        B = [plus(b, x) for x in S]
        ans += (-1) ** len(S) * (read(B + [b]) - read(B))
    return ans


def ordinary_inverse(D, read):
    result = Counter()
    for T in sorted(candidates(D), key=lambda L: L.index):
        k = gain_sum((0, 0), as_cols(Matrix(T.lattice)), read)
        k -= sum(v for L, v in result.items() if contained(L, T))
        assert k >= 0
        if k:
            result[T] = k
    return result


def placed_inverse(D, read):
    """Only pairs are used. Recover the index first, then descend in exponent."""
    result = Counter()
    for T in sorted(candidates(D), key=lambda L: (-L.index, -L.exponent)):
        vec = next(
            (
                v
                for v in product(*[range(T.exponent) for _ in range(2)])
                if matrix_class(diag(T.exponent, T.exponent).row_join(Matrix(v)))
                == T.lattice
            ),
            None,
        )
        assert vec is not None
        b = [(0, 0), vec]
        ratio = Fraction(1, T.index)
        # We may subtract all recovered classes, including those at this index.
        k = read(b)[ratio]
        for L, v in result.items():
            if Fraction(L.scores(b)[0], L.index) == ratio:
                k -= v * L.index
        assert k >= 0 and k % T.index == 0
        if k:
            result[T] = k // T.index
    return result


def signed_inverse(lattices, read):
    """Fourier inversion in the two-torsion of each two-dimensional quotient."""
    result = Counter()
    for T, count in sorted(lattices.items(), key=lambda z: z[0].index):
        H = Matrix(T.lattice)
        U, V = as_cols(H)
        chars = {(0, 0): count}
        for a, b in [(1, 0), (0, 1), (1, 1)]:
            w = plus(mul(a, U), mul(b, V))
            if any(x % 2 for x in w):
                continue
            p = tuple(x // 2 for x in w)
            rest = V if a else U
            s = gain_sum(p, [rest], read)
            for (L, chi), multiplicity in result.items():
                if contained(L, T):
                    s -= multiplicity * Block(L.lattice, chi).signed(L.cls(p))
            chars[a, b] = s
        found = set()
        for chi in product(range(2), repeat=2):
            table = tuple((-1) ** (i * chi[0] + j * chi[1]) for i, j in chars)
            if table in found:
                continue
            found.add(table)
            c = sum(x * y for x, y in zip(table, chars.values(), strict=True))
            assert c >= 0 and c % len(table) == 0
            if c:
                result[T, chi] = c // len(table)
        assert sum(v for (L, _), v in result.items() if L == T) == count
    return result


def recovery_tests():
    rng = Random(104)
    pool = list(candidates(6))
    sample = [
        Block(L.lattice, (rng.randrange(2), rng.randrange(2)))
        for L in rng.choices(pool, k=51)
    ]
    known = Readings(sample)
    truth = Counter(Block(L.lattice, (0, 0)) for L in sample)
    assert ordinary_inverse(6, known.rank) == truth
    assert placed_inverse(6, known.placed) == truth
    signs = signed_inverse(truth, known.signature)

    def key(L):
        H = Matrix(L.lattice)
        return (
            L.lattice,
            tuple(
                L.signed((Fraction(i, 2), Fraction(j, 2)))
                for i, j in product(range(2), repeat=2)
                if all(int(x) % 2 == 0 for x in H * Matrix([i, j]))
            ),
        )

    reconstructed = Counter()
    for (L, sg), k in signs.items():
        reconstructed[key(Block(L.lattice, sg))] += k
    assert reconstructed == Counter(key(L) for L in sample)
    print(
        "51 hidden blocks reconstructed by triples of ranks and pairs of placed and signed probes OK"
    )


def small_witness(p=3):
    def swap(L):
        return Block((L.lattice[1], L.lattice[0]), (0, 0))

    shared = [Block(((1, 0), (a * p, p * p)), (0, 0)) for a in range(p)]
    one = Block(((1, 0), (0, p)), (0, 0))
    last = Block(((p, 0), (0, p**2)), (0, 0))
    A = shared + [swap(one)] + p * [swap(last)]
    B = list(map(swap, A))
    assert sum(L.index for L in A) == sum(L.index for L in B) == 111
    x, y = Readings(A), Readings(B)
    for w in product(range(p * p), repeat=2):
        assert x.signature([w]) == y.signature([w])
        assert x.placed([w]) == y.placed([w])
        assert x.rank([(0, 0), w]) == y.rank([(0, 0), w])
    base = [(0, 0), (1, 0)]
    assert x.placed(base) != y.placed(base)
    mid = Radical(
        [(1, L.index * L.scores(base)[0]) for L in A]
        + [(-1, L.index * L.scores(base)[0]) for L in B]
    )
    assert mid.sign() == -1
    assert x.rank(base + [(0, 3)]) != y.rank(base + [(0, 3)]) or any(
        x.rank([(0, 0), a, b]) != y.rank([(0, 0), a, b])
        for a, b in combinations(product(range(3), repeat=2), 2)
    )
    print(
        "7 vs 7 blocks, degree 111, 81 displacement tests, pair of placed values differs OK"
    )


def flags(n, p=3):
    """All coordinate flags and their lifts, with the signs of the flags.

    For a fixed type and coordinate flag, the column-echelon lifts have
    pivot p^alpha_j in column j. Entry i>j is a multiple of p^(alpha_j+1)
    reduced modulo p^alpha_i.
    """
    assert n >= 2
    types = list(combinations(range(n + 1), n))

    def signed(alpha):
        offsets = list(combinations(range(n), 2))
        widths = [p ** (alpha[i] - alpha[j] - 1) for j, i in offsets]
        terms = {}
        for seq in product(*(range(w) for w in widths)):
            matrix = diag(*(p**a for a in alpha))
            for (j, i), k in zip(offsets, seq, strict=True):
                matrix[i, j] = k * p ** (alpha[j] + 1)
            for perm in permutations(range(n)):
                parity = sum(perm[j] > perm[i] for j, i in offsets)
                key = matrix_class(matrix[list(perm), :])
                assert key not in terms
                terms[key] = (-1) ** parity
        return [(Block(key, (0,) * n), w) for key, w in terms.items()]

    signed_lists = [signed(t) for t in types]
    assert all(sum(k for _, k in a) == 0 for a in signed_lists)

    def contains(L, gen):
        return all(not any(L.cls(b)) for b in gen)

    def queries(gen):
        return [sum(k for L, k in a if contains(L, gen)) for a in signed_lists]

    tests = [queries(as_cols(diag(*(p**b for b in t)))) for t in types if t[-1] == n]
    coefs = Matrix(tests).nullspace()[0]
    k = lcm(*(x.q for x in coefs))
    coefs = [int(k * x) for x in coefs]
    weighted = [
        (L, i * j) for i, a in zip(coefs, signed_lists, strict=True) for L, j in a
    ]
    pos = sum(w for L, w in weighted if w > 0)
    assert (
        pos > 0
        and sum(w for _, w in weighted) == sum(L.index * w for L, w in weighted) == 0
    )
    rng = Random(n)
    for _ in range(100):
        W = [
            tuple(p ** (rng.randrange(n + 1)) * rng.randint(-4, 4) for _ in range(n))
            for _ in range(n - 1)
        ]
        assert not any(queries(W[:-1]))
        assert sum(x * y for x, y in zip(queries(W), coefs, strict=True)) == 0
        assert sum(L.scores(W)[1] * w for L, w in weighted) == 0
        B = W + [(0,) * n]
        assert sum(L.scores(B)[0] * w for L, w in weighted) == 0
        match = Counter()
        for L, w in weighted:
            match[L.index, L.scores(W)[0]] += w
        assert all(x == 0 for x in match.values())
    print(
        f"n={n}, p={p}, flag coefficients {coefs}, {pos} blocks per side, lower tests OK"
    )


def random_cells(runs):
    rng = Random(2718)
    total = 0
    for i in range(runs):
        n = rng.randrange(2, 4)
        points = []
        while len(points) < n + 2:
            pt = tuple(rng.randint(-4, 4) for _ in range(n))
            if pt not in points:
                points.append(pt)
        rows = [[(a, rng.randrange(-(10**6), 10**6)) for a in points] for _ in range(n)]
        cells = mixed_points(rows)
        total += len(cells)
        pivot(rows, cells)
    print(
        f"{runs} common-support systems, {total} transverse roots, sharp bound and pivots OK"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    grid_example()
    recovery_tests()
    small_witness()
    flags(2)
    if args.extended:
        flags(3)
    random_cells(20 if args.extended else 4)


if __name__ == "__main__":
    main()
