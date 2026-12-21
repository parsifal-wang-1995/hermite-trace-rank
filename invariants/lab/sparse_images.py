"""Joint monomial images of generic sparse systems, via integer lattices.

An exact small-instance implementation of the simultaneous model.
The mixed volume routine enumerates all fully mixed cells of a
lexicographic lifting. Exponential enumeration is intentional.
No polynomials are solved in the support-only calculation.
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod
from random import Random

from placed import bits, subsets
from sympy import ZZ, Matrix, eye, zeros
from sympy.matrices.normalforms import smith_normal_decomp, smith_normal_form


def difference(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def columns(vectors, n):
    v = list(vectors)
    return Matrix(v).T if v else zeros(n, 0)


def factors(matrix):
    if 0 in matrix.shape:
        return ()
    smith = smith_normal_form(matrix, domain=ZZ)
    return tuple(abs(int(v)) for v in smith.diagonal() if v)


def index(matrix):
    """Integral span of columns inside its saturation."""
    return prod(factors(matrix))


def mixed_volume(supports):
    """Mixed volume in the saturation of a tight tuple.

    Give each support point a different height t^i for infinitesimal
    positive t. For one edge per equation solve for the slope forcing
    ties at both endpoints, then check every other height symbolically.
    Each accepted cell contributes its lattice index.
    """
    k = len(supports)
    if not k:
        return 1
    n = len(supports[0][0])
    if any(len(a) < 2 for a in supports):
        return 0
    cols = columns((difference(v, a[0]) for a in supports for v in a[1:]), n)
    if cols.rank() != k:
        raise ValueError("This mixed volume routine takes a tight tuple")
    shifts = []
    offset = 0
    for a in supports:
        shifts.append(offset)
        offset += len(a)
    degree = 0
    choices = [tuple(combinations(range(len(a)), 2)) for a in supports]
    for edges in product(*choices):
        E = columns(
            (difference(a[q], a[p]) for a, (p, q) in zip(supports, edges, strict=True)),
            n,
        )
        pivots = E.T.rref()[1]
        if len(pivots) < k:
            continue
        left = E[list(pivots), :].inv()
        good = True
        for i, (p, q) in enumerate(edges):
            a = supports[i]
            for j, v in enumerate(a):
                if j in (p, q):
                    continue
                vec = Matrix(difference(v, a[p]))
                coeff = left * vec[list(pivots), :]
                assert E * coeff == vec
                h = [0] * offset
                h[shifts[i] + j] = 1
                h[shifts[i] + p] = -1
                for c, (a0, a1), off in zip(coeff, edges, shifts, strict=True):
                    h[off + a0] += c
                    h[off + a1] -= c
                if next(t for t in h if t) < 0:
                    good = False
                    break
            if not good:
                break
        if good:
            degree += index(E)
    return degree


def transversal(A):
    """Choose one independent vector per row by shortest exchanges.

    A contains translated supports. If the current span is full on
    all reachable rows except the one new row then those rows certify
    zero mixed volume.
    """
    n = len(A)
    reps = []
    for k in range(n):
        V = columns(reps, n)
        pivots = V.T.rref()[1]
        left = V[list(pivots), :].inv() if k else None
        todo = deque([k])
        previous = {k: None}
        while todo:
            i = todo.popleft()
            for v in A[i]:
                if not any(v):
                    continue
                vec = Matrix(v)
                coeff = left * vec[list(pivots), :] if k else zeros(0, 1)
                if vec != V * coeff:
                    reps.append(None)
                    reps[i] = v
                    while i != k:
                        i, w = previous[i]
                        reps[i] = w
                    break
                for j, c in enumerate(coeff):
                    if c and j not in previous:
                        previous[j] = (i, v)
                        todo.append(j)
            else:
                continue
            break
        else:
            raise ValueError(f"Mixed volume zero, deficient rows {sorted(previous)}")
        assert columns(reps, n).rank() == k + 1
    return columns(reps, n)


class SupportGraph:
    """Compute the smallest subsystem using one transversal and reachability."""

    def __init__(self, supports):
        self.n = len(supports)
        self.all = (1 << self.n) - 1
        raw = tuple(tuple(sorted(set(map(tuple, s)))) for s in supports)
        if not self.n or any(not s or any(len(v) != self.n for v in s) for s in raw):
            raise ValueError("Need n nonempty supports in dimension n")
        self.A = tuple(tuple(difference(v, s[0]) for v in s) for s in raw)
        self.inverse = transversal(self.A).inv()
        edges = []
        for s in self.A:
            mask = 0
            for w in s[1:]:
                mask |= self.coordinates(w)
            edges.append(mask)
        for j in range(self.n):
            for i in range(self.n):
                if edges[i] & (1 << j):
                    edges[i] |= edges[j]
        self.reach = tuple(edges)

    def coordinates(self, w):
        return sum(1 << i for i, x in enumerate(self.inverse * Matrix(w)) if x)

    def closure(self, rows):
        result = 0
        for i in bits(rows):
            result |= self.reach[i]
        return result

    def support(self, w):
        return self.closure(self.coordinates(w))


class SparseModel(SupportGraph):
    """Input is one finite set of integer vectors per equation."""

    def __init__(self, supports):
        super().__init__(supports)
        # Keep caches local to this model and its lifetime.
        self.lattice = lru_cache(None)(self.lattice)
        self.volume = lru_cache(None)(self.volume)
        self.support = lru_cache(None)(self.support)
        self.tight = []
        for m in range(1 << self.n):
            rank = self.lattice(m).rank()
            assert rank >= m.bit_count()
            assert (rank == m.bit_count()) == (self.closure(m) == m)
            if rank == m.bit_count():
                self.tight.append(m)
        self.blocks = []
        for j in sorted(
            {self.closure(1 << i) for i in range(self.n)},
            key=lambda a: (a.bit_count(), a),
        ):
            b = sum(1 << i for i in bits(j) if self.closure(1 << i) == j)
            k = j ^ b
            assert k in self.tight and b
            # The last rows forget the saturated predecessor lattice.
            if k:
                _, left, _ = smith_normal_decomp(self.lattice(k), domain=ZZ)
                forget = left[k.bit_count() :, :]
            else:
                forget = eye(self.n)
            A = self.lattice(b)
            proj = forget * A
            diag, _, right = smith_normal_decomp(proj, domain=ZZ)
            h = b.bit_count()
            assert proj.rank() == h
            lifted = A * right[:, :h]
            m, rem = divmod(self.volume(j), self.volume(k) * index(diag))
            assert not rem and m > 0
            self.blocks.append((b, j, k, lifted, m))
        self.P = Matrix.hstack(*(v for _, _, _, v, _ in self.blocks))
        self.moduli = factors(self.P)
        self.radices = tuple(m for *_, m in self.blocks)
        assert len(self.moduli) == self.n
        assert self.volume(self.all) == prod(self.moduli) * prod(self.radices)
        for s in self.tight:
            select = [(v, m) for b, _, _, v, m in self.blocks if b & s]
            matrix = (
                Matrix.hstack(*(v for v, _ in select)) if select else zeros(self.n, 0)
            )
            assert self.volume(s) == index(matrix) * prod(m for _, m in select)

    def lattice(self, S):
        return columns((v for i in bits(S) for v in self.A[i][1:]), self.n)

    def volume(self, S):
        return mixed_volume([self.A[i] for i in bits(S)])

    def support(self, w):
        c = self.all
        for t in self.tight:
            if self.lattice(t).row_join(Matrix(w)).rank() == t.bit_count():
                c &= t
        assert (
            c in self.tight
            and self.lattice(c).row_join(Matrix(w)).rank() == c.bit_count()
        )
        assert c == super().support(w)
        return c

    def observations(self, exponents, *, verify=True):
        """Return D, tight support and subgroup generators for the residual factor."""
        exponents = tuple(exponents)
        I = 0
        for v in exponents:
            I |= self.support(tuple(v))
        assert I in self.tight
        char = self.lattice(I).row_join(columns(exponents, self.n))
        D, rem = divmod(self.volume(I), index(char))
        assert rem == 0
        if verify:
            branch = prod(m for b, _, _, _, m in self.blocks if b & I)
            denom = index(self.P.row_join(char))
            assert D * denom == branch * prod(self.moduli)
        return D, I, char

    def model_values(self, exponents):
        """Return the values of a model observation on every group element.

        The root group is the product of the cyclic branch groups and
        the character group of the quotient lattice. Its coordinates are
        numbered in Smith form. Output names are arbitrary.
        """
        degree, I, char = self.observations(exponents)
        _, u, _ = smith_normal_decomp(self.P, domain=ZZ)
        weights = u * char
        bpos = [i for i, (b, *_) in enumerate(self.blocks) if b & I]
        result = {}
        for t in product(*(range(q) for q in self.moduli)):
            f = (
                Matrix([[Fraction(x, d) for x, d in zip(t, self.moduli, strict=True)]])
                * weights
            )
            vals = tuple(x % 1 for x in f)
            for a in product(*(range(q) for q in self.radices)):
                result[t, a] = tuple(a[i] for i in bpos) + vals
        cnt = Counter(result.values())
        assert len(cnt) == degree and len(set(cnt.values())) == 1
        return result


def three_supports():
    return (
        [(0, 0, 0), (4, 0, 0), (8, 0, 0)],
        [(0, 0, 0), (2, 0, 0), (1, 2, 0)],
        [(0, 0, 0), (2, 0, 0), (1, 0, 2)],
    )


def roots():
    """All 32 actual roots. Values are (squared magnitude, phase modulo 8)."""
    for branch, r in enumerate([1, 2]):
        for k, a, b in product(range(4), range(2), range(2)):
            u = (-1) ** k * r * r
            x = Fraction(r * r), 2 * k
            y = Fraction(30 + u, r), (4 * a - k) % 8
            z = Fraction(42 + u, r), (4 * b - k) % 8
            assert evaluate((x, y, z), (1, 2, 0)) == ((30 + u) ** 2, 0)
            assert evaluate((x, y, z), (1, 0, 2)) == ((42 + u) ** 2, 0)
            assert (r**4 - 1) * (r**4 - 16) == 0
            yield (branch, (4 * a - k) % 8, (b - a) % 2), (x, y, z)


def evaluate(point, w):
    return (
        prod(m**e for (m, _), e in zip(point, w, strict=True)),
        sum(q * e for (_, q), e in zip(point, w, strict=True)) % 8,
    )


def label(group, w):
    branch, t, h = group
    x, y, z = w
    if not any(w):
        return ()
    # Q for either child is 2Z e_1.
    pred = (t % 2,) if y or z else ()
    return (branch,) + pred + (((-2 * x + y + z) * t + 4 * z * h) % 8,)


def partition(values):
    seen = {}
    return tuple(seen.setdefault(x, len(seen)) for x in values)


def root_example(radius):
    model = SparseModel(three_supports())
    assert model.moduli == (1, 2, 8) and model.radices == (2, 1, 1)
    assert model.tight == [0, 1, 3, 5, 7]
    points = dict(roots())
    assert len(points) == len(set(points.values())) == 32
    count = 0
    for w in product(range(-radius, radius + 1), repeat=3):
        real = partition(evaluate(t, w) for t in points.values())
        coded = partition(label(g, w) for g in points)
        assert real == coded
        count += 1
    axes = [
        (1, 0, 0),
        (0, 1, 0),
        (0, 0, 1),
        (0, 1, -1),
        (0, 1, 1),
        (2, 0, 0),
        (1, 2, 0),
        (0, 0, 0),
    ]
    data = [model.model_values([w]) for w in axes]
    results = {}
    for mask in subsets((1 << len(axes)) - 1, empty=True):
        W = [axes[i] for i in bits(mask)]
        D = model.observations(W)[0]
        exact = Counter(tuple(evaluate(x, v) for v in W) for x in points.values())
        from_model = Counter(tuple(data[i][g] for i in bits(mask)) for g in data[0])
        assert len(exact) == len(from_model) == D and set(exact.values()) == set(
            from_model.values()
        ) == {32 // D}
        results[mask] = D
    assert [results[i] for i in (0, 1, 2, 4, 6, 8, 16, 24, 32, 64, 128)] == [
        1,
        8,
        16,
        16,
        32,
        8,
        8,
        16,
        4,
        4,
        1,
    ]
    print(
        f"32 roots, {count} individual partitions, 256 joint degrees, group Z/2 x Z/8 x Z/2 OK"
    )


def graph_tests(repeats):
    # Force a path through all previous rows on the last augmentation.
    n = 8
    e = tuple(reversed(eye(n).tolist()))
    origin = (0,) * n
    path = [[origin, e[i], e[i + 1]] for i in range(n - 1)] + [[origin, e[0]]]
    graph = SupportGraph(path)
    assert graph.inverse.det() in (1, -1)
    rng = Random(19)
    for _ in range(repeats):
        n = rng.randrange(1, 6)
        rows = [
            [(0,) * n]
            + [
                tuple(rng.choice([0, 0, 0, -1, 1]) for _ in range(n))
                for _ in range(rng.randint(1, 3))
            ]
            for _ in range(n)
        ]
        masks = range(1 << n)
        flats = {m: columns((v for i in bits(m) for v in rows[i]), n) for m in masks}
        ranks = {m: L.rank() for m, L in flats.items()}
        try:
            g = SupportGraph(rows)
        except ValueError as exc:
            assert "deficient rows" in str(exc)
            assert any(ranks[m] < m.bit_count() for m in masks)
            continue
        assert all(ranks[m] >= m.bit_count() for m in masks)
        tight = [m for m in masks if ranks[m] == m.bit_count()]
        assert tight == [m for m in masks if g.closure(m) == m]
        for w in [tuple(rng.randrange(-1, 2) for _ in range(n)) for _ in range(3)]:
            hit = g.all
            for m in tight:
                if flats[m].row_join(Matrix(w)).rank() == ranks[m]:
                    hit &= m
            assert g.support(w) == hit
    print(f"Transversal and least support vs exhaustive ranks on {repeats} tuples OK")


def further_tests():
    # Nonprimitive, incomparable directions; their saturations need not add to Z^2.
    test = SparseModel([[(0, 0), (2, 2), (4, 4)], [(0, 0), (1, -1), (3, -3)]])
    assert prod(test.moduli) == 4 and prod(test.radices) == 6
    assert test.volume(3) == 24
    for W in [[], [(2, 2)], [(1, -1)], [(1, 0)], [(0, 2)], [(1, 1), (1, -1)]]:
        test.model_values(W)
    # One irreducible block in dimension two with nontrivial lattice index.
    test = SparseModel([[(0, 0), (2, 0), (0, 2)], [(0, 0), (4, 0), (0, 4), (2, 2)]])
    assert test.volume(3) == 8 and prod(test.moduli) == 4 and prod(test.radices) == 2
    assert test.observations([(2, 0)])[0] == 2
    assert test.observations([(1, 0), (0, 1)])[0] == 8
    # Same total BKK degree, unbalanced fibers at a special coefficient choice.
    points = [(a, b, 1) for a, b in product([1, 2], repeat=2)] + [(1, 1, 2)]

    def D(s):
        return len({tuple(p[i] for i in s) for p in points})

    lhs = D([0, 2]) * D([1, 2])
    rhs = D([2]) * D([0, 1, 2])
    assert (lhs, rhs) == (9, 10) and lhs < rhs
    print(
        "Nonsaturated split and irreducible examples, special-fiber failure 9 < 10 OK"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    graph_tests(256 if args.extended else 24)
    root_example(7 if args.extended else 2)
    further_tests()


if __name__ == "__main__":
    main()
