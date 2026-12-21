"""First separation and recovery of an exceptional configuration, pages 233-266.

Labels are 0,...,n-1. height_depth(i,j) is the order of h_i-h_j, infinity
for equality. delta(S) is the ordinary colength in the same integral units.
coefficient(J,i,j) is the successful real coefficient with i first and j
second on J union {i,j}. For exact rational inputs use fractions.Fraction
or flint.fmpq. The code includes the pair test, graph jets and linear interpolation
in the range of page 248. Local analytic inversion is a written argument.
"""

from itertools import combinations
from math import inf

WEIGHTS = {
    6: (12, (0, 3, 4, 6, 7, 10)),
    7: (9, (0, 2, 3, 4, 5, 6, 8)),
    8: (15, (0, 3, 5, 6, 8, 9, 11, 14)),
}


class Separation:
    def __init__(self, n, height_depth, delta, *, full_check=False):
        D, self.weights = WEIGHTS[n]
        self.labels = tuple(range(n))
        self.delta = delta
        height_order = min(height_depth(i, j) for i, j in combinations(self.labels, 2))
        if not (0 < height_order < inf and height_order % D == 0):
            raise ValueError("Use integral valuation units after a common splitting extension.")
        self.scale = height_order // D
        y_weight = self.scale * self.weights[1]
        _, clusters = cluster_types(n, height_depth, delta)
        self.parts = tuple(S for S, _ in clusters)
        self.types = tuple(kind for _, kind in clusters)
        self.contacts = {}
        for S in self.parts:
            for i, j in combinations(S, 2):
                ij = frozenset((i, j))
                if len(S) == 2:
                    h = height_depth(i, j) - height_order
                    if h == inf or h % 3:
                        raise ValueError("A real double point requires an integral cubic contact.")
                    self.contacts[ij] = h // 3
                else:
                    self.contacts[ij] = delta(ij) - y_weight
        # The redundant full colength check is optional. A small-subset
        # oracle can stop at four labels, using the height/pair criterion.
        self.curvilinear = all(kind.startswith("A") for kind in self.types)
        self.defect = (
            self.bound(self.labels) - delta(frozenset(self.labels)) if full_check else None
        )
        if full_check and (self.defect < 0 or (self.defect == 0) != self.curvilinear):
            raise ValueError("The data violate the colength bound.")

    def bound(self, S):
        return self.scale * sum(self.weights[: len(S)]) + sum(
            c for ij, c in self.contacts.items() if ij <= set(S)
        )

    def nonzero(self, S):
        if not self.curvilinear:
            raise ValueError("A scaled cluster has corank two.")
        d = self.delta(frozenset(S)) - self.bound(S)
        if d < 0:
            raise ValueError("Invalid minor order.")
        return d == 0

    def positions(self, coefficient):
        """Return the limiting (Y,X) up to a triangular affine transformation.

        In the collinear case X is taken zero. If all the Y values coincide
        two different normalized X values encode the two limiting positions.
        Uses at most 2n-5 coefficient queries, each on <=4 labels.
        """
        centers = [S[0] for S in self.parts]
        pair = next((c for c in combinations(centers, 2) if self.nonzero(c)), None)
        if not pair:
            if len(centers) != 2:
                raise ValueError("Inconsistent support on one projection.")
            return {i: (0, j) for j, S in enumerate(self.parts) for i in S}
        i, j = pair
        A = frozenset((i,))
        Y = {i: 0, j: 1}
        for k in centers:
            if k not in Y:
                Y[k] = coefficient(A, j, k) if self.nonzero((i, k)) else 0
        B = frozenset(pair)
        h = next((k for k in centers if k not in B and self.nonzero((*pair, k))), None)
        X = dict.fromkeys(centers, 0)
        if h is not None:
            X[h] = 1
            for k in centers:
                if k not in B and k != h and self.nonzero((*pair, k)):
                    X[k] = coefficient(B, h, k)
        return {i: (Y[S[0]], X[S[0]]) for S in self.parts for i in S}


def parity_four_to_five(i, j, rest, indices, positive):
    """Rank seven, page 246. rest is the pair outside the five labels."""
    if len(rest) != 2 or i in rest or j in rest:
        raise ValueError("Specify the complementary pair.")
    bit = positive(frozenset(rest), i, j)
    return bit if (indices[i] - indices[j]) % 2 else not bit


def monomials(n):
    """All monomials of allowed weight, including the five affine directions."""
    D, w = WEIGHTS[n]
    u, v = w[2], w[1]
    return [(i, j) for i in range(4) for j in range((D - u * i) // v + 1)]


def _order_sign(S):
    return -1 if sum(i > j for i, j in combinations(S, 2)) % 2 else 1


def _determinants(model, k, coefficient):
    """Orient the nonzero leading minors by a tree of single exchanges."""
    centers = {i: r for r, part in enumerate(model.parts) for i in part}
    active = {S for S in combinations(model.labels, k) if model.nonzero(S)}
    roots = [S for S in active if len({centers[i] for i in S}) >= 2]
    if not roots:
        raise ValueError("Need a nonzero determinant involving two different centers.")
    start = min(roots)
    active.remove(start)
    values = {start: 1}
    queue = [start]
    while queue:
        S = queue.pop()
        for T in sorted(active):
            J = frozenset(S).intersection(T)
            if len(J) != k - 1:
                continue
            (i,) = set(S) - J
            (j,) = set(T) - J
            correction = _order_sign((*sorted(J), i)) * _order_sign((*sorted(J), j))
            values[T] = values[S] * correction * coefficient(J, i, j)
            queue.append(T)
            active.remove(T)

    def determinant(*indices):
        S = tuple(sorted(indices))
        if S in active:
            raise ValueError("The requested minor lies in another exchange component.")
        return _order_sign(indices) * values.get(S, 0)

    return determinant


def critical_graphs(model, coefficient):
    """Return rational graph jets suitable for interpolation.

    Use two or more distinct limiting Y coordinates and cluster lengths
    <=5. On each cluster return a pair of polynomials (X(z),Y(z)).
    The arbitrary units of the two determinant families only change
    triangular affine coordinates. This version uses all accessible
    minors. For just positions, Separation.positions uses fewer probes.
    """
    from flint import fmpq, fmpq_poly

    if any(len(S) > 5 for S in model.parts):
        raise ValueError("Use the high-multiplicity argument for these data.")
    centers = [S[0] for S in model.parts]
    pair = next((S for S in combinations(centers, 2) if model.nonzero(S)), None)
    if pair is None:
        raise ValueError("Use the common-projection inverse.")
    a, b = pair
    d = _determinants(model, 2, coefficient)
    area = _determinants(model, 3, coefficient)
    Y = {i: fmpq(d(a, i)) if i != a else fmpq(0) for i in centers}
    X = {i: fmpq(area(a, b, i)) / Y[b] if i not in pair else fmpq(0) for i in centers}
    graphs = []
    for S in model.parts:
        i = S[0]
        if len(S) == 1:
            row = ([X[i]], [Y[i]])
        elif not d(*S[:2]):
            if len(S) != 2:
                raise ValueError("A higher curvilinear cluster needs a nonzero Y tangent.")
            row = ([X[i], 1], [Y[i]])
        else:
            j = S[1]
            l = next(l for l in centers if Y[l] != Y[i])
            slope = (X[l] - X[i] - fmpq(area(i, j, l)) / d(i, j)) / (Y[l] - Y[i])
            row = ([X[i], slope], [Y[i], 1])
            if len(S) >= 4:
                h = S[2]
                row[0].append(fmpq(area(i, j, h)) / (d(i, j) * d(i, h) * d(j, h)))
        graphs.append(tuple(fmpq_poly(p) for p in row))
    return graphs


def interpolate(model, leading_heights, coefficient):
    """Recover the first polynomial in triangular affine coordinates over Q.

    The dictionary keys (i,j) refer to X^i Y^j. In the collinear product
    case the free pure cube is normalized to X^3/3.
    """
    from flint import fmpq, fmpq_mat, fmpq_poly

    basis = monomials(len(model.labels))
    constraints = []
    for S, (x, y) in zip(model.parts, critical_graphs(model, coefficient)):
        m = len(S)
        for a, b, count in [(0, 0, m + 1), (1, 0, m // 2 + 1), (0, 1, m // 2 + 1)]:
            cols = []
            for i, j in basis:
                if i < a or j < b:
                    cols.append(fmpq_poly(0))
                    continue
                cols.append((i if a else 1) * (j if b else 1) * x ** (i - a) * y ** (j - b))
            for q in range(count):
                rhs = leading_heights[S[0]] if a + b + q == 0 else 0
                constraints.append([r[q] for r in cols] + [rhs])
    M, rank = fmpq_mat(constraints).rref()
    d = len(basis)
    if rank == d - 1:
        col = basis.index((3, 0))
        if any(row[col] for row in constraints):
            raise ValueError("Unexpected freedom in the interpolation problem.")
        constraints.append([int(i == col) for i in range(d)] + [fmpq(1, 3)])
        M, rank = fmpq_mat(constraints).rref()
    if rank != d or any(M[i, i] != 1 for i in range(d)):
        raise ValueError("Inconsistent interpolation system.")
    return {v: M[i, d] for i, v in enumerate(basis)}


def local_type(m, g, depth):
    """Page 252. g is the first scaled height gap and l the least pair
    colength after removing the weight of Y. Only local lengths 2-7 occur.
    """
    if not (2 <= m <= 7 and 0 < g < inf and depth > 0):
        raise ValueError("Invalid cluster size, height gap or pair depth.")
    if m == 2 or g == (m + 1) * depth:
        return f"A{m}"
    if (m == 4 and g <= 3 * depth) or (m >= 5 and g == (m - 1) * depth):
        return f"D{m}"
    if (m == 6 and g <= 4 * depth) or (m == 7 and 2 * g <= 9 * depth):
        return f"E{m}"
    raise ValueError("Inconsistent contact and height depths.")


def cluster_types(n, height_depth, delta, previous_y_weight=0):
    """Cluster labels and local types from height orders and pairs alone.

    At a recursive step height_depth gives orders after removing the
    common factor of the preceding step. delta always refers to original
    pair projections. previous_y_weight is the preceding cumulative weight.
    """
    D, w = WEIGHTS[n]
    r = min(height_depth(i, j) for i, j in combinations(range(n), 2))
    if not (0 < r < inf and r % D == 0):
        raise ValueError("Choose integral splitting units.")
    a = previous_y_weight + r // D * w[1]
    remaining = set(range(n))
    result = []
    while remaining:
        i = min(remaining)
        S = tuple(
            sorted(
                j
                for j in remaining
                if j == i or (height_depth(i, j) > r and delta(frozenset((i, j))) > a)
            )
        )
        remaining.difference_update(S)
        kind = "A1"
        if len(S) > 1:
            g = min(height_depth(i, j) for i, j in combinations(S, 2)) - r
            depth = min(delta(frozenset((i, j))) for i, j in combinations(S, 2)) - a
            kind = local_type(len(S), g, depth)
        result.append((S, kind))
    return a, tuple(result)


def leading_y(i, j, q, a, b, delta, coefficient):
    """Pair depth and leading Y difference divided by the exterior Y chord."""
    pair = frozenset((i, j))
    y_depth = delta(pair) - a
    area_depth = delta(pair | {q}) - a - b
    d = min(y_depth, area_depth)
    if not 0 < d < inf or delta(frozenset((i, q))) != a or not 0 < a < b < 2 * a:
        raise ValueError("Need an internal pair and a different exterior Y coordinate.")
    y = coefficient(frozenset((i,)), q, j) if y_depth == d else 0
    return d, y
