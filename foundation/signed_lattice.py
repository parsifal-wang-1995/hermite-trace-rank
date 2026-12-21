"""Reconstruct an integral real lattice's signed valuations, in any rank.

Input the entropy table on frozensets of labels. Use math.inf on dependent
sets. The extra oracle positive(J,i,j) receives independent J and two
outside labels. It reports feasibility of the positive test in the paper,
not the sign of a sampled coefficient. See check_signed.py for an oracle
computed from minors. No field coordinates are required by the decoder.
"""

from dataclasses import dataclass
from itertools import combinations, islice
from math import inf


def subsets(labels):
    for k in range(len(labels) + 1):
        for s in combinations(labels, k):
            yield frozenset(s)


@dataclass(frozen=True)
class Generator:
    """Zero labels have value inf and sign 0. Other signs are 1 or -1."""

    value: tuple
    sign: tuple

    def initial(self, prices):
        """Use the smallest nonnegative shift putting this generator in the box."""
        shift = max([0] + [a - v for v, a in zip(self.value, prices) if v < inf])
        return tuple(s if a == v + shift else 0 for v, s, a in zip(self.value, self.sign, prices))


def indispensable(labels, delta):
    """Yield each necessary zero flat with one basis and its coordinate minima."""
    # Iterate by size so the first entry for a zero flat gives one of its bases.
    seen = set()
    for J in subsets(labels):
        if delta[J] == inf:
            continue
        v = {i: (delta[J | {i}] - delta[J] if i not in J else inf) for i in labels}
        support = tuple(i for i in labels if v[i] != inf)
        if not support or support in seen:
            continue
        seen.add(support)
        if all(delta[J | {i, j}] > delta[J] + v[i] + v[j] for i, j in combinations(support, 2)):
            yield J, support, tuple(v[i] for i in labels)


class SignedLattice:
    """Minimal signed generators from projected colengths and binary tests."""

    def __init__(self, labels, delta, positive):
        self.labels = tuple(labels)
        if len(set(self.labels)) != len(self.labels) or delta[frozenset()] != 0:
            raise ValueError("Use distinct labels and an empty colength of zero.")
        generators = []
        self.queries = 0
        for J, support, v in indispensable(self.labels, delta):
            i, *others = support
            eps = {i: 1}
            for j in others:
                self.queries += 1
                eps[j] = 1 if positive(J, i, j) else -1
            generators.append(Generator(v, tuple(eps.get(i, 0) for i in self.labels)))
        self.generators = tuple(generators)

    def initial_rows(self, prices):
        if len(prices) != len(self.labels) or not all(
            isinstance(a, int) and a >= 0 for a in prices
        ):
            raise ValueError("Use one nonnegative integer price per label.")
        return [g.initial(prices) for g in self.generators]

    def contains(self, value, sign):
        """Test a signed valuation vector. Infinity means an exact zero."""
        if not (len(value) == len(sign) == len(self.labels)):
            raise ValueError("Use one signed value per label.")
        for v, s in zip(value, sign):
            if v == inf:
                if s != 0:
                    return False
            elif not isinstance(v, int) or v < 0 or s not in (-1, 1):
                return False
        need = {i for i, s in enumerate(sign) if s}
        active = [i for i in range(len(sign)) if sign[i]]
        for g in self.generators:
            if any(v == inf and w != inf for v, w in zip(value, g.value)):
                continue
            shift = max([0] + [value[i] - g.value[i] for i in active if g.sign[i]])
            hit = [i for i in active if shift + g.value[i] == value[i]]
            # Either overall sign may be used. Ties must be conformal.
            if len({sign[i] * g.sign[i] for i in hit}) == 1:
                need.difference_update(hit)
        return not need


def rotation_obstruction(labels, delta, degree=2):
    """A smallest projection on which rotation changes an initial space.

    Return None for invariance under t -> zeta*t, zeta a primitive root
    of the specified order. For degree two this also decides equality
    of the two signed valuation sets. Only the entropy table is used.
    """
    if not isinstance(degree, int) or degree < 1:
        raise ValueError("Use a positive integer degree.")
    labels = tuple(labels)
    for J in subsets(labels):
        if delta[J] == inf:
            continue
        for i, j in combinations((i for i in labels if i not in J), 2):
            a, b = delta[J | {i}], delta[J | {j}]
            if a == inf or b == inf:
                continue
            if delta[J | {i, j}] + delta[J] > a + b and (a - b) % degree:
                return J, i, j
    return None


def complete_table(labels, delta):
    """Complete colengths in a full order with invertible trace dual.

    delta(S) need only accept frozensets of at most floor(n/2)+1 labels.
    The returned mapping includes the empty set and all larger sets.
    """
    labels = tuple(labels)
    n, E = len(labels), frozenset(labels)
    if n < 3 or len(E) != n:
        raise ValueError("Use at least three distinct labels.")
    r = (n - 1) // 2
    table = {S: delta(S) for S in subsets(labels) if len(S) <= n - r}
    b = {S: table[E - S] - table[S] for S in table if len(S) == r}

    def divide(x, y):
        z, rem = divmod(x, y)
        if rem:
            raise ValueError("Inconsistent complementary colengths.")
        return z

    D = divide(n * sum(b.values()), (n - 2 * r) * len(b))
    diff = {labels[0]: 0}
    for i in labels[1:]:
        T = frozenset(islice((j for j in labels[1:] if j != i), r - 1))
        diff[i] = b[T | {labels[0]}] - b[T | {i}]
    first = divide(2 * D - sum(diff.values()), n)
    for S in subsets(labels):
        answer = table[S] - D + sum(first + diff[i] for i in E - S)
        if table.setdefault(E - S, answer) != answer:
            raise ValueError("Inconsistent complementary colengths.")
    return table


def complementary_split(labels, delta, i, j, k):
    """Find one edge witness from colengths through k. Return None for a nonedge."""
    rest = tuple(a for a in labels if a != i and a != j)
    for size in range(max(0, len(rest) + 2 - k), len(rest) // 2 + 1):
        for part in combinations(rest, size):
            J = frozenset(part)
            if delta(J | {i, j}) + delta(J) > delta(J | {i}) + delta(J | {j}):
                return J, frozenset(rest) - J
    return None


def signed_from_projections(labels, delta, positive, k=None):
    """Recover the whole signed valuation set if the comparison graph is connected.

    The probes positive(J,i,j) have the same interface as SignedLattice. They
    involve J and the distinguished pair, at most k labels altogether.
    """
    labels = tuple(labels)
    minimum = (len(labels) + 3) // 2
    k = minimum if k is None else k
    if k < minimum:
        raise ValueError("Complementary projections require k >= ceil((n+2)/2).")
    table = complete_table(labels, delta)
    E = frozenset(labels)
    relative = {labels[0]: 1}
    queue = [labels[0]]
    while queue:
        i = queue.pop()
        for j in labels:
            if j in relative:
                continue
            edge = complementary_split(labels, table.__getitem__, i, j, k)
            if edge is None:
                continue
            J, K = edge
            ratio = -1 if positive(J, i, j) == positive(K, i, j) else 1
            relative[j] = relative[i] * ratio
            queue.append(j)
    if len(relative) != len(labels):
        raise ValueError("The comparison graph is disconnected.")

    def extended(J, i, j):
        if len(J) + 2 <= k:
            return positive(J, i, j)
        bit = positive(E - J - {i, j}, i, j)
        return bit if relative[i] != relative[j] else not bit

    return SignedLattice(labels, table, extended)
