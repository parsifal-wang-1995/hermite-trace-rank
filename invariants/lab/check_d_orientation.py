"""Test the four-label inverse on contact patterns and exact rational arcs."""

from collections import Counter
from fractions import Fraction
from functools import cmp_to_key, lru_cache
from itertools import combinations, product
from random import Random

from check_d_contacts import K, example, order, sign, smith, t

from d_contacts import Contacts, inverse
from d_inverse import height_pattern, indices, signs
from d_orientation import block, recover


def actual_oracle(matrix):
    """Use only elimination and augmented minors over the rational function field."""

    def projection(S):
        return [[row[j] for j in S] for row in matrix]

    @lru_cache(None)
    def delta(S):
        return sum(smith(projection(sorted(S))))

    def determinant(A):
        if not A:
            return K(1)
        return sum(
            (
                (-1) ** j * x * determinant([r[:j] + r[j + 1 :] for r in A[1:]])
                for j, x in enumerate(A[0])
            ),
            K(0),
        )

    @lru_cache(None)
    def probe(S, i, j):
        mat = projection(sorted(S - {i, j}) + [i, j])
        a, b = delta(S - {i}), delta(S - {j})
        d = delta(S)
        for rows in combinations(mat, len(S) - 1):
            x = determinant([r[:-2] + [r[-1]] for r in rows])
            if not x or order(x) != a:
                continue
            y = determinant([r[:-1] for r in rows])
            assert y and order(y) == b
            ratio = t ** (b - a) * x / y
            assert order(ratio) == 0
            z = K(ratio.numer[min(ratio.numer)]) / K(ratio.denom[min(ratio.denom)])
            last = [K(0)] * (len(S) - 2) + [t ** (d - a - 1), z * t ** (d - b - 1)]
            assert sum(smith(mat + [last])) == d
            last[-1] = -last[-1]
            assert sum(smith(mat + [last])) == d - 1
            return sign(z) > 0
        raise AssertionError("No minimal cofactor")

    return delta, probe


def check_positions(n, p, vertical, heights, delta, probe, labels, known=True):
    count4 = 0

    def relabel(S):
        return frozenset(labels[i] for i in S)

    def ask(S, i, j):
        nonlocal count4
        count4 += int(len(S) == 4)
        return probe(relabel(S), labels[i], labels[j])

    cut, word, morse = recover(
        [heights[i] for i in labels],
        lambda S: delta(relabel(S)),
        ask,
        (-1) ** (n - p) if known else None,
    )
    assert count4 <= int(n % 2 == 1 or not known)
    assert cut == p
    positions = [labels[i] for i in word]
    if vertical:
        positions[p - 1 : p + 1] = sorted(positions[p - 1 : p + 1])
    assert positions == list(range(n))
    assert list(morse) == [indices(n, p)[i] for i in labels]


def rational_arcs():
    examples = [
        ([-3 * t, -t], [2 * t, 4 * t], False),
        ([-(t**2) * (1 + t**3), -(t**2)], [t, 2 * t, 4 * t], False),
        ([-3 * t**4, -(t**4)], [t, 2 * t, 3 * t, 4 * t], False),
        ([-3 * t, -2 * t, -(t**8)], [t], False),
        ([-3 * t**5, -(t**7)], [t, 2 * t], False),
        ([-4 * t, -(t**2)], [2 * t**2, t], True),
        ([-(t**2)], [2 * t**4, t**3], True),
    ]
    rng = Random(1937)
    for x, y, vertical in examples:
        mat, h, p = example(x, y, vertical, matrices=True)
        n = len(h)

        def cmp(a, b):
            return 0 if a == b else sign(a - b)

        vals = sorted(h, key=cmp_to_key(cmp))
        heights = [vals.index(v) for v in h]
        delta, probe = actual_oracle(mat)
        labels = list(range(n))
        B = block(n, delta)
        for _ in range(12):
            rng.shuffle(labels)
            check_positions(n, p, vertical, heights, delta, probe, labels)
            check_positions(n, p, vertical, heights, delta, probe, labels, False)
        print(f"Rational arc, n={n}, p={p}, vertical={vertical}, inner block {B}", flush=True)


def one_pattern(n, p, vertical, c, labels):
    edge = p - 1

    def w(i):
        if vertical:
            if i == edge:
                return None
            return min(c[min(i, edge) : max(i, edge)])
        return min(c[min(i, edge) : max(i, p)])

    depths = [w(i) for i in range(n - int(vertical))]
    eta = Fraction(sum(x for x in depths if x is not None), 2)
    if vertical:
        depths.insert(p, None)
        B = {edge, p} | {i for i, x in enumerate(depths) if x and x >= eta}
    else:
        B = {i for i in range(n) for j in range(n) if i != j and depths[i] + depths[j] >= eta}
    data = Contacts(n, p, vertical, c, tuple(depths), eta, 1, 1, tuple(range(n)))

    def ask(S, i, j):
        if len(S) == 3:
            (k,) = S - {i, j}
            assert len(S & B) <= 1
            return (i - k) * (j - k) > 0
        assert len(B) == 3 and B <= S
        a, b = sorted((i, j))
        # Signs flip at every step except across the central cut.
        flips = sum(a < z <= b for z in S) - int(a < p <= b)
        return flips % 2 == 1

    # Construct actual adjacent height gaps with the required orders.
    # A small fixed positive parameter gives their ordering and all ties.
    g = []
    for i, x in enumerate(c):
        z = x + sum(min(c[min(i, j) : max(i + 1, j)]) for j in range(len(c) + 1))
        if vertical:
            z -= min(c[min(i, edge) : max(i + 1, edge)])
        else:
            z -= 2 * min(c[min(i, edge) : max(i, edge) + 1])
        g.append(z)
    heights = [0]
    if vertical:
        g.insert(edge, 0)
    for j, x in enumerate(signs(n, p)):
        heights.append(heights[-1] + (0 if not g[j] else x * 10 ** (max(g) - g[j])))
    check_positions(n, p, vertical, heights, data.colength, ask, labels)
    if len(B) == 3:
        # Reverse the exterior points while preserving the internal order.
        first = min(B)
        reflected = list(reversed(range(first + 3, n))) + sorted(B) + list(reversed(range(first)))
        cut = reflected.index(p - 1) + 1
        rule = list(signs(n, cut))
        if vertical:
            rule[cut - 1] = 0
        assert tuple(rule) == height_pattern([heights[i] for i in reflected])
        left, right = g[:first], g[first + 2 :]
        other = inverse(
            [*reversed(right), *(v or None for v in g[first : first + 2]), *reversed(left)],
            cut,
            [heights[i] for i in reflected],
        )
        assert (cut - p) % 2 == (n - 3) % 2
        assert all(data.depths[i] == other.depths[reflected.index(i)] for i in range(n))
        for i, j in combinations(range(n), 2):
            if vertical and i == p - 1 and j == p:
                continue
            assert data.x_contact(i, j) == other.x_contact(reflected.index(i), reflected.index(j))
        old, new = indices(n, p), indices(n, cut)
        assert all((old[i] == new[reflected.index(i)]) == (i in B) for i in range(n))
    return len(B)


def contact_tests():
    rng = Random(192)
    counts = Counter()
    for n in range(5, 8):
        for vertical in (False, True):
            for p in range(1, n):
                m = n - int(vertical)
                for c in product((1, 2, 4), repeat=m - 1):
                    labels = list(range(n))
                    rng.shuffle(labels)
                    size = one_pattern(n, p, vertical, c, labels)
                    counts[vertical, size] += 1
    print("Contact patterns", sum(counts.values()), counts, flush=True)


def reversal():
    for N in range(2, 14, 2):
        n = N + 3
        a = inverse([3 * N, 3 * N] + [N + 2] * N, 2)
        b = inverse([N + 2] * N + [3 * N, 3 * N], N + 2)
        reorder = [N, N + 1, N + 2, *reversed(range(N))]
        assert a.model_cover == a.sheet_cover == b.model_cover == b.sheet_cover == 1
        assert a.opposite_indices().count(0) == 0 and indices(n, 2).count(0) == N // 2
        assert a.opposite_indices() == tuple(indices(n, N + 2)[i] for i in reorder)
        for r in range(1, 5):
            for S in combinations(range(n), r):
                d = a.colength(S)
                assert d == b.colength([reorder[i] for i in S])
                if r == 3:
                    assert d == (3, 3, 1 + N, 2 * N)[sum(i < 3 for i in S)]
        S = set(range(4))
        assert [a.colength(S) - a.colength(S - {j}) for j in range(4)] == [N + 1] * 3 + [2]
    print("All reversal examples through fifteen sheets verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    rational_arcs()
    reversal()
    contact_tests()
