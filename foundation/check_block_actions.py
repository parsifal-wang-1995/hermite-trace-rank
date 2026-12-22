"""Independent finite tests of the conditional flags and the price certificates.

Compute all conditional ranks directly on truncated generators over Q.
Compare the support function in every subset direction against every ordered
elimination, and check the explicit three-sheet readings by their gradients.
"""

from fractions import Fraction as Q
from itertools import permutations, product
from random import Random

from block_actions import BlockAction, example, gaps, subsets
from flint import fmpz_mat


def all_vectors(model, q):
    """Ordered increments, without choosing a least pivot."""
    rows = set()
    for order in permutations(range(model.n)):
        S = frozenset()
        vector = [0] * model.n
        for i in order:
            T = S | {i}
            vector[i] = q ** (model.delta[T] - model.delta[S])
            S = T
        rows.add(tuple(vector))
    return rows


def dot(v, y):
    return sum(a * b for a, b in zip(v, y, strict=True))


def truncation(A, n, d):
    """A list of polynomial rows in increasing powers, plus t^d times the free module."""
    cols = {
        (i, j): [row[j - l][i] if l <= j else 0 for row in A for l in range(d)]
        for i in range(n)
        for j in range(d)
    }
    cache = {}

    def length(m):
        p = tuple(max(0, min(x, d)) for x in m)
        if p not in cache:
            matrix = [cols[i, j] for i in range(n) for j in range(p[i])]
            cache[p] = fmpz_mat(matrix).rank() if matrix else 0
        return cache[p] + sum(max(0, x - d) for x in m)

    delta = {
        S: len(S) * d - length(tuple(d if i in S else 0 for i in range(n)))
        for S in subsets(range(n))
    }
    return length, delta


def check_face(model, rows, q, g, ell, length):
    levels = model.flag(g, ell)
    # The gaps are prescribed, but the order inside the unit interval is
    # immaterial to this block. Use the reverse order from the certificate.
    r = len(ell)
    v = tuple((1 if h == g else q + (1 - q) * Q(r - h, r + 1)) * q ** (-ell[h]) for h in range(r))
    y = tuple(v[model.of[i]] for i in range(model.n))
    masses = {x: dot(x, y) for x in rows}
    best = max(masses.values())
    assert best == model.mass(y, q)
    active = [x for x, c in masses.items() if c == best]
    G = model.groups[g]
    ranks = {}
    for S in subsets(G):
        for j, level in enumerate(levels):
            m = tuple(j + ell[model.of[i]] for i in range(model.n))
            inc = length(tuple(t + (i in S) for i, t in enumerate(m))) - length(m)
            assert inc == level[S]
        ranks[S] = q**model.depth * len(S) + (1 - q) * sum(
            q**j * t[S] for j, t in enumerate(levels)
        )
        assert ranks[S] == max(sum(x[i] for i in S) for x in active)
    # Every greedy chain of subsets must be realized simultaneously.
    for order in permutations(G):
        prefix = frozenset()
        old = 0
        possible = active
        for i in order:
            prefix = prefix | {i}
            need = ranks[prefix] - old
            possible = [x for x in possible if x[i] == need]
            old = ranks[prefix]
        assert possible
    return len(ranks)


def check_certificate(model, rows, q):
    witness = model.certify(q)
    if witness is None:
        return 0
    y = witness.prices
    z = witness.competitor
    f = witness.factor

    def cost(v):
        m = max(dot(x, v) for x in rows)
        return (f * m + sum(witness.counts[model.of[i]] / v[i] for i in range(model.n))) / 2

    assert cost(z) == witness.upper_bound < witness.block_value == cost(y)
    # At y one active form already proves optimality on block prices.
    slope = max(rows, key=lambda x: dot(x, y))
    for g, G in enumerate(model.groups):
        assert f * sum(slope[i] * y[i] ** 2 for i in G) == len(G) * witness.counts[g]
    return 1


def triangle():
    q = Q(1, 2)
    A, B = example({0, 1, 2}), example({0, 2})
    for i, action in enumerate((A, B)):
        # The evaluations of (1,tX,t^2 X^2) at 0,1,2, and a pair
        # congruence with the other coordinate independent in degree one.
        rows = [[[1] * 3, [0] * 3], [[0] * 3, [0, 1, 2 - i * 2]]]
        _, delta = truncation(rows, 3, 2)
        assert delta == action.delta
    assert A.quotas() == B.quotas()
    assert A.obstruction(q) is None and B.obstruction(q)
    # Compare exact gradients for counts (1,4) in Q(sqrt(6)) and Q(sqrt(2)).
    # In both cases the gradient has the form (p*sqrt(k)+r) up to scale.
    for M, k, target, p, r in [
        (A, 6, (Q(3, 8), Q(3, 8), 1), (Q(2, 3), Q(2, 3), 0), (0, 0, 2)),
        (B, 2, (q * q, q, 1), (0, 1, 0), (2, 0, 2)),
    ]:
        rows = all_vectors(M, q)
        assert any(
            all(u + v == 2 * w for u, v, w in zip(x, y, target)) for x, y in product(rows, repeat=2)
        )
        for x in rows:
            a, b = dot(p, target) - dot(p, x), dot(r, target) - dot(r, x)
            assert (b >= 0 and (a >= 0 or b * b >= a * a * k)) or (a >= 0 and a * a * k >= b * b)
    print("Three sheets, equal quotas. Exact optima at counts (1,4) verified.")


def main():
    triangle()
    rng = Random(12931)
    tested = certs = pairs = 0
    for n in (3, 4, 5):
        for j in range(15):
            d = j % 3 + 1
            A = [
                [[rng.randint(-1, 1) for _ in range(n)] for _ in range(d)]
                for _ in range(rng.randrange(1, n))
            ]
            if j % 2:
                A.append([[1] * n] + [[0] * n] * (d - 1))
            length, delta = truncation(A, n, d)
            r = 1 + (j // 2) % min(3, n - 1)
            groups = [set(range(h, n, r)) for h in range(r)]
            model = BlockAction(groups, delta)
            for q in (Q(1, 3), Q(5, 6)):
                rows = all_vectors(model, q)
                for g in range(r):
                    for ell in gaps(model.sizes, model.depth, g):
                        tested += check_face(model, rows, q, g, ell, length)
                certs += check_certificate(model, rows, q)
                pairs += 1
    assert 0 < certs < pairs
    print(f"{tested} exact rank and slope tests in {pairs} instances, {certs} strict certificates.")


if __name__ == "__main__":
    main()
