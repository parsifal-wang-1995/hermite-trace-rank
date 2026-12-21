"""Logarithmic extra restrictions when the number of sheets is odd.

The setup reads only masks of at most floor(n/2) bits. The returned
query list has no dependence on the unknown conductor vector. For a
query mask S, supply 2*(delta(S)-delta(complement S)) to the decoder.
All tests use exact integers and rational numbers.
"""

from fractions import Fraction as F
from itertools import combinations
from random import Random

from placed import bits, mask_of


def triples(n, lower):
    """Use one ordered partition of the other n-3 labels for each triple."""
    h = n // 2
    if n < 3 or n != 2 * h + 1:
        raise ValueError("odd size at least three required")
    w = {}
    for triple in combinations(range(n), 3):
        rest = [j for j in range(n) if j not in triple]
        a = mask_of(rest[: h - 1])
        b = mask_of(rest[h - 1 :])
        w[triple] = {i: lower(a | 1 << i) + lower(b | 1 << i) for i in triple}
    return w


def feasible(w, b):
    if any(isinstance(x, F) for x in b):
        from math import lcm

        denominator = lcm(*(x.denominator for x in b))
        data = [int(x * denominator) for x in b]
        for triple, m in w.items():
            x = [data[i] - denominator * m[i] for i in triple]
            if x.count(max(x)) < 2:
                return False
        return True
    for triple, m in w.items():
        x = [b[i] - m[i] for i in triple]
        if x.count(max(x)) < 2:
            return False
    return True


def reference(n, w):
    """Descend from zero. A normalized solution is a lower bound."""
    z = [0] * n
    width = max(max(m.values()) - min(m.values()) for m in w.values())
    floor = -(n - 1) * width
    while True:
        changed = False
        for triple, m in w.items():
            for i in triple:
                new = m[i] + max(z[j] - m[j] for j in triple if j != i)
                if z[i] > new:
                    z[i] = new
                    changed = True
                    if new < floor:
                        raise ValueError("inconsistent tropical triples")
        if not changed:
            return z


def cluster_order(n, w, z, with_family=False):
    """Compute all nontrivial clusters by closing pairs, then order the leaves."""
    required = [[0] * n for _ in range(n)]
    for triple, m in w.items():
        for k in triple:
            i, j = (l for l in triple if l != k)
            if not (z[i] - m[i] == z[j] - m[j] > z[k] - m[k]):
                required[i][j] |= 1 << k
                required[j][i] |= 1 << k

    def closure(i, j):
        done = 0
        result = (1 << i) | (1 << j)
        while result != done:
            new = result ^ done
            done = result
            for a in bits(new):
                for b in bits(done):
                    result |= required[a][b]
        return result

    family = {1 << i for i in range(n)} | {(1 << n) - 1}
    family.update(closure(i, j) for i, j in combinations(range(n), 2))
    tree = {s: [] for s in family}
    for s in family:
        parents = [t for t in family if t != s and t & s == s]
        if parents:
            tree[min(parents, key=int.bit_count)].append(s)

    def leaves(s):
        if not tree[s]:
            assert s.bit_count() == 1
            return list(bits(s))
        assert sum(tree[s]) == s
        return [i for t in sorted(tree[s]) for i in leaves(t)]

    order = leaves((1 << n) - 1)
    assert sorted(order) == list(range(n))
    return (order, family) if with_family else order


def design(order):
    """The first label is reserved, the others are paired at opposite points."""
    n = len(order)
    h = n // 2
    anchor = order[0]
    rest = order[1:]
    if n < 3 or n != 2 * h + 1 or sorted(order) != list(range(n)):
        raise ValueError("expected a permutation of an odd number of labels")
    queries = [
        mask_of([anchor, *rest[:h]]),
        mask_of([anchor, *rest[h:]]),
        mask_of(rest[: h + 1]),
    ]
    for values in ([h * h - r * r for r in range(h)], list(range(h))):
        for k in range(max(values).bit_length()):
            chosen = [rest[r if v >> k & 1 else r + h] for r, v in enumerate(values)]
            queries.append(mask_of([anchor, *chosen]))
    assert all(q.bit_count() == h + 1 for q in queries)
    return list(dict.fromkeys(queries))


def plan(n, lower):
    w = triples(n, lower)
    z = reference(n, w)
    order = cluster_order(n, w, z)
    return w, z, order[0], design(order)


def report(s, b):
    return 2 * sum(b[i] for i in bits(s)) - sum(b)


def decode(w, z, anchor, queries, readings):
    """Find b by solving only one-dimensional affine systems.

    The inputs assume a feasible solution exists. Values are allowed to
    be rational for testing. Integer b is automatic for the orders.
    """
    n = len(z)
    fixed = F(readings[queries[0]] + readings[queries[1]], 2)

    def passes(b):
        return all(report(s, b) == readings[s] for s in queries) and feasible(w, b)

    b = [x + fixed - z[anchor] for x in z]
    if passes(b):
        return b
    for i in range(n):
        if i == anchor:
            continue
        constant = [fixed] * n
        constant[i] = 0
        slope = [int(j == i) for j in range(n)]
        breaks = {}
        for j in range(n):
            if j not in (anchor, i):
                m = w[tuple(sorted((anchor, i, j)))]
                constant[j] = fixed + m[j] - m[anchor]
                point = fixed + m[i] - m[anchor]
                breaks.setdefault(point, []).append(j)
        left = None
        for right in [*sorted(breaks), None]:
            for s in queries:
                c = report(s, slope)
                if c == 0:
                    continue
                t = F(readings[s] - report(s, constant), c)
                if (left is None or left <= t) and (right is None or t <= right):
                    b = [a + t * v for a, v in zip(constant, slope)]
                    if passes(b):
                        return b
                break
            if right is None:
                break
            for j in breaks[right]:
                slope[j] = 1
                constant[j] -= right
            left = right
    raise ValueError("no feasible solution for the supplied extra readings")


def reconstruct(n, lower, query):
    """The routine calls query only on the chosen (h+1)-subsets."""
    w, z, o, queries = plan(n, lower)
    E = (1 << n) - 1
    readings = {s: 2 * (query(s) - lower(E ^ s)) for s in queries}
    b = decode(w, z, o, queries, readings)
    if any(x.denominator != 1 or x < 0 for x in b) or sum(b) % 2:
        raise ValueError("non-integral conductor data")
    return list(map(int, b)), queries


def isolated_table(n, j):
    """Odd complete intersection with a single exceptional sheet."""
    h = n // 2

    def delta(s):
        m = s.bit_count()
        return 3 * m * (m - 1) // 2 - max(0, 3 * m - 3 * h - 2 + ((s >> j) & 1))

    return delta


def checks_odd(n):
    h = n // 2

    def lower(s):
        assert s.bit_count() <= h
        return 3 * s.bit_count() * (s.bit_count() - 1) // 2

    w, z, o, queries = plan(n, lower)
    assert len(queries) <= 3 + (h - 1).bit_length() + (h * h).bit_length()
    E = (1 << n) - 1
    signs = set()
    for j in range(n):
        d = isolated_table(n, j)
        observed = {s: 2 * (d(s) - lower(E ^ s)) for s in queries}
        recovered = decode(w, z, o, queries, observed)
        assert recovered == [6 * h - 3 - int(j == i) for i in range(n)]
        signs.add(tuple(observed.values()))
    assert len(signs) == n
    return len(queries)


def checks_tree(n, rng, adaptive=None):
    """Probe all vertices and edge midpoints of a random weighted tree."""
    import networkx as nx

    tree = nx.Graph()
    nodes = list(range(n))
    v = n
    while len(nodes) > 1:
        rng.shuffle(nodes)
        for _ in range(2):
            tree.add_edge(v, nodes.pop(), weight=2 * rng.randrange(1, 10))
        nodes.append(v)
        v += 1
    dist = dict(nx.all_pairs_dijkstra_path_length(tree, weight="weight"))
    offset = [rng.randrange(0, 25) for _ in range(n)]
    w = {}
    for triple in combinations(range(n), 3):
        w[triple] = {}
        for i in triple:
            j, k = (x for x in triple if x != i)
            w[triple][i] = offset[i] - dist[j][k]
    z = reference(n, w)
    order = cluster_order(n, w, z)
    queries = design(order)
    if adaptive is not None:
        make_plan, solve = adaptive
        search = make_plan(n, w)
    vectors = [[offset[i] + dist[s][i] for i in range(n)] for s in tree]
    vectors += [
        [offset[i] + min(dist[s][i], dist[t][i]) + e["weight"] // 2 for i in range(n)]
        for s, t, e in tree.edges(data=True)
    ]
    vectors += [z]
    for b in vectors:
        assert feasible(w, b)
        if adaptive is not None:
            found, _ = solve(search, lambda s, b=b: report(s, b))
            assert tuple(b) == found
        else:
            obs = {s: report(s, b) for s in queries}
            assert decode(w, z, order[0], queries, obs) == b
    return len(vectors)


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    for n in (3, 5, 7, 9, 17, 33):
        used = checks_odd(n)
        print(
            f"{n} exceptional labels separated with {used} queries (lower bound {(n - 1).bit_length()})."
        )
    rng = Random(1222)
    total = sum(checks_tree(n, rng) for n in (3, 5, 7, 9, 11, 17) for _ in range(3))
    print(f"Decoded {total} exact tree data sets.")


if __name__ == "__main__":
    main()
