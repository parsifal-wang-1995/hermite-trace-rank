"""Recover ramification and contacts from pair midpoint readings only.

The oracle side starts with exact finite Puiseux expansions. All tests
use the normalization nu(t)=L with an L-th root of t as uniformizer.
With three or more branches the decoder receives only the rational
numbers Z(pair)^2 and their labels. The integer ramification scale
is fixed by the least common multiple convention in the paper.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from random import Random

import networkx as nx


def contact(f, a, g, b, L):
    """A term (c,h) represents c * exp(2*pi*i*h/L), c a positive integer."""
    for d in sorted(set(f) | set(g)):
        c, h = f.get(d, (0, 0))
        z, k = g.get(d, (0, 0))
        if c != z or (h + a * d - k - b * d) % L:
            return d
    raise ValueError("two conjugates coincide")


def all_contacts(rows, e):
    L = lcm(*e)
    labels = [(i, k) for i, size in enumerate(e) for k in range(size)]
    return {
        ((i, k), (j, l)): contact(rows[i], k, rows[j], l, L)
        for (i, k), (j, l) in combinations(labels, 2)
    }


def greedy(indices, weights):
    """A minimum ordering on a finite ultrametric from the actual contacts."""
    left = set(indices)
    picked = []
    orders = []
    while left:
        cost, i = min(
            (sum(weights[min(i, j), max(i, j)] for j in picked), i) for i in left
        )
        picked.append(i)
        left.remove(i)
        orders.append(cost)
    return orders


def read(alpha):
    return sum(F(1, 2**x) for x in alpha)


def unpack(value, size):
    m = value.denominator
    assert m & (m - 1) == 0
    bits = m.bit_length() - 1
    orders = [bits - k for k in range(bits, -1, -1) if value.numerator >> k & 1]
    if len(orders) != size or read(orders) != value:
        raise ValueError("invalid finite binary data")
    return orders


def infer_size(square):
    """Recognize the number of sheets in a one- or two-branch reading."""
    if square == 1:
        return 1
    if square <= 3:
        return 2
    if square < 4:
        return 3
    if square < 5:
        return 4
    if square < 6:
        extra = square - 5
        return 4 if extra.numerator.bit_count() == 2 else 5
    return int(square)


def raw_decode(r, squares):
    if r < 3:
        raise ValueError("at least three labelled branches required")
    counts = {p: infer_size(y) for p, y in squares.items()}

    def size(i, j):
        return counts[min(i, j), max(i, j)]

    e = []
    for i in range(r):
        j, k = [l for l in range(r) if i != l][:2]
        e.append((size(i, j) + size(i, k) - size(j, k)) // 2)
    assert all(e[i] + e[j] == s for (i, j), s in counts.items())
    return e, decode(e, {p: y / counts[p] for p, y in squares.items()})


def common_prefix(alpha, L):
    """Compute the split exponent and the shared part of the two profiles."""
    n = len(alpha)
    g = 1
    previous = 0
    gamma = [0] * n
    events = []
    while True:
        t = alpha[g] - alpha[g - 1]
        if t <= previous:
            raise ValueError("non-increasing split exponents")
        for s in range(n):
            gamma[s] += (t - previous) * (s // g)
        events.append((g, t))
        q = L // gcd(L, g * t)
        k = q * g
        if q == 1 or k >= n or alpha[k] - alpha[k - 1] == t:
            return t, gamma, events
        previous, g = t, k


def difference(a, b):
    return [u - v for u, v in zip(a, b)]


def merge(a, b):
    return sorted(a + b)


def hist_subtract(a, b):
    h = Counter(a)
    h.subtract(b)
    if any(v < 0 for v in h.values()):
        raise ValueError("cannot subtract these multisets")
    return sorted(h.elements())


def colour(C, D, eta, n1, n2):
    """Colour the elements of a merge using a signed shifted histogram."""
    lists = [[], []]
    sizes = n1, n2
    D = D.copy()
    for v, m in sorted(Counter(C).items()):
        while m:
            l, r = map(len, lists)
            y = min(v + eta[i] for i, n in zip((l, r), sizes) if i < n)
            a, b = (
                sum(v + eta[i] == y for i in range(j, n)) for j, n in zip((l, r), sizes)
            )
            options = [
                (min(x, a), min(m - x, b))
                for x in range(m + 1)
                if l + x <= n1 and r + m - x <= n2 and min(x, a) - min(m - x, b) == D[y]
            ]
            if not options or len(set(options)) != 1:
                raise ValueError("invalid shifted histogram")
            u, w = options[0]
            if u + w == 0:
                u, w = (m, 0) if not a else (0, m)
            for i, count in enumerate((u, w)):
                for _ in range(count):
                    D[v + eta[len(lists[i])]] -= 1 - 2 * i
                    lists[i].append(v)
            m -= u + w
    assert not any(D.values()) and tuple(map(len, lists)) == sizes
    return lists


def triple(keys, e, info):
    """Recover three profiles using their three unordered pair measurements."""
    x, y = min(combinations(keys, 2), key=lambda p: info[tuple(sorted(p))][0])
    (z,) = set(keys) - {x, y}

    def data(i, j):
        return info[tuple(sorted((i, j)))]

    if data(x, z)[0] > data(x, y)[0]:
        x, y = y, x
    i, j, k = x, y, z
    t, g, A = data(i, j)
    t2, g2, B = data(i, k)
    top, g3, C = data(j, k)
    assert t == t2 and top >= t and all(a == b for a, b in zip(g, g2))

    def common(s):
        return g[s] if s < len(g) else g2[s]

    eta = [g3[s] - common(s) for s in range(max(e[j], e[k]))]
    assert min(eta) >= 0 and eta == sorted(eta)
    D = Counter(A)
    D.subtract(B)
    G, H = colour(C, D, eta, e[j], e[k])
    result = {
        j: [p + g3[s] for s, p in enumerate(G)],
        k: [p + g3[s] for s, p in enumerate(H)],
    }
    Fi = hist_subtract(A, difference(result[j], g))
    result[i] = [p + g[s] for s, p in enumerate(Fi)]
    return result


def decode(e, pairs, single=None):
    L = lcm(*e)
    info = {}
    for (i, j), number in pairs.items():
        alpha = unpack(number, e[i] + e[j])
        t, g, _ = common_prefix(alpha, L)
        res = difference(alpha, g)
        assert res == sorted(res) and min(res) >= 0
        info[i, j] = t, g, res
    singles = {}
    if len(e) < 3:
        if single is None:
            raise ValueError("first-branch reading required")
        singles[0] = unpack(single, e[0])
        if len(e) == 2:
            t, g, C = info[0, 1]
            right = hist_subtract(C, difference(singles[0], g))
            singles[1] = [h + k for h, k in zip(right, g)]
    for k in range(2, len(e)):
        for i, a in triple((0, 1, k), e, info).items():
            if i in singles:
                assert singles[i] == a
            singles[i] = a
    for (i, j), (t, g, C) in info.items():
        assert merge(difference(singles[i], g), difference(singles[j], g)) == C
    return singles, {key: t for key, (t, _, _) in info.items()}


def origins(rows, e, T):
    """Only for validation. Align the hidden conjugates to a spanning tree."""
    graph = nx.Graph()
    graph.add_nodes_from(range(len(e)))
    graph.add_weighted_edges_from((i, j, t) for (i, j), t in T.items())
    L = lcm(*e)
    offsets = {0: 0}
    tree = nx.maximum_spanning_tree(graph)
    for i, j in nx.bfs_edges(tree, 0):
        offsets[j] = max(
            range(e[j]), key=lambda l: contact(rows[i], offsets[i], rows[j], l, L)
        )
    return offsets


def from_profiles(e, singles, T):
    r = [
        [None, *[b - a for a, b in zip(singles[i], singles[i][1:])]]
        for i in range(len(e))
    ]
    labels = [(i, k) for i, size in enumerate(e) for k in range(size)]

    def entry(i, k, j, l):
        if i == j:
            return r[i][(l - k) % e[j]]
        value = r[j][(l - k) % e[j]]
        return T[i, j] if value is None else min(value, T[i, j])

    return {
        ((i, k), (j, l)): entry(i, k, j, l)
        for (i, k), (j, l) in combinations(labels, 2)
    }


def check(e, rows):
    weights = all_contacts(rows, e)
    labels = [[(i, k) for k in range(size)] for i, size in enumerate(e)]
    profiles = {i: greedy(a, weights) for i, a in enumerate(labels)}
    pairs = {
        (i, j): read(greedy(labels[i] + labels[j], weights))
        for i, j in combinations(range(len(e)), 2)
    }
    if len(e) >= 3:
        squares = {(i, j): (e[i] + e[j]) * v for (i, j), v in pairs.items()}
        recovered, (singles, T) = raw_decode(len(e), squares)
        assert list(e) == recovered
    else:
        singles, T = decode(e, pairs, read(profiles[0]))
    for i, a in profiles.items():
        assert infer_size(e[i] * read(a)) == e[i]
    assert singles == profiles
    for key in T:
        i, j = key
        assert T[key] == max(weights[u, v] for u in labels[i] for v in labels[j])
    choices = origins(rows, e, T)
    for ((i, k), (j, l)), d in from_profiles(e, singles, T).items():
        a = (i, (choices[i] + k) % e[i])
        b = (j, (choices[j] + l) % e[j])
        assert d == weights[min(a, b), max(a, b)]
    return len(pairs), len(weights)


def sample(e, rng):
    L = lcm(*e)
    common = gcd(*e)
    # Initial exponents shared by all branches. The last coefficient
    # below is private and enforces exact orbit size.
    prefix = {L: (1, 0)}
    if common > 1:
        prefix[L + L // common] = (1, 0)
    rows = []
    for i, n in enumerate(e):
        row = dict(prefix)
        if rng.random() < 0.3:
            row = {L: (rng.randint(1, 4), 0)}
        for _ in range(rng.randint(0, 3)):
            den = rng.choice([d for d in range(1, n + 1) if n % d == 0])
            exponent = rng.randint(1, 3) * L + L // den
            row[exponent] = (rng.randint(1, 3), rng.randrange(L))
        row[5 * L + L // n] = (100 + i, 0)
        shift = rng.randrange(n)
        rows.append({k: (v, (h + shift * k) % L) for k, (v, h) in row.items()})
    return rows


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    rng = Random(12972)
    rows = [
        {2: (1, 0), 3: (1, 0)},
        {2: (1, 0), 3: (1, 1), 9: (1, 0)},
        {2: (2, 0), 7: (1, 0)},
    ]
    sizes = [2, 2, 2]
    check(sizes, rows)
    weights = all_contacts(rows, sizes)
    sets = [[(i, k) for k in range(2)] for i in range(3)]
    example = {
        (i, j): greedy(sets[i] + sets[j], weights) for i, j in combinations(range(3), 2)
    }
    print("Three pair profiles:", example)
    print(
        "Decoded single profiles and maximum contacts:",
        decode(sizes, {p: read(v) for p, v in example.items()}),
    )
    calls = total = 0
    tests = 0
    for _ in range(240):
        count = rng.randint(1, 6)
        sizes = [rng.choice((1, 2, 3, 4, 6, 8, 12)) for _ in range(count)]
        a, b = check(sizes, sample(sizes, rng))
        calls += a
        total += b
        tests += 1
    for count in (3, 4, 5):
        sizes = [12] * count
        for _ in range(15):
            a, b = check(sizes, sample(sizes, rng))
            calls += a
            total += b
            tests += 1
    print(
        f"{tests} exact Puiseux tests using {calls} pair inputs, validating {total} contacts."
    )


if __name__ == "__main__":
    main()
