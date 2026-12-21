"""Recover labelled contacts from leading and univariate data.

Use the tree identity and the prime-power zeros from delgado-recovery.tex.
All factors, products, equalities, elimination steps and candidate roots are
exact. The recovery routine sees neither the tree nor the contact table.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, pairwise, product
from math import prod
from random import Random

import networkx as nx
from sympy import Poly, factorint, integer_nthroot, symbols


def signature(matrix):
    """The data read off from the orders of the one-variable specializations."""
    answer = []
    for i, row in enumerate(matrix):
        d = Counter()
        for j, contact in enumerate(row):
            if j == i:
                continue
            for p, e in factorint(contact).items():
                for k in range(1, e + 1):
                    d[int(p) ** k] += 1
        answer.append(d)
    return answer


def determinant_form(matrix):
    """A cofactor after dividing row i by x_i, stored by exponent tuple."""
    from functools import cache

    n = len(matrix)

    @cache
    def det(cols):
        if not cols:
            return {(0,) * n: 1}
        result = Counter()
        i = len(cols) - 1
        for h, j in enumerate(cols):
            sign = 1 if (i + h) % 2 == 0 else -1
            terms = (
                [(k, matrix[i][k]) for k in range(n) if k != i]
                if i == j
                else [(j, -matrix[i][j])]
            )
            for exponent, coeff in det(cols[:h] + cols[h + 1 :]).items():
                for k, w in terms:
                    q = exponent[:k] + (exponent[k] + 1,) + exponent[k + 1 :]
                    result[q] += sign * w * coeff
        return {e: a for e, a in result.items() if a}

    poly = det(tuple(range(n - 1)))
    assert all(e[-1] > 0 for e in poly)
    entries = {e[:-1] + (e[-1] - 1,): a for e, a in poly.items()}
    return Poly.from_dict(entries, *symbols(f"x:{n}"))


def prufer_form(matrix):
    """Independent direct expansion by labelled trees."""
    n = len(matrix)
    d = Counter()
    for word in product(range(n), repeat=n - 2):
        edges = nx.from_prufer_sequence(word).edges()
        d[tuple(word.count(i) for i in range(n))] += prod(
            matrix[i][j] for i, j in edges
        )
    return Poly.from_dict(dict(d), *symbols(f"x:{n}"))


def tree_matrix(tree, n):
    def trace(i, j):
        path = nx.shortest_path(tree, i, j)
        return prod(tree[a][b]["weight"] for a, b in pairwise(path))

    def weight(i, j):
        if i == j:
            return 0
        w = F(trace(i, j))
        assert w.denominator == 1
        return w.numerator

    table = [[weight(i, j) for j in range(n)] for i in range(n)]
    x = symbols(f"x:{n}")
    f = Poly(prod(d["weight"] for _, _, d in tree.edges(data=True)), *x)
    for v in set(tree) - set(range(n)):
        assert tree.degree(v) >= 3
        f *= Poly(sum(trace(v, i) * x[i] for i in range(n)), *x) ** (tree.degree(v) - 2)
    return table, f.set_domain("ZZ")


def split_tree(T):
    """Find the candidate internal adjacency tree by projective ratios."""
    n = len(T.gens)
    nodes = []
    for form, exponent in T.factor_list()[1]:
        if form.total_degree() != 1 or form.TC() != 0:
            raise ValueError("a factor is not linear homogeneous")
        w = tuple(int(form.coeff_monomial(x)) for x in T.gens)
        if min(w) <= 0:
            raise ValueError("the linear form is not positive")
        nodes.append((w, exponent))
    internal = nx.Graph()
    internal.add_nodes_from(range(len(nodes)))
    for u, v in combinations(internal, 2):
        first = nodes[u][0]
        second = nodes[v][0]
        ratios = [F(a, b) for a, b in zip(first, second)]
        if len(set(ratios)) == 2:
            A = frozenset(i for i, r in enumerate(ratios) if r == ratios[0])
            B = frozenset(range(n)) - A
            internal.add_edge(u, v, sides=(A, B))
    if not nx.is_tree(internal):
        raise ValueError("ambiguous or impossible adjacency data")
    return nodes, internal


def assignments(n, internal):
    """Use a neighboring split to orient each edge."""
    nodes = list(internal)
    if len(nodes) == 1:
        yield (nodes[0],) * n
        return
    if len(nodes) == 2:
        first = internal[0][1]["sides"][0]
        for q in (0, 1):
            yield tuple(q if i in first else 1 - q for i in range(n))
        return
    possible = [set(nodes) for _ in range(n)]
    for u, v in internal.edges():
        if internal.degree(u) == 1:
            u, v = v, u
        w = next(x for x in internal[u] if x != v)
        C, D = internal[u][w]["sides"]
        A, B = internal[u][v]["sides"]
        if not (A & C and A & D):
            A, B = B, A
        if not (A & C and A & D) or (B & C and B & D):
            raise ValueError("incompatible splits")
        reduced = internal.copy()
        reduced.remove_edge(u, v)
        for i in range(n):
            possible[i] &= nx.node_connected_component(reduced, u if i in A else v)
    if any(len(A) != 1 for A in possible):
        raise ValueError("incomplete leaf assignment")
    yield tuple(next(iter(A)) for A in possible)


def candidate(nodes, internal, location, M):
    n = len(location)
    if any(
        internal.degree(v) + location.count(v) != exp + 2
        for v, (_, exp) in enumerate(nodes)
    ):
        return None

    def median(i, j, k):
        a, b, c = location[i], location[j], location[k]
        common = set(nx.shortest_path(internal, a, b))
        common &= set(nx.shortest_path(internal, a, c))
        common &= set(nx.shortest_path(internal, b, c))
        (v,) = common
        return v

    rows = []
    for i in range(n):
        k = next(j for j in range(n) if j != i)
        ratios = [F(1)] * n
        for j in range(n):
            if j not in (i, k):
                row = nodes[median(i, j, k)][0]
                ratios[j] = F(row[j], row[k])
        power = M[i] / prod(ratios)
        if power.denominator != 1:
            return None
        root, exact = integer_nthroot(power.numerator, n - 1)
        if not exact or any((q * root).denominator != 1 for q in ratios):
            return None
        rows.append([int(q * root) if j != i else 0 for j, q in enumerate(ratios)])
    if any(rows[i][j] != rows[j][i] for i, j in combinations(range(n), 2)):
        return None
    return rows


def recover(T, hist):
    n = len(T.gens)
    if n == 2:
        c = int(T.as_expr())
        return [[0, c], [c, 0]]
    nodes, internal = split_tree(T)
    M = [int(T.coeff_monomial(x ** (n - 2))) for x in T.gens]
    solutions = []
    for loc in assignments(n, internal):
        w = candidate(nodes, internal, loc, M)
        if (
            w
            and signature(w) == hist
            and determinant_form(w) == T
            and w not in solutions
        ):
            solutions.append(w)
    if len(solutions) != 1:
        raise ValueError("not a unique admissible tree")
    return solutions[0]


def experiment(tree, n):
    w, form = tree_matrix(tree, n)
    assert determinant_form(w) == form
    if n <= 6:
        assert prufer_form(w) == form
    assert recover(form, signature(w)) == w


def example(groups, edges):
    n = sum(groups)
    g = nx.Graph()
    k = 0
    for j, size in enumerate(groups):
        for _ in range(size):
            g.add_edge(k, n + j, weight=60)
            k += 1
    for i, j, t in edges:
        g.add_edge(n + i, n + j, weight=t)
    return g, n


def random_tree(n, rng):
    groups = [[i] for i in range(n)]
    g = nx.Graph()
    vertex = n
    scale = 2**n
    while len(groups) > 1:
        # The last merge has degree at least three.
        count = rng.randrange(2, len(groups) + 1)
        if count == len(groups) - 1:
            count += 1
        rng.shuffle(groups)
        children = groups[:count]
        groups = groups[count:]
        for (child,) in children:
            w = scale * rng.randint(1, 6) if child < n else F(1, 2)
            g.add_edge(vertex, child, weight=w)
        groups.append([vertex])
        vertex += 1
    return g


def matchings(a, b, c):
    return [[0, a, b, c], [a, 0, c, b], [b, c, 0, a], [c, b, a, 0]]


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    # A pair where the prime-power test is essential.
    a = matchings(16, 2, 2)
    b = matchings(1, 8, 8)
    T = determinant_form(a)
    assert T == determinant_form(b) and signature(a) != signature(b)
    assert recover(T, signature(a)) == a and recover(T, signature(b)) == b
    # Equal leading form AND prime-power data. Neither is a possible
    # contact matrix for a completely symmetric semigroup (unit contacts).
    c, d = matchings(4, 2, 1), matchings(1, 2, 4)
    assert determinant_form(c) == determinant_form(d) and signature(c) == signature(d)
    print("Verified both algebraic ambiguities before the geometric tests.")
    rng = Random(12214)
    cases = [
        example([2, 1, 2], [(0, 1, F(1, 2)), (1, 2, F(1, 3))]),
        example([2, 2, 0, 2], [(0, 2, F(1, 2)), (1, 2, F(1, 3)), (2, 3, F(1, 5))]),
    ]
    for n in range(3, 8):
        cases.extend((random_tree(n, rng), n) for _ in range(5))
    for tree, n in cases:
        experiment(tree, n)
    print(
        f"Recovered all {len(cases)} labelled tables, with {sum(n <= 6 for _, n in cases)} Prüfer checks."
    )
    print("Two-group example:", T.as_expr())


if __name__ == "__main__":
    main()
