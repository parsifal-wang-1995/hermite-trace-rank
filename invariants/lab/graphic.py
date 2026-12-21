"""Exact finite tests of the two graphic constructions in genus-bounds.tex.

Use k=6 for (i) the three-terminal construction at genus one and
(ii) the smaller path replacement construction at genus two.
The general arguments in the paper are combinatorial.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations, pairwise, permutations
from random import Random

Vertex = tuple
Edge = tuple[Vertex, Vertex]
Permutation = tuple[int, ...]
Inputs = tuple[set[object], ...]
A, B, C = ("A",), ("B",), ("C",)


def even(p: Permutation) -> bool:
    return sum(p[i] > p[j] for i, j in combinations(range(len(p)), 2)) % 2 == 0


def rotate(p: Permutation, v: Vertex) -> Vertex:
    if v[0] in ("port", "cell"):
        return (v[0], p[v[1]], *v[2:])
    if v[0] == "tuple":
        return ("tuple", tuple(p[i] for i in v[1]))
    return v


def edge(a: Vertex, b: Vertex) -> Edge:
    return (a, b) if a < b else (b, a)


def core(k: int) -> tuple[set[Vertex], dict[Edge, Edge]]:
    vertices: set[Vertex] = set()
    graph: dict[Edge, Edge] = {}

    def add(a: Vertex, b: Vertex) -> None:
        vertices.update([a, b])
        e = edge(a, b)
        assert a != b and e not in graph
        graph[e] = e

    for i in range(k):
        for j in range(k):
            add(("port", i), ("cell", i, j))
            add(("pos", j), ("cell", i, j))
        for t in range(i + 1):
            add(("pos", i), ("leaf", i, t))
    for p in permutations(range(k)):
        if even(p):
            for j in range(k):
                add(("tuple", p), ("cell", p[j], j))
    for new in (A, B, C):
        for v in list(vertices):
            add(new, v)
    return vertices, graph


@dataclass
class Example:
    k: int
    mode: str
    beta: Permutation
    vertices: set[Vertex]
    base: dict[Edge, Edge]
    left: dict[object, Edge]
    right: dict[object, Edge]
    packages: list[set[object]]


def example(k: int, mode: str) -> Example:
    vertices, base = core(k)
    beta = (1, 0, *range(2, k))
    if mode == "paths":
        for i in range(k):
            del base[edge(A, ("port", i))]
    left, right = dict(base), dict(base)
    packages = []
    for i in range(k):
        extra = [("extra", i, j) for j in range(i + 1)]
        vertices.update(extra)
        part = set()
        for graph, dest in [(left, i), (right, beta[i])]:
            end = ("port", dest)
            if mode == "paths":
                path = [A, *extra, end]
                local = list(pairwise(path))
            else:
                local = [(v, w) for v in extra for w in [A, B, end]]
            for index, (v, w) in enumerate(local):
                label = (i, index)
                graph[label] = edge(v, w)
                part.add(label)
        packages.append(part)
    for graph in (left, right):
        assert len(set(graph.values())) == len(graph)
    assert left.keys() == right.keys()
    return Example(k, mode, beta, vertices, base, left, right, packages)


def slots(t: Inputs) -> list[set[object]]:
    return [
        *t,
        *(u & v for u, v in combinations(t, 2)),
        *(u | v for u, v in combinations(t, 2)),
    ]


def components(edges: list[Edge]) -> tuple[int, dict[Vertex, Vertex]]:
    """Graphic rank by disjoint-set union. Isolated vertices need no entries."""
    parent = {}

    def root(a: Vertex) -> Vertex:
        while a in parent:
            parent[a] = parent.get(parent[a], parent[a])
            a = parent[a]
        return a

    rank = 0
    for a, b in edges:
        x, y = root(a), root(b)
        if x != y:
            parent[x] = y
            rank += 1
    return rank, {v: root(v) for v in parent}


def report(graph: dict[object, Edge], t: Inputs) -> list[tuple[int, int]]:
    return [(len(s), components([graph[e] for e in s])[0]) for s in slots(t)]


def states(ex: Example, i: int, t: Inputs) -> tuple:
    keys = ex.packages[i]
    if ex.mode == "paths":
        return tuple(keys <= s for s in t)
    partitions = []
    for s in t:
        _, group = components([ex.left[e] for e in keys & s])
        terms = [A, B, ("port", i)]
        partitions.append(
            tuple(group.get(a, a) == group.get(b, b) for a, b in combinations(terms, 2))
        )
    return tuple(partitions)


def parity_map(ex: Example, t: Inputs, inverse: bool = False) -> Inputs:
    # Package edges have the same keys on both sides. The names of their
    # port endpoints change by beta, so the states are intrinsic to the keys.
    query = tuple(slots(t))
    types = [states(ex, i, query) for i in range(ex.k)]
    i, j = next((i, j) for i, j in combinations(range(ex.k), 2) if types[i] == types[j])
    alpha = list(ex.beta)
    alpha[i], alpha[j] = alpha[j], alpha[i]
    p = tuple(alpha.index(t) for t in range(ex.k)) if inverse else tuple(alpha)
    assert even(p)

    def act(e: object) -> object:
        if e not in ex.base:
            return e
        x, y = ex.base[e]
        dest = edge(rotate(p, x), rotate(p, y))
        assert dest in ex.base
        return dest

    return tuple({act(e) for e in s} for s in t)


def verify_ports(ex: Example) -> None:
    """Test the full induced action of the 720 possible port permutations."""
    possible = []
    for p in permutations(range(ex.k)):
        if all(edge(rotate(p, x), rotate(p, y)) in ex.base for x, y in ex.base):
            possible.append(p)
    assert len(possible) == 360 and all(even(p) for p in possible)
    assert ex.beta not in possible


def run(mode: str, trials: int) -> None:
    ex = example(6, mode)
    verify_ports(ex)
    rng = Random(1283)
    g = 1 if mode == "triangles" else 2
    labels = sorted(ex.left, key=repr)
    probabilities = [0.01, 0.03, 0.1, 0.2, 0.52, 0.93, 1.0]
    for j in range(trials):
        t = tuple(
            {
                e
                for e in labels
                if rng.random() <= probabilities[(j + i) % len(probabilities)]
            }
            for i in range(g)
        )
        u = parity_map(ex, t)
        assert parity_map(ex, u, inverse=True) == t
        assert report(ex.left, t) == report(ex.right, u)
    if mode == "paths":
        # Exercise each of the five states before the repeated sixth one.
        left, right = set(), set()
        for j, keys in enumerate(ex.packages):
            ordered = sorted(keys)
            if j in (0, 1):
                left.update(keys)
            if j in (0, 2):
                right.update(keys)
            if j == 3:
                left.update(ordered[:1])
                right.update(ordered[1:])
        t = left, right
        assert len({states(ex, i, tuple(slots(t))) for i in range(6)}) == 5
        assert report(ex.left, t) == report(ex.right, parity_map(ex, t))
    print(
        mode, len(ex.vertices), "vertices", len(ex.left), "edges", trials, "round trips"
    )


if __name__ == "__main__":
    run("triangles", 80)
    run("paths", 80)
