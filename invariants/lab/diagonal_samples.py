"""Choose rational orthogonal coordinates for the diagonal sample theorem.

Run with k and N to test all lower sets of size N. Enumeration is intended
for small instances. The model is the tree for product(alpha_i+1)<=N with
an extra arm, conjugated by a product of rational Householder matrices.
The modular rank check certifies nonzero minors in characteristic zero.
"""

import argparse
import json
from pathlib import Path
from random import Random

from flint import nmod_mat
from tree_jets import design, tree

PRIME = 1000000007


def lower_sets(k, N):
    zero = (0,) * k
    current = {frozenset([zero])}
    for _ in range(1, N):
        larger = set()
        for S in current:
            for a in S:
                for i in range(k):
                    v = (*a[:i], a[i] + 1, *a[i + 1 :])
                    if v not in S and all(
                        (*v[:j], c - 1, *v[j + 1 :]) in S for j, c in enumerate(v) if c
                    ):
                        larger.add(S | {v})
        current = larger
    return current


def reduce_shapes(model, p):
    n = model.graph.size
    out = []
    for M in model.shapes:
        A = nmod_mat(n, n, p)
        for (i, j), v in M.todok().items():
            A[i, j] = int(v.p) * pow(int(v.q), -1, p) % p
        out.append(A)
    return out


def frame(model, vectors, p):
    """First N columns after applying the reflections in list order."""
    g = model.graph
    block = 1 << g.k
    m = g.core // block
    N = g.degree + 1
    if len(set(model.mass[:m])) != 1 or m < N:
        raise ValueError("Use a tree with the extra arm.")
    F = nmod_mat(m, N, [int(i == j) for i in range(m) for j in range(N)], p)
    for v in vectors:
        a = nmod_mat(m, 1, [w % p for w in v], p)
        beta = 2 * pow(sum(c * c for c in v), -1, p) % p
        F -= a * ((a.transpose() * F) * beta)
    W = nmod_mat(g.size, N, p)
    for i in range(m):
        for j in range(N):
            W[i * block, j] = int(F[i, j])
    return W


def differences(model, shapes, vectors, p):
    """Project actual power coefficients, then difference against the Nth diagonal."""
    g = model.graph
    n, N = g.size, g.degree + 1
    U = frame(model, vectors, p)
    UT = U.transpose()
    powers = {(0,) * g.k: U}
    out = {}
    for a in sorted(g.witnesses, key=sum)[1:]:
        V = nmod_mat(n, N, p)
        for j, h in enumerate(a):
            if h:
                b = (*a[:j], h - 1, *a[j + 1 :])
                V -= shapes[j] * powers[b]
        powers[a] = V
        diagonal = UT * V
        reference = int(diagonal[N - 1, N - 1])
        out[a] = [(int(diagonal[j, j]) - reference) % p for j in range(N - 1)]
    return out


def find_frame(model, trials=8, p=PRIME):
    g = model.graph
    N = g.degree + 1
    if not (g.reserve and g.cross):
        raise ValueError("Use the reserved cross construction.")
    m = g.core // (1 << g.k)
    tests = lower_sets(g.k, N)
    shapes = reduce_shapes(model, p)
    rng = Random(73519 + N + 10 * g.k)
    for _ in range(trials):
        vectors = [tuple(rng.randrange(1, 31) for i in range(m)) for j in range(N)]
        D = differences(model, shapes, vectors, p)
        if all(nmod_mat([D[a] for a in S if any(a)], p).det() != 0 for S in tests):
            return vectors, len(tests)
    raise ArithmeticError("Try more frames or a different verification prime.")


def write(model, vectors, path):
    model.write(path)
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    data["reflections"] = vectors
    data["vary_diagonal"] = [j * (1 << model.graph.k) for j in range(model.graph.degree + 1)]
    Path(path).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("k", type=int)
    cli.add_argument("N", type=int)
    cli.add_argument("--json", type=Path)
    args = cli.parse_args()
    G = tree(args.k, args.N - 1, True, True)
    model = design(G)
    vectors, count = find_frame(model)
    print("Matrix size", G.size, "varying entries", args.N, "maximal lower sets verified", count)
    if args.json:
        write(model, vectors, args.json)
