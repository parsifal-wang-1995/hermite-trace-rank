"""Exact checks on all partitions, primary and dual spaces, and lifting selectors."""

from fractions import Fraction as Q
from itertools import product
from random import Random

from block_actions import BlockAction, subsets
from check_orders import minors
from price_refinement import canonical, leading_matrix, leverage, negative_discount
from sympy import Matrix, Symbol, cancel, diag, eye


def partitions(E):
    if not E:
        yield ()
        return
    x = min(E)
    for cells in partitions(E - {x}):
        yield (frozenset((x,)), *cells)
        for i, C in enumerate(cells):
            yield (*cells[:i], C | {x}, *cells[i + 1 :])


def refines(A, B):
    return all(any(X <= Y for Y in B) for X in A)


def balanced(model, q):
    if q is not None:
        return model.obstruction(q) is None
    return all(negative_discount(z.polynomial) is None for z in model.inequalities())


def coarsest(model, q):
    chain = canonical(model, q)
    assert balanced(BlockAction(chain[-1], model.delta), q)
    for P in partitions(model.labels):
        if refines(P, model.groups) and balanced(BlockAction(P, model.delta), q):
            assert refines(P, chain[-1])
    return len(chain) - 1


def clusters():
    sizes = (1, 2, 4)
    colors = [j for j, m in enumerate(sizes) for _ in range(m)]
    G = frozenset(range(len(colors)))
    delta = {S: max(0, len(S) - 1) + len(S) - len({colors[i] for i in S}) for S in subsets(G)}
    model = BlockAction((G,), delta)
    assert len(canonical(model, Q(1, 4))) == 1
    path = canonical(model, Q(1, 2))
    assert [sorted(map(len, P)) for P in path] == [[7], [1, 6], [1, 2, 4]]
    assert canonical(model)[-1] == path[-1]


def main():
    for p in [(1, -2, 1), (0, 1, -1), (2, -1, 4), (0, 0)]:
        assert negative_discount(p) is None
    for p in [(1, -3, 2), (1, -5, 5), (-1, 3), (0, -1, 5)]:
        x = negative_discount(p)
        assert 0 < x < 1 and sum(h * x**i for i, h in enumerate(p)) < 0
    clusters()
    t = Symbol("t")
    rng = Random(5212)
    samples = []
    # Nonconstant flags lifted by a matrix with a nontrivial linear term.
    for n in (3, 4):
        for _ in range(5):
            e = [0] + [rng.randrange(3) for _ in range(n - 2)] + [2]
            U = eye(n)
            for i in range(n):
                U[0, i] = 1
            V = eye(n)
            V[1, 2] = t
            for _ in range(6):
                i, j = rng.sample(range(n), 2)
                if i:
                    U[i, :] += rng.choice((-1, 1)) * U[j, :]
            samples.append(diag(*(t**k for k in e)) * V * U)
    row = Matrix(
        [
            [1, 1, 1, 1, 1],
            [-t, -t, -t, t, 2 * t],
            [0, t * t, 0, 0, 0],
            [0, 0, t * t, 0, 0],
            [0, 0, 0, 0, t * t],
        ]
    )
    samples.append(row)
    tests = reductions = 0
    for A in samples:
        n = A.cols
        G = frozenset(range(n))
        model = BlockAction((G,), minors(A))
        scaled_dual = (t**2 * A.inv().T).applyfunc(cancel)
        assert model.depth == 2
        for shifts in product(range(3), repeat=n):
            U = leading_matrix(A, shifts)
            V = leading_matrix(scaled_dual, tuple(1 - w for w in shifts))
            assert U.rows + V.rows == n and (U * V.T).is_zero_matrix
            assert U.rows == model.length(tuple(w + 1 for w in shifts)) - model.length(shifts)
            reductions += 1
        for q in (None, Q(1, 3), Q(3, 4)):
            coarsest(model, q)
            tests += 1
        L = leverage((G,), A, 2, scaled_dual)
        assert refines(L[-1], canonical(model)[-1])
        assert balanced(BlockAction(L[-1], model.delta), None)
    assert len(L) == 3
    print(
        f"Coarsest refinements for {tests} cases checked against all partitions. {reductions} primal-dual pairs checked."
    )
    print("Two strict passes independently witnessed for the two refinement rules.")


if __name__ == "__main__":
    main()
