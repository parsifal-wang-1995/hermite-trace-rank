"""Exact positive rules on every lower set through a prescribed size.

All independent choices of signs of each row are included. The target
is computed from the empirical measure on those very nodes. For each
maximal even support the weights may be different. A final augmented
rank check excludes even a signed solution common to all supports.
"""
from itertools import product

from sympy import Matrix

from cross_design import DEN, cross, moments, monomial_matrix, solve


EXAMPLES = {
    (2, 12): [(535, 1567), (1567, 535), (2493, 3250), (3250, 2493),
              (3784, 4061), (4061, 3784)],
    (2, 14): [(397, 2186), (1451, 611), (2223, 2949), (2837, 1295),
              (3439, 3546), (3821, 4062), (4095, 3917)],
    (3, 10): [(658, 668, 635), (1874, 2878, 2885), (2880, 1823, 1855),
              (3669, 4030, 3651), (4031, 3655, 4053)],
}


def maximal_even(k, size):
    """Grow all downward closed sets of half-exponents with the given budget."""
    level = {frozenset({(0,)*k}): 1}
    while level:
        nxt = {}
        for rows, cost in level.items():
            maximal = True
            for a, j in product(rows, range(k)):
                b = tuple(x+int(i == j) for i, x in enumerate(a))
                add = 2**sum(x != 0 for x in b)
                if b in rows or cost+add > size:
                    continue
                if all(tuple(x-int(i == u) for i, x in enumerate(b)) in rows
                       for u, y in enumerate(b) if y):
                    maximal = False
                    nxt[rows | {b}] = cost+add
            if maximal:
                yield rows
        level = nxt


def example(k, size, reps):
    assert all(len(v) == k and min(v) > 0 and max(v) < DEN for v in reps)
    supports = list(maximal_even(k, size))
    union = set().union(*supports)
    full = list(cross(k, size))
    even = sorted((v for v in full if all(x % 2 == 0 for x in v)), key=sum)
    assert {tuple(2*x for x in a) for a in union} == set(even)
    mat = monomial_matrix(even, reps)
    rhs = moments(even, mat)
    prior = [DEN**2-max(v)**2 for v in reps]
    least = 1
    for rows in supports:
        ids = sorted(even.index(tuple(2*x for x in a)) for a in rows)
        V, b = mat[ids, :], rhs[ids, :]
        weighted = Matrix(len(reps), len(ids), lambda i, j: prior[i]*V[j, i])
        w = weighted*solve(V*weighted, b)
        assert 10000*min(w) > 1 and sum(w) == 1 and V*w == b
        assert V.rank() == len(rows)
        least = min(least, min(w))

    # Any common rule would have to solve the even system on the union.
    rank, augmented = mat.rank(), mat.row_join(rhs).rank()
    assert rank == len(reps) and augmented == rank+1
    assert 2**k*len(reps) == size*2**(k-1) < len(full)
    print(f"k={k}, N={size}, {len(supports)} maximal even supports, "
          f"{2**k*len(reps)} nodes, cross dimension {len(full)}")
    print(f"  least orbit mass > {int(least*10**6)-1}/10^6, "
          f"joint ranks {rank} and {augmented}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    for (k, size), reps in EXAMPLES.items():
        example(k, size, reps)
