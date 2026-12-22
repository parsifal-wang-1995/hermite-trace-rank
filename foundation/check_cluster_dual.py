"""Two-letter inversion using the scaled trace dual, and critical level checks."""

from fractions import Fraction as Q
from itertools import product

from cluster_moments import small_example
from flint import fmpz_mat


def generators(parts):
    """Basis before multiplication by t^d in degrees 0, 1 and 2."""
    labels = [g for g, m in enumerate(parts) for _ in range(m)]
    n = len(labels)
    rows = [[1] * n]
    rows.extend([int(i == j) for i in labels] for j in range(1, len(parts)))
    rows.extend(
        [int(i == j) for i in range(n)] for j, g in enumerate(labels) if j != labels.index(g)
    )
    return fmpz_mat(rows)


def pencils(parts):
    """One determinant pencil for each column. No cluster-size metadata in it."""
    A = generators(parts)
    n, r = sum(parts), len(parts)
    assert abs(A.det()) == 1
    # Multiplying the trace dual by t^2 leaves the dual basis to degree
    # two in degree zero. Compute it from the inverse, not cluster means.
    dual = A.inv().transpose()
    W = A.tolist()[:r]
    K = [[int(x) for x in row] for row in dual.tolist()[r:]]
    assert fmpz_mat(W + K).rank() == n
    assert all(not sum(x * y for x, y in zip(u, v, strict=True)) for u in W for v in K)

    def equation(j, h):
        e = [int(i == j) for i in range(n)]
        columns = [[*e, -h]]
        columns.extend([-x for x in u] + [u[j]] for u in W)
        columns.extend([-x for x in v] + [0] for v in K)
        return fmpz_mat(columns).det()

    return [(equation(j, 0), equation(j, 1)) for j in range(n)]


def recover(rows):
    """Recover the unlabeled sizes from just the rank defects."""
    n = len(rows)
    parts = []
    for m in range(1, n + 1):
        defect = sum((m - 1) * a + b == 0 for a, b in rows)
        if defect % m:
            raise ValueError("Inconsistent rank defect")
        parts.extend([m] * (defect // m))
    if sum(parts) != n:
        raise ValueError("Missing clusters")
    return tuple(parts)


def level(parts):
    labels = [g for g, m in enumerate(parts) for _ in range(m)]
    n, r = len(labels), len(parts)
    weights = [1 + Q(j + 1, r + 1) for j in range(r)]
    chosen = []
    for signs in product((0, 1), repeat=n + r):
        X, Y = signs[:r], signs[r:]
        a = sum(X)
        b = sum(weights[labels[i]] for i, x in enumerate(Y) if x) - sum(
            weights[g] for g, x in enumerate(X) if x
        )
        if (a, b) == (1, 0):
            assert sum(signs) == 2
            chosen.append((X, Y))
    assert len(chosen) == n
    chosen.sort(key=lambda w: w[1].index(1))
    assert all(x.index(1) == labels[i] for i, (x, _) in enumerate(chosen))
    for j, (X, Y) in enumerate(chosen):
        assert Y[j] == 1 and sum(Y) == 1
    # The actual coordinate rows on the chosen critical level.
    linear = fmpz_mat([[1 - 2 * x[g] for x, _ in chosen] for g in range(r)])
    quadratic = fmpz_mat([[1 - 2 * y[i] for _, y in chosen] for i in range(n)] + [[1] * n])
    assert linear.rank() == (r if r != 2 else 1)
    assert fmpz_mat(linear.tolist() + [[1] * n]).rank() == r
    assert quadratic.rank() == n


if __name__ == "__main__":
    for parts in [(1, 1, 1), (2, 3), (1, 2, 2), (3, 4, 5), *small_example()]:
        recovered = recover(pencils(parts))
        assert recovered == tuple(sorted(parts))
        print(f"Two-letter rank defects recovered {recovered}.")
    for parts in [(1, 1, 1), (2, 3), (1, 2, 2), (3, 1, 2), (2, 2, 2, 2)]:
        level(parts)
    print("Enumerated all critical choices for five marked levels.")
