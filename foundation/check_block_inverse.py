"""Round trip using the earlier integer-grid algorithm as a scalar-only oracle.

The forward algorithm uses the generating matrix. The inverse receives only
the block sizes, the conductor bound and dyadic intervals for integer counts.
"""

import sys
from fractions import Fraction as Q
from pathlib import Path

from block_actions import BlockAction, subsets
from block_inverse import enclose, make_plan
from check_orders import minors
from sympy import Matrix, integer_nthroot

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "invariants" / "lab"))
from pivot_iteration import T as t
from principal_grid import MatrixMass, Principal


def forward(rows, sizes, plan, bits):
    q = Q(1, plan.base)
    p = plan.prime
    s = q ** (p - 1)
    M = MatrixMass(rows, q)
    answers = {}
    for counts in plan.queries:
        c = [a for a, m in zip(counts, sizes, strict=True) for _ in range(m)]
        grid = Principal(M, s, M.n * M.bound + 1, c)
        # The exact shares here are for one copy. Evaluate the original
        # power sum, then reveal only two dyadic endpoints to the decoder.
        lo, hi = Q(0), Q(0)
        for num, x in zip(c, grid.central(), strict=True):
            k, exact = integer_nthroot(num, p)
            assert exact
            a, b = enclose(num * x, p, bits + int(k).bit_length() + len(c).bit_length())
            lo += k * a
            hi += k * b
        scale = 1 << bits
        answers[counts] = (Q(lo * scale // 1, scale), Q(-((-hi * scale) // 1), scale))
    return answers


def validate(plan, M, inverse):
    assert M.quotas() == inverse.quotas()
    for prices, value in inverse.lengths().items():
        assert value == M.length([prices[M.of[i]] for i in range(M.n)])
    q = Q(1, plan.base)
    assert inverse.balanced == (M.obstruction(q) is None)
    for (g, ell), spectrum in inverse.distributions.items():
        G = M.groups[g]
        ranks = M.flag(g, ell)
        # Compute the minimum-norm base independently by repeatedly
        # contracting the largest union of minimum-density subsets.
        values = []
        left = G
        while left:

            def density(J, left=left, G=G, ranks=ranks):
                return q**M.depth + (1 - q) * sum(
                    q**i * (r[(G - left) | J] - r[G - left]) for i, r in enumerate(ranks)
                ) / len(J)

            value, _, take = min((density(J), -len(J), J) for J in subsets(left) if J)
            values.extend([value] * len(take))
            left = left - take
        assert tuple(values) == spectrum
    return len(inverse.distributions)


def inputs():
    for last in (0, 2):
        yield (2, 1), 2, [[1] * 3, [0, t, last * t], [0, 0, t * t]]
    yield (2, 2), 2, [[1] * 4, [0, t, t, 2 * t], [0, 0, t, t], [0, 0, 0, t * t]]
    yield (2, 2), 2, [[1, t, 0, 1], [t, 1, 0, t], [0, t, t, 0], [0, 0, 0, t * t]]
    yield (1, 1), 0, [[1, 1], [1, 0]]
    yield (2, 1, 1), 2, [[1] * 4, [0, 1, 0, 0], [0, 0, t, t], [0, 0, 0, t * t]]
    yield (
        (2, 2, 1),
        1,
        [[1] * 5, [0, 1, 1, 0, 1], [0, 0, t, 0, 0], [0, 0, 0, t, 0], [0, 0, 0, 0, t]],
    )
    yield (3,), 4, [[1] * 3, [0, t, t], [0, 0, t**4]]


def main():
    tested = readings = 0
    for sizes, C, rows in inputs():
        labels = tuple(range(sum(sizes)))
        blocks = [labels[sum(sizes[:i]) : sum(sizes[: i + 1])] for i in range(len(sizes))]
        data = BlockAction(blocks, minors(Matrix(rows)))
        assert data.depth <= C
        plan = make_plan(sizes, C)
        approx = forward(rows, sizes, plan, 44)
        recovered = plan.recover(approx, 44)
        tested += validate(plan, data, recovered)
        readings += len(approx)
        shifts = tuple(Q(i, 3) for i in range(len(sizes)))
        print(
            f"Blocks {sizes}, C={C}, p={plan.prime}, balanced={recovered.balanced}, shifted orders {recovered.smith(shifts)}",
            flush=True,
        )
    print(
        f"{readings} scalar intervals, {tested} conditional distributions and all quota minima recovered."
    )
    try:
        plan.recover(dict.fromkeys(approx, (0, 10**9)))
    except ArithmeticError:
        pass
    else:
        raise AssertionError("Failed to reject low precision")


if __name__ == "__main__":
    main()
