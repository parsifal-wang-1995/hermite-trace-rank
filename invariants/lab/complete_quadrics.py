"""Exact Euler characteristic recurrence for generic covariance ML degrees.

Only Python integers are used. The Chern root convention is x_i = roots
of U dual. See covariance-polynomial.tex for the geometric proof.
"""

from __future__ import annotations

import argparse
from functools import cache
from itertools import combinations
from math import comb, factorial, prod

# The exponent of the hyperplane class H is implicit. Only x monomials
# are stored. The list index retains the total degree before setting H=1.
Exponent = tuple[int, ...]
Polynomial = dict[Exponent, int]
Linear = tuple[int, ...]  # (i,j,-k) means x_i + x_j - x_k. 0 denotes H.


def triangular(j: int) -> int:
    return j * (j + 1) // 2


@cache
def psi(indices: tuple[int, ...]) -> int:
    """Classical Lascoux coefficient via the Pfaffian formula (zero based)."""
    if not indices:
        return 1
    if len(indices) % 2 == 1:
        return sum(
            (-1) ** j * 2**i * psi(indices[:j] + indices[j + 1 :])
            for j, i in enumerate(indices)
        )
    i = indices[0]
    return sum(
        (-1) ** (j + 1)
        * sum(comb(i + a, b) for b in range(i + 1, a + 1))
        * psi(indices[1:j] + indices[j + 1 :])
        for j, a in enumerate(indices)
        if j
    )


@cache
def alternating_integral(n: int, monomial: Exponent) -> int:
    """Apply the alternating flag pushforward and Grassmannian integral."""
    if len(set(monomial)) != len(monomial) or any(x >= n for x in monomial):
        return 0
    sign = (-1) ** sum(x < y for x, y in combinations(monomial, 2))
    return sign * psi(tuple(i for i in range(n) if i not in monomial))


def add_linear(
    target: Polynomial, source: Polynomial, root: Linear, n: int, c: int
) -> None:
    """Add c times a linear form times source into target."""
    for r in root:
        sign = c if r >= 0 else -c
        if r == 0:
            for a, b in source.items():
                target[a] = target.get(a, 0) + sign * b
        else:
            i = abs(r) - 1
            for a, b in source.items():
                if a[i] + 1 < n:
                    m = a[:i] + (a[i] + 1,) + a[i + 1 :]
                    target[m] = target.get(m, 0) + sign * b


def multiply(
    rows: list[Polynomial], root: Linear, n: int, *, inverse: bool = False
) -> None:
    """Multiply by (1+root) or its reciprocal, truncated at the last row."""
    ks = range(1, len(rows)) if inverse else range(len(rows) - 1, 0, -1)
    for k in ks:
        add_linear(rows[k], rows[k - 1], root, n, -1 if inverse else 1)


def flag_characteristics(
    n: int, s_max: int, l: int, j: int = 0, u: int = 0
) -> list[int]:
    """Euler characteristics of all incidence flags up to projective dimension s_max."""
    assert 0 <= u <= j <= l < n
    blocks = (range(1, u + 1), range(u + 1, j + 1), range(j + 1, l + 1))
    block_vandermonde = [(a, -b) for group in blocks for a, b in combinations(group, 2)]
    relative = [
        (a, -b) for left, right in combinations(blocks, 2) for a in left for b in right
    ]
    equations = [(a, b) for a in range(1, u + 1) for b in range(a, j + 1)]
    offset = triangular(l) + len(equations) - len(relative)
    assert offset >= 0
    if offset > s_max:
        return [0] * (s_max + 1)
    start: Polynomial = {(0,) * l: 1}
    for root in block_vandermonde + equations:
        result: Polynomial = {}
        add_linear(result, start, root, n, 1)
        start = result
    rows = [start] + [{} for _ in range(s_max - offset)]
    for x in range(1, l + 1):
        for _ in range(n):
            multiply(rows, (x,), n)
            multiply(rows, (x, 0), n, inverse=True)
    for a, b in combinations(range(1, l + 1), 2):
        multiply(rows, (a, b, 0), n)
        multiply(rows, (a, -b), n, inverse=True)
        multiply(rows, (b, -a), n, inverse=True)
    for root in relative:
        multiply(rows, root, n)
    for root in equations:
        multiply(rows, root, n, inverse=True)
    denom = prod(factorial(len(group)) for group in blocks)
    result = []
    for row in rows:
        num = sum(v * alternating_integral(n, m) for m, v in row.items())
        assert num % denom == 0
        result.append(num // denom)
    return [
        sum(comb(s + 1, s - offset - a) * result[a] for a in range(s - offset + 1))
        for s in range(s_max + 1)
    ]


def euler(n: int, s_max: int) -> tuple[list[int], dict[int, list[int]]]:
    """Euler characteristics of the invertible locus and kernel strata."""
    assert n > 0 and 0 <= s_max < triangular(n)
    open_locus = list(range(1, s_max + 2))
    kernels = {}
    for l in range(1, n):
        if triangular(l) > s_max:
            break
        values = flag_characteristics(n, s_max, l)
        for s, x in enumerate(values):
            open_locus[s] += (-1) ** l * x
        for j in range(2, l + 1):
            table = kernels.setdefault(j, [0] * (s_max + 1))
            for u in range(j + 1):
                row = flag_characteristics(n, s_max, l, j, u)
                for s, x in enumerate(row):
                    table[s] += (-1) ** (l - j + u) * x
    return open_locus, kernels


def covariance(n: int, m_max: int | None = None) -> list[int]:
    """ML degree for linear spaces of dimensions 1 to m_max, inclusive."""
    if m_max is None:
        m_max = triangular(n)
    open_locus, kernels = euler(n, m_max - 1)
    b = []
    for s, a in enumerate(open_locus):
        correction = sum(
            (j - 1) * (-1) ** (triangular(j) - 1) * values[s]
            for j, values in kernels.items()
        )
        b.append(a - (n - 1) * sum(b) + correction)
    return [(-1) ** s * y for s, y in enumerate(b)]


# Left side of Table 1 in Sturmfels, Timme and Zwiernik (2020), plus m=1.
TABLE = {
    2: [1, 1, 1],
    3: [1, 3, 7, 7, 3, 1],
    4: [1, 5, 19, 45, 71, 81, 63, 29, 7, 1],
    5: [1, 7, 37, 135, 361, 753, 1245, 1625, 1661, 1323, 801, 347, 97, 15, 1],
    6: [
        1,
        9,
        61,
        299,
        1121,
        3395,
        8513,
        17867,
        31601,
        47343,
        60177,
        64731,
        58561,
        44131,
        27329,
        13627,
        5341,
        1511,
        289,
        31,
        1,
    ],
}


# Keep the published number in TABLE. Verify the proposed correction
# separately, so no change to the raw data can silently pass the test.
DISAGREEMENT = [(6, 17, 5341, 5289)]
MORE = {7: 4_070_319, 8: 343_291_855}
BINOMIAL = [
    (1,),
    (-3, 2),
    (7, -6, 6),
    (-15, 14, -14, 22),
    (31, -30, 30, -28, 92),
    (-63, 62, -62, 64, 12, 426),
    (127, -126, 126, -128, 196, 788, 2144),
    (-255, 254, -254, 256, -232, 1750, 8268, 11572),
]


def check_table(computed):
    differences = []
    checked = 0
    for n, row in TABLE.items():
        actual = computed[n]
        assert len(row) == len(actual) == triangular(n)
        assert actual[0] == 1
        for m, (original, result) in enumerate(
            zip(row[1:], actual[1:], strict=True), 2
        ):
            checked += 1
            if original != result:
                differences.append((n, m, original, result))
    print(
        "Table 1,",
        checked,
        "entries, differences (n, m, published, computed)",
        differences,
        flush=True,
    )
    assert checked == 50 and differences == DISAGREEMENT


def check(extended=False):
    computed = {}
    for n in TABLE:
        result = covariance(n)
        print("n", n, "degrees", result, flush=True)
        computed[n] = result
    check_table(computed)
    a, c = euler(6, 16)
    assert a[-1] == 69 and [c[j][-1] for j in range(2, 6)] == [-3190, 3740, 1348, -64]
    assert sum((-1) ** i * x for i, x in enumerate(computed[6][:16])) == -4038
    for n in range(1, 17):
        highest = min(len(BINOMIAL), triangular(n))
        row = covariance(n, highest)
        for m in range(1, highest + 1):
            assert row[m - 1] == sum(
                a * comb(n, i) for i, a in enumerate(BINOMIAL[m - 1])
            )
    print("Binomial rows m=1..8 through n=16 verified", flush=True)
    if extended:
        for n, expected in MORE.items():
            result = covariance(n, 17)[-1]
            print(f"m=17, n={n}, degree {result}", flush=True)
            assert result == expected


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--extended", action="store_true", help="include the two larger m=17 entries"
    )
    parser.add_argument(
        "--size", type=int, help="compute degrees for a chosen positive matrix size"
    )
    parser.add_argument(
        "--through", type=int, help="largest admissible model dimension to include"
    )
    args = parser.parse_args()
    if args.size is None:
        if args.through is not None:
            parser.error("--through requires --size")
        check(args.extended)
    else:
        if (
            args.size <= 0
            or args.through is not None
            and not 1 <= args.through <= triangular(args.size)
        ):
            parser.error("require n>0 and 1 <= m <= n(n+1)/2")
        print(covariance(args.size, args.through))
