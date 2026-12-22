"""Check branch optimization by minors, flags and independent truncation."""

import sys
from fractions import Fraction as Q
from itertools import pairwise, product
from math import ceil, floor, lcm, prod
from pathlib import Path
from random import Random

from branch_lattice import branch_midpoint

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "invariants" / "lab"))
from branch_filtrations import hilbert, orders, u, vector_rows
from placed import Radical, bits, certify, roots


def original_table(e, rows):
    """Undo the j/e shift on the power columns from the Fourier verifier."""
    h = lcm(*e)
    weights = [j * h // n for n in e for j in range(n)]
    out = {}
    for mask, x in orders(e, rows, False).items():
        value = x - sum(weights[j] for j in bits(mask))
        assert value % h == 0
        out[mask] = value // h
    return out


def raw_certificate(delta, e, q, solution):
    """Test all feasible indicator directions at the proposed prices.

    Compute the derivative by successive ranks of optimal minors,
    independently of the elimination order used to find the solution.
    """
    n = sum(e)
    y = solution.squared_prices
    full = (1 << n) - 1
    assert len(y) == n and min(y) > 0
    tight = []
    start = 0
    for count in e:
        stop = start + count
        for i in range(start, stop):
            j, d = (i + 1, Q(1)) if i + 1 < stop else (start, q * q)
            assert y[i] >= d * y[j]
            if y[i] == d * y[j]:
                tight.append((i, j))
        start = stop
    scores = {s: q ** (2 * v) * prod(y[i] for i in bits(s)) for s, v in delta.items()}
    maxima = [max(v for s, v in scores.items() if s.bit_count() == k) for k in range(n + 1)]
    terms = [b / a for a, b in pairwise(maxima)]
    assert all(x >= z for x, z in pairwise(terms))
    assert roots(terms) == solution.value
    checks = 0
    for s in range(1, full):
        if any(s & (1 << j) and not s & (1 << i) for i, j in tight):
            continue
        difference = -roots(1 / y[i] for i in bits(s))
        for k, (x, z) in enumerate(pairwise(terms + [Q(0)]), 1):
            if x == z:
                continue
            rank = max(
                (r & s).bit_count()
                for r, v in scores.items()
                if r.bit_count() == k and v == maxima[k]
            )
            difference = difference + (Radical.sqrt(x) - Radical.sqrt(z)).scale(rank)
        assert difference.sign() >= 0
        checks += 1
    return checks


def smith(delta, shifts):
    least = [
        min(
            x + sum(shifts[j] for j in bits(mask))
            for mask, x in delta.items()
            if mask.bit_count() == k
        )
        for k in range(len(shifts) + 1)
    ]
    return tuple(b - a for a, b in pairwise(least))


def layer_check(e, rows, delta):
    data = vector_rows(rows)
    n = sum(e)
    count = 0
    # Prices in two different ordered regions, including an entire
    # unit step and repeated levels. Both signs of a branch shift occur.
    for mode in range(3):
        prices = [
            [Q(g - mode, 3) - (Q(j, d) if mode == 0 else Q(int(j > 0), mode)) for j in range(d)]
            for g, d in enumerate(e)
        ]
        w = [x for p in prices for x in p]
        alpha = smith(delta, [-x for x in w])
        for t in [Q(j, 6) for j in range(-8, 19)] + list(alpha):
            ell = [
                max(j + 1 + d * (ceil(t + x) - 1) for j, x in enumerate(p))
                for d, p in zip(e, prices)
            ]
            prev = [a - d for a, d in zip(ell, e)]
            actual = n - hilbert(e, data, ell) + hilbert(e, data, prev)
            assert actual == sum(x >= t for x in alpha)
            # Rounding individual adjusted orders must preserve the Smith list.
            assert smith(delta, [ceil(-x - t) for x in w]) == tuple(ceil(x - t) for x in alpha)
            count += 1
    return count


def twist_check(e, rows):
    data = vector_rows(rows)
    n = sum(e)
    m = n + 1
    for ell in product(*(range(2 * h + 1) for h in e)):
        shifted = tuple(tuple(f * u ** (2 * h - i) for f, h, i in zip(row, e, ell)) for row in rows)
        # The uniform shift by t^2 keeps the polynomial arithmetic integral.
        delta = original_table(e, shifted)
        alpha = smith(delta, [-2] * n)
        mass = sum(Q(m) ** (-x) for x in alpha)
        encoded = floor(mass + Q(1, 3 * m))
        value = 0
        j = 0
        while encoded:
            encoded, digit = divmod(encoded, m)
            value += j * digit
            j += 1
        assert value == hilbert(e, data, ell)
    return prod(2 * h + 1 for h in e)


def random_rows(e, seed):
    # Unimodular change of output coordinates on a diagonal lattice,
    # with a range of t-adic orders and cancellations in its minors.
    n = sum(e)
    rng = Random(seed)
    v = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(2 * n):
        i, j = rng.sample(range(n), 2)
        v[i] = [a - b for a, b in zip(v[i], v[j])]
    exponents = [rng.randrange(3) for _ in range(n)]
    for row, x in zip(v, exponents):
        k = 0
        result = []
        for d in e:
            result.append(sum(row[k + j] * u ** (d * x + j) for j in range(d)))
            k += d
        yield tuple(result)


if __name__ == "__main__":
    cases = checks = tests = 0
    for e in ((2,), (3,), (4,), (2, 1), (2, 2), (3, 1), (1, 2, 1), (1, 1, 1, 1)):
        for seed in range(3):
            rows = tuple(random_rows(e, seed + 31))
            delta = original_table(e, rows)
            sheets = orders(e, rows, True)
            tests += layer_check(e, rows, delta)
            for q in (Q(1, 2), Q(3, 4)):
                original = branch_midpoint(delta, e, q)
                checks += raw_certificate(delta, e, q ** lcm(*e), original)
                split = branch_midpoint(delta, e, q, split=True)
                # The split calculation must also satisfy the independent
                # unrestricted certificate on the actual sheet-basis minors.
                check = certify(
                    sheets, max(sheets), q, {i: 1 / y for i, y in enumerate(split.squared_prices)}
                )
                assert check is not None and check.value == split.value
                assert (original.value - split.value).sign() == int(max(e) > 1)
                cases += 1
    sample = ((1, 1), (u, 0), (u**2, 0), (0, u**3))
    twists = twist_check((2, 2), sample)
    print(
        f"{cases} normalization comparisons, {checks} price directions, {tests} graded ranks and rounded lists, {twists} twisted Hilbert values"
    )
