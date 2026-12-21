"""Boundary cases for the finite principal partition theorem.

Compressed repetitions keep this test small even when the formal
number of sheets is large. The second test compares the full answer
on seeded inputs with the independent active-minor certificate.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
from random import Random

from principal_grid import MatrixMass, Principal, T, certify, minor_table, shares


def path(r, d):
    """A shifted two-column block on every edge of a path."""
    if min(r, d) < 1:
        raise ValueError("The path length and spacing must be positive.")
    p = F(1, 2) ** d
    s = (1 + p) / 2
    L = 4 / p**2
    counts = [int(L * s)]
    n = 2 * r + 1
    rows = [[0] * n for _ in range(n)]
    rows[0][0] = 1
    target = [1 / L]
    for i in range(1, r + 1):
        for j, sign in ((2 * i - 1, 1), (2 * i, -1)):
            rows[i][j] = 1
            rows[i - 1][j] = sign * T**d
            rows[r + i][j] = sign * T ** (2 * d)
            a = s * (1 + p) if i < r else 1 + s * p
            m = L * a * p ** (-2 * i) / 2
            assert m.denominator == 1
            counts.append(int(m))
            target.append(p ** (2 * i) / L)
    return rows, counts, target


def verify_paths():
    for r, d in ((1, 1), (2, 1), (3, 1), (4, 1), (3, 2)):
        rows, counts, target = path(r, d)
        q = F(1, 2)
        M = MatrixMass(rows, q)
        assert M.bound == 2 * d
        # Compare the full bound, one step past the last displaced
        # price, and every shorter positive radius.
        full, stats = shares(rows, q, counts=counts)
        assert full == target
        assert Principal(M, q, r * d + 1, counts).central() == target
        for radius in range(1, r * d + 1):
            low = Principal(M, q, radius, counts).central()
            assert low[0] > target[0]
        if (r, d) == (3, 1):
            assert low[0] == F(17, 240) and target[0] == F(1, 16)
        print(
            f"n={M.n}, D={M.bound}, copies={sum(counts)}, K={r * d} gives {low[0]}, "
            f"K={r * d + 1} and {stats.radius} give {target[0]}"
        )
    # Check the repeated-column interpretation independently, by
    # actually copying the columns in a small nonsymmetric example.
    rows = [[1, 1, 0], [0, T, T**2]]
    counts = [3, 2, 1]
    thick = [[a for a, m in zip(row, counts) for _ in range(m)] for row in rows]
    for q in (F(1, 2), F(9, 10)):
        x, _ = shares(rows, q, counts=counts)
        lifted = [v for v, m in zip(x, counts) for _ in range(m)]
        assert lifted == shares(thick, q)[0]
        assert (
            certify(minor_table(thick, T), 63, q, dict(enumerate(lifted))) is not None
        )


def trials(seed, count):
    rng = Random(seed)
    tested = 0
    for _ in range(count):
        n = rng.choice((2, 3, 3, 4, 4, 5))
        r = rng.randrange(1, n + 2)
        rows = [
            [rng.choice((1, 1, 0, 0, -1, 2)) * T ** rng.randrange(4) for _ in range(n)]
            for _ in range(r)
        ]
        for j in range(n):
            if j and rng.random() < 0.4:
                for row in rows:
                    row[j] += row[j - 1]
            if rng.random() < 0.3:
                for row in rows:
                    row[j] += rng.choice((-1, 0, 0, 1)) * T ** rng.randrange(5)
        if not any(any(row) for row in rows):
            continue
        delta = minor_table(rows, T)
        for q in (F(1, 2), F(999, 1000), F(rng.randrange(1, 19), 19)):
            x, _ = shares(rows, q)
            assert (
                certify(delta, (1 << n) - 1, q, {i: v for i, v in enumerate(x) if v})
                is not None
            )
            tested += 1
    return tested


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    verify_paths()
    total = sum(trials(18761219 + s, 165 if args.extended else 5) for s in range(4))
    if args.extended:
        assert total == 1953
    print(f"{total} independently certified seeded instances")
