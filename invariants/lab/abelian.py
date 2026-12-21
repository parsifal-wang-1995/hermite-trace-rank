"""A rational separating hyperplane for the mixed-linear entropy cone.

Two independent finite checks of the eight-variable counterexample use
projections of the 64 outcomes, and spans of subgroups of (Z/4)^3.
No LP solver, numerical logarithms or external tables are used.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from random import Random

# A, B, C are axes. D, E, F are the opposite face diagonals.
# The eighth label contributes two columns.
generators = {
    "A": [(1, 0, 0)],
    "B": [(0, 1, 0)],
    "C": [(0, 0, 1)],
    "D": [(0, 1, 1)],
    "E": [(1, 0, 1)],
    "F": [(1, 1, 0)],
    "G": [(1, 1, 1)],
    "H": [(1, -1, 0), (0, 0, 2)],
}
letters = "".join(generators)


def subsets(chars: str):
    for r in range(len(chars) + 1):
        for a in combinations(chars, r):
            yield "".join(a)


def test_form(h):
    """Positive output witnesses failure of the linear-rank inequality."""

    def gain(x, y):
        return h(x + y) - h(y)

    def info(x, y, z=""):
        return gain(x, z) - gain(x, y + z)

    t = (
        gain("D", "BC")
        + gain("E", "AC")
        + gain("F", "AB")
        + gain("G", "AD")
        + gain("G", "BE")
        + gain("G", "CF")
    )
    u = h("AB") + h("AC") + h("BC") - 2 * h("ABC")
    e = h("A") + h("B") + h("C") - h("ABC")
    c2 = h("E") - gain("G", "B") + t + u
    odd = (
        h("D")
        + h("E")
        + h("F")
        - gain("G", "BC")
        - gain("G", "AC")
        - gain("G", "AB")
        + 3 * t
        + e
        + u
    )
    a2 = 3 * gain("H", "DEF") + info("D", "A", "F") + info("DE", "C") + info("DE", "G")
    aN = info("H", "A") + gain("G", "FC") + gain("C", "FG") + 2 * info("C", "G")
    lhs = info("H", "AF") + info("H", "C") + info("H", "G") - info("H", "F")
    m = gain("F", "DE")
    return lhs - 2 * m - a2 - aN - c2 - 2 * odd, (lhs, m, t, e, u, c2, odd, a2, aN)


def canonical(s: str):
    return "".join(sorted(set(s)))


def entropy():
    """All logarithms are integers. Each joint output has equal-size fibers."""
    samples = []
    for a, b, c in product(range(4), repeat=3):
        samples.append(
            (
                a,
                b,
                c,
                (b + c) % 4,
                (a + c) % 4,
                (a + b) % 4,
                (a + b + c) % 4,
                ((a - b) % 4, 2 * c % 4),
            )
        )
    ranks = {}
    for s in subsets(letters):
        counts = Counter(tuple(x[letters.index(i)] for i in s) for x in samples)
        assert len(set(counts.values())) == 1
        r = len(counts).bit_length() - 1
        assert len(counts) == 2**r and counts.total() == 64
        ranks[s] = r
    return ranks


def group_ranks():
    """Represent each label by its actual subgroup instead."""

    @lru_cache(None)
    def add(s):
        if not s:
            return frozenset([(0, 0, 0)])
        g = add(s[:-1])
        for col in generators[s[-1]]:
            g = frozenset(
                tuple((y + j * x) % 4 for y, x in zip(v, col))
                for v in g
                for j in range(4)
            )
        return g

    return {s: len(add(s)).bit_length() - 1 for s in subsets(letters)}


def coefficients():
    coeff = {}
    for word in subsets(letters):
        val = test_form(lambda s, word=word: int(canonical(s) == word))[0]
        if val:
            coeff[word] = val
    # The empty-set coefficient never contributes on a normalized rank.
    coeff.pop("", None)
    return coeff


def matrix_ranks(t):
    """Exact Smith profile over Z_2, one group of columns per label."""
    from sympy import Matrix

    @lru_cache(None)
    def cost(s):
        cols = [c for key in s for c in generators[key]]
        total = 0
        before = 0
        for k in range(1, min(3, len(cols)) + 1):
            vals = set()
            for I in combinations(range(3), k):
                for J in combinations(cols, k):
                    x = abs(int(Matrix([[c[i] for c in J] for i in I]).det()))
                    if x:
                        vals.add((x & -x).bit_length() - 1)
            if not vals:
                break
            current = min(vals)
            total += t ** (current - before)
            before = current
        return total

    return lambda s: cost(canonical(s))


def random_fields():
    """Sanity checks over prime fields on general subspaces of varying sizes."""
    rnd = Random(5813283)
    for p in [2, 3, 5, 7]:
        for _ in range(100):
            n = rnd.randrange(1, 9)
            cols = {
                i: [
                    [rnd.randrange(p) for _ in range(n)]
                    for _ in range(rnd.randrange(n + 1))
                ]
                for i in letters
            }

            @lru_cache(None)
            def rk(s, cols=cols, n=n, p=p):
                basis = {}
                for key in s:
                    for row in cols[key]:
                        x = row
                        for j in range(n):
                            if x[j] == 0:
                                continue
                            if j in basis:
                                x = [(u - x[j] * v) % p for u, v in zip(x, basis[j])]
                            else:
                                inverse = pow(x[j], -1, p)
                                basis[j] = [u * inverse % p for u in x]
                                break
                return len(basis)

            def h(s, rk=rk):
                return rk(canonical(s))

            gap, (lhs, m, t, e, u, c2, odd, a2, aN) = test_form(h)
            assert min(m, t, e, u, c2, odd, a2, aN) >= 0
            if p == 2:
                assert h("DEF") - h("DF") <= c2
            else:
                assert h("F") - m <= odd
            assert lhs <= 2 * m + a2 + h("DEF") - h("DF")
            assert lhs <= 2 * h("F") + aN
            assert gap <= 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--coefficients", action="store_true")
    opts = parser.parse_args()
    h = entropy()
    assert h == group_ranks()
    gap, terms = test_form(lambda s: h[canonical(s)])
    assert gap == 1 and terms == (3, 1, 0, 0, 0, 0, 0, 0, 0)
    assert all(h[letters.replace(i, "")] == h[letters] for i in letters)
    coeff = coefficients()
    assert sum(x * h[s] for s, x in coeff.items()) == 1
    # Balance by subtraction of all private directions.
    bal = coeff.copy()
    for key in letters:
        g = sum(x for s, x in coeff.items() if key in s)
        assert g <= 0
        bal[letters] = bal.get(letters, 0) - g
        other = letters.replace(key, "")
        bal[other] = bal.get(other, 0) + g
    assert sum(x * h[s] for s, x in bal.items()) == 1
    assert all(sum(x for s, x in bal.items() if i in s) == 0 for i in letters)
    print("Eight variables, 64 equiprobable samples, 256 ranks, lhs=3, bound=2")
    print(
        "Coefficients",
        len(coeff),
        "balanced L1",
        sum(map(abs, bal.values())),
        "weighted by columns",
        sum(abs(x) * (len(s) + int("H" in s)) for s, x in bal.items()),
    )
    if opts.coefficients:
        for s in subsets(letters):
            if coeff.get(s) or bal.get(s):
                print(s, coeff.get(s, 0), bal.get(s, 0), h[s])
    for t in [F(0), F(1, 11), F(1, 2), F(2, 3), F(97, 100), F(1)]:
        rho = matrix_ranks(t)
        gap, terms = test_form(rho)
        assert terms == (3 * t - t * t, t, 0, 0, 0, 0, 0, 0, 0), (t, terms)
        assert gap == t - t * t
    print("2-adic lift, 6 exact parameters, discrepancy t(1-t) OK")
    random_fields()
    print("400 subspace arrangements over four prime fields OK")


if __name__ == "__main__":
    main()
