"""Independent tests of the binomial Pfaffian used in polynomiality.

A symmetric monomial on a Grassmannian is integrated once by the new
coefficient formula and once by ordinary fixed-point localization.
"""
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, prod

from adjugate_smoothing import elementary, tri


@cache
def entry(n, u, v):
    if not v:
        return comb(n, u)
    return sum(comb(t, u)*comb(t, v-1)-comb(t, u-1)*comb(t, v) for t in range(n))


@cache
def pfaffian(n, weights):
    if not weights:
        return 1
    return sum((-1)**(i+1)*entry(n, weights[0], v) *
               pfaffian(n, weights[1:i]+weights[i+1:])
               for i, v in enumerate(weights[1:], 1))


def binomial_value(n, powers):
    l = len(powers)
    ans = 0
    for term in set(permutations(powers)):
        weights = tuple(i+c for i, c in enumerate(term, 1))
        if l % 2:
            weights += (0,)
        ans += pfaffian(n, weights)
    return ans


def ordinary_value(n, powers):
    from fractions import Fraction

    l = len(powers)
    degree = l*(n-l)-sum(powers)
    if degree < 0:
        return 0
    weights = tuple(range(1, n+1))
    terms = set(permutations(powers))
    ans = Fraction(0)
    for subset in combinations(weights, l):
        roots = [-a-b for a, b in combinations_with_replacement(weights, 2)
                 if a in subset or b in subset]
        c = elementary(roots)[degree]
        val = sum(prod((-a)**j for a, j in zip(subset, term)) for term in terms)
        tangent = prod(b-a for a in subset for b in weights if b not in subset)
        ans += Fraction(c*val, tangent)
    return ans


def tests():
    total = 0
    for length in range(1, 6):
        for powers in combinations_with_replacement(range(5), length):
            if sum(powers) > 4:
                continue
            for n in range(length, 9):
                assert ordinary_value(n, powers) == binomial_value(n, powers), (n, powers)
                total += 1
            bound = tri(length)+sum(powers)
            seq = [binomial_value(n, powers) for n in range(bound+4)]
            for _ in range(bound+1):
                seq = [b-a for a, b in zip(seq, seq[1:])]
            assert not any(seq)
    print(total, "binomial Pfaffians checked against Grassmannian integrals.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    tests()
