"""Caustic, Maxwell and Stokes multiplicities for arbitrary Pham exponents.

The arguments a_i are the degrees of the partial derivatives. The function
is sum x_i**(a_i+1)/(a_i+1). Count by coordinate blocks, without enumerating
the product grid or its quadruples. With no arguments, perform independent
checks using rational cyclotomic arithmetic and published special cases.
"""
import argparse
from bisect import bisect_left
from fractions import Fraction as Q
from itertools import accumulate, combinations, product
from math import comb, lcm, prod
from operator import mul


def falling(n, k):
    return prod(n-i for i in range(k))


class Grid:
    def __init__(self, exponents):
        if not exponents or any(not isinstance(a, int) or a < 1 for a in exponents):
            raise ValueError("Provide one or more positive integer derivative exponents.")
        self.a = sorted((a for a in exponents if a > 1), reverse=True)
        self.rho = [Q(1, a) for a in self.a]
        self.prefix = list(accumulate(self.a, mul, initial=1))
        self.mu = self.prefix[-1]
        # c, p, q and the extra nonmatching antipodal pairs.
        self.sums = list(accumulate((2*a*a-a+(a*(a-2) if a % 2 == 0 else 0)
                                     for a in self.a), mul, initial=1))
        weights = set(self.rho)
        self.cuts = sorted(weights | {x+y for x in weights for y in weights})

    def counts(self, t):
        """Distinct ordered pairs, mixed triples and pure quadruples at lambda >= t."""
        hi = bisect_left(self.rho, t)
        lo = bisect_left(self.rho, t/2)
        prefix, sums = self.prefix, self.sums
        rest = self.mu//prefix[hi]
        pairs = prefix[hi]*falling(rest, 2)
        triples = prefix[hi]*falling(rest, 3)
        # All four labels may coincide in this intermediate count.
        total = prefix[lo]*(sums[hi]//sums[lo])
        for i in range(lo):
            # i is the first nonconstant coordinate, of either matching type.
            j = bisect_left(self.rho, t-self.rho[i])
            assert i < j <= hi
            total += (2*prefix[i]*self.a[i]*(self.a[i]-1) *
                      (prefix[j]//prefix[i+1])**2 * (sums[hi]//sums[j]))
        total *= rest**4
        repeated = (2*self.mu**2-self.mu)+(4*self.mu-3)*pairs+2*triples
        quadruples = total-repeated
        assert quadruples >= 0 and quadruples % 8 == 0
        return pairs, triples, quadruples

    def compute(self):
        tails = [falling(self.mu, k) for k in (2, 3, 4)]
        integrals = list(tails)  # one unit for every ordered tuple
        last = 0
        for t in self.cuts:
            counts = self.counts(t)
            assert all(0 <= v <= u for u, v in zip(tails, counts))
            integrals = [s+(t-last)*count for s, count in zip(integrals, counts)]
            tails, last = counts, t
        caustic = sum(self.mu-self.mu//a for a in self.a)
        values = (caustic, Q(integrals[0]-3*caustic, 2), Q(integrals[1], 2),
                  Q(integrals[2], 8))
        assert all(x >= 0 and x == int(x) for x in values)
        return tuple(map(int, values))


def exact_fourier_check(exponents):
    """Brute force every moment at each tuple on small grids, using a cyclotomic basis."""
    import sympy as sp

    grid = Grid(exponents)
    length = lcm(*grid.a)
    x = sp.Symbol("x")
    modulus = sp.Poly(sp.cyclotomic_poly(length, x), x)
    roots = [tuple(map(int, sp.Poly(x**e, x).rem(modulus).all_coeffs()))
             for e in range(length)]
    vectors = [(0,)*(modulus.degree()-len(row))+row for row in roots]
    labels = list(product(*(range(a) for a in grid.a)))
    moment = []
    for powers in labels[1:]:
        beta = [b*(length//a) for b, a in zip(powers, grid.a)]
        phases = [sum(b*v for b, v in zip(beta, p)) % length for p in labels]
        moment.append((sum(beta), [vectors[phase] for phase in phases]))
    moment.sort()
    # An independent test of zero for sums of two characters. The diagonal
    # pairs give the left side for mixed relations.
    sums = [[tuple(a+b for a, b in zip(v, w)) for w in vectors] for v in vectors]
    index = {v: i for i, v in enumerate(vectors)}
    rows = [(cost, [index[v] for v in phase]) for cost, phase in moment]

    def weight(i, j, k, l):
        for cost, phase in rows:
            if sums[phase[i]][phase[j]] != sums[phase[k]][phase[l]]:
                return Q(cost, length)
        raise AssertionError("Characters must separate nontrivial signed tuples")

    def distribution():
        for i, j in combinations(range(grid.mu), 2):
            yield 0, weight(i, i, i, j)
        for i, j, k in combinations(range(grid.mu), 3):
            yield 1, weight(i, i, j, k)
            yield 1, weight(j, j, i, k)
            yield 1, weight(k, k, i, j)
        for i, j, k, l in combinations(range(grid.mu), 4):
            yield 2, weight(i, j, k, l)
            yield 2, weight(i, k, j, l)
            yield 2, weight(i, l, j, k)

    freq = [{}, {}, {}]
    for kind, value in distribution():
        freq[kind][value] = freq[kind].get(value, 0)+1
        assert value in grid.cuts
    for threshold in grid.cuts:
        actual = tuple(mult*sum(count for v, count in hist.items() if v >= threshold)
                       for mult, hist in zip((2, 2, 8), freq))
        assert grid.counts(threshold) == actual
    return sum(sum(hist.values()) for hist in freq)


def test():
    assert Grid([1, 1]).compute() == (0, 0, 0, 0)
    # Vassiliev, arXiv:1701.03909, Theorems 3 and 4.
    for d in range(2, 201):
        c, m, mixed, pure = Grid([d]).compute()
        assert c == d-1 and m == comb(d-1, 2)
        assert 2*mixed == (d+1)*(d-1)*(d-2)
        assert 8*pure == (d-2)*((d+1)*(d-1)*(d-3)+int(d % 2 == 0))
    # Theorem 5 of the same paper for odd a,b.
    count = 0
    for a in range(3, 44, 2):
        for b in range(3, a+1, 2):
            pure = Grid([a, b]).compute()[-1]
            expected = (Q((a+1)*falling(a*b, 4), 8*a) +
                        Q((a-b)*falling(b, 4), 8*b) +
                        Q(((a-b)*(b-1)+1)*comb(a, 2)*comb(b, 2), a))
            assert pure == expected
            count += 1
    examples = [(d,) for d in range(2, 15)]
    examples += [(a, b) for a in range(2, 9) for b in range(2, a+1) if a*b <= 20]
    examples += [(2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 2, 5), (2, 3, 3), (2, 2, 2, 2)]
    total = sum(map(exact_fourier_check, examples))
    print(f"Checked 199 univariate and {count} odd plane formulas.")
    print(f"Checked all tails against {total} cyclotomic tests on {len(examples)} grids.")
    for sample in [(2, 2), (2, 3), (4, 4), (3, 4, 6), (2,)*10]:
        print(sample, Grid(sample).compute())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exponents", type=int, nargs="*")
    args = parser.parse_args()
    if args.exponents:
        data = Grid(args.exponents)
        print("Milnor number", data.mu)
        for label, value in zip(("Caustic", "Maxwell", "Mixed Stokes", "Pure Stokes"),
                                data.compute()):
            print(label, value)
    else:
        test()
