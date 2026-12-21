"""Read a curve filtration from integer repetitions, using the exact version.

The only response to counts is the monic minimal polynomial of the
positive scalar Z in ascending order. The price, partition and radical
terms are not supplied. All input counts and calculations are exact.
The small-precision existence proof in the paper uses a different discount.
"""

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
from math import factorial, lcm

from flint import fmpq as F
from flint import fmpq_mat, fmpq_poly
from sympy import nextprime
from sympy.ntheory.modular import crt


def subsets(r):
    return [s for k in range(1, r + 1) for s in combinations(range(r), k)]


def coefficient_log(a):
    """Coefficients of log(sum_j a_j x^j) when a_0 = 1."""
    out = [F(0)]
    for j in range(1, len(a)):
        out.append(a[j] - sum((k * out[k] * a[j - k] for k in range(1, j)), F(0)) / j)
    return out


def radicands(poly):
    """Recover independent rational radicands from the conjugate moments."""
    poly = fmpq_poly(poly)
    n = poly.degree()
    if n < 2 or n & (n - 1) or poly[n] != 1:
        raise ValueError("Expected monic polynomial of degree 2^b.")
    b = n.bit_length() - 1
    sums = [F(n)]
    for j in range(1, 2 * b + 1):
        sums.append(-j * poly[n - j] - sum(poly[n - i] * sums[j - i] for i in range(1, j)))
    base = coefficient_log([F(1, factorial(2 * j)) for j in range(b + 1)])
    data = coefficient_log([sums[2 * j] / (n * factorial(2 * j)) for j in range(b + 1)])
    coeffs = [F(1)]
    for j in range(1, b + 1):
        coeffs.append(-sum(coeffs[j - i] * data[i] / base[i] for i in range(1, j + 1)) / j)
    roots = fmpq_poly(list(reversed(coeffs))).roots()
    if len(roots) != b or any(v <= 0 or m != 1 for v, m in roots):
        raise ValueError("Expected distinct positive rational radicands.")
    return [v for v, _ in roots]


def digits(value, q, lower, upper):
    """Sparse nonnegative Laurent list, coefficients below q's denominator."""
    a, b = q.p, q.q
    value *= q ** (-lower) * b ** (upper - lower)
    if value.q != 1:
        raise ValueError("Failed to clear denominator.")
    n = value.p
    degree = upper - lower
    if n < 0:
        raise ValueError("Expected nonnegative polynomial.")
    result = {}
    while n and degree >= 0:
        # Skip any absent leading coefficients by divisibility. No
        # factorization of b is needed, since 0 <= c_i < b.
        left, right = 0, degree + 1
        while left + 1 < right:
            mid = (left + right) // 2
            if n % b**mid:
                right = mid
            else:
                left = mid
        n //= b**left
        degree -= left
        c = (n % b) * pow(a, -degree, b) % b
        if not c:
            raise ValueError("Exponents outside proposed bounds.")
        result[degree + lower] = int(c)
        n = (n - c * a**degree) // b
        degree -= 1
    if n:
        raise ValueError("Invalid Laurent exponent bounds.")
    return result


@dataclass(frozen=True)
class Report:
    price2: tuple
    support: tuple
    jump: tuple
    groups: tuple


class BranchDesign:
    """Parameters computed without knowledge of the curve."""

    def __init__(self, indices, defect):
        if not indices or min(indices) < 1 or defect < 0:
            raise ValueError("Invalid branch data.")
        self.e = tuple(indices)
        self.r = r = len(indices)
        self.n = n = sum(indices)
        self.L = lcm(*indices)
        self.P = P = self.L * (defect + 1)
        self.defect = defect
        self.K = K = 16 * (P + 2)
        self.eta = F(1, 2 * K * (r + 1))
        self.base = int(nextprime(n))
        p = max(self.base, n * n + 2 * n)
        self.primes = {}
        for G in subsets(r):
            p = int(nextprime(p))
            self.primes[G] = p
        mods = [self.base**r] + [p * p for p in self.primes.values()]
        self.residue = []
        for i, e in enumerate(indices):
            tags = [self.base**i]
            for G, p in self.primes.items():
                tags.append((p - len(G) + 1 if i == G[0] else 1) if i in G else n + 1)
            val, H = crt(mods, [a * pow(e, -1, m) % m for a, m in zip(tags, mods, strict=True)])
            self.residue.append(int(val))
        self.mod = int(H)
        self.m = 64 * self.mod * K * (r + 1)
        a = self.mod * (4096 * (r + 1) + 2) * n**2
        self.q = F(1) - F(a, K * a - 1)
        assert self.q.q > n * n * (64 * self.m + self.mod)
        self.power = lru_cache(None)(lambda h: self.q**h)

    def up(self, i, power):
        """Round the positive (r+1)-st root upward in the chosen class."""
        m = self.r + 1
        floor = (power.p // power.q).root(m)
        ceil = int(floor) + (floor**m < power)
        return ceil + (self.residue[i] - ceil) % self.mod

    def read(self, counts, poly):
        if any((c - u) % self.mod for c, u in zip(counts, self.residue, strict=True)):
            raise ValueError("Inadmissible counts.")
        groups = []
        price2, support, jump = ([None] * self.r for _ in range(3))
        for s in radicands(poly):
            (G,) = [G for G, p in self.primes.items() if s.p % p == 0]
            groups.append(G)
            coeffs = digits(s, self.q, -self.r * self.P, self.r * self.P)
            assert sum(coeffs.values()) == sum(self.e[i] for i in G) * sum(
                self.e[i] * counts[i] for i in G
            )
            for i in G:
                powers = []
                for h, c in coeffs.items():
                    powers.extend([self.power(h)] * ((c // self.base**i) % self.base))
                assert len(powers) == sum(self.e[j] for j in G)
                price2[i] = s / sum(powers) ** 2
                support[i] = self.e[i] * counts[i] / price2[i]
                jump[i] = max(
                    a for t in combinations(powers, self.e[i]) if (a := sum(t)) <= support[i]
                )
        if sorted(i for G in groups for i in G) != list(range(self.r)):
            raise ValueError("Missing branch in reading.")
        return Report(tuple(price2), tuple(support), tuple(jump), tuple(sorted(groups)))


def box_section(a, slopes, high):
    """In at most three branches cut one- and two-dimensional faces.

    Each ray in the price box has a representative with a coordinate 1.
    On a section of this kind vertices are obtained by clipping the box
    successively against the half-spaces a.z >= b.z.
    """
    r = len(a)
    for i in range(r):
        polygon = []
        for code in (0,) if r == 1 else (0, 1) if r == 2 else (0, 1, 3, 2):
            point = [F(1)] * r
            for k in range(r - 1):
                if code >> k & 1:
                    point[(i + 1 + k) % r] = high
            polygon.append(tuple(point))
        for b in slopes:
            if a == b or not polygon:
                continue
            normal = [x - y for x, y in zip(a, b, strict=True)]
            new = []
            x = polygon[-1]
            h = dot(normal, x)
            for y in polygon:
                k = dot(normal, y)
                if (h < 0 < k) or (k < 0 < h):
                    d = h / (h - k)
                    new.append(tuple(z + d * (v - z) for z, v in zip(x, y, strict=True)))
                if k >= 0:
                    new.append(y)
                x, h = y, k
            polygon = list(dict.fromkeys(new))
        yield from polygon


def vertices(a, slopes, high):
    """Vertices of the part of the price box with a maximal."""
    r = len(a)
    if r <= 3:
        yield from box_section(a, slopes, high)
        return
    constraints = []
    for i in range(r):
        e = [F(int(i == j)) for j in range(r)]
        constraints.extend([(e, high), ([-z for z in e], F(-1))])
    constraints.extend(([x - y for x, y in zip(b, a, strict=True)], F(0)) for b in slopes if b != a)
    for eqs in combinations(constraints, r):
        rows, rhs = zip(*eqs, strict=True)
        mat = fmpq_mat(list(rows))
        if not mat.det():
            continue
        z = tuple(mat.solve(fmpq_mat(r, 1, list(rhs))).entries())
        if all(dot(h, z) <= t for h, t in constraints):
            yield z


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


class Filtration:
    """Adaptive local jumps and global discovery for fixed branch indices."""

    def __init__(self, design, oracle):
        self.design = design
        self.calls = 0
        self.groups = {}
        self.slopes = []
        self.evidence = []
        self._oracle = oracle
        self.answers = {}
        self.sectors = {}

    def query(self, counts):
        counts = tuple(counts)
        if counts not in self.answers:
            self.calls += 1
            rep = self.design.read(counts, self._oracle(counts))
            self.answers[counts] = rep
            self.groups[rep.groups] = self.groups.get(rep.groups, 0) + 1
        return self.answers[counts]

    def target(self, z):
        d = self.design
        floors = []
        for x in z:
            lo, hi = 0, d.P + 1
            while lo + 1 < hi:
                mid = (hi + lo) // 2
                if d.power(-mid) <= x:
                    lo = mid
                else:
                    hi = mid
            floors.append(lo)
        perm = sorted(range(d.r), key=lambda i: z[i] * d.power(floors[i]))
        return tuple(floors[i] * (d.r + 1) + perm.index(i) + 1 for i in range(d.r))

    def expose(self, z):
        d = self.design
        sector = self.target(z)
        if sector in self.sectors:
            return self.sectors[sector]
        R = d.r + 1
        T = [d.m**R * d.power(-2 * k) for k in sector]
        counts = [d.up(i, t) for i, t in enumerate(T)]
        steps = 0
        while True:
            a = self.query(counts)
            relative = [y**R / t for y, t in zip(a.price2, T, strict=True)]
            assert min(relative) >= 1
            j = relative.index(max(relative))
            if relative[j] <= (1 + d.eta) ** (2 * R):
                self.evidence.append((sector, steps))
                self.sectors[sector] = a.support
                return a.support
            new = d.up(j, T[j] * (a.jump[j] / d.e[j]) ** R)
            assert d.m // 2 <= new < counts[j]
            counts[j] = new
            steps += 1

    def learn(self):
        d = self.design
        forms = self.slopes
        if not forms:
            forms.append(self.expose((F(1),) * d.r))
        while True:
            points = {z for a in forms for z in vertices(a, forms, d.power(-d.P))}
            for z in sorted(points):
                a = self.expose(z)
                if dot(a, z) > max(dot(b, z) for b in forms):
                    forms.append(a)
                    break
            else:
                return self

    def hilbert(self, ell):
        if not self.slopes:
            raise ValueError("Call learn first.")
        d = self.design
        if len(ell) != d.r or min(ell) < 0:
            raise ValueError("Invalid precision.")
        g = [min(d.P - d.L, x * d.L // e) for x, e in zip(ell, d.e, strict=True)]
        excess = sum(max(0, x - e * d.defect) for x, e in zip(ell, d.e, strict=True))
        z = [d.power(-w) for w in g]
        value = max(dot(a, z) for a in self.slopes)
        coeffs = digits(value, d.q, -d.P, d.P)
        assert sum(coeffs.values()) == d.n
        return excess + sum(v * max(0, (-h + d.L - 1) // d.L) for h, v in coeffs.items())


def root_floor(r, bits):
    """Largest integer at most 2^bits times the positive square root."""
    return int(((r.p << (2 * bits)) // r.q).isqrt())


class RoundedPair(BranchDesign):
    """Finite enumeration to decode small two-branch examples.

    An answer is an integer w with |w - 2^bits Z| <= 1. The guard
    computation rejects ambiguous calls. This uses the discount of the
    exact design for convenience, not the global grid search in the proof.
    """

    def __init__(self, e, defect, bits):
        super().__init__(e, defect)
        if len(e) != 2:
            raise ValueError("This enumeration is for pairs.")
        self.bits = bits
        self.candidates = self.all_pairs()

    def all_pairs(self):
        # Unshifted increments have prescribed residues and nonnegative
        # integral parts adding to at most the defect bound.
        def costs(n, d):
            if n == 0:
                yield ()
            else:
                for i in range(d + 1):
                    for rest in costs(n - 1, d - i):
                        yield (i, *rest)

        h = [self.L * j // m for m in self.e for j in range(m)]
        lists = set()
        for d in costs(self.n, self.defect):
            a = tuple(x * self.L + y for x, y in zip(d, h, strict=True))
            if min(a) > 0:
                continue
            x, y = a[: self.e[0]], a[self.e[0] :]
            lists.add((False, x, y))
            for shift in range(-self.P, self.P + 1):
                v = tuple(sorted(x + tuple(z - shift for z in y)))
                lists.add((True, v, tuple(z + shift for z in v)))
        return [
            (tie, x, y, sum(self.power(h) for h in x), sum(self.power(h) for h in y))
            for tie, x, y in sorted(lists)
        ]

    def read(self, counts, value):
        guard = 4
        b = self.bits + guard
        center = value << guard
        d, e = [i * j for i, j in zip(self.e, counts, strict=True)]
        matches = []
        for tie, x, y, a, c in self.candidates:
            score = (
                root_floor(d * a + e * c, b) if tie else root_floor(d * a, b) + root_floor(e * c, b)
            )
            if score - (1 << guard) <= center <= score + 2 + (1 << guard):
                matches.append((tie, x, y, a, c))
        if len(matches) != 1:
            raise ValueError(f"{len(matches)} candidates. Increase precision or change discount.")
        tie, x, y, a, c = matches[0]
        s = d * a + e * c
        price2 = (s / a**2, s / c**2) if tie else (d / a, e / c)
        support = (d / price2[0], e / price2[1])
        jump = []
        for i, L in enumerate([x, y]):
            jump.append(
                max(
                    a
                    for items in combinations(L, self.e[i])
                    if (a := sum(self.power(h) for h in items)) <= support[i]
                )
            )
        return Report(price2, support, tuple(jump), ((0, 1),) if tie else ((0,), (1,)))
