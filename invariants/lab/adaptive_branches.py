"""Adaptive branch recovery with a number of probes independent of the defect.

The observation is either a rational square Z^2 on a price wall or a
quadratic irrational Z^2 on a linear piece. The scripts use the exact
rational discount grids, and count queries to the oracle, not classical
work on answers that were already returned.
"""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as F
from itertools import pairwise, product
from math import gcd, lcm
from random import Random

from branch_filtrations import hilbert
from branch_prices import TwoBranches
from placed import Radical
from repetition_budget import decode_square, matching, read_h
from sympy import integer_nthroot


def mass(pair, q):
    return tuple(sum(q**x for x in row) for row in pair)


def canonical_index(j):
    return (j, 1) if j >= 0 else (-j - 1, -1)


def read_poly(value, q, bound):
    """Recover Laurent coefficients on [-bound,2*bound] by modular division."""
    l = 3 * bound
    v, w = q.numerator, q.denominator
    num = value * q**bound * w**l
    assert num.denominator == 1
    x = num.numerator
    result = {}
    inv = pow(v, -1, w)
    unit = pow(inv, l, w)
    for j in reversed(range(l + 1)):
        c = x * unit % w
        if c:
            result[j - bound] = c
            x -= c * v**j
        x, rem = divmod(x, w)
        assert not rem
        unit = unit * v % w
    assert x == 0
    return result


def parse_wall(e, c, q, value, P, det):
    """The Laurent first moment identifies even walls with equal total charges."""
    U, V = (e[i] * c[i] for i in (0, 1))
    assert q.denominator > (U + V) * sum(e)
    data = read_poly(value, q, P)
    moment = sum(j * a for j, a in data.items())
    k, rest = divmod(moment - (U + V) * det, e[0] * e[1] * (c[1] - c[0]))
    assert not rest and min(data) == -abs(k)
    pool = read_poly(value / (U + V * q**k), q, P)
    assert sum(j * a for j, a in pool.items()) == det - e[1] * k
    return k, pool


def split(e, k, pool, P):
    """All possible adjacent slopes. A shared residue gives at most two choices."""
    L = lcm(*e)
    mod = [{L // size * i for i in range(size)} for size in e]
    mod[1] = {(a - k) % L for a in mod[1]}
    parts = defaultdict(list)
    for d, nu in pool.items():
        parts[d % L].extend([d] * nu)
    if set(parts) != mod[0] | mod[1]:
        return set()
    choices = []
    for r, group in parts.items():
        u, v = r in mod[0], r in mod[1]
        if len(group) != int(u) + int(v):
            return set()
        if u and v:
            a, b = group
            choices.append({(a, b + k), (b, a + k)})
        elif u:
            choices.append({(group[0], None)})
        else:
            choices.append({(None, group[0] + k)})
    out = set()
    for pieces in product(*choices):
        C = tuple(
            tuple(sorted(x for x in row if x is not None)) for row in zip(*pieces)
        )
        if all(min(row) >= 0 and max(row) <= P for row in C):
            out.add(C)
    assert len(out) <= 2 ** gcd(*e)
    return out


def intersect(left, right):
    """At q=1/2, find the sector to the right of the two-line crossing."""
    q = F(1, 2)
    a, b = mass(left, q)
    c, d = mass(right, q)
    assert a > c and d > b
    r = (a - c) / (d - b)
    k = r.numerator.bit_length() - r.denominator.bit_length()
    return k if F(2) ** k <= r else k - 1


def index_of(ratio, weights, d):
    return weights[0] * ratio[1] / (weights[1] * ratio[0]) * d


class Reader:
    def __init__(self, e, P, oracle, vary, force_grid=False):
        assert len(e) == 2 and min(e) > 0 and P >= 0
        self.e = e
        self.P = P
        self.oracle = oracle
        self.vary = vary
        self.force_grid = force_grid
        self.answers = {}
        self.scales = {}
        self.det = None
        self.same_charge = 0
        self.walls = 0
        self.m = 4
        while self.m * (self.m.bit_length() - 1) < 8 * (P + 1):
            self.m += 1
        self.h = 1 << (16 * sum(e) ** 2).bit_length()
        r = 2 * self.m * self.h + 1
        self.single = F(r - self.h, r)
        self.B = 2 * (2 * max(e)).bit_length()
        self.J = self.B * (3 * P + 1)
        self.V = 1
        while self.V <= (32 * self.h * self.J**2 << self.B):
            self.V *= 3

    def q(self, k):
        if not self.vary:
            return self.single
        if k in self.scales:
            return self.scales[k]
        v = self.V
        u = int(integer_nthroot(v**k >> self.B, k)[0])
        u -= (u - v) % self.h
        if u % 3 == 0:
            u -= self.h
        self.scales[k] = F(u, v)
        return self.scales[k]

    def read(self, q, c):
        if (q, c) in self.answers:
            return self.answers[q, c]
        value = self.oracle(q)(c)
        h = 1 if c[0] % 2 else -1
        obs = decode_square(self.e[::h], q, self.P, value, c[::h])
        if obs is None:
            value = value.rational() if isinstance(value, Radical) else value
            obs = (None, parse_wall(self.e, c, q, value, self.P, self.det))
            self.walls += 1
            if self.e[0] * c[0] == self.e[1] * c[1] and obs[1][0]:
                self.same_charge += 1
        else:
            j, v = obs
            det = sum(map(sum, v))
            if self.det is None:
                self.det = det
            assert self.det == det
            obs = (j if h == 1 else -j - 1, v[::h])
        self.answers[q, c] = obs
        return obs

    def count_ratio(self, r):
        """Design a parity-marked pair with q < (c_2/c_1)/r < 1/q."""
        m = self.m
        u = max(r, 1 / r)
        assert u <= m
        k = F(20 * m) // u
        d = 1 << (k.bit_length() - 1)
        small = d + (1 if r >= 1 else 2)
        residue = 2 if r >= 1 else 1
        large = residue + 4 * round((small * u - residue) / 4)
        c = (small, large) if r >= 1 else (large, small)
        assert self.single < F(c[1], c[0]) / r < 1 / self.single and max(c) <= 24 * m
        return c

    def trial(self, j, pairs):
        """Hit the middle predicted ratio among possible lines on this sector."""
        t, sgn = canonical_index(j)
        e = self.e[::sgn]

        def ratios(q):
            return {p: index_of(mass(p[::sgn], q), e, q ** (-2 * t - 1)) for p in pairs}

        def median(data):
            return sorted(data.values())[len(data) // 2]

        if self.vary:
            left, right = 1, self.J
            while right > left + 1:
                mid = (left + right) // 2
                if median(ratios(self.q(mid))) >= 2:
                    left = mid
                else:
                    right = mid
            k = right if median(ratios(self.q(right))) >= 2 else left
            q = self.q(k)
            c = (1, 2)[::sgn]
        else:
            q = self.single
            r = median(ratios(q))
            c = self.count_ratio(r if sgn == 1 else 1 / r)
        data = ratios(q)
        m = F(c[1], c[0]) if sgn == 1 else F(c[0], c[1])
        assert q * median(data) < m < median(data) / q
        return self.read(q, c), data, m, q

    def bisection(self, j):
        """Search a finite grid by the signed sector. No list of possible splits."""
        t, sgn = canonical_index(j)
        if self.vary:
            left, right = 1, self.J

            def ask(k):
                return self.read(self.q(k), (1, 2)[::sgn])
        else:
            m = self.m
            counts = []
            for p in range(2, (20 * m).bit_length()):
                for i in (0, 1):
                    for n in range(8 * m + i + 1, 24 * m + 1, 4):
                        counts.append((n, 2**p + 2 - i)[:: 1 - 2 * i])
            counts.sort(key=lambda c: F(c[1], c[0]), reverse=sgn == -1)
            left, right = 0, len(counts) - 1

            def ask(k):
                return self.read(self.single, counts[k])

        while right - left > 1:
            mid = (left + right) // 2
            s, obs = ask(mid)
            if s == j:
                return obs
            if s is None:
                below = sgn * obs[0] <= t
            else:
                below = (s if sgn == 1 else -s - 1) < t
            if below:
                left = mid
            else:
                right = mid
        for k in (left, right):
            s, obs = ask(k)
            if s == j:
                return obs
        raise ArithmeticError("predicted interval was missed")

    def neighbor(self, k, pool, j):
        """Find one adjacent line by bisecting the possible assignments."""
        if self.force_grid or gcd(*self.e) > self.J.bit_length():
            return self.bisection(j)
        t, sgn = canonical_index(j)
        choices = {p for p in split(self.e, k, pool, self.P) if 0 in p[::sgn][1]}
        while choices:
            (s, tbl), data, m, q = self.trial(j, choices)
            if s == j:
                return tbl

            if s is None:
                below = sgn * tbl[0] <= t
            else:
                below = (s if sgn == 1 else -s - 1) < t
            if below:
                choices = {p for p in choices if q * data[p] >= m}
            else:
                choices = {p for p in choices if data[p] <= q * m}
            assert 2 * len(choices) <= len(data)
        raise ArithmeticError("lost every possible split on a wall")

    def extreme(self, sgn):
        q = self.q(self.J)
        if self.vary:
            c = (1, 2)[::sgn]
        else:
            c = (1, 4 * self.m + 2) if sgn == 1 else (4 * self.m + 1, 2)
        j, v = self.read(q, c)
        assert j == (self.P if sgn == 1 else -self.P - 1)
        return v

    def run(self):
        start, end = self.extreme(-1), self.extreme(1)
        assert start != end
        confirmed = {start, end}
        pending = [(start, end)]
        ref = F(1, 2)
        while pending:
            left, right = pending.pop()
            j = intersect(left, right)
            anchor = right if j >= 0 else left
            (k, obs), _, _, _ = self.trial(j, {anchor})
            new = set()
            if k is not None:
                new.add(obs)
            else:
                s, pool = obs
                for p in (s - 1, s):
                    new.add(self.neighbor(s, pool, p))
            chain = sorted(new | {left, right}, key=lambda v: mass(v, ref)[1])
            inside = chain[chain.index(left) : chain.index(right) + 1]
            if len(inside) > 2:
                confirmed.update(inside)
                pending.extend(pairwise(inside))
            assert len(confirmed) <= self.e[0] * self.e[1] + 1
        # Fill every exposed sector without further readings.
        result = {}
        for j in range(-self.P - 1, self.P + 1):
            s = F(3, 2) * F(2) ** j

            def value(p, s=s):
                a, b = mass(p, ref)
                return a + s * b

            result[j] = max(confirmed, key=value)
        return result


def exercise(e, P, oracle, expected=None, verbose=False, stats=None):
    for vary in (True, False):
        r = Reader(e, P, oracle, vary)
        result = r.run()
        count = len(set(result.values()))
        assert len(r.answers) <= 2 + (2 * count - 3) * (1 + 2 * (gcd(*e) + 1))
        if stats is not None:
            stats[0] += r.same_charge
            stats[1] += r.walls
            stats[2] = max(stats[2], len(r.answers))
        # Check the recovered envelope against an independent evaluation.
        q = F(2, 3)
        checker = oracle(q)
        for j, p in result.items():
            s = q ** (-j) * F(5, 4)
            a, b = mass(p, q)
            assert a + s * b == checker.mass((1, s))
        if expected is not None:
            assert result == expected
        expected = result
        if verbose:
            print(
                f"e={e}, P={P}, varying={vary}: {len(set(result.values()))} lines from "
                f"{len(r.answers)} queries, {r.walls} wall readings, max {max(max(c) for q, c in r.answers)} copies."
            )
    return expected


def examples():
    rng = Random(513)
    stats = [0, 0, 0]
    tests = 0
    cases = 0
    for e in (
        (1, 1),
        (1, 2),
        (2, 4),
        (4, 2),
        (6, 3),
        (3, 6),
        (4, 8),
        (8, 4),
        (3, 4),
        (4, 4),
        (5, 5),
        (2, 7),
    ):
        for _ in range(4):
            L = lcm(*e)
            delayed = [rng.randrange(1, 5) for _ in e]
            tails = [L * (x + 1) for x in delayed]
            groups = [list(range(1, size)) for size in e]
            for g in groups:
                rng.shuffle(g)
            rows = [({0: 1}, {0: 1})]
            lines = [[(0,), (min(tails),)], [(min(tails),), (0,)]]
            for i, j in zip(*groups):
                a, b = (d * t + w for d, t, w in zip(e, delayed, (i, j)))
                rows.append(({a: 1}, {b: 1}))
                a, b = (a * L // e[0], b * L // e[1])
                lines = [
                    (u + (x,), v + (y,))
                    for u, v in lines
                    for x, y in ((a, b + L), (a + L, b))
                ]
            m = min(map(len, groups))
            extra = [
                tuple(t + L * i // d for i in group[m:])
                for t, group, d in zip(tails, groups, e)
            ]
            data = [(u + extra[0], v + extra[1]) for u, v in lines]
            P = max(max(max(a), max(b)) for a, b in data)

            def oracle(q, e=e, data=data):
                return TwoBranches(e, [mass(pair, q) for pair in data])

            table = exercise(e, P, oracle, stats=stats)
            if _ == 0:
                for vary in (True, False):
                    assert Reader(e, P, oracle, vary, force_grid=True).run() == table
            cases += 1
            for _ in range(16):
                ell = [rng.randrange(d * (k + 1) + 1) for d, k in zip(e, delayed)]
                assert read_h(e, ell, table) == hilbert(e, rows, ell)
                tests += 1
    assert stats[0] > 0
    print(
        f"{cases} extra rings, {tests} independent Hilbert values. {stats[1]} wall calls, "
        f"{stats[0]} with equal total charges and nonzero signed index. Max {stats[2]} calls per run."
    )


def main():
    examples()
    for N in (1, 2, 4, 10):
        for crossed in (False, True):
            exercise(
                (7, 7),
                14 * N + 6,
                lambda q, N=N, crossed=crossed: matching(N, crossed, q),
                verbose=True,
            )


if __name__ == "__main__":
    main()
