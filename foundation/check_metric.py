"""Exhaustive small tests for Theorem N over F_p[[t]] on three labels.

Every module considered contains the unit and t^depth O^3.  We enumerate its
image after removing the common coordinate.  At a=1/2 the prices and readings
are sums of square roots of rationals. All sign tests below are certified by
rational enclosures or exact cancellation within square classes.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import isqrt


def valuation(x, p, depth):
    for k in range(depth):
        if x % p:
            return k
        x //= p
    return depth


def length(group, p):
    size, result = len(group), 0
    while size > 1:
        size, rem = divmod(size, p)
        assert not rem
        result += 1
    return result


def modules(p, depth):
    """A vector is the pair (x_2-x_1,x_3-x_1) modulo t^depth."""
    # Encode coefficients in base p. Use digit
    # arithmetic without carries to work in F_p[t]/(t^depth).
    m = p**depth

    @lru_cache(None)
    def add_scalar(x, y):
        return sum(((x//u+y//u) % p)*u for u in [p**i for i in range(depth)])

    def add(v, w):
        return add_scalar(v[0], w[0]), add_scalar(v[1], w[1])

    def join(left, right):
        if isinstance(right, frozenset) and len(right) > len(left):
            left, right = right, left
        span = left
        for v in right:
            if v in span:
                continue
            level = span
            for _ in range(p-1):
                level = frozenset(add(x, v) for x in level)
                span |= level
        return span

    zero = frozenset({(0, 0)})
    cyclic = set()
    for x, y in product(range(m), repeat=2):
        shift = [(x*p**i % m, y*p**i % m) for i in range(depth)]
        cyclic.add(join(zero, shift))
    # Two generators suffice since the preimage in O^2 is free of rank two.
    family = {join(a, b) for a, b in combinations_with_replacement(cyclic, 2)}
    return family, join, add_scalar


def table(group, p, depth, add):
    def ord_min(coords):
        return min(valuation(x, p, depth) for x in coords)

    def neg(x):
        return sum((- (x//u) % p)*u for u in [p**i for i in range(depth)])

    pair = [ord_min(x for x, y in group), ord_min(y for x, y in group),
            ord_min(add(y, neg(x)) for x, y in group)]
    d, other, big = sorted(pair)
    assert d == other
    total = 2*depth-length(group, p)
    assert total >= d+big
    return d, big, total, tuple(pair)


@lru_cache(None)
def bounds(x):
    """Return rigorous dyadic bounds for a nonnegative square root."""
    den = 1 << 72
    a = isqrt(x.numerator*den**2//x.denominator)
    return F(a, den), F(a+1, den)


def sign(terms):
    """Exact sign of sum(coeff_i * sqrt(x_i)), refusing unresolved cases."""
    low = high = F(0)
    for c, x in terms:
        l, h = bounds(x)
        low += c*(l if c > 0 else h)
        high += c*(h if c > 0 else l)
    if low > 0:
        return 1
    if high < 0:
        return -1
    # Algebraic equality by grouping square classes. Never round to zero.
    classes = {}
    for c, x in terms:
        if not x:
            continue
        for y in classes:
            z = x/y
            r = F(isqrt(z.numerator), isqrt(z.denominator))
            if r*r == z:
                classes[y] += c*r
                break
        else:
            classes[x] = c
    assert not any(classes.values()), (terms, low, high)
    return 0


@lru_cache(None)
def optimum(d, big, total, q):
    """Permutation formula on three labels after averaging the closest pair."""
    # For each of the three positions of the outsider, the two other
    # coordinates can be symmetrized. A strictly increasing objective
    # takes its maximum on an edge or a vertex of the resulting triangle.
    vertices = [(F(1), (q**d+q**(total-d))/2),
                (q**d, (1+q**(total-d))/2),
                (q**(total-big), (1+q**big)/2)]
    candidates = set(vertices)
    for (x, y), (u, v) in combinations(vertices, 2):
        dx, dy = u-x, v-y
        if dx*dy >= 0:
            continue
        ratio = (2*dy/dx)**2
        parameter = (ratio*x-y)/(dy-ratio*dx)
        if 0 < parameter < 1:
            candidates.add((x+parameter*dx, y+parameter*dy))

    def score(xy, c=1):
        return [(c, xy[0]), (2*c, xy[1])]

    best = next(iter(candidates))
    for z in candidates:
        if sign(score(z)+score(best, -1)) > 0:
            best = z
    # The supporting hyperplane must bound the whole triangle.
    x, y = best
    for u, v in vertices:
        assert sign([(x-u, y), (2*(y-v), x)]) >= 0
    return best


def check(p=3, depth=3):
    family, join, add = modules(p, depth)
    data = {a: table(a, p, depth, add) for a in family}
    # Include nonmultiplicative modules as well as orders.
    # A first-coordinate image of length r and second-coordinate kernel
    # of colength s permit p^min(r,s) homomorphisms.
    assert len(family) == sum(p**min(r, s) for r, s in product(range(depth+1), repeat=2))
    pairs = []
    for left, right in combinations(family, 2):
        top, bot = join(left, right), left & right
        assert top in family and bot in family
        ds = []
        for j in range(1, depth+1):
            def trunc(a):
                return frozenset((x % p**j, y % p**j) for x, y in a)
            x, y = trunc(left), trunc(right)
            ds.append(length(trunc(top), p)-length(x & y, p))
        assert ds[-1] > 0
        pairs.append((left, right, top, bot, ds))

    for q in (F(1, 100), F(1, 4), F(9, 10)):
        prices, value, smith = {}, {}, {}
        for group, (d, big, delta, contacts) in data.items():
            x, y = optimum(d, big, delta, q)
            # Positions of contacts are 12,13,23. Reverse to get the outsider.
            prices[group] = tuple(x if b == big else y for b in contacts[::-1])
            if d == big:
                assert x == y
            value[group] = [(1, x), (2, y)]
            smith[group] = 1+q**d+q**(delta-d)
        for left, right, top, bot, ds in pairs:
            neg = lambda a: [(-c, x) for c, x in value[a]]
            assert sign(value[left]+value[right]+neg(top)+neg(bot)) >= 0
            for a in (left, right):
                assert all(u <= v <= w for u, v, w in
                           zip(prices[bot], prices[a], prices[top]))
            dg = 2*smith[top]-smith[left]-smith[right]
            series = sum(d*q**j for j, d in enumerate(ds))
            # Beyond depth the length distance is constant.
            assert dg == (1-q)**2*series+(1-q)*q**depth*ds[-1]
            gap = value[top]*2+neg(left)+neg(right)
            assert sign(gap+[(-dg/2, F(1))]) >= 0
            assert sign(gap+[(-dg/2, F(3))]) <= 0
            assert sign(gap) > 0
    print(f"F_{p}, depth {depth}: {len(family)} modules, {len(pairs)} pairs, "
          "3 scales. Submodularity, optimizer order, both metric bounds "
          "and the exact reduction series verified.")


if __name__ == "__main__":
    check(2, 3)
    check(3, 3)
