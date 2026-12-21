"""Exact checks for the scale expansion and the cone examples in the main paper."""

from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb

from sympy import Matrix, Rational, diff, exp, simplify, symbols

from collision_cube import pivots, sheets, values

from placed import bits, certify, minor_table, pivot_orders


def norm2(v):
    return sum(x * x for x in v)


def cone(k, b, exceptional):
    """Evaluate actual monomials on the constant point configurations."""
    m = k + b
    if exceptional:
        points = [tuple(j**d for d in range(1, k)) + (0,) for j in range(m)]
        points.append((0,) * (k - 1) + (1,))
    else:
        points = [tuple(j**d for d in range(1, k + 1)) for j in range(m + 1)]
    quad = list(combinations_with_replacement(range(k), 2))
    linear = Matrix([[1, *p] for p in points])
    higher = Matrix([[p[i] * p[j] for i, j in quad] for p in points])
    assert linear.row_join(higher).rank() == m + 1
    table = {0: 0}
    for mask in range(1, 1 << (m + 1)):
        size = mask.bit_count()
        rank = linear[list(bits(mask)), :].rank()
        # Degree zero contributes one pivot. Degree one adds rank-1.
        # Degree two completes the rest on every subset.
        table[mask] = rank - 1 + 2 * (size - rank)
    return table


def smith(table):
    n = (len(table) - 1).bit_count()
    prefix = [min(v for mask, v in table.items() if mask.bit_count() == j)
              for j in range(n + 1)]
    return tuple(y - x for x, y in zip(prefix, prefix[1:]))


def samples(k, b):
    m, n = k + b, k + b + 1
    full = (1 << n) - 1
    regular = cone(k, b, False)
    exceptional = cone(k, b, True)
    assert smith(regular) == smith(exceptional) == (0,) + (1,) * k + (2,) * b
    changed = [s for s in regular if regular[s] != exceptional[s]]
    assert min(s.bit_count() for s in changed) == k + 1
    assert len(changed) == sum(comb(m, j) for j in range(k + 1, m + 1))
    # Verify optimality by the independent active-minor test in placed.py.
    discounts = {F(1, 5), F(3, 4), F(9, 10)}
    if b > 1:
        discounts.add(F(1, b))
    for q in sorted(discounts):
        u = (1 + k * q + b * q**2) / n
        f = (1 + (k - 1) * q + b * q**2) / m
        base = certify(regular, full, q, dict.fromkeys(range(n), u))
        special = [f] * m + [q] if b * q > 1 else [u] * n
        other = certify(exceptional, full, q, dict(enumerate(special)))
        assert base and other
        assert (base.value - other.value).sign() == int(b * q > 1)
    # At the midpoint, the slopes of the squared shares in q at 1
    # determine the difference of second variations in s.
    avg = F(k + 2 * b, n)
    flat = F(k - 1 + 2 * b, m)
    gap = norm2([flat] * m + [1]) - n * avg**2
    assert gap == F((b - 1)**2, n * m)
    # Differentiate the two exact expressions independently in s.
    s = symbols("s")
    for a in (Rational(1, 2), Rational(2, 3)):
        q_s = exp(-s / a)
        u_s = (1 + k*q_s + b*q_s**2) / n
        f_s = (1 + (k-1)*q_s + b*q_s**2) / m
        difference = n*u_s**a - m*f_s**a - exp(-s)
        assert difference.subs(s, 0) == diff(difference, s).subs(s, 0) == 0
        assert simplify(diff(difference, s, 2).subs(s, 0)) == (1-a)*gap/a
    print(f"k={k} b={b} n={n}: {len(discounts)} discounts, second-variation gap {gap}")


def nonconstant_norms():
    """A Vandermonde order with two different squared increment norms."""
    t = symbols("t")
    roots = [0, t**2, t]
    table = minor_table([[1]*3, roots, [x**2 for x in roots]], t)
    vectors = [tuple(p[i] for i in range(3)) for p in pivot_orders(table, 7)]
    assert {norm2(h) for h in vectors} == {8, 10}
    left, right = (0, 3, 1), (3, 0, 1)
    assert left in vectors and right in vectors
    mean = tuple(F(x+y, 2) for x, y in zip(left, right))
    # Supporting hyperplane test for a concave quadratic on the simplex.
    for a in [F(1, 4), F(1, 2), F(3, 4)]:
        for h in vectors:
            diff = sum(x * (y-x) for x, y in zip(mean, h))
            assert norm2(h) - 10 <= 2 * (1-a) * diff
    assert 20 - norm2(mean) == F(29, 2)
    print("Vandermonde example: midpoint second variation 29/2")


def symmetric_collision():
    # Recover the Smith list from the local score series, without using
    # sign characters to generate it. Compare the scale derivatives.
    s = symbols("s")
    for p in (3, 5):
        d = p - 1
        n = 2**d
        for r in (1, 3):
            orders = pivots(values(p, r, sheets(p)), 2*p + 1)
            assert orders == tuple(j for j in range(d+1) for _ in range(comb(d, j)))
        reading = n * ((1 + exp(-2*s))/2)**(d//2)
        assert -diff(reading, s).subs(s, 0) == sum(orders) == n*d//2
        second = diff(reading, s, 2).subs(s, 0)
        assert second == 2*norm2(orders) - F(sum(orders)**2, n)
        print(f"p={p}: colength {sum(orders)}, midpoint second variation {second}")


if __name__ == "__main__":
    nonconstant_norms()
    for params in [(3, 1), (3, 2), (4, 2), (4, 3)]:
        samples(*params)
    symmetric_collision()
