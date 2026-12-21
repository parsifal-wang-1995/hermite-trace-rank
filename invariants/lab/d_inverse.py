"""The real height inverse for the two-variable D_n normal forms.

Find a numerical solution in an ordered cell by damped continuation.
Independently certify the solutions used in the six-point example by
outward rational interval arithmetic. Also exhaust all orderings of
the labels in small ranks to check the binary test and the counts.
"""

import itertools
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

from d_models import Box
from exceptional_centers import absolute, inverse, matmul, middle, round_to
from mpmath import mp
from sympy import integer_nthroot


def signs(n, p):
    """Signs of h[j+1]-h[j], p negative roots, zero-based gaps."""
    return tuple(-1 if j == p - 1 else (-1) ** abs(j - (p - 1)) for j in range(n - 1))


def indices(n, p):
    return [1 if (p - i) % 2 else 2 for i in range(p)] + [
        1 if (i - p) % 2 == 0 else 0 for i in range(p, n)
    ]


def height_pattern(target):
    return tuple(1 if b > a else -1 if b < a else 0 for a, b in itertools.pairwise(target))


def chamber_count(n, p):
    """Number of linear extensions by the rank of the last entry."""
    last = [1]
    for sign in signs(n, p):
        total = sum(last)
        partial = [0]
        for z in last:
            partial.append(partial[-1] + z)
        last = partial if sign == 1 else [total - v for v in partial]
    return sum(last)


def orderings(n, p):
    rule = signs(n, p)

    def fill(prefix, unused):
        if not unused:
            yield prefix
            return
        for label in unused:
            if not prefix or (label - prefix[-1]) * rule[len(prefix) - 1] > 0:
                yield from fill(prefix + (label,), tuple(i for i in unused if i != label))

    return fill((), tuple(range(n)))


def betweenness(labels, positive):
    """Use t^2(e_i+z e_j) on triples to insert the next label in an order."""
    order = list(labels[:2])
    for x in labels[2:]:
        # Keep the first two starting labels in their relative order.
        if not positive(x, order[1], order[0]):
            order.insert(0, x)
            continue
        left, right = 1, len(order)
        while left < right:
            mid = (left + right) // 2
            if positive(order[0], x, order[mid]):
                right = mid
            else:
                left = mid + 1
        order.insert(left, x)
    return order


def decode(heights, positive):
    """For distinct heights, recover the pole, the normal form cell and indices."""
    n = len(heights)
    if n < 5:
        raise ValueError("Use the three-label test from rank five up.")
    labels = betweenness(list(range(n)), positive)
    for order in (labels, list(reversed(labels))):
        pattern = height_pattern([heights[j] for j in order])
        for p in range(1, n):
            if pattern == signs(n, p):
                inertia = indices(n, p)
                return p, order, [inertia[order.index(i)] for i in range(n)]
    raise ValueError("No open cell has these adjacent signs.")


def allowed_list(word, p):
    """Test a list of indices in increasing height order."""
    n = len(word)
    maxes = [j for j, x in enumerate(word) if x == 2]
    mins = [j for j, x in enumerate(word) if x == 0]
    saddles = [j for j, x in enumerate(word) if x == 1]
    if sorted(word) != sorted(indices(n, p)):
        return False
    left_count = (p + 1) // 2
    left = saddles[: left_count - 1] + [saddles[left_count]]
    right = [saddles[left_count - 1]] + saddles[left_count + 1 :]
    return all(x > left[j + p % 2] for j, x in enumerate(maxes)) and all(
        x < right[j] for j, x in enumerate(mins)
    )


def count_lists(n, p):
    left_count = (p + 1) // 2
    a = (n - p) // 2
    b = p // 2
    z = n - a - b

    @lru_cache(None)
    def count(i, j, k):
        if i + j + k == n:
            return 1
        total = 0
        if k < z:
            total += count(i, j, k + 1)
        if i < a and k < left_count + i + 1 - (i == 0):
            total += count(i + 1, j, k)
        if j < b and k >= j + 1 + p % 2 + (j + 1 == b):
            total += count(i, j + 1, k)
        return total

    return count(0, 0, 0)


def all_cells():
    expected = {
        5: (13, 13),
        6: (89, 28),
        7: (297, 297),
        8: (2396, 1011),
        9: (10841, 10841),
        10: (101187, 50666),
    }
    total = 0
    for n, tally in expected.items():
        counts = [0, 0]
        distinct = [set(), set()]
        assignments = [0, 0]
        for p in range(1, n):
            kinds = indices(n, p)
            q = n - p
            assert kinds.count(0) == q // 2 and kinds.count(2) == p // 2
            sign_case = int(q % 2 == 0)
            counts[sign_case] += chamber_count(n, p)
            assignments[sign_case] += count_lists(n, p)
            if n > 9:
                continue
            # Use the exact sign of the coefficient ratio on a triple.
            size = 0
            for order in orderings(n, p):
                position = [order.index(i) for i in range(n)]

                def test(i, j, k, position=position):
                    return (position[i] - position[k]) * (position[j] - position[k]) > 0

                cut, word, morse = decode(list(range(n)), test)
                assert cut == p and tuple(word) == order and morse == [kinds[i] for i in position]
                assert allowed_list(morse, p)
                distinct[sign_case].add(tuple(morse))
                size += 1
            assert size == chamber_count(n, p)
            total += size
        assert tuple(counts) == tally
        if n <= 9:
            assert list(map(len, distinct)) == assignments
        print(
            f"n={n}, D minus/plus classes {counts}, labelled index lists {assignments}", flush=True
        )
    print("Recovered the complete cell and index list in", total, "orders.", flush=True)


def seed(n, p):
    """Ordered roots with vanishing reciprocal sum, with a scale chosen later."""
    q = n - p
    rescale = mp.harmonic(q) / mp.harmonic(p)
    u = [-mp.mpf(j) for j in range(p, 0, -1)] + [rescale * j for j in range(1, q + 1)]
    H = [mp.mpf((-1) ** q)]
    for v in u:
        H = [-v * H[0]] + [a - v * b for a, b in itertools.pairwise(H)] + [H[-1]]
    assert H[0] > 0
    poly = [mp.zero] + [H[i + 1] / i for i in range(1, n)]
    value = [mp.polyval(poly[::-1], x) - H[0] / x for x in u]
    return u, poly, H[0], value


def system(n, p, v, h, cert=False):
    """Both equations on each root, followed by the complete analytic Jacobian."""
    a = list(v[: n - 1]) + [(Q if cert else mp.mpf)((-1) ** (n - p)) / (n - 1)]
    beta = v[n - 1]
    residual = []
    jac = []
    for i, (x, t) in enumerate(zip(v[n:], h)):
        powers = [1]
        for _ in range(n):
            powers.append(x * powers[-1])
        y = sum(a[j] * powers[j] for j in range(n))
        dy = sum(j * a[j] * powers[j - 1] for j in range(1, n))
        g = y + x * dy - t
        f = sum(j * (j + 1) * a[j] * powers[j] for j in range(1, n))
        residual += [x * (y - t) - beta, x * x * dy + beta]
        jac.append(powers[1:n] + [-1] + [g if i == j else 0 for j in range(n)])
        jac.append(
            [j * powers[j + 1] for j in range(n - 1)] + [1] + [f if i == j else 0 for j in range(n)]
        )
    if cert:
        return residual, [[Box.bound(u) for u in row] for row in jac]
    return mp.matrix(residual), mp.matrix(jac)


def numerical(target, p, precision=84):
    n = len(target)
    if n < 4 or not 0 < p < n or height_pattern(target) != signs(n, p):
        raise ValueError("The ordered list fails the gap inequalities.")
    with mp.workdps(precision):
        target = [mp.mpf(t) for t in target]
        u, poly, beta, initial = seed(n, p)
        scale = ((max(target) - min(target)) / (max(initial) - min(initial))) ** (mp.one / (n - 1))
        delta = mp.fsum(target) / n - scale ** (n - 1) * mp.fsum(initial) / n
        init = [delta + x * scale ** (n - 1) for x in initial]
        v = mp.matrix(
            [delta]
            + [poly[i] * scale ** (n - 1 - i) for i in range(1, n - 1)]
            + [beta * scale**n]
            + [x * scale for x in u]
        )

        def in_cell(w):
            r = w[n:]
            return (
                w[n - 1] > 0
                and r[p - 1] < 0 < r[p]
                and all(a < b for a, b in itertools.pairwise(r))
            )

        t, step = mp.zero, mp.one
        while t < 1:
            new = min(t + step, mp.one)
            h = [(1 - new) * a + new * b for a, b in zip(init, target)]
            x = v.copy()
            for _ in range(40):
                f, M = system(n, p, x, h)
                error = mp.norm(f, mp.inf)
                if error < mp.mpf(10) ** (-precision + 12 if new == 1 else -24):
                    v = x
                    t = new
                    step = min(1, 2 * step)
                    break
                try:
                    d = mp.lu_solve(M, -f)
                except ZeroDivisionError:
                    # Back up to a regular point and take a shorter path step.
                    step /= 2
                    break
                for j in range(20):
                    y = x + d / (2**j)
                    if in_cell(y) and mp.norm(system(n, p, y, h)[0], mp.inf) < error:
                        x = y
                        break
                else:
                    step /= 2
                    break
            else:
                step /= 2
            if step < mp.mpf("1e-18"):
                raise ArithmeticError("Continuation stalled on the ordered cell.")
        return list(v)


def heights(n):
    result = []
    for j in range(n):
        scale = 10**89
        k = int(integer_nthroot(2**j * scale**n, n)[0])
        assert k**n <= 2**j * scale**n < (k + 1) ** n
        a = Box.bound(Q(k, scale), Q(k + 1, scale))
        # For 0 <= a <= 2, terms after the first omitted one have ratio <= 1/2.
        val = Box.bound(1)
        for i in range(140, 0, -1):
            val = 1 + val * a / i
        result.append(val + Box.bound(0, Q(2**142, factorial(141))))
    return result


def certificate(order, p):
    n = len(order)
    assert sorted(order) == list(range(n))
    with mp.workdps(90):
        target = [mp.exp(mp.power(2, mp.mpf(i) / n)) for i in order]
        sol = numerical(target, p)
        center = [Q(int(mp.nint(z * 10**64)), 10**64) for z in sol]
    H = heights(n)
    assert all((b - a).sign() == 1 for a, b in itertools.pairwise(H))
    target = [H[i] for i in order]
    radius = Q(1, 10**40)
    box = [Box.bound(z - radius, z + radius) for z in center]
    assert box[n - 1].sign() == 1
    u = box[n:]
    assert all((b - a).sign() == 1 for a, b in itertools.pairwise(u))
    assert sum(a.sign() < 0 for a in u) == p
    val, _ = system(n, p, [Box.bound(a) for a in center], target, True)
    _, mat = system(n, p, box, target, True)
    A = inverse([[round_to(middle(x), 58) for x in row] for row in mat])
    D = matmul(A, mat)
    norm = max(sum(absolute(x - int(i == j)) for j, x in enumerate(row)) for i, row in enumerate(D))
    err = max(absolute(v[0]) for v in matmul(A, [[x] for x in val]))
    assert norm < Q(1, 10**35) and err < Q(1, 10**63) and err < radius / 2
    inertia = []
    for x in u:
        dd = (
            sum(j * (j - 1) * box[j] * x ** (j - 2) for j in range(2, n - 1))
            + (n - 2) * (-1) ** (n - p) * x ** (n - 3)
            - 2 * box[n - 1] / x**3
        )
        inertia.append(int(x.sign() < 0) + int(dd.sign() < 0))
    assert inertia == indices(n, p)
    print(
        p,
        [round(float(z), 8) for z in center[n:]],
        float(norm),
        float(err),
        [inertia[order.index(j)] for j in range(n)],
        flush=True,
    )
    return box


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    all_cells()
    for j, h in [(1, [5, 4, 0, 3, 1, 2]), (3, [0, 5, 4, 3, 1, 2]), (5, [0, 4, 1, 5, 3, 2])]:
        result = certificate(h, j)
        printed = {
            1: (-2167, 2314, 56750, 173249, 306835, 387939),
            3: (-219138, -82240, -7516, 7561, 88563, 161092),
            5: (-443620, -320145, -179060, -44155, -1338, 1280),
        }
        for root, value in zip(result[6:], printed[j]):
            assert absolute(root * 10**5 - value) < Q(1, 2)
