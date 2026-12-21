"""Independent valuation checks for the height inverse in the D series."""

from itertools import combinations, pairwise, product

import sympy as sp
from sympy.polys.fields import field

from d_contacts import inverse
from d_inverse import signs

K, t = field("t", sp.QQ)


def order(x):
    x = K(x)
    if not x:
        raise ValueError("A zero was not expected.")
    return min(i for (i,) in x.numer) - min(i for (i,) in x.denom)


def sign(x):
    x = K(x)

    def leading(p):
        return p[min(p)]

    return 1 if leading(x.numer) * leading(x.denom) > 0 else -1


def smith(matrix):
    """Eliminate over Q(t) with an entry of smallest order as pivot."""
    m = [list(row) for row in matrix]
    result = []
    while m[0]:
        d, i, j = min((order(x), i, j) for i, row in enumerate(m) for j, x in enumerate(row) if x)
        result.append(d)
        a = m.pop(i)
        m = [[x - row[j] * a[k] / a[j] for k, x in enumerate(row) if k != j] for row in m]
        if len(a) == 1:
            break
    return result


def integrate(roots, lead, vertical):
    """P' has the supplied roots directly, or after clearing the pole."""
    H = [K(lead)]
    for u in roots:
        H = [-u * H[0]] + [a - u * b for a, b in pairwise(H)] + [H[-1]]
    if vertical:
        beta = K(0)
    else:
        beta = H[0]
        assert not H[1] and sign(beta) == 1
        H = H[2:]

    def P(x):
        return sum(a * x**i / i for i, a in enumerate(H, 1))

    def deriv2(x):
        return sum(i * a * x ** (i - 1) for i, a in enumerate(H) if i)

    return P, deriv2, (-H[0] if vertical else beta)


def example(left, right, vertical=False, *, matrices=False):
    """Supply the roots except the first positive point, or both vertical points."""
    if vertical:
        roots = left + right
        p = len(left) + 1
        n = len(roots) + 2
    else:
        extra = -1 / sum(1 / x for x in left + right)
        roots = left + [extra] + right
        p = len(left)
        n = len(roots)
    assert all(sign(b - a) > 0 for a, b in pairwise(roots))
    assert all((sign(x) < 0) == (i < len(left)) for i, x in enumerate(roots))
    P, dd, beta = integrate(roots, (-1) ** (n - p), vertical)
    assert sign(beta) == 1
    h = [P(x) if vertical else P(x) - beta / x for x in roots]
    J = [2 * x * (dd(x) if vertical else dd(x) - 2 * beta / x**3) for x in roots]
    u = roots[:]
    if vertical:
        h[p - 1 : p - 1] = [K(0), K(0)]
        J[p - 1 : p - 1] = [-4 * beta, -4 * beta]
        u[p - 1 : p - 1] = [K(0), K(0)]
    gaps = [b - a for a, b in pairwise(h)]
    for i, d in enumerate(gaps):
        assert (not d and vertical and i == p - 1) or sign(d) == signs(n, p)[i]
    data = inverse([order(d) if d else None for d in gaps], p)
    assert 2 * data.beta_half == order(beta)
    assert data.jacobian_orders() == tuple(map(order, J))
    assert data.depths == tuple(order(x) if x else None for x in u)
    for i, j in combinations(range(n), 2):
        if u[i] != u[j]:
            assert data.x_contact(i, j) == order(u[i] - u[j])

    # Double the disk weights to avoid a square root. Drop the common
    # analytic unit in the y row. This does not change any of the minors' orders.
    def double(poly):
        return sum((K(c) * t ** (2 * i) for (i,), c in poly.items()), K(0))

    x = [double(v.numer) / double(v.denom) for v in u]
    b = t ** order(beta)
    y = [(K(0) if vertical else b / v) if v else (-b if j == p - 1 else b) for j, v in enumerate(x)]
    mat = [[v**i if i else K(1) for v in x] for i in range(n - 1)] + [y]
    if matrices:
        return mat, h, p
    for labels, cost in data.table().items():
        if not labels:
            continue
        exps = smith([[row[j] for j in labels] for row in mat])
        assert sum(exps) == 2 * cost, (data, labels, cost, exps)
    print(
        n,
        p,
        "vertical" if vertical else "open",
        data.gaps,
        data.sheet_cover,
        data.model_cover,
        flush=True,
    )
    return data


def cluster_tests():
    checked = 0
    for n in range(5, 9):
        for vertical in (False, True):
            for p in range(1, n):
                m = n - int(vertical)

                def valuation(c, i, j):
                    return min(c[min(i, j) : max(i, j)])

                def dist(c, i, j):
                    # valuation of a typical point in gap i minus position j
                    return min(c[min(i, j) : max(i + 1, j)])

                for c in product((1, 2, 4), repeat=m - 1):
                    g = []
                    for i, depth in enumerate(c):
                        total = sum(dist(c, i, j) for j in range(m))
                        if vertical:
                            total -= dist(c, i, p - 1)
                        else:
                            total -= 2 * min(c[min(i, p - 1) : max(i, p - 1) + 1])
                        g.append(depth + total)
                    if vertical:
                        g.insert(p - 1, None)
                    data = inverse(g, p)
                    assert data.gaps == c and sum(data.jacobian_orders()) == 2 * data.colength(
                        range(n)
                    )
                    # The determinant identity for the map between the gaps.
                    vand = sum(valuation(c, i, j) for i, j in combinations(range(m), 2))
                    expected = (
                        2 * vand - 4 * data.beta_half + 2 * c[p - 1]
                        if not vertical
                        else 2 * vand - 2 * data.beta_half
                    )
                    assert sum(i for i in g if i) - sum(c) == expected
                    checked += 1
    print(checked, "cluster patterns verified.", flush=True)


def descent():
    g = [5, 5, 5, 7, 7]
    yes = inverse(g, 1, [4, 3, 1, 2, 0, 2])
    no = inverse(g, 1)
    assert yes.table() == no.table()
    assert (yes.sheet_cover, yes.model_cover, no.sheet_cover, no.model_cover) == (2, 1, 2, 2)
    assert yes.opposite_indices() == (1, 1, 2, None, 1, None)
    assert no.opposite_indices() == (1, 1, 0, 1, 0, 1)
    print("Tied and untied examples separate descent.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Verification requires Python assertions.")
    descent()
    example([-(t**2) * (1 + t**3), -(t**2)], [t, 2 * t, 4 * t])
    example([-3 * t**4, -(t**4)], [t, 2 * t, 3 * t, 4 * t])
    example([-3 * t, -2 * t, -(t**8)], [t])
    example([-4 * t, -(t**2)], [2 * t**2, t], True)
    v = example([-(t**2)], [2 * t**4, t**3], True)
    assert v.sheet_cover == 2 and v.model_cover == 1 and v.opposite_indices()[1:3] == (None, None)
    cluster_tests()
