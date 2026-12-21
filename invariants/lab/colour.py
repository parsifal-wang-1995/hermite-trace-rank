"""Exact checks for graphic-separation.tex and its cut-code application.

Small cases compute the original two assignments after summing the
internal vertices. --extended also compares 9! core summands modulo
an integer to give a concrete parameter for the two-input theorem.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, prod

from graphic import even


def capacity(g: int) -> int:
    d = [[3, 1, 1, 1], [1, 2, 1, 2], [1, 1, 2, 2], [1, 2, 2, 3]]
    return sum(
        prod(d[a][b] for a, b in combinations(row, 2))
        for row in product(range(4), repeat=g)
    )


def tables(
    q: int,
    weights: tuple[int, ...],
    two_anchors: bool,
    second: int | None = None,
    genus_three: bool = False,
):
    """Use W(x,y)=1+sum_l t_l [x_l=y_l] for the specializations tested."""
    words = list(product(range(q), repeat=len(weights)))
    k = len(words)
    colors = range(k)
    a = 0
    b = second if second is not None else words.index((1,) * len(weights))
    W = [
        [1 + sum(t for i, j, t in zip(x, y, weights) if i == j) for y in words]
        for x in words
    ]
    if genus_three:
        assert len(weights) == 3
        for i in colors:
            W[i][i] += 16 * prod(weights)
    if two_anchors:
        H = [
            sum(
                W[u][a] * W[u][b] * W[u][x] * W[v][a] * W[v][x] * W[u][v]
                for u, v in product(colors, repeat=2)
            )
            for x in colors
        ]
    else:
        H = [sum(W[u][a] * W[u][x] for u in colors) for x in colors]
    F = [
        [sum(W[u][a] * W[u][x] * W[u][y] for u in colors) for y in colors]
        for x in colors
    ]
    return W, H, F, b


def checks() -> None:
    assert capacity(1) == 4 and capacity(2) == 26
    for g in range(2, 7):
        assert capacity(g) < 3 ** comb(g + 1, 2)
        assert capacity(g + 1) <= 8 * 3 ** (g - 1) * capacity(g)
    _, h, f, b = tables(3, (1,), True)
    assert h == [61, 48, 40]
    assert [row[0] for row in f] == [10, 7, 7]
    assert [row[b] for row in f] == [7, 7, 6]
    assert [Fraction(row[b], row[0]) for row in f] == [
        Fraction(7, 10),
        1,
        Fraction(6, 7),
    ]
    _, h, _, _ = tables(3, (1, 1), True)
    assert [h[j] for j in (0, 1, 3, 4)] == [2143, 1895, 1895, 1625]
    assert h[0] * h[4] - h[1] * h[3] == -108650
    _, h, f, b = tables(2, (1,), False)
    assert h == [5, 4] and f == [[9, 6], [6, 6]]
    _, h, _, _ = tables(2, (1, 1), False)
    assert h == [18, 16, 16, 14] and h[0] * h[3] - h[1] * h[2] == -4
    print("Two-anchor and single-anchor local tests and dimension bounds OK")


def vandermonde(h: list[int]) -> int:
    return prod(h) * prod(y - x for x, y in combinations(h, 2))


def evaluate(
    q: int,
    weights: tuple[int, ...],
    d: int,
    two_anchors: bool,
    modulus: int,
    direct: bool,
    second: int | None = None,
    genus_three: bool = False,
):
    """Compute the two coset products at distinct anchor colours.

    For two ternary anchors only pairs differing in each letter contribute.
    For two binary anchors specify the second word and fix the first to zero.
    With genus_three the normalizing scalar on edges is absorbed into W.
    """
    W, H, F, b = tables(q, weights, two_anchors, second, genus_three)
    k = len(H)
    colours = range(k)
    if second is None:
        assert len(set(H)) == k
        assert len({Fraction(row[b], row[0]) for row in F}) == k

    def links(y):
        return W[0][y] * (W[b][y] if two_anchors else 1)

    def front(ports):
        return (W[0][b] if two_anchors else 1) * prod(links(y) for y in ports)

    def fast():
        # Tabulate factors involving a fixed internal colour.
        coeff = [
            pow(H[y], d, modulus) * links(y) * prod(W[x][y] for x in colours) % modulus
            for y in colours
        ]
        t = [
            [[pow(F[x][y], j, modulus) for x in colours] for j in range(1, k + 1)]
            for y in colours
        ]
        c = [1, 1]
        for p in permutations(colours):
            side = int(not even(p))
            factor = sum(
                coeff[y] * prod(row[x] for row, x in zip(t[y], p)) for y in colours
            )
            c[side] = c[side] * factor % modulus
        return (front(colours) * vandermonde(H) * (c[0] - c[1])) % modulus, c

    def slow():
        # Sum directly over repeated and distinct port colours for the
        # original two graph assignments. No use of a determinant.
        perm = [p for p in permutations(colours) if even(p)]
        total = 0
        for ports in product(colours, repeat=k):
            factors = [
                links(y) * H[y] ** d * prod(W[x][y] for x in ports) for y in colours
            ]
            core = front(ports)
            for p in perm:
                core *= sum(
                    factors[y] * prod(F[ports[x]][y] ** j for j, x in enumerate(p, 1))
                    for y in colours
                )
                core %= modulus

            def outside(z):
                return prod(H[x] ** j for j, x in enumerate(z, 1))

            total += core * (outside(ports) - outside((ports[1], ports[0], *ports[2:])))
        return total % modulus

    fixed, cosets = fast()
    if direct:
        assert slow() == fixed
    anchors = (
        1 if second is not None else (q * (q - 1) if two_anchors else q) ** len(weights)
    )
    diff = fixed * anchors % modulus
    if second is None:
        assert diff
    u = k * (k + 1) // 2
    ell = factorial(k) // 2
    a = 1 + int(two_anchors)
    v = a + k + ell * (1 + a * d + u) + a * u
    e = (
        a
        - 1
        + a * k
        + ell * (a + k + (6 if two_anchors else 2) * d + 3 * u)
        + (6 if two_anchors else 2) * u
    )
    print(
        f"k={k}, t={weights}, d={d}, |V|={v}, |E|={e}, C={cosets}, "
        f"fixed={fixed}, difference={diff} (mod {modulus})"
    )
    return v, e, fixed, diff


def main():
    checks()
    p = 1_000_003
    assert evaluate(3, (1,), 1, True, p, True) == (44, 130, 500622, 3723)
    assert evaluate(2, (1, 2), 1, False, p, True) == (159, 468, 488412, 953645)
    fixed_anchor = [evaluate(2, (1, 2), 1, True, p, True, j)[2] for j in range(4)]
    print(
        "Binary with two anchors, fixed anchor results",
        fixed_anchor,
        "enumerator difference",
        sum(fixed_anchor) % p,
    )
    assert (
        fixed_anchor == [709279, 63834, 735909, 290877]
        and sum(fixed_anchor) % p == 799896
    )
    assert evaluate(2, (1, 2, 4), 1, False, p, False, genus_three=True) == (
        766125,
        2399120,
        664888,
        319089,
    )
    if "--extended" in sys.argv:
        assert evaluate(3, (1, 2), 1, True, p, False) == (
            8709221,
            27579169,
            886223,
            903935,
        )


if __name__ == "__main__":
    main()
