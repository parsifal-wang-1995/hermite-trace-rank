"""Exact certificates for the 18-column three-site separation.

No floating point, optimizer or stored solutions. Enumerate nine-column
pivot vectors, find a rational candidate, exhibit it as a convex combination,
then test the supporting hyperplane against every pivot.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations

from abelian import generators
from placed import Radical, bits, mask_of
from prime_squares import balance
from random_zeros import minors, smith
from sympy import Matrix


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def mix(hull, weights):
    return tuple(dot(c, weights) for c in zip(*hull, strict=True))


def closest(vertices):
    """A finite exact active-set search for a convex combination.

    Only the final witness is needed for the proof. Stop at the supporting
    condition for the minimum-norm point on the unpriced maximizing face.
    """
    hull = [vertices[0]]
    weights = [F(1)]
    for _ in range(500):
        x = mix(hull, weights)
        y = min(vertices, key=lambda v: dot(x, v))
        if dot(x, y) >= dot(x, x):
            assert all(q >= 0 for q in weights) and sum(weights) == 1
            assert all(v in vertices for v in hull)
            return x
        hull.append(y)
        weights.append(F(0))
        while True:
            # The affine minimizer has dot product constant on the hull.
            G = Matrix([[dot(v, w) for w in hull] for v in hull])
            raw = G.inv() * Matrix.ones(len(hull), 1)
            opt = [F(a / sum(raw)) for a in raw]
            step = min(
                [F(1)]
                + [a / (a - b) for a, b in zip(weights, opt, strict=True) if b < 0]
            )
            q = [a + step * (b - a) for a, b in zip(weights, opt, strict=True)]
            hull = [v for v, t in zip(hull, q, strict=True) if t]
            weights = [t for t in q if t]
            assert all(t > 0 for t in weights)
            if step == 1:
                break
    raise ArithmeticError("No finite certificate found")


def pivots(delta, mask, q):
    """The rational list c on independent ordered bases."""
    order = smith(delta, mask)
    labels = list(bits(mask))
    values = set()
    for seq in permutations(labels, len(order)):
        if delta[mask_of(seq)] is None:
            continue
        v = [F(0) for _ in labels]
        B = 0
        for j in seq:
            C = B | (1 << j)
            v[labels.index(j)] = q ** (delta[C] - delta[B])
            B = C
        values.add(tuple(v))
    rho = sum(q**h for h in order)
    assert max(map(sum, values)) == rho
    return sorted(values), rho


def certificate(vertices, x, e):
    for row in vertices:
        # The gradient, up to a positive constant, is 1 / sqrt(1+e*x).
        test = Radical((a - b, 1 / (1 + e * b)) for a, b in zip(row, x, strict=True))
        assert test.sign() <= 0


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    q = F(1, 2)
    cols = [v for blocks in generators.values() for v in blocks]
    delta = minors(list(map(list, zip(*cols, strict=True))), 2)
    summary = Counter()
    counts = 0
    for group, k in balance(2).items():
        S = mask_of(group) | (256 if 7 in group else 0)
        vertices, rho = pivots(delta, S, q)
        x = closest([v for v in vertices if sum(v) == rho])
        for h in range(1, 10):
            certificate(vertices, x, q**h)
        counts += len(vertices)
        for b in x:
            summary[b] += k
    assert sum(summary.values()) == 0
    assert sum(x * k for x, k in summary.items()) == F(1, 4)
    print(counts, "distinct pivots across the 45 restrictions")
    print("Combined radical coefficients", sorted(summary.items()))
    for h in range(1, 10):
        signed = Radical((k, 2 * (1 + q**h * b)) for b, k in summary.items())
        print("k", h, "sign", signed.sign())
        assert signed.sign() == (1 if h >= 5 else -1)
        if h == 5:
            assert (signed - Radical.scalar(F(1, 1000))).sign() > 0
            assert (signed - Radical.scalar(F(2, 1000))).sign() < 0


if __name__ == "__main__":
    main()
