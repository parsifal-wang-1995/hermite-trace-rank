"""Independent checks of equality-pattern readings and coefficient tests."""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod
from random import Random

from coincidence import cubic_mask, framed, pattern, quartic_mask, relation_words
from flint import fmpz_mat, nmod_mat
from sympy import Symbol, expand, rem


@cache
def ranks(z, S):
    """Cumulative ranks on a power of (0,1,z) over Q."""
    arity = len(next(iter(S)))
    points = [[(0, 1, z)[i] for i in w] for w in S]
    terms = list(product(range(3), repeat=arity))
    data = []
    out = []
    for degree in range(2 * arity + 1):
        for exp in terms:
            if sum(exp) == degree:
                data.append([prod(a**e for a, e in zip(x, exp, strict=True)) for x in points])
        out.append(fmpz_mat(data).rank())
    return out


def small_masks():
    total = 0
    for k in (1, 2, 3):
        words = list(product(range(3), repeat=k))
        parts = sorted({pattern(w) for w in words})
        for bits in product(range(2), repeat=len(parts)):
            groups = {p for p, b in zip(parts, bits, strict=True) if b}
            if not groups:
                continue
            S = [w for w in words if pattern(w) in groups]
            assert ranks(2, tuple(S)) == ranks(3, tuple(S))
            total += 1
    U = quartic_mask()
    assert len(U) == 27
    assert ranks(2, U)[:6] == [1, 5, 13, 21, 26, 27]
    assert ranks(3, U)[:6] == [1, 5, 13, 22, 26, 27]
    print(f"Identical Smith lists on all {total} nonempty masks through three positions.")
    print("The fourth power changes rank 21 to 22 in degree three.")


def rows(points, precision, d):
    """Flatten polynomial vectors and all their shifts below the precision."""
    series = [[int(x.coeff(t, i)) for i in range(precision) for x in row] for row in points]
    out = []
    for row in series:
        shift = row
        while any(shift):
            out.append(shift)
            shift = [0] * d + shift[:-d]
    return out


t = Symbol("t")
prime = 37


def truncated(points, S, s, precision):
    """Compute the projected length over F_37[[t]], using actual monomials."""
    arity = len(next(iter(S)))
    functions = []
    for exp in product(range(3), repeat=arity):
        if s * sum(exp) >= precision:
            continue
        functions.append(
            [
                expand(
                    t ** (s * sum(exp)) * prod(points[i] ** e for i, e in zip(w, exp, strict=True))
                )
                for w in S
            ]
        )
    return nmod_mat(rows(functions, precision, len(S)), prime).rank()


def masks_on_arcs():
    p, r, u = map(Symbol, ("p", "r", "u"))
    cubic = u**3 + p * u + r
    assert (
        rem(u * (3 * u**2 + p) ** 3, cubic, u)
        == 27 * p * r * u**2 + (27 * r * r - 8 * p**3) * u - 9 * p * p * r
    )
    tests = 0
    for s in (1, 2, 3):
        for z in (2, 11, 3):
            # 11^2-11+1 = 0 mod 37, the equianharmonic case.
            for depth in (1, 2, 5):
                points = [0, 1, z + t**depth]
                for W, n, total, special in (
                    (cubic_mask(), 9, 14, {11}),
                    (quartic_mask(), 27, 68, {2, 11}),
                ):
                    cut = (4 if n == 9 else 6) * s
                    measured = cut * n - truncated(points, W, s, cut)
                    assert measured == s * total + (min(s, depth) if z in special else 0), (
                        s,
                        z,
                        depth,
                        n,
                        measured,
                    )
                    tests += 1
    print(f"{tests} colengths on cubic and quartic masks over the truncated valuation ring.")


def effort():
    """Verify the two exact action optima by independent submodular ranks."""
    S = sorted(cubic_mask())
    for z in [2, 3]:
        for q, N in [(Q(1, 2), 4), (Q(1, 3), 9), (Q(4, 5), 2)]:
            target = []
            common = (1 + 2 * q + 2 * q * q + q**3) / 6
            for w in S:
                if len(set(w)) > 1:
                    target.append(common)
                elif z == 3:
                    target.append((q + 2 * q * q) / 3)
                elif w[0] == 1:
                    target.append(q * q)
                else:
                    target.append((q + q * q) / 2)
            # Maximization on the convex hull of marginal vectors is
            # certified by every subset bound and tight gradient prefixes.
            level = [(N if len(set(w)) > 1 else 1) / x for w, x in zip(S, target, strict=True)]
            for mask in range(1, 1 << len(S)):
                I = [j for j in range(len(S)) if (mask >> j) & 1]
                data = ranks(z, tuple(S[i] for i in I))
                cap = sum((a - b) * q**j for j, (a, b) in enumerate(zip(data, [0, *data])))
                actual = sum(target[j] for j in I)
                assert actual <= cap
                if all(level[i] > level[j] for i in I for j in range(len(S)) if j not in I):
                    assert actual == cap
    print("Three-position action values checked against every subset at three discounts.")


def frame_test():
    # Constant directions 0,1,2 with two entries constrained in one block
    # by taking a plane of evaluations in degree one instead.
    blocks = ((0, 1), (2,))
    U = ((0,), (2,))
    for k in (1, 2, 3, 4):
        S = sorted(framed(blocks, [(U, k)]))
        assert len(S) == 2 * (2**k)
        assert all(tuple(1 - i if i < 2 else i for i in w) in S for w in S)
        # Basis 1, t*(0,1,0), t^2*(0,0,1). The two projections have
        # orders (0,2) and (0,1). The two temporary frames cost one.
        basis = ((1, 1, 1), (0, 1, 0), (0, 0, 1))
        terms = sorted(product(range(3), repeat=k + 1), key=sum)
        A = [
            [prod(basis[a][i] for a, i in zip(alpha, w, strict=True)) for w in S] for alpha in terms
        ]
        prev = 0
        mass = 0
        q = Q(1, 2)
        for j in range(2 * (k + 1) + 1):
            h = fmpz_mat(A[: sum(sum(t) <= j for t in terms)]).rank()
            mass += q**j * (h - prev)
            prev = h
        estimate = (1 + q) ** k + (1 + q * q) ** k
        assert q * estimate <= mass <= estimate
    print("Frame bound checked on direct powers of a three-sheet lattice.")


def polynomial_tests():
    rng = Random(592)
    count = 0
    for case in range(12):
        d = 1 + case % 3
        raw = [[rng.randint(2, 5) + rng.randint(-2, 2) * t for _ in range(d)] for point in range(3)]
        coords = [[int(i == h + 1) for h in range(d)] for i in range(d + 1)] + raw
        P = []
        for j in range(3):
            coeff = rng.choice([-1, 1, 2, -3])
            factors = [
                (rng.randint(d + 1, d + 3), rng.randrange(d)) for _ in range(1 + (case + j) % 2)
            ]
            P.append((coeff, factors))
        value = expand(sum(c * prod(coords[i][j] for i, j in word) for c, word in P))
        constant = int(value.subs(t, 0)) if case % 4 else 0
        P.append((-constant, []))
        y = value - constant
        W = relation_words(d, P)
        m = len(W)
        data = [[1 + t * 0] * m]
        for coord in zip(*W, strict=True):
            for axis in range(d):
                data.append([expand(coords[i][axis]) for i in coord])
        b = 2 + case % 3
        numeric = rows(data, b, m)
        hidden = b * m - fmpz_mat(numeric).rank()
        expected = next((i for i in range(b) if y.coeff(t, i) != 0), b)
        assert hidden == expected, (case, hidden, expected)
        count += 1
    print(f"{count} polynomial tests on normalized configurations in dimensions one to three.")


if __name__ == "__main__":
    small_masks()
    frame_test()
    effort()
    masks_on_arcs()
    polynomial_tests()
