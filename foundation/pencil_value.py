"""The three-site formula for 2 by m by 2 with entries in Q[t] or F_p[t].

A slice is a row-major iterable (a,b,c,d) for the matrix [[a,b],[c,d]].
Orders are at t=0. Empty minors have infinite order when the indicated
rank is missing. Optimal spreads at a rational placement are exact
fractions. log_value is a numerical convenience for positive scales.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import exp, inf, log1p

from sympy import Poly, Symbol, isprime

t = Symbol("t")


@dataclass(frozen=True)
class Pencil:
    """A, L, R and D after removal of the common content A."""

    content: int
    left: int | float
    right: int | float
    determinant: int | float

    def spreads(self, position=Q(1, 2)):
        a = Q(position)
        if not 0 < a < 1:
            raise ValueError("An interior position is required")
        if self.left == inf or self.right == inf:
            return self.left, self.right
        x = min(self.left, max(self.determinant - self.right, a * self.determinant))
        return x, self.determinant - x

    def log_value(self, scale, position=Q(1, 2)):
        if scale <= 0:
            raise ValueError("A positive scale is required")
        x, y = self.spreads(position)
        a = float(position)
        b = float(1 - Q(position))

        def term(w, h):
            return 0.0 if h == inf else w * log1p(exp(-scale * float(h) / w))

        return -scale * self.content + term(a, x) + term(b, y)


def from_minima(content, left, right, determinant):
    """Read orders of entries, endpoint minors and determinant coefficients."""
    if content == inf:
        raise ValueError("Zero tensor has log value -infinity and no finite content")
    L, R, D = (x - 2 * content for x in (left, right, determinant))
    if min(L, R) < 0 or not max(L, R) <= D <= L + R:
        raise ValueError("Inconsistent minor orders")
    return Pencil(content, L, R, D)


def pencil(slices, variable=t, *, prime=None):
    """Compute the invariant polynomial measurements using exact polynomials."""
    if prime is not None and not isprime(prime):
        raise ValueError("Expected a prime characteristic")
    options = {"domain": "QQ"} if prime is None else {"modulus": prime}

    def make(x):
        return Poly(x, variable, **options)

    def order(p):
        return inf if p.is_zero else p.terms()[-1][0][0]

    def lowest(vectors):
        return min(
            (order(x * v - y * u) for (x, y), (u, v) in combinations(vectors, 2)), default=inf
        )

    matrices = [tuple(make(x) for x in M) for M in slices]
    if any(len(M) != 4 for M in matrices):
        raise ValueError("Each slice is given by four row-major entries")
    A = min((order(x) for M in matrices for x in M), default=inf)
    L = lowest(y for a, b, c, d in matrices for y in ((a, c), (b, d)))
    R = lowest(y for a, b, c, d in matrices for y in ((a, b), (c, d)))
    dets = [order(a * d - b * c) for a, b, c, d in matrices]
    dets.extend(
        order(a * h + d * e - b * g - c * f)
        for (a, b, c, d), (e, f, g, h) in combinations(matrices, 2)
    )
    return from_minima(A, L, R, min(dets, default=inf))
