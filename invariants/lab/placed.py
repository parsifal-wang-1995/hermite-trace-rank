"""Finite exact calculation of the exponential midpoint action.

Inputs are the minimum valuations of minors with prescribed columns.
Use None for infinity. A label is a nonnegative integer and a subset
is its bit mask. See Theorems H and I of the main paper. No numerical
convex solver or tensor-functional oracle is used here.
"""

from __future__ import annotations

from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, pairwise, permutations
from math import isqrt, prod

Table = Mapping[int, int | None]


def bits(mask: int) -> Iterator[int]:
    """Labels of a mask in increasing order."""
    if mask < 0:
        raise ValueError("Expected a nonnegative mask")
    while mask:
        flag = mask & -mask
        yield flag.bit_length() - 1
        mask -= flag


def subsets(mask: int, *, empty: bool = False) -> Iterator[int]:
    """All nonempty submasks in descending order, optionally including zero."""
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask
    if empty:
        yield 0


def mask_of(labels: Iterable[int]) -> int:
    mask = 0
    for label in labels:
        mask |= 1 << label
    return mask


@lru_cache(maxsize=8192)
def rational_sqrt(value: F) -> F | None:
    if value < 0:
        raise ValueError("Negative radicand")
    a, b = isqrt(value.numerator), isqrt(value.denominator)
    if a * a == value.numerator and b * b == value.denominator:
        return F(a, b)
    return None


class Radical:
    """Exact rational linear combination of square roots.

    Group proportional roots by testing if a ratio is a rational square.
    Distinct square classes imply linear independence over Q. Once exact
    zero is ruled out, dyadic enclosures eventually certify the sign.
    """

    __slots__ = ("terms",)
    __hash__ = None

    def __init__(self, terms: Iterable[tuple[F, F]] = ()) -> None:
        grouped: dict[F, F] = {}
        for raw_coeff, raw_rad in terms:
            c, r = F(raw_coeff), F(raw_rad)
            if r < 0:
                raise ValueError("Negative radicand")
            if c == 0 or r == 0:
                continue
            sq = rational_sqrt(r)
            if sq is not None:
                c, r = c * sq, F(1)
            if r not in grouped:
                for old in grouped:
                    ratio = rational_sqrt(r / old)
                    if ratio is not None:
                        r, c = old, c * ratio
                        break
            grouped[r] = grouped.get(r, F(0)) + c
            if not grouped[r]:
                del grouped[r]
        self.terms = tuple((v, k) for k, v in grouped.items())

    @classmethod
    def sqrt(cls, r: F | int) -> Radical:
        return cls([(F(1), F(r))])

    @classmethod
    def scalar(cls, c: F | int) -> Radical:
        return cls([(F(c), F(1))])

    def __add__(self, other: Radical) -> Radical:
        return Radical((*self.terms, *other.terms))

    def __neg__(self) -> Radical:
        return Radical((-c, r) for c, r in self.terms)

    def __sub__(self, other: Radical) -> Radical:
        return self + (-other)

    def scale(self, k: int | F) -> Radical:
        return Radical((F(k) * c, r) for c, r in self.terms)

    def square(self) -> Radical:
        return Radical((a * b, x * y) for a, x in self.terms for b, y in self.terms)

    def rational(self) -> F:
        if not self.terms:
            return F(0)
        if len(self.terms) == 1 and self.terms[0][1] == 1:
            return self.terms[0][0]
        raise ValueError("Expected a rational result")

    def sign(self) -> int:
        if not self.terms:
            return 0
        if all(c > 0 for c, _ in self.terms):
            return 1
        if all(c < 0 for c, _ in self.terms):
            return -1
        digits = 8
        while True:
            low = high = F(0)
            for c, r in self.terms:
                floor = isqrt((r.numerator << (2 * digits)) // r.denominator)
                a = c * floor
                low += min(a, a + c)
                high += max(a, a + c)
            if low > 0:
                return 1
            if high < 0:
                return -1
            digits *= 2

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Radical):
            return NotImplemented
        return not (self - other).terms

    def __repr__(self) -> str:
        return (
            " + ".join(str(c) if r == 1 else f"{c}*sqrt({r})" for c, r in self.terms)
            or "0"
        )


def roots(values: Iterable[F]) -> Radical:
    return Radical((F(1), value) for value in values)


def symmetric_exchange(bases: Iterable[int]) -> bool:
    """The finite strong exchange test in the Lean certificate."""
    family = frozenset(bases)
    for left in family:
        for right in family:
            for i in bits(right & ~left):
                if not any(
                    (left ^ (1 << i) ^ (1 << j)) in family
                    and (right ^ (1 << i) ^ (1 << j)) in family
                    for j in bits(left & ~right)
                ):
                    return False
    return True


@dataclass(frozen=True)
class Certificate:
    """Squared shares suffice to verify optimality. Labels index shares."""

    support: int
    squared_shares: tuple[tuple[int, F], ...]
    squared_terms: tuple[F, ...]
    active: tuple[tuple[int, ...], ...]

    @property
    def value(self) -> Radical:
        return roots(s for _, s in self.squared_shares)


def certify(
    delta: Table, mask: int, q: F, shares: Mapping[int, F]
) -> Certificate | None:
    """Independently check Theorem H. No candidate partition is needed."""
    if not 0 < q < 1 or delta[0] != 0:
        raise ValueError("Require 0 < q < 1 and the empty minor of order zero")
    support = mask_of(i for i in bits(mask) if delta[1 << i] is not None)
    if set(shares) != set(bits(support)) or any(s <= 0 for s in shares.values()):
        return None
    n = support.bit_count()
    maximum = [F(1)] + [F(0)] * n
    selected: list[list[int]] = [[0]] + [[] for _ in range(n)]
    for sub in subsets(support):
        order = delta[sub]
        if order is None:
            continue
        k = sub.bit_count()
        value = q ** (2 * order) / prod(shares[i] for i in bits(sub))
        if value > maximum[k]:
            maximum[k], selected[k] = value, [sub]
        elif value == maximum[k]:
            selected[k].append(sub)
    rank = max(j for j, v in enumerate(maximum) if v)
    terms = tuple(maximum[j] / maximum[j - 1] for j in range(1, rank + 1))
    if any(x < y for x, y in pairwise(terms)):
        return None
    total = roots(shares.values())
    if total != roots(terms):
        return None
    gaps = []
    for j, (x, y) in enumerate(zip(terms, terms[1:] + (F(0),)), start=1):
        if x > y:
            if not symmetric_exchange(selected[j]):
                return None
            gaps.append((Radical.sqrt(x) - Radical.sqrt(y), selected[j]))
    for sub in subsets(support):
        if sub == support:
            continue
        deficit = -roots(shares[i] for i in bits(sub))
        for gap, bases in gaps:
            rank_on_sub = max((a & sub).bit_count() for a in bases)
            deficit = deficit + gap.scale(rank_on_sub)
        if deficit.sign() < 0:
            return None
    return Certificate(
        support,
        tuple(sorted(shares.items())),
        terms,
        tuple(tuple(v) for v in selected[1 : rank + 1]),
    )


def check_certificate(delta: Table, mask: int, q: F, cert: Certificate) -> bool:
    return certify(delta, mask, q, dict(cert.squared_shares)) == cert


def partitions(mask: int) -> Iterator[tuple[int, ...]]:
    if not mask:
        yield ()
        return
    first = mask & -mask
    for part in subsets(mask ^ first, empty=True):
        block = part | first
        for tail in partitions(mask ^ block):
            yield (block, *tail)


def exchange_offsets(
    delta: Table, support: int
) -> dict[tuple[int, int], tuple[int, ...]]:
    """Possible height differences on an active exchange edge."""
    offsets = {}
    for i, j in combinations(bits(support), 2):
        diffs = set()
        for rest in subsets(support ^ (1 << i) ^ (1 << j), empty=True):
            a, b = delta[rest | (1 << i)], delta[rest | (1 << j)]
            if a is not None and b is not None:
                diffs.add(a - b)
        offsets[i, j] = tuple(sorted(diffs))
        offsets[j, i] = tuple(sorted(-d for d in diffs))
    return offsets


def heights(
    block: int, edges: Mapping[tuple[int, int], tuple[int, ...]]
) -> list[dict[int, int]]:
    """Grow a connected exchange tree and quotient by a common shift."""
    start = next(bits(block))
    seen = set()
    output = []

    def grow(h: dict[int, int]) -> None:
        state = tuple(sorted(h.items()))
        if state in seen:
            return
        seen.add(state)
        if len(h) == block.bit_count():
            shift = min(h.values())
            output.append({i: e - shift for i, e in state})
            return
        for i in bits(block ^ mask_of(h)):
            for j, e in h.items():
                for d in edges[i, j]:
                    grow({**h, i: e + d})

    grow({start: 0})
    return output


def pivot_orders(delta: Table, support: int) -> Iterator[dict[int, int]]:
    """All possible increments along chains ending at a column basis."""
    r = max(a.bit_count() for a in subsets(support, empty=True) if delta[a] is not None)
    seen = set()
    for base in subsets(support, empty=True):
        if base.bit_count() != r or delta[base] is None:
            continue
        for order in permutations(bits(base)):
            prefix, last = 0, 0
            increments = {}
            for i in order:
                prefix |= 1 << i
                d = delta[prefix]
                if d is None or d < last:
                    raise ValueError("Input is not an integral minor table")
                increments[i] = d - last
                last = d
            key = tuple(sorted(increments.items()))
            if key not in seen:
                seen.add(key)
                yield increments


def chain_share_candidates(delta: Table, support: int, q: F) -> Iterator[dict[int, F]]:
    """Finite search of Theorem I, with a few inexpensive reductions."""
    edges = exchange_offsets(delta, support)
    data = {}
    seen = set()
    for pivots in pivot_orders(delta, support):
        for blocks in partitions(support):
            if any(not (b & mask_of(pivots)) for b in blocks):
                continue
            states = [{}]
            for block in blocks:
                if block not in data:
                    data[block] = heights(block, edges)
                new = []
                for offsets in data[block]:
                    d = sum(q**h for h in offsets.values())
                    e = sum(
                        q ** (pivots[i] - offsets[i]) for i in offsets if i in pivots
                    )
                    local = {i: q ** (2 * h) * e / d for i, h in offsets.items()}
                    new.extend({**state, **local} for state in states)
                states = new
            for s in states:
                key = tuple(sorted(s.items()))
                if key not in seen:
                    seen.add(key)
                    yield s


def midpoint(delta: Table, mask: int, q: F) -> Certificate:
    """Return the certificate, including the exact value, of a small input."""
    q = F(q)
    if not 0 < q < 1 or delta[0] != 0:
        raise ValueError("Require 0 < q < 1 and the empty minor of order zero")
    support = mask_of(i for i in bits(mask) if delta[1 << i] is not None)
    if not support:
        return Certificate(0, (), (), ())
    # Test the common price before enumeration. At this price each
    # squared share is the unpriced Smith mass divided by the size.
    orders = {}
    for sub in subsets(support, empty=True):
        d = delta[sub]
        if d is not None:
            k = sub.bit_count()
            orders[k] = min(d, orders.get(k, d))
    m = sum(q ** (orders[k] - orders[k - 1]) for k in range(1, len(orders)))
    equal = {i: m / support.bit_count() for i in bits(support)}
    cert = certify(delta, mask, q, equal)
    if cert is not None:
        return cert
    for shares in chain_share_candidates(delta, support, q):
        cert = certify(delta, mask, q, shares)
        if cert is not None:
            return cert
    raise ValueError("No certificate was found. Check realizability of the input table")


def minor_table(matrix: Sequence[Sequence[object]], t: object) -> dict[int, int | None]:
    """Compute minimum orders of polynomial minors at t=0, using SymPy."""
    from sympy import Matrix, Poly

    v = Matrix(matrix)
    table = {0: 0}
    for sub in range(1, 1 << v.cols):
        cols = list(bits(sub))
        best = None
        for rows in combinations(range(v.rows), len(cols)):
            det = v.extract(rows, cols).det()
            polynomial = Poly(det, t)
            if not polynomial.is_zero:
                order = min(e for (e,) in polynomial.monoms())
                best = order if best is None else min(best, order)
                if best == 0:
                    break
        table[sub] = best
    return table


def frontier(delta: Table, mask: int) -> int:
    """Least possible finite last order, given independent proper subsets."""
    if mask.bit_count() < 2:
        raise ValueError("The two-deletion formula needs at least two columns")
    bound = 0
    for i, j in combinations(bits(mask), 2):
        a = delta[mask ^ (1 << i)]
        b = delta[mask ^ (1 << j)]
        c = delta[mask ^ (1 << i) ^ (1 << j)]
        if a is None or b is None or c is None:
            raise ValueError("A dependent proper set forces dependence")
        bound = max(bound, a + b - c)
    return bound


def _invert_last(
    known: dict[int, int | None], mask: int, value: Radical, q: F
) -> int | None:
    if value.sign() < 0:
        raise ValueError("Negative reading")
    if mask.bit_count() == 1:
        if not value.terms:
            return None
        target = value.square().rational()
        if target > 1:
            raise ValueError("Nonintegral singleton valuation")
        low, high = 0, 1
        while q**high > target:
            low, high = high, high * 2
        while low + 1 < high:
            mid = (low + high) // 2
            if q**mid > target:
                low = mid
            else:
                high = mid
        for order in [low, high]:
            if q**order == target:
                return order
        raise ValueError("Singleton weight is not an integral power of q")

    def trial(order: int | None) -> Radical:
        return midpoint({**known, mask: order}, mask, q).value

    dependent = trial(None)
    difference = (value - dependent).sign()
    if difference == 0:
        return None
    if difference < 0:
        raise ValueError("Reading below the dependent completion")
    deletions = [known[mask ^ (1 << i)] for i in bits(mask)]
    if None in deletions:
        raise ValueError("A dependent proper subset already forces this reading")
    low = frontier(known, mask)
    cmp = (trial(low) - value).sign()
    if not cmp:
        return low
    if cmp < 0:
        raise ValueError("Reading exceeds all realizable completions")
    gap = value.square() - dependent.square()
    lower = gap.scale(q ** max(deletions) / mask.bit_count())
    step = 1
    while True:
        high = low + step
        # The lower bound also terminates the search on inconsistent inputs.
        if (Radical.scalar(q**high) - lower).sign() < 0:
            break
        cmp = (trial(high) - value).sign()
        if cmp <= 0:
            if not cmp:
                return high
            break
        step *= 2
    while low + 1 < high:
        mid = (low + high) // 2
        cmp = (trial(mid) - value).sign()
        if not cmp:
            return mid
        if cmp > 0:
            low = mid
        else:
            high = mid
    raise ValueError("No integral last order gives the supplied reading")


def decode_minor_table(readings: Mapping[int, Radical], q: F) -> dict[int, int | None]:
    """Recover the orders for a downward closed family, with no matrix input.

    The inverse assumes realizability as in Theorem J. The checks reject
    various corruptions but do not decide general matroid representability.
    """
    q = F(q)
    if not 0 < q < 1:
        raise ValueError("Require 0 < q < 1")
    known = {0: 0}
    for mask in sorted(readings, key=lambda s: (s.bit_count(), s)):
        if mask == 0:
            if readings[0].terms:
                raise ValueError("Reading on the empty subset must be zero")
            continue
        if any(mask ^ (1 << i) not in known for i in bits(mask)):
            raise ValueError("Missing proper restriction")
        known[mask] = _invert_last(known, mask, readings[mask], q)
    return known


def profile(delta: Table, mask: int, q: F, k: int | None = None) -> dict[int, Radical]:
    """All readings through order k, including the empty set."""
    return {
        s: midpoint(delta, s, F(q)).value
        for s in subsets(mask, empty=True)
        if k is None or s.bit_count() <= k
    }
