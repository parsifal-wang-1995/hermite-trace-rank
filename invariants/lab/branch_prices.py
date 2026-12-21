"""Certified recovery of the branch prices from actual integer repetitions.

The oracle receives positive integer counts. Its answer is Z(c)^2,
either a Fraction or a Radical from placed.py. The inverse works with
outward rational bounds, without recognizing an exact radical.
"""

from fractions import Fraction as F
from itertools import permutations
from math import gcd, isqrt, lcm

from placed import Radical


def ray(vector):
    """A rational scale and primitive positive integer vector."""
    top = lcm(*(x.denominator for x in vector))
    entries = [int(top * x) for x in vector]
    d = gcd(*entries)
    return F(d, top), tuple(a // d for a in entries)


def below(z, tol):
    """A lower estimate with certified absolute error at most tol."""
    if not isinstance(z, Radical):
        return F(z)
    # Bound the total rounding error by a single power of two.
    m = sum(abs(c) for c, _ in z.terms)
    h = 1 << max(0, (m // tol).bit_length())
    value = F(0)
    for c, a in z.terms:
        n = isqrt((a.numerator * h * h) // a.denominator)
        value += c * (n if c > 0 else n + 1)
    return value / h


def approximate_mass(e, prices, oracle, tolerance):
    """Return M(x) from below to the given absolute tolerance.

    On the simplex sum w_i=1, take c_i=w_i*x_i/e_i. The normalized
    squared reading is concave, bounded by sum e_i*x_i. Optimize by
    nested interval searches in the interior of successively smaller
    simplices. Every query is made on a positive integer ray.
    """
    r = len(e)
    if not r or len(prices) != r or tolerance <= 0 or min(prices) <= 0 or min(e) <= 0:
        raise ValueError("expected positive prices, sizes and tolerance")
    prices = tuple(map(F, prices))
    U = sum(a * b for a, b in zip(e, prices))

    def opt(fixed, mass, err):
        if len(fixed) + 1 == r:
            w = (*fixed, mass)
            scale, c = ray([a * x / n for a, x, n in zip(w, prices, e)])
            return scale * below(oracle(c), err / scale)

        def evaluate(y):
            return opt((*fixed, mass * y), mass * (1 - y), err / 3)

        lo, hi = F(0), F(1)
        best = F(0)
        while 3 * U * (hi - lo) > err:
            left, right = (2 * lo + hi) / 3, (lo + 2 * hi) / 3
            a, b = evaluate(left), evaluate(right)
            best = max(best, a, b)
            if a <= b:
                lo = left
            else:
                hi = right
        return max(best, evaluate(max(lo, min(hi, F(1, 2)))))

    return opt((), F(1), F(tolerance))


def recognize(interval, b, count, D):
    """The isolation theorem needs no exponent bound on the unknown."""
    lo, hi = interval
    if hi - lo >= F(1, b ** (D + count)):
        return None
    # The only possible grid point in this interval.
    value = int(hi * b**D)
    if value < 0 or value < F(lo) * b**D:
        return None
    exps = []
    for d in range(D, -1, -1):
        value, digit = divmod(value, b)
        if digit > 1:
            return None
        if digit:
            exps.append(d)
    if value or len(exps) != count:
        return None
    return tuple(reversed(exps))


def decode_pivots(e, b, g, oracle, bound=None):
    """Integer per-branch shifts g, then a small generic perturbation.

    With no supplied bound, double the candidate frontier until every
    branch has a certified list. Return the list of original exponents
    on the branch pivots (before subtracting the g_i).
    """
    if b < 2 or any(i < 0 for i in g):
        raise ValueError("integer base at least two and nonnegative shifts required")
    r = len(e)
    step = F(1, 4 * (r + 1))
    x = [b**j * (1 + 2 * (i + 1) * step) for i, j in enumerate(g)]
    D = 1 if bound is None else bound
    while True:
        err = step / (4 * b ** (D + max(e)))
        y = approximate_mass(e, x, oracle, err)
        result = []
        for i in range(r):
            w = x.copy()
            dx = step * b ** g[i]
            w[i] += dx
            v = approximate_mass(e, w, oracle, err)
            digits = recognize(((v - y - err) / dx, (v - y + err) / dx), b, e[i], D)
            if digits is None:
                break
            result.append(digits)
        if len(result) == r:
            return tuple(result)
        if bound is not None:
            raise ValueError("invalid exponent bound or inconsistent oracle")
        D *= 2


def recover_hilbert(e, b, ell, oracle, bound=None):
    """Recover H(ell) without any individual sheet readings."""
    L = lcm(*e)
    g = [max(0, h) * (L // s) for h, s in zip(ell, e)]
    orders = decode_pivots(e, b, g, oracle, bound)
    return sum(
        max(0, (t - p + L - 1) // L) for t, branch in zip(g, orders) for p in branch
    )


def normalization_defect(e, b, oracle):
    L = lcm(*e)
    d = decode_pivots(e, b, [0] * len(e), oracle)
    full = sum(sum(p) for p in d)
    defect = F(full, L) - F(sum(n - 1 for n in e), 2)
    assert defect.denominator == 1 and defect >= 0
    return defect.numerator, full


class TwoBranches:
    """Exact oracle from any list of linear pieces M(1,t)=max(a+b*t)."""

    def __init__(self, e, lines):
        self.e = e
        self.queries = 0
        self.max_count = 0
        intercepts = {}
        for a, b in lines:
            assert a > 0 and b > 0
            intercepts[b] = max(intercepts.get(b, 0), a)
        # The upper envelope, starting from the smallest slope.
        hull = []
        for slope in sorted(intercepts):
            intercept = intercepts[slope]
            while hull:
                left, a, b = hull[-1]
                t = F(a - intercept, slope - b)
                if t > left:
                    break
                hull.pop()
            hull.append((t if hull else F(0), F(intercept), F(slope)))
        self.hull = hull

    def mass(self, x):
        return max(a * x[0] + b * x[1] for _, a, b in self.hull)

    def __call__(self, c):
        """Minimize (a+b*t)*(n+m/t) on each envelope piece."""
        self.queries += 1
        self.max_count = max(self.max_count, *c)
        n, m = (u * v for u, v in zip(self.e, c))
        for k, (left, a, b) in enumerate(self.hull):
            critical = a * m / (b * n)
            if critical <= left * left:
                return (a + b * left) * (n + m / left)
            if k + 1 < len(self.hull) and self.hull[k + 1][0] ** 2 < critical:
                continue
            return Radical.scalar(a * n + b * m) + Radical.sqrt(4 * a * b * n * m)
        raise ArithmeticError("lost the minimum on a convex envelope")


def from_subsets(e, delta, b=2):
    """Pivot formula from all individual labelled orders (small tests)."""
    n = sum(e)
    slopes = set()
    for order in permutations(range(n)):
        w = [F(0), F(0)]
        s = 0
        for i in order:
            t = s | 1 << i
            w[int(i >= e[0])] += F(1, b ** (delta[t] - delta[s]))
            s = t
        slopes.add(tuple(w))
    return TwoBranches(e, slopes)


def matched_levels(N, crossed, b=2):
    """The family with two seven-sheet branches, built from mode pairs."""
    a = 7 * N + 2
    low = [a, a + 1]
    d = 14 * N - 3
    high = [d + 1, d] if crossed else [d, d + 1]

    # In a two-column block of individual orders r,s and determinant
    # order d0 either column can pivot first. Unpaired modes give a
    # fixed linear term. Use the normalization v(t)=7.
    def powers(k):
        return F(1, b**k)

    blocks = [(0, 0, 14 * N), (7 * N + 1, 7 * N + 1, 21 * N + 2)]
    for i, j in zip(low, high):
        top = i + j + 7
        blocks.extend([(i, j, top), (j, i, top)])
    fixed = powers(14 * N + 6)
    lines = [(fixed, fixed)]
    for r, s, top in blocks:
        shifts = [(powers(r), powers(top - r)), (powers(top - s), powers(s))]
        lines = [(x + a0, y + b0) for x, y in lines for a0, b0 in shifts]
    return TwoBranches((7, 7), lines)


def check_family():
    for N in (1, 2, 4, 12):
        ordinary = matched_levels(N, False)
        swapped = matched_levels(N, True)
        first = 2 ** (7 * N - 6)
        assert ordinary.mass([1, first]) == swapped.mass([1, first])
        assert ordinary.mass([1, 2 * first]) < swapped.mass([1, 2 * first])

        def exact(x):
            return x if isinstance(x, Radical) else Radical.scalar(x)

        _, p, q = next(t for t in ordinary.hull if t[0] == 1)
        last = (q * first**2) // p
        if N == 1:
            assert last == 1330
        for m in range(1, last + 1) if N == 1 else (1, 2, 7, last):
            assert exact(ordinary((1, m))) == exact(swapped((1, m)))
        small = (1, last + 1)
        assert (exact(swapped(small)) - exact(ordinary(small))).sign() > 0
        # Repetitions exposing the larger middle mass use its active slope.
        lam = 2 * first
        val = swapped.mass([1, lam])
        _, a, b = next(t for t in swapped.hull if t[1] + lam * t[2] == val)
        scale, counts = ray((a / 7, b * lam * lam / 7))
        larger = exact(swapped(counts))
        smaller = exact(ordinary(counts))
        assert larger.scale(scale) == Radical.scalar(val * val)
        assert (larger - smaller).sign() > 0

        assert normalization_limit(ordinary) == normalization_limit(swapped) == 21 * N
        print(f"N={N}: equal unweighted values, first separation at counts {small}.")


def normalization_limit(oracle):
    """First orthant shift. Read off the pooled exponents at a small price tilt."""
    _, a, b = next(t for t in oracle.hull if t[1] * 5 + t[2] * 6 == oracle.mass([5, 6]))
    D = 1
    while True:
        digits = [recognize((x, x), 2, 7, D) for x in (a, b)]
        if None not in digits:
            return F(sum(sum(d) for d in digits), 7) - 6
        D *= 2


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_family()
    for crossed in (False, True):
        oracle = matched_levels(1, crossed)
        e = oracle.e
        Δ, full = normalization_defect(e, 2, oracle)
        assert (Δ, full) == (21, 189)
        H = recover_hilbert(e, 2, (10, 12), oracle, full)
        assert H == 6 + crossed
        print(
            f"Integer-repetition inverse for crossed={crossed}: H(10,12)={H}, "
            f"Δ={Δ}, {oracle.queries} calls, maximum count bit length {oracle.max_count.bit_length()}."
        )
    # With three independent singleton pivots, the product formula is a
    # sum of three square roots squared. Check the recursive simplex step.
    x = (F(2, 3), F(3, 2), F(5, 3))
    from placed import roots

    def diagonal(c):
        return roots([F(c[i], 2**i) for i in range(3)]).square()

    tol = F(1, 64)
    lo = approximate_mass((1, 1, 1), x, diagonal, tol)
    assert lo <= sum(x[i] / 2**i for i in range(3)) <= lo + tol
    print("The three-variable interval search encloses the exact mass.")


if __name__ == "__main__":
    main()
