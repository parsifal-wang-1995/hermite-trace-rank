"""Compute mixed degrees, the leading systems of escaping roots and exact checks.

The three-dimensional elimination uses a norm determinant in a finite-dimensional
algebra and exact interpolation. No complex roots are approximated.
"""

from __future__ import annotations

from fractions import Fraction as Q
from itertools import combinations, pairwise, product
from math import factorial, gcd, prod
from operator import index

import sympy as sp

from real_cells import binary_count


def degree_profile(a, c, k=1, prime=2):
    """Return (trace of kth power, spectral radius, rank mod p) for every m.

    Entry m corresponds to m likelihood hyperplanes and n-m from the
    polynomial map. Storage is linear in n, with O(n**2) arithmetic operations.
    For k>1 only the first coordinate changes. For the local bound subtract
    the contribution of the unique largest product, assuming strict ratios.
    """
    a, c = tuple(map(index, a)), tuple(map(index, c))
    k, prime = index(k), index(prime)
    if not a or len(a) != len(c) or min(a + c) < 1 or k < 1 or not sp.isprime(prime):
        raise ValueError("Use positive degrees and power, and a prime")
    out = [(1, 1, 1)]
    for x, y in zip(a, c):
        prev = [(0, 0, 0), *out, (0, 0, 0)]
        out = []
        for L, R in pairwise(prev):
            out.append(
                (
                    x**k * L[0] + y**k * R[0],
                    max(x * L[1], y * R[1]),
                    int(x % prime != 0) * L[2] + int(y % prime != 0) * R[2],
                )
            )
    return out


def escape_groups(a, c, m):
    """Joint pole orders and multiplicities, including arbitrary ties.

    Each key is (indices with faster ratio and prescribed powers, tied block).
    Indices in returned data start at 1, as in the note.
    """
    a, c = tuple(map(index, a)), tuple(map(index, c))
    n = len(a)
    if len(c) != n or not 0 < m < n or min(a + c) < 1:
        raise ValueError("Need two lists of positive degrees and 0 < m < n")
    ratios = tuple(Q(t, u) for t, u in zip(c, a))
    groups = {}
    values = []
    for I in combinations(range(n), m):
        weight = prod(a[i] if i in I else c[i] for i in range(n))
        values.append(weight)
        kappa = max(ratios[i] for i in I)
        U = tuple(i for i in I if ratios[i] < kappa)
        T = tuple(i for i in range(n) if ratios[i] == kappa)
        key = (tuple(i + 1 for i in U), tuple(i + 1 for i in T))
        rates = tuple(Q(1, a[i]) if i in U else kappa / c[i] for i in range(n))
        if key not in groups:
            # A single maximum belongs to the bounded central fiber.
            bounded = int(len(U) == sum(x < kappa for x in ratios))
            groups[key] = [rates, -weight * bounded]
        groups[key][1] += weight
    groups = {k: (w, count) for k, (w, count) in groups.items() if count}
    if sum(item[1] for item in groups.values()) != sum(values) - max(values):
        raise ArithmeticError("The escape partition failed to account for every point")
    return sum(values), max(values), groups


def packets(a, c, A, B, leading=None):
    """Predict escaping branches for the family in the note.

    A gives m linear conditions on the fractional coordinates. B gives n-m
    conditions on the polynomial coordinates with degrees c. Genericity of
    the finite central fiber is a separate hypothesis of the theorem.
    """
    a, c = tuple(map(index, a)), tuple(map(index, c))
    n = len(a)
    A, B = sp.Matrix(A), sp.Matrix(B)
    m = A.rows
    if len(c) != n or not 0 < m < n or A.cols != n or B.shape != (n - m, n):
        raise ValueError("Incompatible sizes")
    if min(a + c) <= 0:
        raise ValueError("All exponents must be positive")
    slopes = tuple(Q(y, x) for x, y in zip(a, c))
    if any(x >= y for x, y in pairwise(slopes)):
        raise ValueError("Order columns by strictly increasing c_i / a_i")
    if leading is None:
        leading = (1,) * n
    if len(leading) != n or not all(leading):
        raise ValueError("One nonzero leading coefficient is needed per polynomial")
    leading = tuple(map(Q, leading))
    out = []
    total = 0
    for I in combinations(range(n), m):
        J = tuple(i for i in range(n) if i not in I)
        degree = prod(a[i] for i in I) * prod(c[j] for j in J)
        total += degree
        AI, BJ = A[:, list(I)], B[:, list(J)]
        if AI.det() == 0 or BJ.det() == 0:
            raise ValueError("The slicing matrices must have nonzero maximal minors")
        if I == tuple(range(m)):
            finite = degree
            continue
        k = I[-1]
        fast = [j for j in J if j < k]
        q = -AI.inv() * A[:, fast] * sp.ones(len(fast), 1)
        if any(v in (0, 1) for v in q):
            raise ValueError("A leading fractional coordinate is zero or one")
        v = -BJ.inv() * B[:, k]
        # Binomial rows for X_i^a_i and X_j^c_j / X_k^c_k.
        rows = [(a[i] % 2) << i for i in I]
        rows.extend(((c[j] % 2) << j) ^ ((c[k] % 2) << k) for j in J)
        counts = {}
        for sign in (1, -1):
            rhs = [Q(z / (1 - z)) * sign for z in q]
            rhs.extend(Q(t) * leading[k] / leading[j] for j, t in zip(J, v))
            counts[sign] = binary_count(rows, [int(t < 0) for t in rhs], n)
        out.append(
            {
                "subset": tuple(i + 1 for i in I),
                "weight": degree,
                "rates": tuple(
                    Q(1, a[i]) if i in I else slopes[k] / c[i] for i in range(n)
                ),
                "q": tuple(map(Q, q)),
                "positive_side": counts[1],
                "negative_side": counts[-1],
            }
        )
    return total, finite, out


def real_roots_of_simple_projection(poly):
    """Check separability by a modular certificate and isolate over QQ."""
    poly = poly.clear_denoms(convert=True)[1].primitive()[1]
    for p in (1000003, 1000033, 1000037, 1000039, 1000081):
        if not sp.isprime(p):
            continue
        mod = poly.set_modulus(p)
        if mod.degree() == poly.degree() and mod.gcd(mod.diff()).degree() == 0:
            return len(poly.intervals(sqf=True, fast=True))
    if not poly.is_sqf:
        raise ValueError(
            "Repeated roots require a different projection or multiplicity analysis"
        )
    return len(poly.intervals(sqf=True, fast=True))


def descartes_count(poly):
    """An independent exact count for a polynomial already certified squarefree.

    On each half-line use x = +/- t/(1-t), t in (0,1). The Bernstein
    coefficients of (1-t)^n P(x), scaled by n!, are then signed multiples
    of i!(n-i)!. Bisect by de Casteljau until the variation is 0 or 1.
    """
    p = poly.clear_denoms(convert=True)[1]
    n = int(p.degree())
    base = [int(p.nth(i)) * factorial(i) * factorial(n - i) for i in range(n + 1)]
    total = int(base[0] == 0)
    stack = [base, [v * (-1) ** i for i, v in enumerate(base)]]
    while stack:
        values = stack.pop()
        signs = [v > 0 for v in values if v]
        changes = sum(u != v for u, v in pairwise(signs))
        if changes <= 1:
            total += changes
            continue
        left, right = [], []
        for j in range(n + 1):
            left.append(values[0] << (n - j))
            right.append(values[-1] << (n - j))
            values = [u + v for u, v in pairwise(values)]
        total += int(left[-1] == 0)
        for section in (left, right[::-1]):
            common = gcd(*section)
            stack.append([v // common for v in section])
    return total


def plane_eliminant(h, tied=False):
    """The x-eliminant of a mixed likelihood and distance slice."""
    x, y = sp.symbols("x y")
    h = sp.Rational(h)
    b = 2 if tied else 3
    f = 1 + (2 + h) * x**2 + (3 + h) * y**b + h * (5 + h) * x**2 * y**b
    if tied:
        g = 8 * (2 * x**3 + x) + 2 * y**3 + y - 7
    else:
        g = 11 + 2 * x**3 - 64 * x + 3 * y**5 - 64 * y**2 + y
    P = sp.Poly(sp.resultant(f, g, y), x, domain=sp.QQ)
    # The linear functions of x^2 giving the constant and y^b coefficients
    # in f have determinant -6. At a common zero the denominators cannot
    # vanish simultaneously for these values of h. Check exceptional x too.
    if P.gcd(sp.Poly(x * (x**2 - 1) * (1 + h * x**2), x)).degree():
        raise ValueError("A projected root is on an excluded divisor")
    alt = sp.Poly(sp.resultant(f, g, x), y, domain=sp.QQ)
    if alt.gcd(sp.Poly(y * (y**b - 1) * (1 + h * y**b), y)).degree():
        raise ValueError("A solution is on an excluded y-divisor")
    return P


def certified_interval():
    """Certify the degree, simplicity and the disk count for 0 < |h| <= 1/10000.

    These are exact finite sums over integer coefficients. Clearing the
    lowest power of h allows the determinant to vanish at h = 0.
    """
    x, y, h = sp.symbols("x y h")
    F = 1 + (2 + h) * x**2 + (3 + h) * y**3 + h * (5 + h) * x**2 * y**3
    G = 11 + 2 * x**3 - 64 * x + 3 * y**5 - 64 * y**2 + y
    P = sp.Poly(sp.resultant(G, F, y), x)
    W = sp.Poly(sp.resultant(G, F, x), y)
    tests = [
        sp.discriminant(P, x),
        P.LC(),
        P.TC(),
        P.eval(1),
        P.eval(-1),
        W.TC(),
        sp.resultant(W, y**3 - 1, y),
        sp.resultant(P, 1 + h * x**2, x),
    ]
    eta = sp.Rational(1, 10000)
    fractions = []
    orders = []
    for expr in tests:
        coeffs = sp.Poly(expr, h).all_coeffs()[::-1]
        k = next(i for i, u in enumerate(coeffs) if u)
        orders.append(k)
        tail = sum(abs(c) * eta**i for i, c in enumerate(coeffs[k + 1 :], 1))
        fractions.append(tail / abs(coeffs[k]))
    if max(fractions) >= sp.Rational(1, 8) or orders[:2] != [40, 5]:
        raise ArithmeticError("Uncertified punctured disk")
    poly = sp.Poly(P.as_expr(), x, h)
    R = 30
    tail = sum(
        abs(c) * R**i * eta**j for (i, j), c in poly.terms() if (i, j) != (10, 0)
    )
    ratio = tail / (abs(poly.nth(10, 0)) * R**10)
    if ratio >= sp.Rational(3, 10):
        raise ArithmeticError("Uncertified separating circle")
    return max(fractions), ratio


def _norm_value(t, numerator, denominator, a):
    """Evaluate the cleared three-variable norm at an integer t."""
    p = (2 + 2 * t, 1 - 3 * t, t)
    u = tuple(denominator * b for b in p)
    v = tuple(denominator - numerator * b for b in p)
    if not all(v):
        raise ZeroDivisionError("Avoid interpolation nodes at poles")
    L = prod(b * b for b in v)
    basis = list(product(*(range(d) for d in a)))
    ids = {b: j for j, b in enumerate(basis)}
    rank = len(basis)
    # Multiply by L*(sum_i (a_i x_i^(2a_i-1)+x_i) - 7) modulo x_i^a_i=u_i/v_i.
    mat = [[0] * rank for _ in basis]
    for j, power in enumerate(basis):
        mat[j][j] -= 7 * L
        for i, d in enumerate(a):
            for exponent, coeff in ((2 * d - 1, d), (1, 1)):
                q, r = divmod(power[i] + exponent, d)
                new = power[:i] + (r,) + power[i + 1 :]
                mat[ids[new]][j] += coeff * (L // v[i] ** q) * u[i] ** q
    det = int(sp.polys.matrices.DomainMatrix.from_list(mat, sp.ZZ).det())
    # Retain v_i^(rank*(2a_i-1)/a_i) after clearing the denominator L^24.
    value, rem = divmod(det, prod(b ** (rank // d) for b, d in zip(v, a)))
    if rem:
        raise ArithmeticError("Nonintegral cleared norm")
    return value


def space_eliminant(h, a=(2, 3, 4)):
    """Interpolate the integral norm in t, then audit at three extra nodes."""
    if a not in ((2, 3, 4), (2, 3, 3)):
        raise ValueError("This test handles (2,3,4) and (2,3,3)")
    h = Q(h)
    t = sp.Symbol("t")
    degree = sum((2 * d - 1) * (prod(a) // d) for d in a)
    values = [_norm_value(j, h.numerator, h.denominator, a) for j in range(degree + 1)]
    # Forward differences give integral coefficients on the falling factorials.
    coeffs = []
    factorial = 1
    while values:
        c, r = divmod(values[0], factorial)
        if r:
            raise ArithmeticError("The interpolant must have integral coefficients")
        coeffs.append(c)
        factorial *= len(coeffs)
        values = [b - a for a, b in pairwise(values)]
    P = sp.Poly(coeffs[-1], t, domain=sp.ZZ)
    for i in reversed(range(len(coeffs) - 1)):
        P = P * sp.Poly(t - i, t, domain=sp.ZZ) + coeffs[i]
    for j in (-1, 125, 179):
        if P.eval(j) != _norm_value(j, h.numerator, h.denominator, a):
            raise ArithmeticError("Norm failed independent interpolation check")
    # Exclude poles, x_i=0, and x_i^a_i=1.
    for b in (2 + 2 * t, 1 - 3 * t, t):
        for f in (b, 1 - h * b, (1 + h) * b - 1):
            p = sp.Poly(f, t, domain=sp.QQ)
            if p.is_zero or (p.degree() == 1 and P.eval(-p.nth(0) / p.nth(1)) == 0):
                raise ArithmeticError("Root on an excluded divisor")
    return P
