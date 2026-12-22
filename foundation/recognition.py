"""Recognition of gradient orders, Arithmetic tensor geometry on a line, Part XVII.

All exponents are integer orders on the splitting disk. The flag hypothesis
can be checked independently from the ordinary scalar table. The direct
jet calculation takes truncated rational power series in python-flint
(fmpq_series) with a common precision ctx.cap. It rejects insufficient precision.
"""

from itertools import combinations, product
from math import inf, prod

from flint import ctx, fmpq_mat, fmpq_series


def profile(n, a):
    if n < 5 or a <= 0 or not isinstance(a, int) or (n - 2) * a % 2:
        raise ValueError("Need n >= 5 with a and (n-2)a/2 positive integers.")
    return tuple(sorted([a * i for i in range(n - 1)] + [(n - 2) * a // 2]))


def reciprocal_exponent(n, a, v1, v3):
    """v1,v3 are valuations of coefficients H_1,H_3. Use infinity for exact zero."""
    b = profile(n, a)[-1] // 2
    m = min(a, b - a)
    defect = max(0, min(a, b - a + v3) - v1)
    return 2 * b + a + min(m, defect)


def signed_gap(labels, positive):
    """Recover the entire signed type from sorted labels (either direction).

    Return 0 in the outside/polynomial case or the count before the pole.
    positive(J,i,j) is the conditional bit of signed_lattice.py. No one
    comparison uses more than floor((n-2)/2)+3 labels.
    """
    labels = tuple(labels)
    n = len(labels)
    if n < 5 or len(set(labels)) != n:
        raise ValueError("Supply at least five different ordered labels.")
    lo, hi = 1, n
    while lo < hi:
        mid = (lo + hi) // 2
        i, j = lo - 1, mid
        indices = [k for k in range(n) if k not in (i, j)][: n // 2]
        J = frozenset(labels[k] for k in indices)
        reference = sum(i < k < j for k in indices) % 2 == 0
        if positive(J, labels[i], labels[j]) != reference:
            hi = mid
        else:
            lo = mid + 1
    return 0 if lo == n else lo


def order(x):
    """The valuation of a truncated series, treating zero to precision as infinite."""
    return x.valuation() if x else inf


def _divide(x, y):
    """Pick a lift of the integral quotient, determined modulo t^(cap-v(y))."""
    if x.prec < ctx.cap or y.prec < ctx.cap or not y or order(x) < order(y):
        raise ValueError("Need an integral quotient at the working precision.")
    return fmpq_series((x / y).coeffs())


def _check_basis(coords, matrix, expected):
    """Check the strict-step minors and closure under each coordinate.

    The rows are expected to be independent after division by their
    individual content. This suffices for the bases in Part XVII.
    """
    weighted = sorted(((min(map(order, row)), row) for row in matrix), key=lambda z: z[0])
    weights = tuple(w for w, _ in weighted)
    if weights != expected or weights[-1] >= ctx.cap:
        raise ValueError("The proposed basis has incorrect row weights or low precision.")
    n = len(weights)
    leading = [[x[w] for x in row] for w, row in weighted]
    for r in range(1, n + 1):
        if r < n and weights[r] == weights[r - 1]:
            continue
        for cols in combinations(range(n), r):
            if not fmpq_mat([[v[i] for i in cols] for v in leading[:r]]).det():
                raise ValueError("A required leading minor vanishes.")

    # In each step, errors in the quotient times the pivot row have order
    # at least ctx.cap, since all entries have order >= the pivot order.
    pivots = []

    def clear(values):
        for j, row in pivots:
            if order(values[j]) < order(row[j]):
                raise ValueError("The proposed lattice is not closed under multiplication.")
            if values[j]:
                q = _divide(values[j], row[j])
                values = [x - q * y for x, y in zip(values, row)]
        return values

    for w, values in weighted:
        row = clear(values)
        j = next(i for i, x in enumerate(row) if order(x) == w)
        pivots.append((j, row))
    for x, values in product(coords, matrix):
        clear([a * b for a, b in zip(x, values)])


def _plus(*vectors):
    return tuple(map(sum, zip(*vectors)))


def _jets(coords, basis, expected):
    k = len(coords)
    unit = [tuple(int(i == j) for i in range(k)) for j in range(k)]
    cache = {}

    def values(indices):
        if indices not in cache:
            cache[indices] = [
                prod((x**j for x, j in zip(xs, indices)), start=fmpq_series([1]))
                for xs in zip(*coords)
            ]
        return cache[indices]

    _check_basis(coords, [values(m) for m in basis], expected)

    # Relations x_i b_j - sum c_l b_l generate the presentation ideal:
    # modulo them, multiplication reduces every monomial to the basis.
    # Their first jets need only be multiplied by a basis element b_h,
    # since the square of the ideal vanishes on jets through order one.
    exps = {_plus(u, v, w) for u, v, w in product(basis, basis, [(0,) * k, *unit])}
    out = []
    for m in sorted(exps, key=lambda e: (sum(e), e)):
        f = values(m)
        row = []
        for j, e in enumerate(m):
            if e:
                row.extend(z * e for z in values(tuple(a - b for a, b in zip(m, unit[j]))))
            else:
                row.extend([fmpq_series([0])] * len(f))
        out.append(row + [z - f[0] for z in f[1:]])
    return out


def _eliminate(rows, n):
    largest = 0
    k = len(rows[0]) - n + 1
    while k:
        # Minimize on all remaining derivative columns. Errors stay at
        # order cap there, since every pivot row entry in these columns
        # has order at least a. In the value columns the guaranteed
        # precision is cap minus the largest pivot order used so far.
        pivot = min(
            ((order(x), i, j) for i, row in enumerate(rows) for j, x in enumerate(row[:k]) if x),
            default=None,
        )
        if pivot is None:
            raise ValueError("No pivot. Increase series precision.")
        a, i, j = pivot
        row = rows.pop(i)
        largest = max(largest, a)
        v = row.pop(j)
        for i, r in enumerate(rows):
            x = r.pop(j)
            if x:
                c = _divide(x, v)
                rows[i] = [p - c * q for p, q in zip(r, row)]
        k -= 1
    e = min(order(x) for row in rows for x in row)
    if e >= ctx.cap - largest:
        raise ValueError("Increase series precision to resolve the first differences.")
    return e


def recognize(coords, basis, a):
    """Return (is_gradient, first_nonconstant_stationary_exponent).

    coords gives one row per state variable. basis is an iterable of
    monomial exponent tuples including the unit. The normalized basis
    property and all required leading minors are checked, as is closure.
    """
    k, n = len(coords), len(coords[0])
    basis = tuple(basis)
    if len(basis) != n or (0,) * k not in basis or any(len(m) != k or min(m) < 0 for m in basis):
        raise ValueError("Supply n monomials in the state variables, including the unit.")
    if any(len(row) != n or any(x.prec < ctx.cap or order(x) < 1 for x in row) for row in coords):
        raise ValueError("Use rows of equal length vanishing at zero with full precision.")
    rows = _jets(coords, basis, profile(n, a))
    e = _eliminate(rows, n)
    return (e == (n - 1) * a, e)
