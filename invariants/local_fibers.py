"""Local algebra of a generically reduced finite family over Q[t]_(t).

All calculations use exact rational functions. No Puiseux series, root
solving or numerical eigenvalue tests are used. The outputs classify the
completed, normalized real algebra with oriented parameter t. They do
not specify how close an ordinary real value of t must be to zero.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

import sympy as sp


def _matrix_of(columns, d):
    cols = tuple(columns)
    return sp.Matrix.hstack(*cols) if cols else sp.zeros(d, 0)


def _span(M):
    return _matrix_of(M.columnspace(), M.rows)


def _kernel(M):
    return _matrix_of(M.nullspace(), M.cols)


def _complement(V):
    d = V.rows
    H = V.row_join(sp.eye(d))
    return H[:, list(H.rref()[1][V.cols :])]


def _reduce(x, t):
    a, b = sp.cancel(x).as_numer_denom()
    n, d = a.subs(t, 0), b.subs(t, 0)
    if d == 0:
        raise ValueError("The multiplication table must be integral at t=0")
    if not n.is_Rational or not d.is_Rational:
        raise ValueError("Expected rational coefficients in one parameter")
    return n / d


def _mod_t(M, t):
    return M.applyfunc(lambda x: _reduce(x, t))


def _order(x, t):
    a, b = sp.cancel(x).as_numer_denom()
    if a == 0:
        raise ValueError("The generic trace pairing is singular")
    return min(i for (i,) in sp.Poly(a, t, domain=sp.QQ).monoms()) - min(
        i for (i,) in sp.Poly(b, t, domain=sp.QQ).monoms()
    )


def _inertia(M):
    """Exact symmetric elimination, allowing a singular matrix."""
    pos = neg = 0
    while M.rows:
        j = next((j for j in range(M.rows) if M[j, j]), None)
        if j is not None:
            if M[j, j] > 0:
                pos += 1
            else:
                neg += 1
            pivot = [j]
        else:
            pair = next(
                ((i, j) for i in range(M.rows) for j in range(i) if M[i, j]), None
            )
            if not pair:
                break
            pivot = list(pair)
            pos += 1
            neg += 1
        indices = [i for i in range(M.rows) if i not in pivot]
        B = M.extract(indices, pivot)
        M = M.extract(indices, indices) - B * M.extract(pivot, pivot).inv() * B.T
    return pos, neg


def signature(M):
    if M != M.T:
        raise ValueError("Expected a symmetric matrix")
    p, n = _inertia(M)
    return p - n


def monic_table(f, x, t):
    """Left multiplication by the basis 1,x,...,x^(d-1) modulo f."""
    if x == t:
        raise ValueError("Use different symbols for the variable and parameter")
    f = sp.Poly(f, x, domain=sp.QQ.frac_field(t))
    if f.is_zero or f.degree() < 1:
        raise ValueError("Supply a polynomial of positive degree")
    f = f.monic()
    d = f.degree()
    X = sp.zeros(d)
    for j in range(d - 1):
        X[j + 1, j] = 1
    for i in range(d):
        _reduce(f.nth(i), t)
        X[i, d - 1] = -f.nth(i)
    table = [sp.eye(d)]
    for _ in range(1, d):
        table.append((X * table[-1]).applyfunc(sp.cancel))
    return table


def trace_form(table):
    traces = sp.Matrix([M.trace() for M in table])
    return sp.Matrix.vstack(*(traces.T * M for M in table)).applyfunc(sp.cancel)


def _linear(table, x):
    return sum(
        (c * M for c, M in zip(x, table, strict=True) if c), sp.zeros(len(table))
    )


def change_basis(table, C):
    """Columns of C are the new basis vectors in the old coordinates."""
    D = C.inv()
    return [
        (D * _linear(table, C[:, j]) * C).applyfunc(sp.cancel) for j in range(C.cols)
    ]


def _ideal_product(table, V, W):
    if V.cols * W.cols == 0:
        return sp.zeros(len(table), 0)
    return _span(sp.Matrix.hstack(*(_linear(table, v) * W for v in V.columnspace())))


def _ideal_power(table, V, e):
    result = sp.eye(len(table))
    while e:
        if e % 2:
            result = _ideal_product(table, result, V)
        e //= 2
        if e:
            V = _ideal_product(table, V, V)
    return result


def _annihilator(table, V):
    if V.cols == 0:
        return sp.eye(len(table))
    return _kernel(sp.Matrix.vstack(*(_linear(table, v) for v in V.columnspace())))


def _enlargement(table, t):
    """Basis of (J:J), J the preimage of the radical of the residue algebra."""
    d = len(table)
    N = _kernel(_mod_t(trace_form(table), t))
    J = N.row_join(t * _complement(N))
    Jinv = J.inv()
    # x/t is a multiplier of J iff the action of x on J/tJ is zero.
    columns = [_mod_t(Jinv * M * J, t).reshape(d * d, 1) for M in table]
    U = _kernel(sp.Matrix.hstack(*columns))
    return (U / t).row_join(_complement(U)), U.cols


@dataclass(frozen=True)
class Branches:
    order: int
    cycles: int
    real_centers: int
    imbalance: int

    @property
    def conjugate_pairs(self):
        return (self.cycles - self.real_centers) // 2

    @property
    def real_counts(self):
        """Numbers on (negative side, positive side)."""
        return self.real_centers - self.imbalance, self.real_centers + self.imbalance

    @property
    def positive_oriented_centers(self):
        return None if self.order % 2 else self.real_counts[1] // 2


@dataclass
class LocalResult:
    degree: int
    discriminant_order: int
    index_steps: tuple[int, ...]
    normalized_basis: sp.Matrix
    radical_dimensions: tuple[int, ...]
    blocks: tuple[Branches, ...]
    q0: sp.Matrix
    q1: sp.Matrix

    @property
    def slopes(self):
        return tuple(
            sorted(
                Fraction(j, b.order)
                for b in self.blocks
                for _ in range(b.cycles)
                for j in range(b.order)
            )
        )

    @property
    def real_counts(self):
        return signature(self.q0) - signature(self.q1), signature(self.q0) + signature(
            self.q1
        )

    @property
    def permutation(self):
        return tuple(b.order for b in self.blocks for _ in range(b.cycles))


def analyze_table(table, t):
    """Input M_i has j-th column e_i*e_j, in a common integral basis.

    No choice of a primitive element is required. The algorithm rejects
    generically inseparable examples and assumes finite free input.
    """
    table = [sp.Matrix(M) for M in table]
    d = len(table)
    if not d or any(M.shape != (d, d) for M in table):
        raise ValueError("Expected d square d-by-d multiplication matrices")
    for i, M in enumerate(table):
        _mod_t(M, t)
        for j, H in enumerate(table):
            if any(sp.cancel(u) for u in M[:, j] - H[:, i]) or any(
                sp.cancel(u) for u in M * H - H * M
            ):
                raise ValueError("Table must be commutative and associative")
    initial = _order(trace_form(table).det(), t)
    basis, steps = sp.eye(d), []
    while True:
        C, increment = _enlargement(table, t)
        if increment == 0:
            break
        steps.append(increment)
        if 2 * sum(steps) > initial:
            raise ArithmeticError("Index exceeds discriminant bound")
        basis = (basis * C).applyfunc(sp.cancel)
        table = change_basis(table, C)
    B = trace_form(table)
    B0 = _mod_t(B, t)
    B1 = _mod_t(B.diff(t), t)
    residue = [_mod_t(M, t) for M in table]
    N = _kernel(B0)
    U = _complement(N)
    q0 = U.T * B0 * U
    q1 = N.T * B1 * N
    if q0.det() == 0 or q1.det() == 0 or _order(B.det(), t) != N.cols:
        raise ArithmeticError("Normalized pairing failed the first-order check")

    # A block of size j contributes max(j-e,0) to dim N^e.
    powers = [sp.eye(d), N]
    while powers[-1].cols:
        powers.append(_ideal_product(residue, powers[-1], N))
        if len(powers) > d + 1:
            raise ArithmeticError("Residue radical failed to be nilpotent")
    dims = tuple(P.cols for P in powers) + (0,)
    previous_q0 = previous_q1 = 0
    block_data = []
    for e in range(1, len(powers)):
        number = dims[e - 1] - 2 * dims[e] + dims[e + 1]
        if not number:
            continue
        # Ann(N^e)^d is precisely the sum of blocks of length <= e.
        short = _ideal_power(residue, _annihilator(residue, powers[e]), d)
        short_radical = _ideal_product(residue, N, short)
        a = signature(short.T * B0 * short)
        b = signature(short_radical.T * B1 * short_radical)
        centers, diff = a - previous_q0, b - previous_q1
        if (
            centers < 0
            or centers > number
            or (number - centers) % 2
            or abs(diff) > centers
            or (diff if e % 2 else (centers - diff) % 2)
        ):
            raise ArithmeticError("Inconsistent signed data")
        block_data.append(Branches(e, number, centers, diff))
        previous_q0, previous_q1 = a, b
    result = LocalResult(
        d, initial, tuple(steps), basis, dims[:-1], tuple(block_data), q0, q1
    )
    if (
        sum(result.permutation) != d
        or initial != 2 * sum(steps) + d - len(result.permutation)
        or tuple(sum(b.real_counts[j] for b in result.blocks) for j in (0, 1))
        != result.real_counts
    ):
        raise ArithmeticError("Branch identities failed")
    return result


def analyze_polynomial(f, x, t):
    return analyze_table(monic_table(f, x, t), t)
