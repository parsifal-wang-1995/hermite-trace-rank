"""Small exact calculations with partitions of a full lattice.

canonical() uses only projected colengths. It can require sufficiency at
one rational discount or at all discounts. leverage() uses the leading
coefficient spaces of the actual lattice, and may make extra splits.
Both routines refer to equality with the block-price upper bound.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import count

from block_actions import BlockAction, gaps, subsets
from sympy import Matrix, Poly, Symbol, zeros


@cache
def negative_discount(polynomial):
    """A rational point of negativity in (0,1), or None. Low coefficients first."""
    if not any(polynomial):
        return None
    t = Symbol("q")
    f = Poly.from_list(list(reversed(polynomial)), t, domain="QQ")
    original = f
    if next(a for a in polynomial if a) > 0:
        # With positive initial sign negativity requires a sign change.
        for end in (0, 1):
            while not f.eval(end):
                f = f.exquo(Poly(t - end, t, domain="QQ"))
        if not any(m % 2 and h.count_roots(0, 1) for h, m in f.sqf_list()[1]):
            return None
    for level in count(1):
        for x in range(1, 2**level, 2):
            q = Q(x, 2**level)
            if original.eval(q) < 0:
                return q


def principal_values(group, flags, q):
    """Each plateau is a largest subset of minimum contracted density."""
    R = {
        S: sum((1 - q) * q**j * r[S] for j, r in enumerate(flags)) + q ** len(flags) * len(S)
        for S in subsets(group)
    }
    fixed = frozenset()
    x = {}
    while fixed != group:
        densities = {S: (R[fixed | S] - R[fixed]) / len(S) for S in subsets(group - fixed) if S}
        d = min(densities.values())
        plateau = frozenset().union(*(S for S, c in densities.items() if c == d))
        assert densities[plateau] == d
        x.update(dict.fromkeys(plateau, d))
        fixed = fixed | plateau
    assert all(sum(x[i] for i in S) <= R[S] for S in R)
    return x


def partition(indices, values):
    parts = {}
    for i in sorted(indices):
        parts.setdefault(values[i], set()).add(i)
    return tuple(frozenset(S) for S in parts.values())


def canonical(model, q=None):
    """Successive forced refinements, ending with the unique coarsest one."""
    if q is not None:
        q = Q(q)
        if not 0 < q < 1:
            raise ValueError("Use an interior discount")
    steps = [model.groups]
    while True:
        for test in model.inequalities():
            use = negative_discount(test.polynomial) if q is None else q
            if use is not None and sum(a * use**j for j, a in enumerate(test.polynomial)) < 0:
                break
        else:
            return steps
        i = test.block
        G = model.groups[i]
        x = principal_values(G, model.flag(i, test.offsets), use)
        split = partition(G, x)
        assert len(split) > 1
        groups = model.groups[:i] + split + model.groups[i + 1 :]
        model = BlockAction(groups, model.delta)
        steps.append(groups)


def leading_matrix(source, precision):
    """Residual rows at requested orders. Supply a polynomial generating matrix.

    Columns of negative precision have zero residue and impose no equations.
    The result has independent rows. This direct implementation can inspect
    the lattice, and does not assemble the large anonymous systems in the proof.
    """
    n = source.cols
    if len(precision) != n:
        raise ValueError("One precision per sheet is required")
    H = max(precision)
    if H < 0:
        return zeros(0, n)
    t = Symbol("t")
    polys = source.applyfunc(lambda x: x.expand())
    coeffs = [polys.applyfunc(lambda x, j=j: x.coeff(t, j)) for j in range(H + 1)]

    def col(i, j):
        return Matrix.vstack(
            *(coeffs[j - h][:, i] if j >= h else zeros(source.rows, 1) for h in range(H + 1))
        )

    lower = [col(i, j) for i, b in enumerate(precision) for j in range(b)]
    lead = Matrix.hstack(*(col(i, b) for i, b in enumerate(precision)))
    mat = Matrix.hstack(*lower, lead).rref()[0]
    start = len(lower)
    selected = [
        i
        for i in range(mat.rows)
        if mat[i, :start].is_zero_matrix and not mat[i, start:].is_zero_matrix
    ]
    return mat[selected, start:]


def leverage(groups, source, depth, dual=None):
    """Refine at all levels using rational projections. Optional scaled dual check."""
    groups = tuple(frozenset(g) for g in groups)
    steps = [groups]
    n = source.cols

    @cache
    def leading(p):
        M = leading_matrix(source, p)
        if dual is not None:
            K = leading_matrix(dual, tuple(depth - h - 1 for h in p))
            assert M.rows + K.rows == n and (M * K.T).is_zero_matrix
        return M

    while True:
        result = []
        for i, G in enumerate(groups):
            if len(G) == 1:
                result.append(G)
                continue
            scores = {a: [] for a in G}
            sizes = list(map(len, groups))
            seen = set()
            for ell in gaps(sizes, depth, i):
                if all(len(p) == 1 for p in partition(G, {a: tuple(x) for a, x in scores.items()})):
                    break
                for j in range(depth):
                    p = [0] * n
                    for h, H in enumerate(groups):
                        for z in H:
                            p[z] = min(depth, max(0, j + ell[h]))
                    p = tuple(p)
                    if p in seen:
                        continue
                    seen.add(p)
                    block = leading(p)[:, sorted(G)]
                    if not block.rank():
                        continue
                    rows = Matrix.vstack(*block.rowspace())
                    P = rows.T * (rows * rows.T).inv() * rows
                    for k, a in enumerate(sorted(G)):
                        scores[a].append(P[k, k])
            result.extend(partition(G, {a: tuple(x) for a, x in scores.items()}))
        groups = tuple(result)
        if groups == steps[-1]:
            return steps
        steps.append(groups)
