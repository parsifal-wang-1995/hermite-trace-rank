"""Recover a colored contact tree from a single flag with hidden triples.

A flag consists of spaces of leading vectors of a split monogenic order.
Only rational matrices are used by this implementation. The flag may be
changed by an unknown rational orthogonal map on each block fixing the
constant vector. Neither the roots nor the individual gauges are inputs.
"""

from itertools import product

from sympy import Matrix, Rational, diag, eye, ones, sqrt, zeros


def node(depth, children):
    """Unordered rooted tree. An integer leaf is a block label."""
    return int(depth), tuple(sorted(children, key=repr))


def project(columns):
    """Orthogonal projector in the ambient rational space."""
    return columns * (columns.T * columns).inv() * columns.T


def basis(P):
    return Matrix.hstack(*P.columnspace())


def split(P, operators):
    """Simultaneous eigenspaces on the image of P, using rational arithmetic."""
    pieces = [P]
    for M in operators:
        new = []
        for A in pieces:
            if A.trace() == 1:
                new.append(A)
                continue
            B = basis(A)
            T = (B.T * B).inv() * B.T * M * B
            if B.T * M * B != B.T * M.T * B:
                raise ValueError("Expected a self-adjoint compression")
            if T == T[0, 0] * eye(T.rows):
                new.append(A)
                continue
            for val, mult, vs in T.eigenvects():
                if not val.is_Rational or len(vs) != mult:
                    raise ValueError("Expected rational joint spectra")
                new.append(project(B * Matrix.hstack(*vs)))
        pieces = new
        if len(pieces) == P.trace():
            break
    return pieces


def compressed(levels, ambient):
    """Omit unchanged spaces and check that these are nested projectors."""
    previous = zeros(ambient.rows)
    result = []
    for j, P in levels:
        if P == previous:
            continue
        if P != P.T or P * P != P or P * previous != previous:
            raise ValueError("Expected nested orthogonal projections")
        result.append((j, P))
        previous = P
    if previous != ambient:
        raise ValueError("Flag does not exhaust its ambient space")
    return result


def recover(sizes, flag):
    """Input pairs (integer level, matrix of row generators). Return the tree.

    The rows at a level span its whole leading space, including earlier levels.
    Concentrate labels of each given block in consecutive coordinates.
    """
    sizes = tuple(sizes)
    if not sizes or any(s not in (1, 2, 3) for s in sizes):
        raise ValueError("Each block must have size at most three")
    n = sum(sizes)
    colors = [
        diag(*[int(sum(sizes[:i]) <= j < sum(sizes[: i + 1])) for j in range(n)])
        for i in range(len(sizes))
    ]
    levels = []
    for j, rows in flag:
        rows = Matrix(rows)
        if rows.cols != n or not all(x.is_Rational for x in rows):
            raise ValueError("Need rational leading vectors of the given size")
        if j < 0 or int(j) != j or (levels and levels[-1][0] >= j):
            raise ValueError("Expected increasing nonnegative levels")
        if not rows.is_zero_matrix:
            levels.append((j, project(basis(rows.T))))
    return subtree(colors, ones(n, 1), levels, 0)


def subtree(colors, unit, levels, origin):
    """Keep subspaces in the original ambient coordinates through recursion."""
    z = zeros(unit.rows)
    ambient = sum(colors, z)
    n = int(ambient.trace())
    if n == 1:
        return next(g for g, C in enumerate(colors) if C.trace())
    H = compressed(levels, ambient)
    values = []
    end = {}
    for j, F in H:
        while len(values) < F.trace():
            values.append(j)
        end[j] = F
    b = values[1]
    residual = [j - k * b for k, j in enumerate(values)]
    if min(residual) != 0 or residual != sorted(residual):
        raise ValueError("Invalid root splitting levels")
    # At the end of every tie the flag is a direct sum of child flags.
    stages = {}
    for t, j in zip(residual, values, strict=True):
        stages[t] = end[j]
    D = stages[0]
    if D.trace() < 2 or D * unit != unit:
        raise ValueError("Invalid first split")
    unit_weight = unit.dot(unit) / n
    spaces = split(D, colors)
    remainder = list(colors)
    classes = []
    for W in spaces:
        u = W * unit
        counts = {}
        for g, C in enumerate(colors):
            if (a := C * u).is_zero_matrix:
                continue
            m = a.dot(a) / unit_weight
            if m not in (1, 2, 3):
                raise ValueError("Impossible block multiplicities")
            counts[g] = int(m)
        for g, m in counts.items():
            # Subtract the projection onto block g of all child-constant lines.
            remainder[g] -= Rational(sum(counts.values()), m) * colors[g] * W * colors[g]
        classes.append((W, u, counts))

    parts = []

    def coordinates(u, counts, extra):
        A = z.copy()
        for g in counts:
            A += project(colors[g] * u)
            if extra and counts[g] > extra:
                A += remainder[g]
        return A

    for W, u, counts in classes:
        h = int(W.trace())
        if h == 1:
            parts.append((coordinates(u, counts, 1), u, 1))
        elif set(counts.values()) == {h}:
            # One occurrence of each present color per child. Compressions
            # are diagonal in the hidden child basis. Equal joint spectra
            # mean exactly the same sequence of projected flags.
            ops = (
                colors[g] * F * colors[l] for F, g, l in product(stages.values(), counts, counts)
            )
            for V in split(W, ops):
                v = V * unit
                parts.append((coordinates(v, counts, 0), v, int(V.trace())))
        elif h == 2 and set(counts.values()) == {3}:
            # One small and one large child, each with the same colors.
            v = basis(W - project(u))[:, 0]
            c = sqrt(2 * unit_weight * len(counts) / (3 * v.dot(v)))
            if not c.is_Rational:
                raise ValueError("Expected a rational change of coordinates")
            for sign in (1, -1):
                a = u / 3 + sign * c * v
                first = coordinates(a, counts, 0)
                second = coordinates(u - a, counts, 2)
                if all(P * F == F * P for P, F in product((first, second), stages.values())):
                    parts.extend([(first, a, 1), (second, u - a, 1)])
                    break
            else:
                raise ValueError("No orthogonal splitting of the two sizes")
        else:
            raise ValueError("Unsupported child profile")

    if sum(int(P.trace()) * k for P, _, k in parts) != n:
        raise ValueError("Inconsistent child dimensions")
    # One representative of a repeated flag suffices. In that case
    # the unit is scaled by the square root of the multiplicity.
    children = []
    for P, v, k in parts:
        if any(P * F != F * P for F in stages.values()):
            raise ValueError("Child spaces fail to split a leading space")
        subtree_flag = [(j, P * F) for j, F in stages.items()]
        child = subtree([P * C for C in colors], v, subtree_flag, origin + b)
        children.extend([child] * k)
    return node(origin + b, children)
