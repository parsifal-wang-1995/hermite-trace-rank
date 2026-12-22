"""Recover a root contact tree with unlabelled singletons and pairs.

The only observation is the minimum colength at a tuple of block counts.
Each requested tuple has at most four nonzero entries. The input is assumed
to be the evaluation order of a monic polynomial with distinct split roots.
The output is a contact matrix up to interchanging the roots of any pair.
"""

from functools import cache
from itertools import combinations, product


def recover(sizes, quota):
    """Use O(r^2) quota requests on r blocks. Diagonal entries are set to zero."""
    sizes = tuple(sizes)
    if not sizes or any(m not in (1, 2) for m in sizes):
        raise ValueError("Expected a nonempty partition into singletons and pairs")
    r = len(sizes)
    groups = range(r)
    pairs = [g for g in groups if sizes[g] == 2]

    @cache
    def ask(k):
        return quota(k)

    def cost(single=(), full=()):
        if not single and not full:
            return 0
        if set(single) & set(full) or len(single) + len(full) > 4:
            raise ValueError("Invalid quota support")
        k = [0] * r
        for g in single:
            k[g] = 1
        for h in full:
            k[h] = sizes[h]
        return ask(tuple(k))

    def after(single, full):
        return cost(single, full) - cost((), full)

    internal = [cost(full=(g,)) if sizes[g] == 2 else 0 for g in groups]
    total = {}
    for g, h in combinations(groups, 2):
        total[g, h] = total[h, g] = cost(full=(g, h)) - internal[g] - internal[h]

    # Orient a pair by one other block whose total contact distinguishes
    # its endpoints. For all other blocks the sign follows by addition.
    sums = {}
    pin = {}
    for g in groups:
        others = [h for h in groups if h != g]
        if sizes[g] == 1:
            for h in others:
                sums[g, h] = (total[g, h],)
            continue
        small = {h: after((g,), (h,)) for h in others}
        pin[g] = next((h for h in others if 2 * small[h] != total[g, h]), None)
        for h in others:
            row = (small[h], total[g, h] - small[h])
            if row[0] != row[1] and h != pin[g]:
                u = pin[g]
                if after((g,), (u, h)) != small[u] + small[h]:
                    row = tuple(reversed(row))
            sums[g, h] = row

    def match(g, h, b):
        """An equal matching between two already oriented pairs."""
        u, v = pin[g], pin[h]
        if u is None or v is None:
            return None
        for witnesses in ((u,), (v,), tuple(sorted({u, v}))):

            def preferences(i, witnesses=witnesses):
                return tuple(sum(sums[i, k][j] for k in witnesses) for j in range(2))

            a, c = preferences(g), preferences(h)
            if a[0] == a[1] or c[0] == c[1]:
                continue
            hit = after((g, h), witnesses) > min(a) + min(c) + b
            return int(a[0] > a[1]) ^ int(c[0] > c[1]) ^ int(not hit)
        raise ValueError("Cannot find a common set of witnesses")

    blocks = {}
    adj = {g: {g} for g in pairs}
    orientation = {}
    weights = {}
    for g, h in combinations(groups, 2):
        if sizes[g] == 1 or sizes[h] == 1:
            blocks[g, h] = [
                [sums[g, h][i] if sizes[h] == 1 else sums[h, g][j] for j in range(sizes[h])]
                for i in range(sizes[g])
            ]
            continue
        b = cost((g, h))
        rows = [s - 2 * b for s in sums[g, h]]
        cols = [s - 2 * b for s in sums[h, g]]
        if min(rows) == 0:
            blocks[g, h] = [[b + (y if x else 0) for y in cols] for x in rows]
        elif min(cols) == 0:
            blocks[g, h] = [[b + (x if y else 0) for y in cols] for x in rows]
        else:
            adj[g].add(h)
            adj[h].add(g)
            weights[g, h] = b, rows
            if rows[0] != rows[1]:
                flip = cols.index(rows[0])
            else:
                flip = match(g, h, b)
            if flip is not None:
                orientation[g, h] = orientation[h, g] = flip

    # Matched pairs straddle the same two children of one contact cluster.
    # The equivalence classes therefore form cliques, with consistent signs.
    starts = set(pairs)
    while starts:
        G = adj[min(starts)]
        if not all(adj[g] == G for g in G):
            raise ValueError("The pairs do not form matching classes")
        starts -= G
        root = next((g for g in sorted(G) if pin[g] is not None), min(G))
        flip = {g: orientation.get((g, root), 0) for g in G}
        for g, h in combinations(sorted(G), 2):
            parity = flip[g] ^ flip[h]
            if (g, h) in orientation and parity != orientation[g, h]:
                raise ValueError("Inconsistent orientations")
            b, rows = weights[g, h]
            blocks[g, h] = [
                [b + (x if j == i ^ parity else 0) for j in range(2)] for i, x in enumerate(rows)
            ]

    out = [[0] * sum(sizes) for _ in range(sum(sizes))]
    offset = [sum(sizes[:g]) for g in groups]
    for g in pairs:
        i = offset[g]
        out[i][i + 1] = out[i + 1][i] = internal[g]
    for (g, h), values in blocks.items():
        for i, j in product(range(sizes[g]), range(sizes[h])):
            u, v = offset[g] + i, offset[h] + j
            out[u][v] = out[v][u] = values[i][j]
    return tuple(map(tuple, out))


def four_block_example(together):
    """Two child clusters. In each pair the first leaf is in child zero."""

    def entry(i, j):
        if i == j:
            return 0
        if (i ^ j) & 1:
            return 1
        gh = {i // 2, j // 2}
        if gh == {0, 2} and i % 2 == 0:
            return 3
        if gh == {1, 3} and i % 2 == int(not together):
            return 3
        return 2

    return tuple(tuple(entry(i, j) for j in range(8)) for i in range(8))
