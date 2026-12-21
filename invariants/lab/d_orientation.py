"""Recover the position order of real D_n critical points from observations.

The heights can be replaced by their ranks, with equal ranks for identical
germs. The function delta(S) gives the projected colength. positive(S,i,j)
reports positive feasibility for the two conductor entries inside S. All
labels here are zero-based. Distinguish the size of S from the number of
nonzero coordinates in the additional row, which is always two.
"""

from itertools import combinations, permutations

from d_inverse import betweenness, height_pattern, indices, signs


def block(n, delta):
    """Find the largest parallel class of incident normalized differences."""
    edges = list(combinations(range(n), 2))
    cost = {frozenset(e): delta(frozenset(e)) for e in edges}
    graph = {tuple(e): set() for e in edges}
    for triple in combinations(range(n), 3):
        val = delta(frozenset(triple))
        for a, b in combinations(combinations(triple, 2), 2):
            # Singletons have colength zero.
            if val > cost[frozenset(a)] + cost[frozenset(b)]:
                graph[a].add(b)
                graph[b].add(a)
    unseen = set(edges)
    groups = []
    while unseen:
        queue = [unseen.pop()]
        group = set(queue)
        while queue:
            new = graph[queue.pop()] & unseen
            unseen -= new
            group.update(new)
            queue.extend(new)
        groups.append(group)
    primary = max(groups, key=len)
    rest = set(edges) - primary
    B = tuple(sorted({i for edge in rest for i in edge}))
    if len(B) > 3 or rest != set(combinations(B, 2)):
        raise ValueError("The leading differences do not have the required pattern.")
    return B


def recover(heights, delta, positive, sigma=None):
    """Return p, the position order of the labels and their original indices.

    If the central D_n sign is known, pass it as sigma in (-1, 1). In
    even rank this removes the last bit on four labels altogether.
    """
    n = len(heights)
    if n < 5:
        raise ValueError("Use at least five critical points.")
    B = block(n, delta)
    labels = [i for i in range(n) if i not in B[1:]]
    order = betweenness(labels, lambda i, j, k: positive(frozenset((i, j, k)), i, j))
    extra = None
    same_side = None
    if len(B) == 3:
        pos = order.index(B[0])
        outside = order[pos - 1] if pos else order[pos + 1]
        if heights[outside] < min(heights[i] for i in B):
            extra = max(B, key=heights.__getitem__)
            left_extra = True
        elif heights[outside] > max(heights[i] for i in B):
            extra = min(B, key=heights.__getitem__)
            left_extra = False
        else:
            raise ValueError(
                "The internal height differences must be smaller than the adjacent gaps."
            )
        if sigma is None or n % 2:
            same_side = positive(frozenset((*B, outside)), outside, extra)
    solutions = []
    for sequence in (tuple(order), tuple(reversed(order))):
        for inside in permutations(B):
            word = sequence
            if B:
                slot = sequence.index(B[0])
                word = sequence[:slot] + inside + sequence[slot + 1 :]
            pattern = height_pattern([heights[i] for i in word])
            for p in range(1, n):
                if B and any(x not in B for x in word[p - 1 : p + 1]):
                    continue
                vertical = pattern[p - 1] == 0
                if vertical and not B:
                    continue
                needed = list(signs(n, p))
                if vertical:
                    needed[p - 1] = 0
                if tuple(needed) != pattern:
                    continue
                if sigma is not None and (-1) ** (n - p) != sigma:
                    continue
                if extra is not None:
                    if word.index(extra) != (p - 2 if left_extra else p + 1):
                        continue
                    if (
                        same_side is not None
                        and ((word.index(outside) < p) == left_extra) != same_side
                    ):
                        continue
                if vertical and word[p - 1] > word[p]:
                    continue
                inertia = indices(n, p)
                solutions.append((p, word, tuple(inertia[word.index(i)] for i in range(n))))
    if len(solutions) != 1:
        raise ValueError("Expected one admissible position order, including the cut.")
    return solutions[0]
