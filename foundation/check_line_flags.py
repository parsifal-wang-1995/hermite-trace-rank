"""Test passage of a weighted subspace through an internal diagonal.

Use every lattice H between t^2 O^3 and O^3 for O=F_2[[t]]. Compute graded
images directly by binary elimination on a large enough truncation.
"""

from itertools import product

from check_weighted_hall import basis, extrema, subspaces


def lattices(n, depth):
    mask = (1 << (n * depth)) - 1
    for h in subspaces(n * depth):
        if basis((*h, *((v << n) & mask for v in h))) == h:
            yield h


def filtration(h, depths, depth, bound):
    """Graded subspaces through degree bound after multiplying by t^depths."""
    n = len(depths)
    mask = (1 << n) - 1
    trunc = (1 << (n * (bound + 1))) - 1
    rows = {}
    for x in (*h, *(1 << (depth * n + i) for i in range(n))):
        y = sum(1 << (j + n * depths[j % n]) for j in range(x.bit_length()) if x & (1 << j))
        while y & trunc:
            v = y & trunc
            while v:
                p = (v & -v).bit_length() - 1
                if p not in rows:
                    rows[p] = v
                    break
                v ^= rows[p]
            y <<= n
    return tuple(
        basis((v >> (a * n)) & mask for p, v in rows.items() if p // n == a)
        for a in range(bound + 1)
    )


def projection(space, mask):
    return len(basis(v & mask for v in space))


def flags_test():
    depth = 2
    n = 3
    count = 0
    strict = 0
    slack = 0
    all_lattices = tuple(lattices(n, depth))
    for h in all_lattices:
        before = filtration(h, (0,) * n, depth, depth)
        assert sum(map(len, before[:-1])) == len(h)
        for d in product(range(3), repeat=n):
            after = filtration(h, d, depth, depth + 2)
            assert sum(n - len(x) for x in after) == n * depth - len(h) + sum(d)
            p = tuple(1 << (2 - i) for i in d)
            for a, x in enumerate(before):
                high = extrema(x, p)[1]
                # Omitting the diagonal transport can fail on a mixed line.
                if high > extrema(x, p)[0]:
                    strict += 1
                for r in range(3):
                    mask = sum(1 << i for i, z in enumerate(d) if z <= r)
                    y = after[a + r]
                    left = projection(x, mask)
                    right = len(y) - projection(y, ((1 << n) - 1) ^ mask)
                    assert left <= right
                    if left < right:
                        slack += 1
                    lost = sum(w for w, z in zip(p, d) if z > r)
                    assert high <= extrema(y, p)[0] + lost
                    count += 1
    print(
        f"{len(all_lattices)} lattices, {count} prefix checks ({slack} strict), {strict} strict differences of basis weights before transport"
    )
    return len(all_lattices), count, strict, slack


if __name__ == "__main__":
    assert flags_test() == (129, 31347, 2496, 5565)
