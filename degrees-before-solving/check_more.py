"""Optional consistency checks on small examples. Run with python check_more.py."""

import random
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

import sympy as sp

from degree_tensors import (
    dilation,
    full_row_rank_by_pivots,
    graph_matrix,
    lattice,
    minkowski,
    mixed_lattice,
    smith_factors,
    smith_orders_mod,
)
from escape import degree_profile, descartes_count, escape_groups
from real_cells import _root_upper, certify


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so consistency assertions are checked")
    rng = random.Random(81)
    x = sp.Symbol("x")
    tot = 0
    for k in range(300):
        s = {
            (j,): rng.choice([1, 2, 4, 6, -7, -3, -1]) * 2 ** rng.randrange(14)
            for j in rng.sample(range(-4, 7), rng.randrange(2, 7))
        }
        cert = certify([s])
        lowest = min(a[0] for a in s)
        p = sp.Poly(
            sum(c * x ** (i[0] - lowest) for i, c in s.items()), x, domain=sp.QQ
        )
        rr = p.count_roots(-sp.oo, sp.oo)
        pr = p.count_roots(0, sp.oo)
        assert p.degree() == cert.mixed_volume
        if p.is_sqf:
            assert descartes_count(p) == rr
        if cert.complete:
            assert cert.counts() == (rr, pr)
            tot += 1
        else:
            re, pos = cert.lower_counts()
            assert re <= rr and pos <= pr
    print(
        "Verified 300 univariate tests including Laurent powers and partial certificates, complete",
        tot,
    )
    for k in range(70):
        A = tuple(
            rng.sample(list(product(range(-2, 3), repeat=2)), rng.randrange(2, 6))
        )
        B = tuple(
            rng.sample(list(product(range(-2, 3), repeat=2)), rng.randrange(2, 6))
        )
        polys = [{a: rng.choice([-2, 1, 10, 100]) for a in C} for C in [A, B]]
        Z = certify(polys, scales=(2,))
        assert Z.mixed_volume == mixed_lattice(A, B)
        R = dilation(minkowski(A, B), 2)
        spaces = [[{a: 1} for a in T] for T in (A, B)]
        M = graph_matrix(R, *spaces)
        assert full_row_rank_by_pivots(M) == len(lattice(minkowski(R, A, B)))
    print(
        "Verified 70 random sparse support pairs via independent mixed-volume calculations"
    )
    for n in range(1, 6):
        for i in range(6):
            mat = sp.Matrix(
                [
                    [
                        rng.randrange(-3, 4) * rng.randrange(2**a, 2 ** (a + 1))
                        for a in range(n + 2)
                    ]
                    for k in range(n)
                ]
            )
            s = smith_factors(mat)
            for p in [2, 3, 5, 31]:
                assert tuple(min(5, sp.multiplicity(p, b)) for b in s) + (5,) * (
                    n - len(s)
                ) == smith_orders_mod(mat, p, 5)
    print("Verified 120 local Smith order calculations against integral Smith forms")
    for k in range(300):
        base = Q(rng.randrange(0, 100), rng.randrange(1, 100))
        d = rng.randrange(1, 40)
        a = _root_upper(base, d)
        assert a**d >= base and max(0, a - Q(1, 2**64)) ** d <= base
    print("Verified 300 rational upper bounds with various radical denominators")
    tests = 0
    for n in range(2, 8):
        for _ in range(8):
            a = [rng.randint(1, 5) for _ in range(n)]
            c = [rng.randint(1, 5) for _ in range(n)]
            power = rng.randint(1, 4)
            p = rng.choice([2, 3, 5])
            data = degree_profile(a, c, k=power, prime=p)
            for m in range(1, n):
                weights = [
                    prod(a[j] if j in S else c[j] for j in range(n))
                    for S in combinations(range(n), m)
                ]
                assert data[m] == (
                    sum(v**power for v in weights),
                    max(weights),
                    sum(v % p != 0 for v in weights),
                )
                total, center, groups = escape_groups(a, c, m)
                assert total == sum(weights) and center == max(weights)
                assert total - center == sum(w for _, w in groups.values())
                tests += 1
    print("Verified", tests, "degree profiles with subset enumeration, including ties")


if __name__ == "__main__":
    main()
