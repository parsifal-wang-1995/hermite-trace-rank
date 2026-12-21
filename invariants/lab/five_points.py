"""One marked five-point configuration for six degree calculations.

The default run verifies the three-site inverse, the matroid transform,
the cleared and saturated likelihood equations and the real counts of
the six stored eliminants. With --singular it rebuilds all six eliminants
over the rational numbers from the original equations and compares them.
"""

from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path

from placed import bits, decode_minor_table, minor_table, profile
from sympy import QQ, Matrix, Poly, Rational, gcd, groebner, prod, symbols

DATA = Path(__file__).with_name("data") / "five-points.json"
CONFIGS = {
    "parabola": [(j, j * j) for j in range(5)],
    "triple": [(0, 0), (1, 0), (2, 0), (0, 1), (1, 3)],
}
EXPECTED = {
    "parabola": [(6, 6, 6), (17, 1, 25), (34, 6, 48)],
    "triple": [(5, 5, 5), (13, 1, 19), (25, 5, 35)],
}
LOW = [[1, 2, 3, 4, 5], [1] * 5, [2, 3, 5, 7, 11]]
HIGH = [[1] * 5, [13, 17, 19, 23, 29], [13, 17, 19, 23, 29]]


def cone(points):
    t = symbols("t")
    A = Matrix(
        [(1, t * x, t * y, t**2 * x**2, t**2 * x * y, t**2 * y**2) for x, y in points]
    ).T
    minors = minor_table(A.tolist(), t)
    q = F(1, 2)
    observations = profile(minors, 31, q)
    recovered = decode_minor_table(observations, q)
    assert recovered == minors
    # On this cone the orders are 0, the missing rank-one increments
    # at degree 1, then a 2 for every point beyond affine independence.
    ranks = [0] + [2 * k.bit_count() - 1 - recovered[k] for k in range(1, 32)]
    U = Matrix([(1, x, y) for x, y in points])
    for k, r in enumerate(ranks):
        assert r == U[list(bits(k)), :].rank()
    d = [
        sum(
            (-1) ** (3 + k.bit_count()) * (j + 1) ** r * j ** (3 - r)
            for k, r in enumerate(ranks)
        )
        for j in range(3)
    ]
    P = sorted(k for k, r in enumerate(ranks) if k.bit_count() == 3 and r < 3)
    tau = len(P)
    assert d == [6 - tau, 17 - 4 * tau, 34 - 9 * tau]
    assert observations[31].square().rational() == F(25, 2)
    assert observations[7].square().rational() == 6 - tau * F(3, 4)
    return observations, d


def likelihood(points, d):
    X, Y, u = symbols("X Y u")
    a, b = [sum((i + 1) * p[j] for i, p in enumerate(points)) for j in range(2)]
    L = [1 + (15 * x - a) * (X + Y) + (15 * y - b) * (3 * X + 4 * Y) for x, y in points]
    assert sum((i + 1) * l for i, l in enumerate(L)).expand() == 15
    assert all(
        (L[i].diff(X) * L[j].diff(Y) - L[j].diff(X) * L[i].diff(Y)) != 0
        for j in range(5)
        for i in range(j)
    )
    f = prod(L).expand()
    g, h = f.diff(X), f.diff(Y)
    for p in (g, h):
        assert all(Poly(p, X, Y).nth(i, j) for i, j in [(0, 0), (4, 0), (0, 4)])
    assert all(gcd(g.subs(z, 0), h.subs(z, 0)).is_Number for z in (X, Y))
    G = groebner([g, h, 1 - u * f], u, Y, X, order="lex", domain=QQ)
    assert [p.LM(order=G.order).exponents for p in G.polys] == [
        (1, 0, 0),
        (0, 1, 0),
        (0, 0, d),
    ]
    poly = Poly(G.polys[-1].as_expr(), X)
    assert poly.is_sqf and len(poly.intervals()) == d


def bezout_inertia(a):
    """Exact inertia of (p(x)p'(y)-p(y)p'(x))/(x-y), in ascending order."""
    n = len(a) - 1
    b = [i * a[i] for i in range(1, n + 1)] + [0]
    T = [[0] * n for _ in range(n)]
    for i in range(n + 1):
        for j in range(i):
            s = a[i] * b[j] - a[j] * b[i]
            for k in range(i - j):
                T[i - 1 - k][j + k] += s
    assert T == list(map(list, zip(*T)))
    pos = 0
    previous = 1
    for i in range(n):
        pivot = T[i][i]
        assert pivot, "this example needs a nonzero principal pivot"
        pos += previous * pivot > 0
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                numerator = pivot * T[j][k] - T[j][i] * T[i][k]
                T[j][k], r = divmod(numerator, previous)
                assert not r
        previous = pivot
    return pos, n - pos


def verify_eliminant(a):
    p = Poly.from_list(list(reversed(a)), gens=symbols("z"))
    assert p.primitive()[0] == 1 and p.LC() > 0 and p.is_sqf
    pos, neg = bezout_inertia(a)
    real = pos - neg
    assert len(p.intervals()) == real
    return pos + neg, real, pos + 2 * neg


def singular_code(points, j):
    x = symbols("x1:6")
    U = Matrix([(1, a, b) for a, b in points])
    y = U * Matrix(symbols("u v w"))
    rel = [x[i] * y[i] - 1 for i in range(5)]
    scores = U.T * Matrix(
        [b * z ** (j + 1) - a * z**j for z, a, b in zip(x, LOW[j], HIGH[j])]
    )
    expr = ",".join(str(p).replace("**", "^") for p in [*rel, *scores])
    return f"""ring R=0,(x1,x2,x3,x4,x5,u,v,w),dp;
ideal I={expr};
ideal G=std(I);
vdim(G);
ideal B=kbase(G);
int n=size(B);
int i,j;
poly f;
for(i=1;i<=n;i++){{
 f=reduce(x1*B[i],G);
 while(f!=0){{
  for(j=1;j<=n;j++){{
     if(leadmonom(f)==B[j]){{break;}}
  }}
  print(string(i)+","+string(j)+","+string(leadcoef(f)));
  f=f-lead(f);
 }}
}}
quit;
"""


def eliminate(points, j):
    exe = shutil.which("Singular")
    if not exe:
        raise SystemExit("Install Singular for --singular.")
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "five.sing"
        path.write_text(singular_code(points, j))
        r = subprocess.run(
            [exe, "-q", str(path)], capture_output=True, text=True, check=True
        )
    assert not r.stderr, r.stderr
    n, *lines = r.stdout.strip().splitlines()
    n = int(n)
    assert n > 0
    M = Matrix.zeros(n)
    for line in lines:
        i, k, v = line.split(",")
        i, k = int(i) - 1, int(k) - 1
        assert 0 <= i < n and 0 <= k < n and M[i, k] == 0
        M[i, k] = Rational(v)
    z = symbols("z")
    poly = Poly(M.charpoly(z).as_expr(), z, domain=QQ)
    char = poly.clear_denoms(convert=True)[1].primitive()[1]
    return list(map(int, reversed(char.all_coeffs())))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--singular", action="store_true", help="recompute all six eliminants over Q"
    )
    args = parser.parse_args()
    data = json.loads(DATA.read_text())
    seen = []
    for name, points in CONFIGS.items():
        obs, d = cone(points)
        seen.append(obs)
        likelihood(points, d[0])
        for j, a in enumerate(data[name]):
            if args.singular:
                assert eliminate(points, j) == a
            counts = verify_eliminant(a)
            assert counts == EXPECTED[name][j] and d[j] == counts[0]
            print(name, (j, j + 1), "complex, real, real multiplication rank", counts)
    assert [i for i in sorted(seen[0]) if seen[0][i] != seen[1][i]] == [7]
    print("Of 32 labelled restriction values, only the first triple changes.")
    if args.singular:
        print(
            "Six exact multiplication matrices over Q reproduced the stored polynomials."
        )


if __name__ == "__main__":
    main()
