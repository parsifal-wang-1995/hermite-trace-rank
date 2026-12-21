"""A rational perturbation with twenty certified simple positive roots.

Run with Python 3.10 or later. Only the standard library is used.
All computations after the three-decimal seeds are integer operations.
See the certificate in "When a sparse multiple root splits".
"""

from itertools import combinations, product
from math import comb, factorial, prod

K = 1000
Q = 10**26
POWERS = range(1, 4)
D = tuple(Q * K**j for j in POWERS)
L = 720 * prod(d ** (6**j) for j, d in enumerate(D, 1))
R = 10**15  # box radius 1/R
SEEDS = [
    (385, -13724, -24549),
    (-36, -13307, 24284),
    (899, -15303, -22600),
    (-863, -15859, 21130),
    (885, 711, -2398),
    (-967, 680, 2620),
    (1374, 602, -3694),
    (-1137, 642, 3078),
    (3788, -5884, 3596),
    (-3764, -5950, -3789),
    (4876, -27890, 1555),
    (-4798, -28267, -4526),
    (4979, -3945, -5850),
    (-4951, -4153, 5533),
    (7771, -23689, 31083),
    (-7471, -23642, -31745),
    (10047, -14351, -563),
    (-10017, -14940, -299),
    (14188, -25814, 11923),
    (-13788, -25854, -12689),
]


def scaled_jet(center, *directions, majorant=False):
    """L times the partial derivative at center/Q, in scaled coordinates.

    Write X_j=1+y_j/K**j. The derivative directions are indexed by 1,2,3.
    The three functions are h_d/t^d minus the linear combination of
    h_i/t^i, with t=1/K and coefficients from section (6).
    """
    m = []
    for k in range(7):
        value = Q ** len(directions)
        for j, denominator in enumerate(D, 1):
            exponent = k**j
            r = directions.count(j)
            if r > exponent:
                value = 0
                break
            value *= (
                prod(range(exponent - r + 1, exponent + 1))
                * (denominator + center[j - 1]) ** (exponent - r)
                * denominator ** (6**j - exponent)
            )
        m.append(value)
    h = [
        (720 // factorial(d))
        * K**d
        * sum((-1) ** (d - i) * comb(d, i) * m[i] for i in range(d + 1))
        for d in range(7)
    ]
    if majorant:
        assert min(h) >= 0
    sign = 1 if majorant else -1
    return (
        h[4] + 6 * h[2] + sign * 5 * h[0],
        h[5] + 27 * h[1] + 13 * h[3],
        h[6] + sign * 3 * h[2] + 2 * h[0],
    )


def cross(a, b):
    return tuple(a[i] * b[j] - a[j] * b[i] for i, j in ((1, 2), (2, 0), (0, 1)))


def dot(a, b):
    return sum(i * j for i, j in zip(a, b, strict=True))


def newton_data(center):
    """Return |det(L J)|, its oriented adjugate times L F, and an inverse bound."""
    f = scaled_jet(center)
    a, b, c = (scaled_jet(center, j) for j in POWERS)
    adj = cross(b, c), cross(c, a), cross(a, b)
    det = dot(a, adj[0])
    assert det
    step = tuple(dot(row, f) * (1 if det > 0 else -1) for row in adj)
    norm = max(sum(map(abs, row)) for row in adj) * L
    return abs(det), step, norm


def certify():
    """Pointwise residuals and an analytic majorant for the entire box."""
    box_limits = 16, 30, 33
    majorant = tuple(Q * r for r in box_limits)
    hessian = max(
        max(scaled_jet(majorant, i, j, majorant=True))
        for i, j in product(POWERS, repeat=2)
    )
    assert 0 < hessian < 10**7 * L
    centers = []
    for seed in SEEDS:
        center = tuple(a * (Q // 1000) for a in seed)
        for _ in range(5):
            det, step, _ = newton_data(center)
            center = tuple(a - Q * b // det for a, b in zip(center, step, strict=True))
        det, step, inverse = newton_data(center)
        assert 10**20 * max(map(abs, step)) < det
        assert inverse < 10**4 * det
        assert 2 * 9 * hessian * inverse < R * L * det
        assert all(
            abs(a) * R + Q < bound * R * Q
            for a, bound in zip(center, box_limits, strict=True)
        )
        assert all(limit < K**j for j, limit in enumerate(box_limits, 1))
        centers.append(center)
    assert len(centers) == 20
    assert all(R * abs(a[0] - b[0]) > 2 * Q for a, b in combinations(centers, 2))
    return centers


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    points = certify()
    print("Twenty disjoint positive-root certificates at t=1/1000")
    print("Centers in y coordinates with common denominator", Q)
    print("Every infinity-norm radius is 1 /", R)
    for point in points:
        print(*point)
