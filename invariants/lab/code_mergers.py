"""Five field-linear comparison tables are necessary and sufficient.

Only the Python standard library is used. The target ranks are counted
on the 64 actual inputs in abelian.py. The lower bound works for all
symmetric submodular tables obeying the balanced field inequality.
"""

from __future__ import annotations

from collections import Counter
from functools import cache
from itertools import combinations

from abelian import coefficients, entropy, generators, letters

PARTIES = letters + "*"
ALL = (1 << len(PARTIES)) - 1
OBSERVERS = ALL >> 1
PAIRS = list(combinations(range(9), 2))
COLS = [generators[s][0] for s in letters[:-1]]


def mask(word):
    return sum(1 << letters.index(c) for c in word)


def binary_vector(triple):
    return sum(x << i for i, x in enumerate(triple))


def observer_side(s):
    return ALL ^ s if s > OBSERVERS else s


def names(s):
    return "".join(j for i, j in enumerate(letters) if s >> i & 1)


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def ternary_rank(rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            x = v[i]
            if x % 3 == 0:
                continue
            if i not in pivots:
                pivots[i] = [x * t % 3 for t in v]
                break
            v = [(a - x * b) % 3 for a, b in zip(v, pivots[i], strict=True)]
    return len(pivots)


def comparisons():
    # Directions are three-bit integers with the first axis in the low bit.
    # The second three coordinates record the nilpotent part.
    perturbations = {
        "ADG": (0, 0, 1, 2, 0),
        "BEG": (0, 0, 1, 1, 0),
        "ACE": (0, 2, 0, 0, 1),
        "BCD": (1, 0, 0, 0, 1),
        "ABF": (0, 0, 4, 0, 1),
        "DEF": (0, 0, 0, 0, 1),
    }
    for cut, p in perturbations.items():
        shift = (0, 0, 0, *p)
        groups = [
            (binary_vector(u) | (v << 3), binary_vector(u) << 3)
            for u, v in zip(COLS, shift[:7], strict=True)
        ]
        groups.append((3 | (shift[7] << 3), 3 << 3, 4 << 3))
        yield (
            cut,
            [
                binary_rank(a for i, g in enumerate(groups) if s >> i & 1 for a in g)
                for s in range(256)
            ],
        )
    for cut, extra in [("GH", (0, 0, 1)), ("CH", (1, 0, -1))]:
        parts = []
        for s in range(256):
            selected = [v for i, v in enumerate(COLS) if s >> i & 1]
            binary = [binary_vector(v) for v in selected] + ([3] if s & 128 else [])
            ternary = selected + ([(1, -1, 0), extra] if s & 128 else [])
            parts.append(binary_rank(binary) + ternary_rank(ternary))
        yield cut, parts


def separate(S, i, j):
    return ((S >> i) ^ (S >> j)) & 1


def upper(target):
    chosen = {"ADG", "BEG", "ACE", "DEF", "GH"}
    used = set()
    for cut, h in comparisons():
        q = mask(cut)
        assert [i for i in range(256) if h[i] != target[i]] == [q]
        assert h[q] - target[q] == (-1 if cut == "DEF" else 1)
        if cut in chosen:
            for i, j in PAIRS:
                if separate(q, i, j):
                    # Equality on every cut that survives the merger.
                    assert all(
                        target[x] == h[x] for x in range(256) if not separate(x, i, j)
                    )
                    used.add((i, j))
    assert used == set(PAIRS)
    print("Eight one-coordinate comparisons. Five suffice for all 36 pair mergers.")


def balanced_form(target):
    raw = {mask(k): v for k, v in coefficients().items()}
    out = Counter(raw)
    for i in range(8):
        w = sum(c for s, c in raw.items() if s >> i & 1)
        out[255] -= w
        out[255 ^ (1 << i)] += w
    result = {s: c for s, c in out.items() if c}
    assert len(result) == 45 and sum(abs(c) for c in result.values()) == 221
    assert sum(c * target[s] for s, c in result.items()) == 1
    for i in range(8):
        assert sum(c for s, c in result.items() if s >> i & 1) == 0
    return result


def active_rules(target):
    """Sign +s means that the difference at s can be strictly positive.

    In a tight submodularity inequality d(Xij)+d(X)-d(Xi)-d(Xj) <= 0,
    a strictly positive term requires some other term to be negative.
    """
    rules = set()
    for i, j in PAIRS:
        a, b = 1 << i, 1 << j
        for X in range(512):
            if X & (a | b):
                continue
            u, v, w, t = map(observer_side, (X | a | b, X, X | a, X | b))
            slack = target[w] + target[t] - target[u] - target[v]
            assert slack >= 0
            if slack == 0:
                rule = tuple(sorted(c for c in (u, v, -w, -t) if c))
                assert len(set(map(abs, rule))) == len(rule)
                rules.add(rule)
    assert len(rules) == 1528
    return rules


def lower(target):
    forms = balanced_form(target)
    constraints = active_rules(target)
    # Encode all 36 potential pair identifications in a single mask.
    cuts = {
        s: sum(1 << k for k, (i, j) in enumerate(PAIRS) if separate(s, i, j))
        for s in range(1, 256)
    }
    pairs = (1 << len(PAIRS)) - 1

    @cache
    def rounds(other):
        # A difference here must separate every pair missed by all the
        # other representatives. Extra comparisons can only remove options.
        possible = {t for t in cuts if (cuts[t] | other) == pairs}
        signs = possible | {-x for x in possible}
        results = []
        for _ in range(2):
            # A rule with exactly one possible negative term excludes
            # positivity of that term. With none, all are excluded.
            remove = set()
            for rule in constraints:
                neg = [x for x in rule if -x in signs]
                if not neg:
                    remove.update(rule)
                elif len(neg) == 1:
                    remove.add(neg[0])
            results.append(signs & remove)
            signs -= remove
        return results

    counts = Counter()
    for rep in combinations(sorted(forms), 4):
        a, b, c, d = map(cuts.get, rep)
        if a | b | c | d != pairs:
            continue
        # Every comparison must lower at least one term of the field test.
        first = 3
        for s in rep:
            x, y, z = [cuts[t] for t in rep if s != t]
            needed = -s if forms[s] > 0 else s
            for k, removed in enumerate(rounds(x | y | z), 1):
                if needed in removed:
                    first = min(first, k)
        assert first <= 2, list(map(names, rep))
        counts[first] += 1
    assert counts == {1: 46, 2: 7}
    print(
        "Four cannot suffice. Of 53 candidate cut lists, 46 fail in round one and 7 in round two."
    )


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    values = entropy()
    target = [values[names(i)] for i in range(256)]
    upper(target)
    lower(target)


if __name__ == "__main__":
    main()
