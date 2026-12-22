"""Optimal adaptive sign queries on the certified real exceptional height boxes.

In Python a query (S,i,j) uses zero-based labels in increasing height order.
For the common weighted disk the two row exponents equal the weight of the
last pivot minus one. The JSON export uses one-based sheet and chart labels.
Run exceptional_heights.py --decisions Exceptional-decisions.json to build it.
"""

import json
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path

WEIGHTS = {6: (0, 3, 4, 6, 7, 10), 7: (0, 2, 3, 4, 5, 6, 8), 8: (0, 3, 5, 6, 8, 9, 11, 14)}
EXPECTED = {
    (6, 4): {5: 23, 6: 18},
    (7, 4): {9: 256, 10: 512},
    (8, 4): {11: 324, 12: 3164, 13: 568},
    (8, 5): {11: 69, 12: 3929, 13: 58},
    (8, 6): {11: 40, 12: 4016},
}


def masks(cells):
    """Each bit is one certified class. Use complementarity beyond the middle."""
    n = len(cells[0].morse)
    E = tuple(range(n))
    full = (1 << len(cells)) - 1
    minus = {}
    for j, attr in enumerate(("directions", "triangles", "fourths"), 2):
        if j > n // 2:
            break
        for k, S in enumerate(combinations(E, j)):
            minus[S] = sum(1 << r for r, c in enumerate(cells) if getattr(c, attr)[k] < 0)
    odd = [sum(1 << r for r, c in enumerate(cells) if c.morse[i] % 2) for i in E]
    tests = {}
    for size in range(2, n + 1):
        for S in combinations(E, size):
            for i, j in combinations(S, 2):
                if size == 2:
                    answer = full
                elif size - 1 <= n // 2:
                    a, b = (tuple(l for l in S if l != k) for k in (i, j))
                    answer = minus[a] ^ minus[b]
                    if (S.index(i) - S.index(j)) % 2:
                        answer ^= full
                else:
                    other = tuple(l for l in E if l not in S or l in (i, j))
                    answer = full ^ odd[i] ^ odd[j] ^ tests[other, i, j]
                tests[S, i, j] = answer
    return {q: answer for q, answer in tests.items() if len(q[0]) >= 3}


def optimum(m):
    """Minimum external path length for m equiprobable classes, in bits."""
    if m < 2:
        return 0
    d = (m - 1).bit_length()
    return m * (1 + d) - (1 << d)


def first_split(total, tests, k):
    """Best possible larger child using at most k labels."""
    m = total.bit_count()
    return min(
        max(v, m - v)
        for (S, i, j), x in tests.items()
        if len(S) <= k
        for v in [(total & x).bit_count()]
    )


def tree(tests, N, schedule):
    """Choose the most balanced available test, in lexicographic order on ties."""

    @cache
    def allowed(sizes):
        return sorted((q, x) for q, x in tests.items() if len(q[0]) in sizes)

    def visit(active, d):
        n = active.bit_count()
        if n == 1:
            return active.bit_length()
        sizes = schedule[min(len(schedule) - 1, d)]
        best = None
        for q, x in allowed(sizes):
            yes = active & x
            gap = abs(n - 2 * yes.bit_count())
            if best is None or gap < best[0]:
                best = (gap, q, yes)
                if gap <= n % 2:
                    break
        if best is None or best[0] == n:
            raise ValueError("Inseparable charts for the specified schedule.")
        _, q, yes = best
        return q, visit(yes, d + 1), visit(active ^ yes, d + 1)

    result = visit((1 << N) - 1, 0)
    allowed.cache_clear()
    return result


def recover(root, positive):
    """Return the chart label. The callable positive(S,i,j) is the feasibility oracle."""
    node = root
    while not isinstance(node, int):
        query, yes, no = node
        node = yes if positive(*query) else no
    return node


def verify(root, cells, expected):
    """Run every chart through the tree using its individual determinant signs."""
    histogram = Counter()
    for cell in cells:
        path = []

        def ask(S, i, j, cell=cell, path=path):
            path.append(len(S))
            return cell.probe(S, i, j)

        assert recover(root, ask) == cell.label
        histogram[len(path)] += 1
    assert histogram == expected, histogram
    return sum(d * v for d, v in histogram.items())


def impossible_schedule(tests, N):
    """Rule out 12 tests with widths at most 6,5,4,4,... by exhaustive capacity pruning."""
    choices = {k: [x for (S, _, _), x in tests.items() if len(S) <= k] for k in (4, 5, 6)}

    @cache
    def possible(active, d):
        m = active.bit_count()
        if m <= 1:
            return True
        if m > 1 << d:
            return False
        candidates = []
        for x in choices[max(4, d - 6)]:
            v = active & x
            q = v.bit_count()
            if 0 < q < m and max(q, m - q) <= 1 << (d - 1):
                candidates.append((abs(m - 2 * q), v))
        return any(
            possible(v, d - 1) and possible(active ^ v, d - 1) for _, v in sorted(candidates)
        )

    result = not possible((1 << N) - 1, 12)
    possible.cache_clear()
    return result


def check_decisions(cells):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    n = len(cells[0].morse)
    N = len(cells)
    assert all(c.label == i for i, c in enumerate(cells, 1))
    tests = masks(cells)
    total = 2**N - 1
    budgets = {4: ((4,),)}
    if n == 8:
        budgets[5] = ((4, 5),)
        budgets[6] = ((6,), (6,), (3, 4))
    output = {}
    for k, schedule in budgets.items():
        root = tree(tests, N, schedule)
        old = first_split(total, tests, k)
        lengths = verify(root, cells, EXPECTED[n, k])
        assert lengths == N + optimum(old) + optimum(N - old)
        assert max(EXPECTED[n, k]) == 1 + (old - 1).bit_length()
        if n == 8:
            assert old == {4: 2332, 5: 2077, 6: 2030}[k]
        print(
            f"E{n} through {k} labels, best larger child {old}, total path length {lengths}, depths {EXPECTED[n, k]}",
            flush=True,
        )
        output[str(k)] = root
    if n == 8:
        assert len(tests) == 1764
        allowed = [x for x in tests.values() if 2008 <= x.bit_count() <= 2048]
        trouble = [max(first_split(x, tests, 4), first_split(total ^ x, tests, 4)) for x in allowed]
        assert len(allowed) == 8 and min(trouble) == 1030, trouble
        assert impossible_schedule(tests, N)
        # An alternative optimal tree if only one six-label query is allowed.
        alt = tree(tests, N, ((6,), (4, 5)))
        assert verify(alt, cells, EXPECTED[8, 6]) == optimum(N)
        output["6-once"] = alt
        assert output["6"][0] == ((2, 3, 4, 5, 6, 7), 2, 4)
        assert output["6"][1][0] == ((0, 1, 3, 4, 5, 6), 4, 6)
        assert output["6"][2][0] == ((0, 2, 3, 4, 5, 7), 3, 4)
        print("E8 verified both 12-bit schedules and the obstruction for 6,5,4,4,...", flush=True)
    return output


def export_decisions(path, plans, tables, target, powers):
    """Use [subset, first, second, yes, no] at nodes, a chart number at leaves."""

    def encode(node):
        if isinstance(node, int):
            return node
        (S, i, j), yes, no = node
        return [[u + 1 for u in S], i + 1, j + 1, encode(yes), encode(no)]

    output = {}
    for n, choices in plans.items():
        output[f"E{n}"] = {
            "heights": target[:n],
            "radius_power_of_two": powers[n],
            "weights": WEIGHTS[n],
            "indices": [c.morse for c in tables[n]],
            "trees": {k: encode(root) for k, root in choices.items()},
        }
    Path(path).write_text(json.dumps(output, separators=(",", ":")) + "\n", encoding="utf-8")


def visit_chart(tree, chart, sofar=""):
    """Return one answers string for this chart in an exported tree."""
    if isinstance(tree, int):
        return sofar if tree == chart else None
    _, _, _, yes, no = tree
    left = visit_chart(yes, chart, sofar + "1")
    if left is not None:
        return left
    return visit_chart(no, chart, sofar + "0")


def follow(record, width, answers):
    """Walk the exported tree. Return a partial query or a chart with its index list."""
    tree = record["trees"][str(width)]
    path = []
    for j in range(len(answers) + 1):
        if isinstance(tree, int):
            if j != len(answers):
                raise ValueError("Extra bits after the chart was identified.")
            return path, tree, record["indices"][tree - 1]
        S, i, k, yes, no = tree
        if j == len(answers):
            path.append((S, i, k, record["weights"][len(S) - 1] - 1, None))
            break
        bit = answers[j]
        if bit not in "10":
            raise ValueError("Use only 0 and 1 for recorded answers.")
        path.append((S, i, k, record["weights"][len(S) - 1] - 1, bit))
        tree = yes if bit == "1" else no
    return path, None, None


def main():
    from argparse import ArgumentParser

    cli = ArgumentParser(
        description="Walk an exported decision tree using one-based height labels."
    )
    cli.add_argument("path", type=Path, help="JSON from exceptional_heights.py --decisions")
    cli.add_argument(
        "--type", choices=("E6", "E7", "E8"), default="E8", help="E6 denotes the positive real form"
    )
    cli.add_argument(
        "--width", choices=("4", "5", "6", "6-once"), help="default 4 for E6 and E7, 6 for E8"
    )
    group = cli.add_mutually_exclusive_group()
    group.add_argument(
        "--answers", default="", help="recorded bits, with 1 for successful positive membership"
    )
    group.add_argument("--chart", type=int, help="replay one complete chart instead")
    args = cli.parse_args()
    data = json.loads(args.path.read_text(encoding="utf-8"))
    if args.type not in data:
        cli.error("Type missing from export.")
    item = data[args.type]
    width = args.width or ("6" if args.type == "E8" else "4")
    if width not in item["trees"]:
        cli.error("Requested tree missing. Use --width 4 in rank six or seven.")
    print(args.type, "scaled target", item["heights"], "radius 2^", item["radius_power_of_two"])
    answers = args.answers
    if args.chart is not None:
        answers = visit_chart(item["trees"][width], args.chart)
        if answers is None:
            cli.error("No matching chart.")
    try:
        path, leaf, indices = follow(item, width, answers)
    except ValueError as e:
        cli.error(str(e))
    for S, i, j, power, answer in path:
        print("labels", S, "pair", i, j, "exponent", power, "answer", answer or "?")
    if leaf is not None:
        print("Chart", leaf, "indices", indices, "answers", answers)


if __name__ == "__main__":
    main()
