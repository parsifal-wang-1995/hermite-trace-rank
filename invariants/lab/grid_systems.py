"""Independent Singular checks of the torus systems of reciprocal.tex.

The default runs 128 exact modular calculations at the first sample
and the exceptional case at the second. The optional --rational run
adds the four displayed masks at the second sample directly over Q.
It can take substantially longer. Use --emit to inspect a Singular job.
"""

from __future__ import annotations

import argparse
import subprocess
from math import isqrt
from pathlib import Path
from shutil import which
from tempfile import TemporaryDirectory

from grid import points, table


def script(prime: int, rows: list[tuple[int, int]], special=False) -> str:
    commands = [
        f"ring R={prime},(x0,x1,x2,x3,x4,x5),dp;",
        Path(__file__).with_name("grid.sing").read_text(),
    ]
    for high, mask in rows:
        levels = ",".join(str(2 if mask >> i & 1 else high) for i in range(6))
        sample = "2,3,5,7,11,13" if special or prime == 0 else "5,23,17,43,19,37"
        commands.append(f"check_grid(intvec({levels}),1,{mask},intvec({sample}));")
    commands.append("quit;")
    return "\n".join(commands) + "\n"


def run(prime: int, rows: list[tuple[int, int]], emit: bool, special=False):
    if prime:
        assert prime > 1 and all(prime % d for d in range(2, isqrt(prime) + 1))
    text = script(prime, rows, special)
    if emit:
        print(text)
        return
    exe = which("Singular")
    if not exe:
        raise SystemExit("Install Singular, or use --emit to inspect the calculation.")
    with TemporaryDirectory() as folder:
        path = Path(folder) / "compare.sing"
        path.write_text(text)
        result = subprocess.run(
            [exe, "-q", str(path)], capture_output=True, text=True, check=True
        )
    if result.stderr:
        raise ValueError(result.stderr)
    logs = result.stdout.strip().splitlines()
    if len(logs) != len(rows):
        raise ValueError(result.stdout[:1000])
    _, lines = points(2, False, False)
    expected = {high: table(6, lines, 2, high) for high in (3, 4)}
    for (high, mask), line in zip(rows, logs, strict=True):
        total, excluded, squared, degree, simple, i = map(int, line.split(","))
        assert mask == i and total >= excluded >= 0 and squared == excluded, line
        target = expected[high][mask]
        if special:
            assert (high, mask, target) == (4, 56, 117)
            target = 113
        assert total - excluded == degree == target and simple == 1, (high, line)
        if mask in (13, 14, 56):
            print(
                f"characteristic={prime}, powers=2,{high}, mask={mask}, {total} - {excluded} = {degree}, simple"
            )
    print(
        f"{len(rows)} saturated lengths and Jacobian checks at characteristic {prime} OK"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rational", action="store_true")
    parser.add_argument("--emit", action="store_true")
    parser.add_argument(
        "--short", action="store_true", help="Use only the four displayed masks"
    )
    options = parser.parse_args()
    short = [(h, m) for h in (3, 4) for m in (13, 14)]
    rows = short if options.short else [(h, m) for h in (3, 4) for m in range(64)]
    if not (options.emit and options.rational):
        run(1_000_003, rows, options.emit)
        if not options.emit:
            run(1_000_003, [(4, 56)], False, special=True)
    if options.rational:
        run(0, short, options.emit)


if __name__ == "__main__":
    main()
