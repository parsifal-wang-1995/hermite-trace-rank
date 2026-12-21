"""Run the exact examples in isolated interpreters with assertions enabled."""

from __future__ import annotations

import argparse
import os
import shlex
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORE = (
    "stable_readings",
    "five_points",
    "pivot_iteration",
    "principal_grid",
    "grid_depth",
    "sturm_data",
    "conductor",
    "odd_queries",
    "adaptive_queries",
    "branch_prices",
    "repetition_budget",
    "adaptive_branches",
    "copy_descent",
    "branch_filtrations",
    "plane_pairs",
    "pair_rigidity",
    "pair_budgets",
    "poincare",
    "prime_scales",
    "chains",
)
EXTENDED = {
    "arrowhead",
    "colour",
    "complete_quadrics",
    "covariance",
    "image_degrees",
    "grid_depth",
    "quadrics_localization",
    "sparse_images",
    "tropical",
}
LIBRARIES = {"placed", "verify"}


def commands(args):
    names = sorted(
        p.stem for p in HERE.glob("*.py") if p.stem not in LIBRARIES | {"grid_systems"}
    )
    assert set(CORE) <= set(names) and EXTENDED <= set(names)
    if args.core:
        names = CORE
    jobs = {
        name: [
            name + ".py",
            *(["--extended"] if args.extended and name in EXTENDED else []),
        ]
        for name in names
    }
    jobs["prime_table"] = [
        "prime_scales.py",
        "2",
        "3",
        "5",
        "8",
        "10",
        "12",
        "16",
        "20",
        "--coarse",
    ]
    if args.extended:
        jobs["prime_more"] = ["prime_scales.py", "32", "50", "64"]
    if args.singular or args.rational:
        if not shutil.which("Singular"):
            raise SystemExit("Singular was requested but was not found on PATH.")
        jobs["five_points"].append("--singular")
        jobs["grid_systems"] = [
            "grid_systems.py",
            *(["--rational"] if args.rational else []),
        ]
    return jobs


def check(key, cmd, folder):
    env = dict(os.environ, PYTHONHASHSEED="0", PYTHONUTF8="1")
    env.pop("PYTHONOPTIMIZE", None)
    completed = subprocess.run(
        [sys.executable, "-B", "-u", *cmd],
        cwd=HERE,
        capture_output=True,
        text=True,
        encoding="utf-8",
        env=env,
        check=False,
    )
    output = completed.stdout + completed.stderr
    if folder:
        (folder / (key + ".txt")).write_text(output, encoding="utf-8")
    report = f"$ python -B lab/{shlex.join(cmd)}\n" + output.rstrip() + "\n"
    return completed.returncode, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    size = parser.add_mutually_exclusive_group()
    size.add_argument(
        "--core", action="store_true", help="central hierarchy and curve tests only"
    )
    size.add_argument(
        "--extended",
        action="store_true",
        help="also run the slower larger-size examples",
    )
    parser.add_argument(
        "--singular",
        action="store_true",
        help="enable the additional modular Singular tests",
    )
    parser.add_argument(
        "--rational",
        action="store_true",
        help="also check four systems over Q in Singular",
    )
    parser.add_argument(
        "--jobs", type=int, default=2, help="parallel Python processes (default 2)"
    )
    parser.add_argument("--logs", type=Path, help="write one output file per test")
    parser.add_argument(
        "--report", type=Path, help="write commands and output in deterministic order"
    )
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error("enable assertions and use a positive number of jobs")
    if args.logs:
        args.logs.mkdir(parents=True, exist_ok=True)
    suite = commands(args)
    results = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        running = {
            executor.submit(check, key, cmd, args.logs): key
            for key, cmd in suite.items()
        }
        for future in as_completed(running):
            key = running[future]
            rc, out = results[key] = future.result()
            print(("FAIL" if rc else "PASS"), key, flush=True)
            if rc:
                print(out, file=sys.stderr, flush=True)
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(
            "\n".join(results[k][1] for k in suite), encoding="utf-8"
        )
    failures = sum(1 for rc, _ in results.values() if rc)
    print(f"Passed {len(suite) - failures} of {len(suite)} commands.")
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
