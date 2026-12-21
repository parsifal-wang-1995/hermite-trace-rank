"""Check each generated proof without the project library on Lean's path.

Run with 'lake env python3 -B verify_standalone.py' after building dependencies.
Reports go to stdout only after Lean exits successfully on each package.
"""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from standalone import HERE, PACKAGES, collect


def main():
    sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    packages = (HERE / ".lake/packages").resolve()
    entries = [Path(s).resolve() for s in os.environ.get("LEAN_PATH", "").split(os.pathsep) if s]
    allowed = [p for p in entries if p.is_relative_to(packages) or p.is_relative_to(sysroot)]
    if not any(p.is_relative_to(packages / "mathlib") for p in allowed):
        raise SystemExit("Run with lake env from the pinned Lean project.")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, allowed)))
    with TemporaryDirectory(prefix="proof-bundles-") as work:
        for name, (_, results) in sorted(PACKAGES.items()):
            path = Path(work) / f"{name}.lean"
            path.write_text(collect(name))
            proc = subprocess.run(["lean", "-DautoImplicit=false", path.name], cwd=work,
                                  text=True, stdout=subprocess.PIPE, env=env)
            if proc.returncode:
                raise SystemExit(f"{path.name} failed\n{proc.stdout}")
            report = re.sub(r",\n\s*", ", ", proc.stdout)
            for result in results:
                key = f"'DegreeInvariants.{result}'"
                if key not in report:
                    raise SystemExit(f"{path.name} did not report {key}")
            if "sorryAx" in report:
                raise SystemExit(f"{path.name} used sorryAx")
            print(f"== {path.name} ==\n{report.rstrip()}", flush=True)


if __name__ == "__main__":
    main()
