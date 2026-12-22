"""Run the computational checks accompanying the two current manuscripts.

Without topics, run the complete list. Use --list to see individual commands.
These are executable examples and finite certificates. The separate Lean
verification and the proofs in the text have different scopes.
"""
from argparse import ArgumentParser
from pathlib import Path
from shlex import join
from subprocess import PIPE, STDOUT, run
import sys
from time import monotonic


ROOT = Path(__file__).resolve().parent
# A group is a reading route. Unqualified names live in the shared lab.
TOPICS = {
    "action": (
        "foundation/check_weighted_hall", "foundation/check_line_flags", "foundation/check_pencil_value",
        "foundation/check_ideal_norms", "foundation/check_branch_lattice",
        "foundation/check_orders", "foundation/check_metric", "foundation/check_signed",
        "foundation/check_sparse_probes", "foundation/check_recognition",
        "foundation/check_ordinary_inverse", "foundation/check_inverse_algebra",
        "foundation/check_simple_inverse", "foundation/check_degree_coordinates",
        "foundation/check_block_actions", "foundation/check_block_inverse",
        "foundation/check_block_contacts", "foundation/check_flag_contacts",
        "foundation/check_coincidence", "foundation/check_cluster_moments",
        "foundation/check_cluster_dual", "foundation/check_price_refinement",
        "check_adaptive_filtration", "check_branch_counts", "check_retained_branch",
        "second_variation", "centered_orders", "centered_collision",
    ),
    "marks": (
        "foundation/check_heights", "foundation/check_socle", "foundation/check_forms",
        "foundation/check_plane", "foundation/check_reciprocal", "oriented_probes", "marked_critical",
        "jet_contacts", "anchored_indices", "morse_separation",
    ),
    "bifurcations": (
        "bifurcation", "four_readings", "newton_bifurcation", "pham_stokes",
        "stokes_resultants",
    ),
    "pencils": (
        "pencil_inverse", "check_pencil_solver", "fixed_pencil",
        "pencil_divisors --eliminate",
    ),
    "heights": (
        "four_heights", "check_four_heights", "matched_quartics", "d_inverse",
        "check_d_contacts", "check_d_orientation", "exceptional_heights",
        "check_e6_orientation", "check_exceptional_coefficients", "check_exceptional_clusters",
        "check_exceptional_triples", "check_simple", "check_quartic_inverse", "check_cubic_inverse",
        "check_odd_cubic",
    ),
    "jets": (
        "covariance_jets", "optimal_jets", "quartic_design", "quintic_design",
        "sextic_design", "cross_design", "lower_sets", "check_symmetric_jets",
    ),
    "sizes": (
        "minimal_models", "quartic_obstruction", "small_universal", "d_models",
        "exceptional_models", "exceptional_centers", "quartic_family", "length_ten", "plane_sample",
        "weighted_cubic", "ternary_cubic",
    ),
    "degree": ("adjugate_smoothing", "kernel_polynomial", "certify_scores --workers 4"),
}


def commands(topics):
    for topic in topics:
        for spec in TOPICS[topic]:
            name, *args = spec.split()
            script = name if "/" in name else "invariants/lab/"+name
            yield topic, [script+".py", *args]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("topics", nargs="*", metavar="topic",
                        help="one or more of "+", ".join(TOPICS))
    parser.add_argument("--list", action="store_true", help="list scripts without running them")
    parser.add_argument("--verbose", action="store_true", help="show the diagnostic output")
    args = parser.parse_args()
    unknown = set(args.topics)-TOPICS.keys()
    if unknown:
        parser.error("Unknown topics "+", ".join(sorted(unknown)))
    tasks = list(commands(dict.fromkeys(args.topics) or TOPICS))
    if args.list:
        for topic, cmd in tasks:
            print(f"{topic:<15} "+join(["python3", "-B", *cmd]))
        return
    failures = []
    start = monotonic()
    for i, (topic, cmd) in enumerate(tasks, 1):
        before = monotonic()
        print(f"[{i}/{len(tasks)}] {topic}  {join(cmd)}", flush=True)
        result = run([sys.executable, "-B", *cmd], cwd=ROOT, stdout=PIPE, stderr=STDOUT,
                     encoding="utf-8", errors="replace")
        if result.returncode != 0:
            failures.append(cmd[0])
        if args.verbose or result.returncode != 0:
            print(result.stdout, end="")
        print("  "+("FAILED" if result.returncode else "passed")+
              f" in {monotonic()-before:.1f}s", flush=True)
    print(f"{len(tasks)-len(failures)}/{len(tasks)} passed in {monotonic()-start:.1f}s.")
    if failures:
        raise SystemExit("Failed scripts "+", ".join(failures))


if __name__ == "__main__":
    main()
