# Verification record

These runs used Lean 4.37.0 on Linux AArch64 with Mathlib v4.37.0 at commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The Lake project was checked using the pinned manifest and exact revisions of the dependencies. The local build used source checkouts. The two kernel replays and Nanoda completed on 21 December 2026. Downloaded toolchains and compiled dependencies are excluded.

| Record | What passed |
| --- | --- |
| [Project and kernel checks](lean.txt) | Lake built the project. All 560 selected declarations use only subsets of the permitted axioms. Both kernels replayed 401 project modules, including the library entry point. Nanoda checked 75,717 declarations including dependencies. |
| [Standalone files](standalone.txt) | Each of 33 [generated Lean files](../lean/verify_standalone.py) compiled separately with only Lean, Mathlib and Mathlib's dependencies on the import path. |
| [Positive statistical samples](ade-centers.txt) | Integer interval enclosures for 35 centers, positivity, first-order contraction and full unfolding ranks. Run `python3 -B lab/exceptional_centers.py --samples` from the manuscripts directory. |
| [Exceptional inverse](../lab/exceptional_heights.py) | Recompute the 4,865 representative boxes from the [seeds](../lab/data/exceptional_heights.txt.gz) with the [pinned paper environment](../../paper-requirements.txt). The classical component count is an input as specified on [page 222](../../applications/statistics/indices.pdf#page=222). |
| [Core run](core.txt) | 21 commands covering the primary examples, decoders and proof inputs. |
| [Standard run](standard.txt) | 51 commands using Python 3.11.18, SymPy 1.14.0 and NetworkX 3.6.1, without python-flint or Singular. |
| [Extended command status](commands.txt) and [full calculations](examples.txt) | 53 commands with the larger instances, optional python-flint 0.9.0, and Singular 4.4.1. |
| [Five-point elimination](five-points.txt) | All six characteristic polynomials of multiplication by the separating coordinate were reconstructed over the rationals and matched the stored data. |
| [Reciprocal grid](rational.txt) | 128 modular masks, one exceptional sample and four rational specializations with saturation and Jacobian tests. |

See [the proof map](../lean/README.md) and [the lab instructions](../lab/README.md) for the commands. The full Lean check is `bash lean/verify.sh --full` from the manuscripts directory. Membership of the axiom list alone does not establish a correspondence with a geometric application. The Lean sources state the precise mathematical inputs.

## What to audit independently

For the general interior site see [the price formula](../hierarchy.pdf#page=3). At the midpoint, Lean also checks [an independent argument](../hierarchy.pdf#page=33) from explicit tensor rules. For [the principal partition](../central-level.pdf#page=6), see [the alternative formal proof](../central-level.pdf#page=19). The continuous hypotheses in [Grid.Data](../lean/DegreeInvariants/GridFamily.lean) are derived in [MatrixGeometry](../lean/DegreeInvariants/MatrixGeometry.lean). The two-site input is in [TwoToThree](../lean/DegreeInvariants/TwoToThree.lean). The computation tested all 64 subsets of the two five-point configurations and 1,953 seeded inputs against the active-minor certificate. It also checked the range obstruction on five families. Two further checks are [the elimination on power columns and the Hilbert function](../branch-filtrations.pdf#page=4) and [the adaptive search](../repetition-bounds.pdf#page=20), including the signed wall calculation.

For the disputed covariance count, [the score certificate](../score-certificate.pdf) and [the integral](../covariance-polynomial.pdf#page=6) establish different implications. A proof of at least 5,289 roots does not by itself disprove a larger count.

## Data integrity

The following SHA-256 digests refer to paths relative to the manuscripts directory.

```text
e6b1181bac82f200df986d83b5ccf899eb00e488e282bdaa8db2a1b3d23df587  lab/data/covariance_6_17.txt.gz
3716f7e937b2e2fd897da4cbfc52fda776ab46af5faf992b707fc12b19d651c6  lab/data/exceptional_heights.txt.gz
ee757cd0807f3f0a89f900edf8ecb0cbe25f0d0d8aa79ee702bd3d9269938177  lab/data/five-points.json
```
