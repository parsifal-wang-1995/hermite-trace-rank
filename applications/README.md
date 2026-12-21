# Applications of evaluation actions

[Foundation](../foundation/README.md) · [Technical archive](../invariants/RESEARCH.md)

## 1. Real critical points and statistical models

Read [Morse indices from four branches](statistics/indices.pdf) first. The score equations supply the finite algebra. Its evaluation order detects rectangles among colliding branches. An identified symmetric branch and a real side turn the recovered distances into Morse indices. The proof covers odd group size. [Source](statistics/indices.typ) · [Exact tests](../invariants/lab/anchored_indices.py)

The underlying statistical arguments form three parts of a single story.

1. [Separated samples](../invariants/morse-recovery.pdf) realize polar coefficients by counting real critical points by index. Placement enters in a separate inverse problem.
2. [Moving the sample](../invariants/real-spectrum.pdf) uses simple branching to interpolate real counts. Comparing two evaluation orders distinguishes genuine branching from projection artifacts.
3. [Variance hyperplanes](../invariants/variance-modes.pdf) give sharp bounds by root counting and inertia. The symmetric collision supplies the germ for the application above.

## 2. Curve singularities

[Branch filtrations](../invariants/branch-filtrations.pdf) and [copy budgets](../invariants/repetition-bounds.pdf) study the same order when entire branches must be queried together. The extra input is the partition into branches.

## 3. Sparse systems and other work

[Marked supports](../invariants/recovering-supports.pdf) uses coefficient deformations. The characteristic-zero rank criterion also follows from component counts and classical multiplication rank. [Real sign tests](../invariants/orthant-degree.pdf) and [binary determinants](../invariants/lab/binary_interval.py) remain independent studies. No dependency on the comparison theorem is asserted.

## Reproduction

From the repository root run `python3 -B invariants/lab/anchored_indices.py` with SymPy 1.14.0. Rebuild the application with `typst compile applications/statistics/indices.typ` using Typst 0.15.2.
