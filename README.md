# Arithmetic tensor geometry of finite fibers

**[Read the 26-page paper](foundation/evaluation.pdf)** · [Mathematical overview](foundation/README.md) · [Applications](applications/README.md) · [Proof sources](invariants/lean/README.md) · [Earlier work](BACKGROUND.md)

A polynomial family gives a finite algebra near a generic sample. Which features of the family can we recover by measuring how its functions act on its solutions? Our starting point is the regular representation. Keeping the integral structure as solutions collide turns it into an evaluation tensor with a classical interpretation.

## What the tensor remembers

**[The main paper](foundation/evaluation.pdf)** starts from the regular representation and asks how much survives two successive operations. Passing to an integral evaluation tensor preserves the split order up to isomorphism. Passing on to its scalar values retains exactly the projected colengths when every labelled restriction is available at one interior placement.

The first ambiguity occurs on three sheets. The families with roots `(0,t,2t)` and `(0,t,3t)` have identical restriction values, even with repetitions. Their orders are nonisomorphic. Appending the same specified row separates them. [Pages 8–9](foundation/evaluation.pdf#page=8) give the inequality and example.

**[Scale variation](foundation/evaluation.pdf#page=10)** connects the first derivative to interpolation colength and the second derivative to a finite optimization over permutations. For cones the latter reduces to a minimum-norm base problem. The [six-sheet example](foundation/evaluation.pdf#page=14) has the same Smith list and identical readings through triples on both sides. Its full readings separate near scale zero, then coincide beyond an explicit threshold.

**[Critical curves and discriminants](foundation/evaluation.pdf#page=18)** give a geometric interpretation. The first variation recovers the curve Milnor number after accounting for degree. Scaling the evaluation columns by inverse square roots of the relative Jacobian determinants makes the lattice self-dual up to units. Its [second variation](foundation/evaluation.pdf#page=20) integrates the multibranch Hilbert function, and its [centered germ](foundation/evaluation.pdf#page=24) at an irrational site bounds the alternating Morse count.

**[The statistics chapter](applications/statistics/indices.pdf)** applies this comparison to the local score algebra of a variance hyperplane. A marked symmetric branch supplies the extra information needed to recover Morse indices in the odd case.

## Reading order

1. **[Foundation](foundation/README.md)** develops the construction, comparison theorem, and limits of recovery. The central object is a finite algebra over a valued base with a chosen order. The placement rules come from arithmetic tensor geometry.
2. **[Applications](applications/README.md)** follows the same construction through real critical points, curve singularities and sparse systems. Each application identifies the extra geometric input.
3. **[Source archive](invariants/RESEARCH.md)** indexes the earlier technical papers. The original filenames remain stable for citations and reproducible builds. The archive predates the current statistics chapter.

These are research drafts. Logical dependence, formal verification and priority are separate questions. The [original proof audit](invariants/AUDIT.md) covers the early results.

## Reproduce the current papers

Use Python 3.11 in a virtual environment. Run from the repository root.

```sh
python3 -m pip install -r paper-requirements.txt
python3 -B build_papers.py
python3 -B foundation/check_orders.py
python3 -B invariants/lab/second_variation.py
python3 -B invariants/lab/centered_orders.py
python3 -B invariants/lab/centered_collision.py
python3 -B invariants/lab/anchored_indices.py
```

The build checks bookmarks and pagination. The tests use exact arithmetic for the examples. [Typst source of the main paper](foundation/evaluation.typ) · [Typst source of the statistics chapter](applications/statistics/indices.typ). The earlier TeX and Lean projects have their own build instructions.
