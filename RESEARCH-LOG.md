# Research log

## 21 December 2026 · Real structure and critical orders

The starting point is [the two-path example](applications/statistics/indices.pdf#page=14). It has identical scalar restriction data and distinct absolute local degrees. The goal is to identify exactly what real data close the gap, and how often these phenomena arise in actual statistical models.

| Investigation | Test or obstruction | Status |
| --- | --- | --- |
| Orientation of the trace dual | Can one recover a sign relation at the conductor using positive row tests? | [Written proof and tests](foundation/evaluation.pdf#page=27) |
| Limits of scalar measurements | Can a parameterized family defeat arbitrary finite rational preprocessing before valuation measurements? | [Obstruction proved for the specified query model](applications/statistics/indices.pdf#page=24) |
| Local realization by covariance models | Which analytic critical germs occur at positive samples in one fixed linear model? | [Local realization theorem](applications/statistics/indices.pdf#page=17) |

The [main paper](foundation/evaluation.pdf) and [statistics chapter](applications/statistics/indices.pdf) contain the mathematical claims and their hypotheses. This log distinguishes new arguments from the material already in those papers. The earlier scripts and source paths remain available for comparison.


### Checks and remaining questions

The real residue orientation is classical. The test compares this sign relation with one binary extension of the action measurement. It includes an existential quantifier over positive coefficients. The ten-coordinate example explains why a fixed menu of ordinary probes is weaker.

The statistical construction first realizes finite jets by exact moment matching. A Dirichlet mean supplies positivity on a sufficiently fine grid. The analytic argument then removes the truncation by a coordinate change and a sample deformation. The explicit grid is large. Determining the smallest number of coordinates for positive jet realization remains a separate problem.

The new claims are research drafts with written proofs. Exact finite checks and Lean coverage must be read separately. No priority claim is made.

### Lean verification of the orientation example

The two new modules built with Lean 4.37.0 and the pinned Mathlib revision. The combined Mathlib-only file passed independently. Its [13 reports](invariants/checks/covariance-jets.txt) contain only standard axioms. The analytic realization theorem is outside this formal scope. The proof source caught an incorrect sign in the initial transcription of the central sample correction. The checked expression agrees with the independent symbolic solver.

### Optimal designs and the pencil inverse

The monomial lower bound for open jet control is attained in degrees one to three, and for one variable in any degree. [Optimal designs](applications/statistics/indices.pdf#page=26) separate this question from realizing one singularity up to coordinate change.

The [global pencil inverse](applications/statistics/indices.pdf#page=28) recovers a pencil and group masses jointly under the stated normalizations. It does not prescribe arbitrary critical locations on a preassigned pencil. Consecutive likelihood gaps determine ordered contact valuations. The forward area formula is an instance of the result of Bodin, García Barroso, Popescu-Pampu and Sorea. The cluster recursion, analytic lifting, descent and sensitivity arguments are in the statistics chapter.

The exact script checks 819 contact patterns. The separate high-precision solver tests include three examples with a combined 664 positive minors of the two inverse derivatives. The numerical runs test the formulas and do not certify the unconditional inverse theorems.

### Complete verification run

The pinned Lean release passed the project build, all 543 axiom checks, both replays of the 400 modules, and Nanoda on 75,696 declarations including dependencies. All 32 standalone packages passed with the project library removed from the import path. The [archive verifier](invariants/research.py) had still been expecting an older set of 377 names. It now checks the expanded reports including individual package membership. The two reconstructed archives passed integrity checks.

### Sharp size results

For fixed shape dimension $k$, a spherical design and a density comparison reduce the existence bound to $O_k(d^k)$. This matches the order of growth of the monomial count. The exact dimension lower bound is attained for degree four by a correction on coordinate supports of sizes one and two with smaller perturbations on larger supports. Tests use exact rational moment fitting and symbolic sign checks. The minimum for arbitrary $k,d$ remains open in this work.
