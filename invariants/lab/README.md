# Exact computations

For the two current papers see the [verification commands](../../README.md#reproduce-the-current-papers) and [complete list of check groups](../../verify_papers.py). The original examples and their individual commands follow.

Start in the parent directory, `invariants/`, with Python 3.11 or newer. The [guide](../research-guide.pdf) explains the motivating computations. The [index](../RESEARCH.md) links the proofs. Use an environment with assertions enabled.

```sh
python3 -m venv .build/research-env
. .build/research-env/bin/activate
python3 -m pip install -r lab/requirements.txt
python3 -B lab/five_points.py
python3 -B lab/repetition_budget.py
python3 -B lab/adaptive_branches.py
python3 -B lab/copy_descent.py
```

The first script checks all 32 restrictions on each of two configurations. The rank and critical-degree comparison is on [guide pages 3–6](../research-guide.pdf#page=3). The other three exercise the algorithms in [How many copies recover a curve?](../repetition-bounds.pdf). Charges are computed using an oracle whose inputs are integers. No expanded tensor with millions of columns is allocated.

## Check the exceptional real inverses

Use the pinned [paper environment](../../paper-requirements.txt) for the [exceptional height inverse](../../applications/statistics/indices.pdf#page=219). From the repository root run

```sh
python3 -B invariants/lab/exceptional_heights.py --csv charts.csv
python3 -B invariants/lab/exceptional_heights.py 8 --chart 643
```

The [compressed proposals](data/exceptional_heights.txt.gz) give one row per chart, with rank followed by the first and second coordinates in increasing height order. They were found by continuing real simple critical points, including swaps of consecutive values at distinct critical points. They are untrusted inputs for the verified contractions on [page 224](../../applications/statistics/indices.pdf#page=224). The CSV labels start at 1. The Python query labels start at 0. The second command recovers a single parameter and position vector with enclosures.

## Audit the covariance count

The [current statistics chapter](../../applications/statistics/indices.pdf#page=146) contains a second derivation of the disputed covariance count. From this directory's parent run the following checks.

```sh
python3 -B lab/adjugate_smoothing.py
python3 -B lab/kernel_polynomial.py
python3 -B lab/certify_scores.py --workers 4
```

The first computes the global degree by smoothing and two torus actions. The second compares the binomial Pfaffian in the polynomiality proof with Grassmannian localization. The last proves the lower bound for an explicit sample by integer inequalities.

## Compute a reading from a matrix

Run the following commands to reproduce the direct iteration, exact principal partition and examples where a smaller interval of levels changes the answer.

```sh
python3 -B lab/pivot_iteration.py
python3 -B lab/principal_grid.py
python3 -B lab/grid_depth.py --extended
```

Here is the first example of [the exact algorithm](../central-level.pdf#page=2), from the `lab` directory. The entries are polynomials in `T` over the rationals. The default discount is one half at the midpoint.

```python
from fractions import Fraction
from principal_grid import T, shares
from pivot_iteration import iterate

rows = [[1, T]]
x, stats = shares(rows)
assert x == [Fraction(2,3), Fraction(1,6)]
print(stats)
for interval in iterate(rows):
    if interval.rounds == 16:
        print(interval.decimal())
        break
```

At the midpoint the answer is the sum of the square roots of the returned entries. With `counts=[...]` each entry is per copy. For sites other than the midpoint the two rational arguments `q` and `s` determine the exponent as described on [page 3](../central-level.pdf#page=3). The example solver uses the exact Fujishige–Wolfe method with a certificate of optimality at each stop. The polynomial bound in the theorem uses a polynomial-time submodular minimizer. The interval code retains the smallest upper bound seen so far. To try unit weights use `weighted=False`.

## Run the suites

```sh
python3 -B lab/verify.py --core
python3 -B lab/verify.py --jobs 4
python3 -B lab/verify.py --extended --jobs 4 --report .build/examples.txt
```

Each calculation is run in a fresh process. A failure prints the command and its output. Use `--logs .build/tests` to keep the per-script logs. The standard suite ran without optional numerical libraries. The larger run also used the optional package `python-flint==0.9.0` to accelerate SymPy arithmetic. The proofs do not depend on that backend.

With the executable `Singular` on the path, the following commands recompute the additional Gröbner bases.

```sh
python3 -B lab/five_points.py --singular
python3 -B lab/grid_systems.py
python3 -B lab/grid_systems.py --rational
python3 -B lab/verify.py --extended --singular --jobs 4 --report .build/singular.txt
```

The two grid commands use [grid.sing](grid.sing). The option `--rational` adds four exact characteristic-zero examples, which can take about an hour. The default modular tests are exact finite-field checks. See the [recorded runs](../checks/README.md). The finite samples test the derived formulas. They cannot establish a statement quantified over arbitrary models.

## What the computations cover

| Scripts | What is checked |
| --- | --- |
| [placed.py](placed.py), [stable_readings.py](stable_readings.py) | Minimum minors, certificates for the midpoint price, decoding from exact radicals or intervals and sharp noise examples. |
| [pivot_iteration.py](pivot_iteration.py), [principal_grid.py](principal_grid.py), [grid_depth.py](grid_depth.py) | Two certified intervals, the principal partition, the central cutoff and exact tests of compressed copies and boundary effects. |
| [five_points.py](five_points.py), [sturm_data.py](sturm_data.py) | Recover the rank tables, check the two saturated likelihood systems and the real counts of six eliminants. The second script compares the Lean input with [the integer polynomials](data/five-points.json). |
| [conductor.py](conductor.py), [odd_queries.py](odd_queries.py), [adaptive_queries.py](adaptive_queries.py) | Complementary minors, split plane intersections, odd-size query bounds and decoding on 588 weighted tree inputs. |
| [branch_filtrations.py](branch_filtrations.py), [branch_prices.py](branch_prices.py) | Cyclotomic minors, truncated coefficient spaces and the original fixed-discount inverse. |
| [repetition_budget.py](repetition_budget.py), [adaptive_branches.py](adaptive_branches.py), [pair_budgets.py](pair_budgets.py), [copy_descent.py](copy_descent.py) | Rational scale schedules, first moments, active lines, three-branch obstructions and finite-precision recovery. |
| [plane_pairs.py](plane_pairs.py), [pair_rigidity.py](pair_rigidity.py), [poincare.py](poincare.py) | Puiseux examples, two-branch exceptions, tree enumerators, prime-power histograms and reconstruction. |
| [chains.py](chains.py), [genus.py](genus.py), [graphic.py](graphic.py), [colour.py](colour.py) | Separating chains, joint subsets and graphic examples. The largest colored graphs are counted by formulas, without storing the graphs. |
| [euler_counts.py](euler_counts.py), [likelihood.py](likelihood.py), [degree_bits.py](degree_bits.py) | Euler counts, conditional models, signed critical points, moments and inverse tests. |
| [reciprocal.py](reciprocal.py), [two_sides.py](two_sides.py), [determinants.py](determinants.py), [grid.py](grid.py), [grid_systems.py](grid_systems.py) | Endpoint transformations, boundary corrections, polar and determinant examples. |
| [sparse_images.py](sparse_images.py), [image_degrees.py](image_degrees.py), [tropical.py](tropical.py) | Projection fibers, power sums, triangular minors and mixed-cell lattice reconstruction. |
| [positive_splitting.py](positive_splitting.py), [twenty_boxes.py](twenty_boxes.py), [patchworking.py](patchworking.py), [random_signs.py](random_signs.py) | Sparse deformations, rational certificates of positivity, real-root gaps and distributions. |
| [covariance.py](covariance.py), [prime_pencil.py](prime_pencil.py), [arrowhead.py](arrowhead.py), [elliptope.py](elliptope.py), [affine_slices.py](affine_slices.py) | Real and positive-definite counts, pencil and score examples, Voronoi boundaries and affine slices. |
| [complete_quadrics.py](complete_quadrics.py), [quadrics_localization.py](quadrics_localization.py), [certify_scores.py](certify_scores.py) | Two exact algorithms for one integral and an independent lower bound for one actual score system. |
| [prime_scales.py](prime_scales.py), [random_zeros.py](random_zeros.py) | Prime selection, collisions and probability inversion for local Smith data. |
| [abelian.py](abelian.py), [prime_squares.py](prime_squares.py), [twin_prices.py](twin_prices.py), [code_mergers.py](code_mergers.py) | Finite abelian tables, field-rank inequalities, mixed-characteristic action values and party mergers. |

## Two certificates worth inspecting

**Five points.** With `--singular` the script constructs the eight equations for five reciprocals and three parameters, uses a standard monomial basis and computes the characteristic polynomial of multiplication by the first reciprocal. Six squarefree characteristic polynomials of full quotient degree give six separating coordinates. Their coefficients are stored constant first, with positive leading coefficient and content one. The code checks integer Bézout matrices using fraction-free symmetric elimination and also counts isolated real roots. [FiveCounts.lean](../lean/DegreeInvariants/FiveCounts.lean) independently checks six Sturm certificates. Regenerate its source with `python3 -B lab/sturm_data.py --emit`.

**Covariance.** [The compressed file](data/covariance_6_17.txt.gz) contains integer centers. Each row stores 21 complex coordinates as consecutive pairs of integer numerators with denominator $2^{176}$. Conjugates are reconstructed. Recheck them with `python3 -B lab/certify_scores.py --workers 4`. The discovery search is unnecessary for checking the strict integer inequalities. The certificate proves the existence of 5,289 simple critical points for one instance. The [upper bound](../score-certificate.pdf#page=5) uses a geometric argument.
