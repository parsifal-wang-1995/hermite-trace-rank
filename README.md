# Arithmetic tensor geometry of finite fibers

**[Read the main paper](foundation/evaluation.pdf)** · [Mathematical overview](foundation/README.md) · [Applications](applications/README.md) · [Proof sources](invariants/lean/README.md) · [Research log](RESEARCH-LOG.md) · [Earlier work](BACKGROUND.md)

A polynomial family gives a finite algebra near a generic sample. Which features of the family can we recover by measuring how its functions act on its solutions? Our starting point is the regular representation. Keeping the integral structure as solutions collide turns it into an evaluation tensor with a classical interpretation.

## A geometric consequence

The [four measurements theorem](foundation/evaluation.pdf#page=73) starts with the **abstract Milnor algebra** of an isolated complex critical germ. Deform a set of equations for this algebra along a generic line. Measure the full evaluation order and the three power orders of a quadratic probe on the original space, its exterior square and its symmetric square. These four first variations recover four classical bifurcation multiplicities. The proof shows why changing the presentation does not affect the answer. A [trace computation](invariants/lab/four_readings.py) works over the original disk without finding any roots.

The four full readings at [one explicit positive scale](foundation/evaluation.pdf#page=84) also suffice, with a uniform error allowance. The [small quotient criterion](foundation/evaluation.pdf#page=85) applies the result to families with fewer parameters than a versal deformation.

For a complex analytic germ with an isolated critical point, let $\mu$ be its Milnor number. The [caustic](foundation/evaluation.pdf#page=54) records a degenerate critical point in a versal deformation. The [Maxwell set](foundation/evaluation.pdf#page=60) records two distinct Morse points of equal value. Their multiplicities can be measured on **one generic gradient line**. The full first variation gives the caustic multiplicity. Adding all pair first variations gives the Maxwell multiplicity.

In $n$ variables the resulting bounds are

$$
C(f)\le n\mu(1-\mu^{-1/n}),\qquad M(f)\ge\binom{\mu-1}{2}.
$$

The first answers the inequality asked on [page 2 of Vassiliev’s paper](https://arxiv.org/pdf/1701.03909#page=2). The second is sharp for every $\mu$. [Pages 63–67](foundation/evaluation.pdf#page=63) characterize equality by comparing two projections of the same polar curve. [Exact eliminations](invariants/lab/bifurcation.py) test the formulas. The proofs also give classical computations using discriminants and colengths.

For [Pham singularities](foundation/evaluation.pdf#page=68), a change of coordinates turns the entire evaluation order into a product of grids of roots of unity. [The calculator](invariants/lab/pham_stokes.py) computes the caustic, Maxwell, mixed and pure Stokes multiplicities in any dimension, including even derivative exponents. For $x^4/4+y^5/5+z^7/7$, run `python3 -B invariants/lab/pham_stokes.py 3 4 6`.

[Newton diagrams](foundation/evaluation.pdf#page=80) give a finite symbolic rank calculation for generic coefficients and a closed formula for the homogeneous simplex. For example a generic plane quartic has pure Stokes multiplicity 504. The sum of fourth powers has the same diagram and gives 507. The [diagram calculator](invariants/lab/newton_bifurcation.py) includes exact checks by elimination.

## What the tensor remembers

**[The main paper](foundation/evaluation.pdf)** starts from the regular representation and asks how much survives two successive operations. Passing to an integral evaluation tensor preserves the split order up to isomorphism. Passing on to its scalar values retains exactly the projected colengths when every labelled restriction is available at one interior placement.

The first ambiguity occurs on three sheets. The families with roots `(0,t,2t)` and `(0,t,3t)` have identical restriction values, even with repetitions. Their orders are nonisomorphic. Appending the same specified row separates them. [Pages 8–9](foundation/evaluation.pdf#page=8) give the inequality and example.

**[Scale variation](foundation/evaluation.pdf#page=10)** connects the first derivative to interpolation colength and the second derivative to a finite optimization over permutations. For cones the latter reduces to a minimum-norm base problem. The [six-sheet example](foundation/evaluation.pdf#page=14) has the same Smith list and identical readings through triples on both sides. Its full readings separate near scale zero, then coincide beyond an explicit threshold.

**[Critical curves and discriminants](foundation/evaluation.pdf#page=18)** give a geometric interpretation. The first variation recovers the curve Milnor number after accounting for degree. Scaling the evaluation columns by inverse square roots of the relative Jacobian determinants makes the lattice self-dual up to units. Its [second variation](foundation/evaluation.pdf#page=20) integrates the multibranch Hilbert function, and its [centered germ](foundation/evaluation.pdf#page=24) at an irrational site bounds the alternating Morse count.

**[The statistics chapter](applications/statistics/indices.pdf)** applies this comparison to the local score algebra of a variance hyperplane. Odd group sizes require a marked symmetric branch. In the even case, ramification identifies it. Four-sheet observations suffice for the local Morse indices on either specified side, and three do not. The [two-path example](applications/statistics/indices.pdf#page=14) shows the limit of that inverse outside this family. Within one fixed covariance model the integral tensors distinguish absolute local degrees 2 and 0 even when the scalar hierarchies agree.

[A metric on orders](foundation/evaluation.pdf#page=35) compares two row modules by reading each one and the stack of their generators. It is strictly positive for different labelled orders. At small scales its first derivative measures their total lattice distance. At large scales its exponential decay recovers the first precision at which their reductions disagree. This comparison uses submodularity under a simultaneous change of rows and prices.

## From a critical order to a family

[Analytic classification](foundation/evaluation.pdf#page=30) uses the integral order, its centered critical heights and the inertia of the nonsingular quadratic part. An isomorphism preserving these data lifts to a parameter-preserving change of coordinates, up to an additive parameter function. The critical algebra must be finite flat and generically simple.

[One arc suffices](foundation/evaluation.pdf#page=32) if the centered critical-value polynomials agree over the entire base and the roots separate on that arc. Comparing the two orders then requires one extra measurement on their stacked generators. The same test works on the [differential of the Lyashko–Looijenga map](foundation/evaluation.pdf#page=34) using traces without a root solver.

The [same-height example](applications/statistics/indices.pdf#page=47) explains why a joint comparison matters. Two positive sample paths in one model have exactly the same four distinct critical values and the same separate scalar tables. On one side of the collision the lowest stationary point is a strict local minimum for one path and a saddle for the other.

The [product theorem](applications/statistics/indices.pdf#page=102) shows that the ambiguity can grow without bound. In a single model of $9r$ variances, the same $9^r$ distinct labelled heights and the same scalar tables for all subsets and every stationary jet order allow between one and $2^r$ local minima, attaining each power of two. An [explicit pair](invariants/lab/matched_quartics.py) has nine matching rational values and absolute local degrees three and one. The proof for arbitrary products uses full monodromy of the labelled gradient points.

## The four-value inverse

[Four real critical values of a $D_4$ family](applications/statistics/indices.pdf#page=50) give three real classes after finite ramification when the values are generically distinct. The possible index lists in increasing height order are $(0,1,1,1)$, $(1,1,1,2)$ and $(0,1,1,2)$ after removal of the nonsingular quadratic part. A [degree-nine equation](applications/statistics/indices.pdf#page=54) gives the affine configurations. The [descent rule](applications/statistics/indices.pdf#page=56) computes the least ramification and every projected colength from consecutive gap orders, also allowing permanent ties.

[One fixed ten-variance model](applications/statistics/indices.pdf#page=60) realizes all these local classes. The three can even have the same entire order of stationary heights as well as the same scalar tables. The [calculator](invariants/lab/four_heights.py) implements the inverse and the [examples](applications/statistics/indices.pdf#page=62) show how it distinguishes ramification of the potential from ramification of its points.

## How many variances are needed?

For fixed $k$ shape variables and complex Milnor number at most $M$, one rational linear covariance model at the identity suffices with

$$
M\ \le\ \text{minimum number of entries}\ \le\ C_k M\log^k(2M).
$$

The [uniform size theorem](applications/statistics/indices.pdf#page=126) includes all analytic unfoldings, positive data and one extra positive scale square. It matches a quotient of linear length in place of all Taylor coefficients. The [positive moment rule](applications/statistics/indices.pdf#page=129) controls both the empirical law of the nodes and its Dirichlet mean. [Four exact examples](invariants/lab/cross_design.py) include a rotated $D_6$ calculation. The general constants and optimal logarithmic factors remain undetermined.

For a [fixed rational model covering all two-variable germs up to a bound](applications/statistics/indices.pdf#page=90), the sharp initial counts including [the first continuous family](applications/statistics/indices.pdf#page=96) are

| Complex Milnor number bound | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum diagonal entries | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 8 | 9 |

Each column uses one three-dimensional linear diagonal covariance model for all real analytic germs under that bound, including arbitrary analytic unfoldings. The positive center and sample may vary. Realization preserves parameters up to an additive parameter function and an extra positive scale square. See the [six-entry model](applications/statistics/indices.pdf#page=82) and the [seven- and eight-entry models](applications/statistics/indices.pdf#page=93). The proofs include [computer-assisted interval certificates](invariants/lab/exceptional_centers.py). The [sample enclosures](invariants/checks/ade-centers.txt) are reproducible with `python3 -B invariants/lab/exceptional_centers.py --samples`.

The [nine-entry model](applications/statistics/indices.pdf#page=96) includes every real binary quartic with four distinct complex projective roots. [A rational path of positive samples](applications/statistics/indices.pdf#page=98) controls the real modulus. Its proof uses polynomial sign checks over the entire interval. For the form $-(x^4-8x^2y^2+y^4)$ run `python3 -B invariants/lab/quartic_family.py four -4` to obtain a certified center bracket and all nine sample enclosures.

For **arbitrary analytic unfoldings**, the [optimal size theorem](applications/statistics/indices.pdf#page=74) gives a single rational model of $m$ variances for both real forms $xy^2\pm x^{m-1}$ of $D_m$ for every $m\ge 6$. Its construction uses the pencil inverse. The [one-variable result](applications/statistics/indices.pdf#page=81) gives the same optimal count for $A_m$ when $m\ge4$. The minimum here concerns unfolding control. The choice of center can depend on the form.

[An exact seven-entry example](applications/statistics/indices.pdf#page=80) and the [model generator and interval verifier](invariants/lab/d_models.py) give concrete positive samples. Run `python3 -B invariants/lab/d_models.py 7 10` to print the rational slopes and brackets for two sizes.

[Sharp model sizes](applications/statistics/indices.pdf#page=63) separate control up to analytic coordinate changes from control of every jet coefficient. One rational model with **five variances** realizes the three four-value classes if the center may move. Six are necessary and sufficient to include both real cubic types at the same center. One [six-entry model](applications/statistics/indices.pdf#page=66) also realizes both real forms of $D_5$ and $D_6$ with their analytic unfoldings.

The [five-entry quartic obstruction](applications/statistics/indices.pdf#page=68) has a [computer-assisted proof](invariants/lab/quartic_obstruction.py) by exact open-cell decomposition and Sturm counts. It separates the [two signs of a five-sheet potential](applications/statistics/indices.pdf#page=73). They have the same integral critical action and identical determinant signs, but require five and six variances respectively.

## From heights to Morse indices

The [relative differential kernel](foundation/evaluation.pdf#page=40) gives all value vectors of functions stationary on a specified complete intersection. A [determinant test](foundation/evaluation.pdf#page=44) selects precisely the functions with that gradient ideal. Smith reduction then gives a symmetric form on each exponent block and recovers every labelled real Morse index.

At a single collision of rank at least five, [heights modulo the conductor](foundation/evaluation.pdf#page=46) of the differential kernel suffice. A four-point example shows where this fails. [Real determinant factors](foundation/evaluation.pdf#page=52) give the exact smallest linear quotient when the mark is known to generate. For [products of real one-variable orders](foundation/evaluation.pdf#page=50), one adjacent height comparison per factor suffices even for coupled potentials.

## Real orientation and statistical realization

[Positive row tests](foundation/evaluation.pdf#page=27) recover the relative signs at the conductor of a real Gorenstein curve. These are sign-sensitive tests with a real feasibility condition. Sampling a fixed list of rows cannot replace that condition in general.

The [local realization theorem](applications/statistics/indices.pdf#page=17) starts from a converse question. For fixed bounds on the number of state variables and the complex Milnor number, one rational linear diagonal covariance model realizes every such real analytic critical germ and its analytic unfoldings near the identity. The equivalence preserves the base parameters and allows an additive parameter function, positive rescaling and an additional positive square. The [ten-coordinate experiment](applications/statistics/indices.pdf#page=22) realizes an orientation change inside one model with strictly positive samples.

The [design bounds](applications/statistics/indices.pdf#page=41) give optimal growth for every fixed dimension. For open degree-$d$ jet control in $k$ shape variables, the exact minimum is $\binom{k+d}{d}$ when $d\le5$ or $k=1$. This concerns the fixed-coordinate jet problem, which is stronger than realizing one specified critical germ.

## Inverting a two-dimensional model

For a [fixed pencil](applications/statistics/indices.pdf#page=110) with $m$ distinct slopes the full $2m-3$ collision can split into at most $m$ real points for odd $m$, or $m-1$ for even $m$. Every permitted count is attained locally. At the maximum, the ordered real height gaps determine the normalized group masses, with the mean position in one parity. The [contact inverse](applications/statistics/indices.pdf#page=117) also recovers every evaluation colength involving the nonreal points.

Even when that real count falls, [all four complex multiplicities](applications/statistics/indices.pdf#page=121) in the fixed sample space agree with the versal values. At seven slopes and eleven colliding points the caustic, Maxwell, mixed and pure Stokes multiplicities are $10,45,540,1080$. The [small cases](invariants/lab/pencil_divisors.py) use exact polynomial certificates.

With fewer real points even their exact positions and heights can lose information. In the [seven-slope example](applications/statistics/indices.pdf#page=119) the same three real solutions with the same heights, indices and centered readings allow full colengths 122 and 98. The [test program](invariants/lab/fixed_pencil.py) checks all limiting factors and a positive rational-function sample on each path.

The [pencil inverse](applications/statistics/indices.pdf#page=28) allows the pencil and the sample to vary together. After normalization, one may specify either the complete feasible critical divisor or all consecutive critical height gaps. A prescribed list of gaps near a collision also gives a [test for analytic descent](applications/statistics/indices.pdf#page=36). The [solver](invariants/lab/pencil_solver.py) works numerically on the interior. The paper treats boundary multiplicities.

## The degree of a general symmetric model

For a general 17-dimensional subspace of symmetric six-by-six covariance matrices, [Sturmfels, Timme and Zwiernik, Table 1](https://arxiv.org/pdf/1909.00566#page=9) report 5,341. The [smoothing calculation](applications/statistics/indices.pdf#page=146) gives **5,289**, agreeing with the two archived computations and a separate [Newton certificate](invariants/score-certificate.pdf#page=1) for the lower bound. The proof computes local Milnor fibers from two ranks and gives a binomial Pfaffian proof of polynomiality. The proposed correction is subject to external review.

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
python3 -B foundation/check_metric.py
python3 -B foundation/check_heights.py
python3 -B invariants/lab/second_variation.py
python3 -B invariants/lab/centered_orders.py
python3 -B invariants/lab/centered_collision.py
python3 -B invariants/lab/anchored_indices.py
python3 -B invariants/lab/morse_separation.py
python3 -B invariants/lab/covariance_jets.py
python3 -B invariants/lab/marked_critical.py
python3 -B invariants/lab/four_heights.py
python3 -B invariants/lab/check_four_heights.py
python3 -B invariants/lab/minimal_models.py
python3 -B invariants/lab/quartic_obstruction.py
python3 -B invariants/lab/d_models.py
python3 -B invariants/lab/small_universal.py
python3 -B invariants/lab/exceptional_models.py
python3 -B invariants/lab/exceptional_centers.py
python3 -B invariants/lab/quartic_family.py
python3 -B invariants/lab/matched_quartics.py
python3 -B invariants/lab/bifurcation.py
python3 -B invariants/lab/pham_stokes.py
python3 -B invariants/lab/stokes_resultants.py
python3 -B invariants/lab/four_readings.py
python3 -B invariants/lab/newton_bifurcation.py
python3 -B invariants/lab/fixed_pencil.py
python3 -B invariants/lab/pencil_divisors.py --eliminate
python3 -B invariants/lab/jet_contacts.py
python3 -B invariants/lab/cross_design.py
python3 -B invariants/lab/oriented_probes.py
python3 -B invariants/lab/optimal_jets.py
python3 -B invariants/lab/quartic_design.py
python3 -B invariants/lab/quintic_design.py
python3 -B invariants/lab/adjugate_smoothing.py
python3 -B invariants/lab/kernel_polynomial.py
python3 -B invariants/lab/certify_scores.py --workers 4
python3 -B invariants/lab/pencil_inverse.py
python3 -B invariants/lab/check_pencil_solver.py
```

The build checks bookmarks and pagination. The pencil solver has separate high-precision tests. The $D_m$ model search proposes numerical candidates, then verifies the resulting rational data by integer interval arithmetic. [Typst source of the main paper](foundation/evaluation.typ) · [Typst source of the statistics chapter](applications/statistics/indices.typ). The earlier TeX and Lean projects have their own build instructions.

The [Lean verification record](invariants/checks/README.md) covers 560 selected declarations, 401 modules replayed by each kernel checker and 75,717 declarations checked by Nanoda including dependencies. The 33 standalone packages also compiled separately. These counts apply to the formal results listed in the [proof map](invariants/lean/README.md), not to every written theorem.
