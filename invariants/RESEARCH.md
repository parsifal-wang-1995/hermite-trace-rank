# Earlier work on three-site measurements

The [foundation paper](../foundation/evaluation.pdf) gives the current comparison theorem. Its [application](../applications/statistics/indices.pdf) studies real critical points. Use this archive for the earlier proofs, especially the results on repeated whole branches.

[**Read the 12-page guide**](research-guide.pdf) · [The main theorem](hierarchy.pdf) · [Exact computation](central-level.pdf) · [Curve rings](branch-filtrations.pdf) · [Copy budgets and adaptive recovery](repetition-bounds.pdf) · [Lean](lean/README.md) · [Computations](lab/README.md) · [Verification records](checks/README.md)

**The hierarchy measures a loss of interpolation.** Fix an integral model and a valuation. On a chosen set of solutions, take the least order of a determinant of evaluations. Knowing these orders through subset size $k$ is equivalent to knowing the three-site action values on exactly those restrictions. The inverse is on [page 6](hierarchy.pdf#page=6).

For a full lattice this target already appears in [El Maazouz, equation (5)](https://arxiv.org/pdf/2101.00767#page=6) after transposing the basis matrix. Related module information is studied by [Fink and Moci](https://arxiv.org/abs/1209.6571). The proposed inverse identifies exactly which coordinates can be recovered from the three-site action under each access rule.

Two-site Smith data give the same information with full labelled restriction access. The strongest distinction occurs when we must preserve entire branches. Repeating columns leaves the nonzero Smith factors unchanged. Repeating the action coordinates at three sites can recover the entire multibranch Hilbert function. This is the result to scrutinize first.

The current [adaptive recovery theorem](../foundation/evaluation.pdf#page=173) treats all fixed branch indices and gives a logarithmic bit bound. The [full classification](../foundation/evaluation.pdf#page=190) gives the sharp list exponent and copy growth for every tuple with omission allowed. The [positive-count theorem](../foundation/evaluation.pdf#page=207) completes the case of compulsory branches. Together they resolve the asymptotic three-branch budget question in the older study.

The [two-branch classification](repetition-bounds.pdf#page=25) separates two resources. For fixed indices $2\le e\le f$ with $f\ge3$ and defect bound $D$, the worst-case copy budget is of order $D/\log D$ at a single discount designed using $D$. With a varying discount two copies suffice and are necessary in the worst case. The minimum number of preselected scalar queries grows linearly in $D$. The adaptive bound is independent of $D$. For $(2,2)$ a single chosen discount and two copies already suffice. The treatment of $(1,f)$ depends on whether one may omit an entire branch.

## Two ways to compute a reading

The [direct midpoint proof](hierarchy.pdf#page=33) derives the minor formula from explicit tensor laws. After $m$ weighted Gaussian eliminations on $n$ nonzero columns it gives a certified interval of width at most $(n/m) Z$. The [iteration](lab/pivot_iteration.py) works on the matrix itself.

The [principal partition theorem](central-level.pdf), with a [second proof in Lean](central-level.pdf#page=19) at the midpoint, computes the contribution of each column at every interior site from one weighted partition of shifted columns. With $D$ bounding the finite increments of determinant order, $nD+1$ levels on either side suffice. The [path examples](central-level.pdf#page=14) show that order $nD$ can be necessary with repetitions. For dense matrices over $\mathbb Q[t]$ and a rational midpoint discount, the output is a sum of square roots of rational numbers, computable in polynomial time with a polynomial-time submodular minimizer. The [implementation](lab/principal_grid.py) uses a different exact solver with rational certificates. The count of restrictions in a whole hierarchy can still be exponential.

## A route through the main example

The guide begins with the likelihood problem of [Lindberg, Nicholson, Rodriguez and Wang](https://arxiv.org/pdf/2105.07449#page=5). Then [one triple in two five-point configurations](research-guide.pdf#page=3) controls the whole degree comparison. Among 32 labelled restriction values only one changes. The full reading alone misses it.

| Critical system | Complex degrees | Real counts at the specified data | Real multiplication ranks |
| --- | --- | --- | --- |
| Linear likelihood | 6 and 5 | 6 and 5 | 6 and 5 |
| Diagonal Gaussian covariance | 17 and 13 | 1 and 1 | 25 and 19 |
| Squared distance on the reciprocal cone | 34 and 25 | 6 and 5 | 48 and 35 |

The common transform uses the rank function of the five forms. Under the conventions of the guide it is $(-d)^3\chi_M(b/d)$ at $(b,d)=(0,1),(1,2),(2,3)$. The gradient degrees of the products of the five lines also equal 6 and 5. The [six exact eliminants](lab/data/five-points.json) concern specific rational coefficients. The [Sturm proof](lean/DegreeInvariants/FiveCounts.lean) starts at the eliminants. [The computation](lab/five_points.py) derives them from the equations. No prime is assigned to a kind of degree.

## The research collection

The 38 linked manuscripts and the guide are drafts for discussion. Page numbers refer to the individual PDFs. Every PDF has a TeX source of the same name and uses [style.tex](style.tex). The thematic groups separate the direct inverse results from applications and independent questions.

### 1. The recovery problems

| Paper | Pages | Main question or result |
| --- | ---: | --- |
| [The information in three sites](hierarchy.pdf) | 40 | Recover all minor orders through level k. Every step can be strict, even with the full action fixed. |
| [Three sites from one principal partition](central-level.pdf) | 22 | An exact computation from shifted two-site matrices. The required range of levels can grow linearly with the number of labels and the largest pivot order. |
| [How precise must a reading be?](stable-readings.pdf) | 13 | A sharp noise tolerance from a bound on single-column increments. |
| [How many sheets must be observed?](conductor-recovery.pdf) | 16 | Given Jacobian orders, complementary subsets give the optimal query count for split complete intersections. |
| [Logarithmically many extra restrictions](odd-recovery.pdf) | 12 | Learn missing conductor orders when the number of sheets is odd. |
| [Branch filtrations from three sites](branch-filtrations.pdf) | 21 | Whole-branch repetitions recover the value semigroup. Distinct prime indices govern recovery of individual sheet orders. |
| [How many copies recover a curve?](repetition-bounds.pdf) | 30 | A classification for every pair and sharp bounds for equal triples of index at least three. Adaptive recovery takes a bounded number of calls for fixed pairs of indices. |
| [Plane curves from pair readings](plane-pairs.pdf) | 17 | Pair readings recover embedded topology for at least three branches. The two-branch exceptions are classified. |
| [Poincaré series and branch contacts](delgado-recovery.pdf) | 15 | Recover a plane-curve semigroup even against arbitrary completely symmetric competitors. |

### 2. Sparse systems and real solutions

| Paper | Pages | Main question or result |
| --- | ---: | --- |
| [The projections of a sparse system](bkk-projections.pdf) | 16 | A simultaneous abelian labeling for the monomial fibers of a generic sparse system. |
| [How many different values?](image-degrees.pdf) | 14 | One exact midpoint recovers every group size through total length eleven. The first collision occurs at twelve. |
| [Counting mixed cells by tensor rank](tropical-tensors.pdf) | 18 | Bound isolated tropical intersections by the size of the union of the supports. Recover mixed-cell lattices. |
| [How many monomials must we test?](lattice-thresholds.pdf) | 9 | A sharp saving of one monomial for aggregated binomial systems. |
| [When a sparse multiple root splits](positive-splitting.pdf) | 17 | A graded local degree and positive splittings of a moment-curve family, including twenty certified points. |
| [Real roots beyond fine patchworking](real-patchworking.pdf) | 11 | A family of irreducible quadratic systems with an exponential gap over fine binomial patchworking. |
| [Real roots and random signs](random-signs.pdf) | 14 | How low-order observations determine moments of a random real root count. |

### 3. Critical degrees and matroids

| Paper | Pages | Main question or result |
| --- | ---: | --- |
| [One flag apart](chain-recovery.pdf) | 16 | Nested sets give a strict hierarchy, with a three-site realization and a one-flag discrepancy. |
| [One more set](one-more-set.pdf) | 12 | Separate successive genus Tutte polynomials on simple rational rank-three matroids. |
| [Reconstruction from genus Tutte data](genus-bounds.pdf) | 14 | A sublinear sufficient genus in the number of bases. |
| [One more set in a graph](graphic-separation.pdf) | 14 | Separate successive genera on simple three-connected graphs. |
| [Counting overlapping systems](overlapping-systems.pdf) | 20 | Recover joint ranks from products of signed degrees and from an Euler integral of placed actions. |
| [Changing the powers in reciprocal equations](reciprocal.pdf) | 23 | Unequal upper exponents and a criterion for recovery using two powers. |
| [Two ends of a reciprocal equation](two-ends.pdf) | 17 | One endpoint formula for likelihood, polar and generic distance counts on a common linear model. |
| [Polar degrees and matroid determinants](matroid-determinants.pdf) | 16 | Compute positive-power polar degrees and factor the reciprocal determinant. |

### 4. Statistical models

| Paper | Pages | Main question or result |
| --- | ---: | --- |
| [Which smaller models have low degree?](real-degrees.pdf) | 17 | Conditioning, BKK corrections and real likelihood solutions for plane arrangements. |
| [One bit of a critical degree](likelihood-bits.pdf) | 11 | Recover a labelled dependence table from yes-or-no observations on submodels. |
| [How many Gaussian score solutions are real?](covariance.pdf) | 17 | One pencil realizes every permitted pair of real and positive-definite counts under the simple generic count. |
| [Polynomiality of covariance degrees](covariance-polynomial.pdf) | 20 | A proposed generic polynomiality proof and two exact calculations of the disputed table entry. |
| [A direct check of 5289 critical points](score-certificate.pdf) | 7 | Disjoint rational Newton balls give a separate lower bound. Equality uses the geometric proof. |
| [One real critical point](affine-parity.pdf) | 12 | Local uniqueness near a real covariance model implies odd generic degree. |
| [A covariance model and two of its slices](affine-slices.pdf) | 8 | Compute the change in critical count caused by a generic affine normalization. |
| [Logarithmic Voronoi cells of the elliptope](elliptope.pdf) | 14 | Classify which cells in size three can be described by polynomial inequalities. |

### 5. Valuations and rank inequalities

| Paper | Pages | Main question or result |
| --- | ---: | --- |
| [Changing the valued field](field-transfer.pdf) | 9 | Transfer the placed rules from a local existence assumption. Reduce finite determinant data to discrete valuations. |
| [One prime for many matrices](slope-primes.pdf) | 7 | A polynomial bound for a common prime in a two-level problem. Small-prime collisions are explicit. |
| [A random equation on the solutions](random-zeros.pdf) | 15 | One exact Haar probability determines the rank and all the finite Smith factors. |
| [Rank inequalities for evaluation actions](rank-inequalities.pdf) | 8 | A sharp ordinary-rank term in information and Ingleton inequalities. |
| [Three sites beyond field ranks](mixed-ranks.pdf) | 15 | Placements and restricted actions separate finite-ring data from mixtures of field ranks. |
| [One bit beyond field ranks](abelian-separation.pdf) | 11 | An explicit eight-variable abelian entropy vector outside the closed mixed-linear cone. |

## How to weigh the results

- **Directly about three sites.** The [whole-branch theorem](branch-filtrations.pdf#page=1) and [measurement lower bounds](repetition-bounds.pdf#page=9) distinguish access to an action from access to the pooled matrix. The interesting claim is the recovery of a classical invariant under these restrictions. The equivalence of the Hilbert function and value semigroup is an input. See [Némethi, Lemma 4.2.1](https://arxiv.org/pdf/2306.13889#page=12). The tensor interpretation uses the collinear rules in [OpenAI's December 14 preprint](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex). The explicit price formulas can be studied independently.
- **A proposed algorithmic contribution.** The shifted matrix, the central-level identity and the range bound in [the principal partition paper](central-level.pdf) apply classical techniques. Compare [Fujishige on principal partitions](https://www.kurims.kyoto-u.ac.jp/~fujishig/Preprint010208.pdf#page=14), [Bach on separable optimization](https://arxiv.org/pdf/1111.6453#page=100) and [Iwata, Fleischer and Fujishige on submodular minimization](https://arxiv.org/abs/math/0004089). The finite reading algorithm does not provide an efficient way to obtain an evaluation matrix for a general unsolved system.
- **A geometric application.** The [Poincaré paper](delgado-recovery.pdf#page=12) addresses the plane-curve case against arbitrary completely symmetric competitors in [Delgado's problem](https://arxiv.org/pdf/2611.38996#page=42). This goes beyond comparing two plane curves. The general problem is open in these notes. The proof uses the leading tree polynomial, prime-power tests and Delgado's results. The new measurement procedure supplies a different route to the contact data.
- **A reformulation and a proposed extension.** The five-point example combines established formulas. Compare [Eur, Fife, Samper and Seynnaeve](https://arxiv.org/pdf/2011.14182#page=3) and [Briand, Kayser and Weigert](https://arxiv.org/pdf/2606.26281#page=3). The two-endpoint result with coordinate-dependent powers and the inverse questions ask for more. The overlap and genus results compare directly with [Miezaki, Oura, Sakuma and Shinohara, Problem 5.8 and Conjecture 5.12](https://arxiv.org/pdf/2402.06845#page=27).
- **Independent claims requiring review.** The tropical bound comes from a common-kernel construction. Compare [Bihan, Proposition 5.7](https://arxiv.org/pdf/2612.02674#page=13). The positive splitting result addresses cases of [Question 1.2 and the separate Question 1.4](https://arxiv.org/pdf/2402.08410#page=4). The eight-variable inequality concerns the cones in [Khazaei, Section V](https://arxiv.org/pdf/2608.09543#page=6). Each result has a separate argument. The inverse theorem by itself does not imply these applications.
- **The disputed covariance count.** [Sturmfels, Timme and Zwiernik, Table 1](https://arxiv.org/pdf/1909.00566#page=9) report 5,341 for size six and dimension seventeen. The two archived enumerations give 5,289 from a common logarithmic integral on complete quadrics. A [separate smoothing argument](../applications/statistics/indices.pdf#page=146) now gives 5,289 without that integral. It uses the local Milnor fibers of the trace of the adjugate. [Two localization calculations](lab/adjugate_smoothing.py) agree on all intermediate compact incidences through size six. The [Newton certificate](score-certificate.pdf#page=1) proves a matching lower bound. These are research claims for independent review. The calculations do not establish why the table differs.

The comparison with nearby literature is provisional. Priority remains unestablished. No peer review is claimed. The earlier [audit](AUDIT.md) covers the two predecessor papers [Can tensor rank recover the exponents?](recovering-supports.pdf) and [Evaluation tensors at three sites](three-sites.pdf). Use the [proof map](lean/README.md) for the additional work.

## Reproduce the collection

See [the lab instructions](lab/README.md) for Python and Singular and [the Lean instructions](lean/README.md) for proof replays. With TeX Live, latexmk and [the optional book dependency](research-requirements.txt) installed, run the following from this directory.

```sh
python3 -m pip install -r research-requirements.txt
python3 -B research.py check
python3 -B research.py build
python3 -B research.py bundle --out .build/reading
```

The last command creates the combined reader for the two active drafts, a focused volume, a full volume with a navigable index, the standalone Lean files, and archives of the project and study materials. The individual manuscripts retain their own page numbers. The project contains no compiled Mathlib dependency tree.
