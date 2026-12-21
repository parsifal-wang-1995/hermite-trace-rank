# Arithmetic tensor geometry of finite fibers

**[Main paper · Evaluation actions on finite fibers](foundation/evaluation.pdf)**

[Theorem guide](foundation/README.md) · [Statistics chapter](applications/statistics/indices.pdf) · [Applications and examples](applications/README.md) · [Verification](#reproduce-the-current-papers)

A family of polynomial equations can have the same number of solutions on every nearby fiber and still have very different collisions. Which information about a collision is intrinsic to the algebra of the family? How much can we read from a tensor, and how much survives a scalar measurement?

## The common construction

Start with a finite flat algebra $A$ on a disk, with distinct generic solutions labelled by $E$ after splitting. An integral function acts by multiplication on each eigenline in the normalization. Put the input and output of that multiplication at separate sites. If $v_i$ is the column of function values on sheet $i$, the resulting action is

$$
C(A)=\sum_{i\in E} v_i\otimes e_i^*\otimes e_i.
$$

The first leg remembers which functions extend across the collision. For example, for roots $0,t^m$ the allowed pairs of values are exactly those congruent modulo $t^m$. Both the generic algebra and the special fiber are independent of $m$. The order detects $m$.

The external starting points are [Arithmetic tensor geometry](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026) and the [local collinear comparison rules](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L171). The main paper assumes these rules for the placed functional. The classical computations use multiplication, minors and traces directly.

| Measurement | Classical meaning | Where to start |
| --- | --- | --- |
| Integral evaluation action | The split order up to relabelling | [Construction and restriction](foundation/evaluation.pdf#page=2) |
| Scalar readings on every labelled subset at one interior placement and scale | Exactly the projected colengths, equivalently the restricted Smith lists | [Comparison and its inverse](foundation/evaluation.pdf#page=7) |
| Scalar table over the real disk | Exactly the unsigned coordinate valuations of all lattice rows, including zeros | [Tropicalization](foundation/evaluation.pdf#page=145) |
| Add binary tests for a positive coefficient on selected restrictions | Exactly the signed valuations, with a unique minimal generating family up to signs | [Which tests are needed](foundation/evaluation.pdf#page=146) · [Decoder](foundation/signed_lattice.py) |
| One additional row supported on at most $k$ entries per query | All projected contractions on $k$ entries. On general one-variable collisions this determines precisely the order modulo $t^k$ for $2\le k\le n-1$ | [Sharp support bound](foundation/evaluation.pdf#page=152) |
| Append a specified row or stack two orders | Membership and a distance on labelled lattices | [Strictness](foundation/evaluation.pdf#page=8) · [Metric](foundation/evaluation.pdf#page=35) |
| Scale variation and centering | The discriminant and an integral of the multibranch Hilbert function | [Critical curves](foundation/evaluation.pdf#page=18) |

The [three-sheet example](foundation/evaluation.pdf#page=9) separates the first two rows. The roots $(0,t,2t)$ and $(0,t,3t)$ give identical scalar tables and nonisomorphic orders. The same additional row distinguishes them.

## The inverse from small projections

The [marked reconstruction theorem](foundation/evaluation.pdf#page=174) starts with $k\ge2$ residual variables and a degree $d$ tangent cone smooth in projective space. Suppose all $(d-1)^k$ critical points are real and simple with a common pair contact $s$. The ordinary scalar readings and the actual successful two-entry coefficients through **$k+2$ labels** recover the leading configuration. This cutoff is sharp even when the full labelled heights are given. With the heights through order $ds$ one obtains every Morse index. With heights modulo $t^{(k(d-2)+d-1)s}$ one recovers the entire integral action.

The [solver](foundation/ordinary_inverse.py) uses affine determinant ratios and successive interpolation. A [degree-five example](foundation/evaluation.pdf#page=187) separates existence of the proposed heights from recovery of the order. The [exact checks](foundation/check_ordinary_inverse.py) change a single last coefficient while preserving every proper integral projection. See the [statistical results](#real-algebraic-geometry-and-statistics) for arbitrary rates in the simple types and the full quartic family.

## From the action to nonlinear algebra

**[Which orders can be critical points?](foundation/evaluation.pdf#page=160)** For $n\ge5$ suppose every projected Smith list is the corresponding prefix of $0,a,\ldots,(n-2)a$ with one additional entry $(n-2)a/2$, sorted. The stationary order is the kernel of relative differentiation. The original order comes from a gradient exactly when the **second stationary exponent equals $(n-1)a$**. One [full scalar reading](foundation/evaluation.pdf#page=165) of the stationary order suffices. Even all ordinary initial spaces can miss the decision. The [signed test](foundation/evaluation.pdf#page=168) settles the weaker question of whether *some* gradient could give the same observations. [Exact algorithm](foundation/recognition.py) · [Checks](foundation/check_recognition.py).

**[Four measurements of a Milnor algebra](foundation/evaluation.pdf#page=73)** recover the caustic, Maxwell, mixed and pure Stokes multiplicities of a versal deformation. The inputs are the evaluation order on a generic deformation of its equations and three power orders from a quadratic probe. The measurements work at [one positive scale with an error allowance](foundation/evaluation.pdf#page=84). The [classical algorithm](invariants/lab/four_readings.py) uses four trace matrices over the original disk.

For an isolated complex critical germ of Milnor number $\mu$ in $n$ variables, the paper proves

$$
\operatorname{mult}(\mathrm{caustic})\le n\mu(1-\mu^{-1/n}),\qquad
\operatorname{mult}(\mathrm{Maxwell})\ge\binom{\mu-1}{2}.
$$

The [caustic proof](foundation/evaluation.pdf#page=54) addresses the inequality asked in [Vassiliev, p. 2](https://arxiv.org/pdf/1701.03909#page=2). The [sharp Maxwell minimum](foundation/evaluation.pdf#page=63) uses two projections of a polar curve. The [theorem guide](foundation/README.md) gives the equality cases, the precise measurement assumptions, and routes to analytic equivalence, real orientation and higher stationary jets.

**[A real modulus in the height class](foundation/evaluation.pdf#page=94)** links the same construction to individual normal forms. In the $X_{9+k}$ and $J_{10+k}$ series for $k>0$, multiplication specifies a canonical generator of the socle. The centered height in that coordinate recovers a parameter that is absent from the unmarked algebra. The [decoder](foundation/check_socle.py) works directly with two multiplication matrices and the mark.

**[The real central inverse](foundation/evaluation.pdf#page=99)** isolates the remaining sign choices. Fix the Milnor algebra, its centered function class, and the nonsingular quadratic data. At Hessian corank $k$ there are at most $2^k$ real right classes, or $2^{k-2}$ when the mark is nonzero. Both bounds are sharp. The real signs come from the [irreducible factors of a determinant](foundation/evaluation.pdf#page=104). In particular the marked algebra suffices in corank two with nonzero mark.

**[Which gradient line is measured?](foundation/evaluation.pdf#page=111)** For an explicit sequence of plane singularities the integral action along a general gradient line determines the analytic type of the central complex curve. At one exceptional slope the same action is compatible with arbitrarily many independent parameters of that type. The leading critical heights agree and separate every sheet. [A 49-sheet example](foundation/evaluation.pdf#page=123) and [exact computations](foundation/check_plane.py) give the first case. [Three full readings](foundation/evaluation.pdf#page=133) on additional lattices count the remaining right and contact parameters. The [general contact test](foundation/evaluation.pdf#page=124) compares principal ideals of admissible marks.

## Real algebraic geometry and statistics

**[Critical points of linear covariance models](applications/statistics/indices.pdf)** applies the foundation to likelihoods. The [application guide](applications/README.md) links the proofs, solvers and exact examples.

[The simple inverse theorem](applications/statistics/indices.pdf#page=273) gives sharp cutoffs across all real simple types. With all sheets real and simple on the chosen side, the original scalar readings and numerical two-entry tests through four labels recover the labelled Morse indices. Only the first nonzero term of each height difference is needed, with ties marked and the split quadratic ranks specified. With the whole height germs the same observations recover the analytic right class on the original disk, except that $E_8$ can require a fifth label. The table separates known and hidden real forms. The first height and pair orders already [identify the complex type](applications/statistics/indices.pdf#page=274) under the simplicity hypothesis.

| Question | Result |
| --- | --- |
| What changes when the central germ has a continuous modulus? | For the [quartic $X_9$ family](applications/statistics/indices.pdf#page=280) four labels are still sharp for both the indices and the full real right class, including the hidden quartic. The [lower example](applications/statistics/indices.pdf#page=295) uses a fixed positive definite quartic. [Exact checks](invariants/lab/check_quartic_inverse.py). |
| Can the readings determine real Morse indices? | [Four-sheet recovery](applications/statistics/indices.pdf#page=3) at a symmetric collision. In general [exact labelled heights and the separate scalar tables for every stationary jet order](applications/statistics/indices.pdf#page=102) allow unbounded ambiguity in the number of local minima. |
| Can this ambiguity persist at one fixed sample? | [Yes](applications/statistics/indices.pdf#page=192). For $D_6^-$ the same six labelled height germs and all the same separate scalar tables allow **89 right classes and 10 labelled Morse lists**, with zero, one or two minima. The [stationary Smith formulas](foundation/evaluation.pdf#page=134) explain the loss. A [positive test on triples](applications/statistics/indices.pdf#page=199) recovers the class. |
| What if the heights collide at different rates? | For $D_n$, $n\ge5$, [signed recovery](applications/statistics/indices.pdf#page=211) needs three labels for known even rank and sign, and at most one additional four-label test in odd rank. [On one path](applications/statistics/indices.pdf#page=216), all heights are even and every integral triple agrees across zero, yet the minimum count changes by $(n-3)/2$. |
| What happens for $E_6^+,E_7,E_8$? | [The exceptional inverse](applications/statistics/indices.pdf#page=219) gives 7, 24 and 70 possible labelled Morse lists over arbitrary distinct height germs after finite ramification. On [explicit neighborhoods](applications/statistics/indices.pdf#page=225), one extra four-label bit after signed triples recovers the list. [Verified charts](invariants/lab/exceptional_heights.py). At $E_6$ [four labels suffice for the indices](applications/statistics/indices.pdf#page=230) at arbitrary rates, including ties. |
| What do the numerical probe coefficients add? | For $E_6,E_7,E_8$ and arbitrary height germs, [four labels are necessary and sufficient](applications/statistics/indices.pdf#page=250) for the Morse indices. Even [identical integral triples, labelled heights and stationary scalar tables at every order](applications/statistics/indices.pdf#page=267) can leave the minimum count ambiguous. The full class needs four labels at ranks six and seven. At rank eight **one extra sign on five labels** suffices and can be necessary. The [sharp example](applications/statistics/indices.pdf#page=265) is a reversal invisible to every separate stationary scalar table. [Algorithms](invariants/lab/exceptional_coefficients.py). |
| What if the covariance pencil is fixed? | [Sharp real counts and a height inverse](applications/statistics/indices.pdf#page=110). At a full collision with seven slopes at most seven of eleven points can stay real, while the [four complex multiplicities](applications/statistics/indices.pdf#page=121) retain their versal values. |
| How much does full jet control cost? | For $d\le6$ in every dimension the answer is exactly $\binom{k+d}{d}$. The [sextic construction](applications/statistics/indices.pdf#page=184) includes [rational checks](invariants/lab/sextic_design.py) through 924 entries. |
| How general are these models? | In fixed state dimension $k$, [one rational model](applications/statistics/indices.pdf#page=173) with $O_k(M\log(2M))$ diagonal entries realizes every germ through Milnor bound $M$ with its analytic unfoldings, positive samples and an extra positive scale square. [Sharp plane counts](applications/statistics/indices.pdf#page=90) are known here through [ten](applications/statistics/indices.pdf#page=164). The last model covers all three continuous families. |
| How many complex critical points occur globally? | For a general 17-dimensional subspace of symmetric six-by-six matrices, [adjugate smoothing](applications/statistics/indices.pdf#page=146) gives **5,289**. [Sturmfels, Timme and Zwiernik, Table 1](https://arxiv.org/pdf/1909.00566#page=9) report 5,341. The [Newton certificate](invariants/score-certificate.pdf) independently proves a lower bound of 5,289. The discrepancy remains a research claim for review. |

## Reproduce the current papers

Use Python 3.11 in a virtual environment at the repository root. Both PDFs have a linked guide on page one, nested bookmarks and return links in the footer.

```sh
python3 -m pip install -r paper-requirements.txt
python3 -B build_papers.py
python3 -B verify_papers.py --list
python3 -B verify_papers.py action bifurcations
```

Run `python3 -B verify_papers.py` for all computational checks or add `--verbose` for individual results. Use `python3 -B build_papers.py --check` to compare rebuilt PDFs byte for byte when the compiler and fonts match. [Main source](foundation/evaluation.typ) · [Statistics source](applications/statistics/indices.typ) · [Check groups](verify_papers.py).

The [Lean proof map](invariants/lean/README.md) and [verification records](invariants/checks/README.md) identify the formalized statements. They cover selected results. Most geometric proofs are written arguments. These are research drafts and no claim of priority is made.

[Research log](RESEARCH-LOG.md) · [Earlier articles and open questions](invariants/RESEARCH.md) · [Background](BACKGROUND.md) · [Original proof audit](invariants/AUDIT.md)
