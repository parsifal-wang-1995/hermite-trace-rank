# Applications of evaluation actions

[Foundation](../foundation/README.md) · [Technical archive](../invariants/RESEARCH.md)

## 1. Real critical points and statistical models

**[Critical points of linear covariance models](statistics/indices.pdf)** · [Source](statistics/indices.typ) · [Topic index](statistics/indices.pdf#page=374)

The score equations supply a finite algebra. The first variation of its evaluation action gives projected colengths. For a symmetric variance hyperplane collision these detect rectangles among sign directions. Folded Hamming distance then determines the inertia on each real side.

For a simple central singularity, the [table of sharp label cutoffs](statistics/indices.pdf#page=273) gives a common result across all $A,D,E$ types. It separates Morse indices from analytic right equivalence and states exactly when knowing the real form saves a measurement. The observations are defined by the [comparison theorem](../foundation/evaluation.pdf#page=150) and the [conditional coefficient](../foundation/evaluation.pdf#page=292).

### Choose a question

* For **real recovery**, start with the [variance hyperplane](statistics/indices.pdf#page=3), compare the [four-height inverse](statistics/indices.pdf#page=50), then compare ambiguity [in products](statistics/indices.pdf#page=102) and [at one fixed positive sample](statistics/indices.pdf#page=192). For arbitrary height germs see [signed recovery in the D series](statistics/indices.pdf#page=211), [numerical recovery in the exceptional types](statistics/indices.pdf#page=250), [the quartic modulus](statistics/indices.pdf#page=280) and [the ternary cubic modulus](statistics/indices.pdf#page=297).
* For **covariance pencils**, first decide what can vary. The [global inverse](statistics/indices.pdf#page=28) moves both slopes and masses. The [local inverse](statistics/indices.pdf#page=110) holds slopes fixed. The latter recovers the nonreal contacts at the maximal real count.
* For **model construction**, start with [one model for a bounded family](statistics/indices.pdf#page=17). For the [real ternary cubic family](statistics/indices.pdf#page=323), one four-dimensional model with eight variances is optimal. The [optimal size theorem](statistics/indices.pdf#page=368) applies a sharp degree bound to the [gradient quotient](statistics/indices.pdf#page=127). The [sampling theorem](statistics/indices.pdf#page=173) addresses the separate problem of covering many lower sets in fixed coordinates. The [sextic construction](statistics/indices.pdf#page=184) treats the stronger requirement of controlling all coefficients in fixed coordinates.
* For **global enumeration**, the [adjugate calculation](statistics/indices.pdf#page=146) uses general symmetric matrices and a generic sample. Its local corrections only need two ranks at each matrix. The draft obtains **5,289** at size six and dimension seventeen. [Sturmfels, Timme and Zwiernik, Table 1](https://arxiv.org/pdf/1909.00566#page=9) report 5,341. The [Newton certificate](../invariants/score-certificate.pdf) proves the lower bound 5,289 independently. The equality and discrepancy remain research claims for review.

### Results and proof sources

| Question | Result |
| --- | --- |
| [Odd group size, pp. 3–5](statistics/indices.pdf#page=3) | Four-sheet sets through the symmetric branch suffice. An external mark is necessary. |
| [Even group size, pp. 6–10](statistics/indices.pdf#page=6) | Pair and triple data identify the ramified lifts. Four-sheet data identify the symmetric branch and recover all labelled restrictions without a mark. |
| [Discriminant and Morse theory, pp. 11–13](statistics/indices.pdf#page=11) | The Hessian-centered second variation recovers the normalization defect in this family. The real signature bound is sharp for both parities. |
| [Two positive sample paths, pp. 14–15](statistics/indices.pdf#page=14) | In one product model the local scalar hierarchies agree but the absolute alternating counts are 2 and 0. The affine relations in the integral tensors recover the distinction. |
| [Local realization, pp. 17–21](statistics/indices.pdf#page=17) | A fixed rational linear model realizes all analytic unfoldings with prescribed variable and Milnor number bounds, up to a positive square, rescaling and a parameter function. |
| [Ten-coordinate model, pp. 22–24](statistics/indices.pdf#page=22) | A positive rational sample family changes its alternating count from 0 to −2. An adaptive procedure based only on valuation data after rational preprocessing cannot detect the chamber on every input. |
| [Optimal jet designs, pp. 26–27](statistics/indices.pdf#page=26) | The monomial count suffices in every dimension for degrees up to six (proofs on pp. 44–46, 140–145 and 184–191) and in every degree for one state variable. |
| [Pencil inverse, pp. 28–33](statistics/indices.pdf#page=28) | Normalized inverse from all feasible critical directions or from the whole ordered list of height gaps. |
| [Collisions, pp. 34–37](statistics/indices.pdf#page=34) | Gap orders recover the oriented sequence of contacts. A separate equality test on the gaps decides analytic descent. |
| [Sensitivity, pp. 39–40](statistics/indices.pdf#page=39) | Both inverse Jacobians are strictly totally positive for simple feasible configurations. |
| [Size bounds, pp. 41–46](statistics/indices.pdf#page=41) | For fixed dimension the required number of entries grows like the monomial count. The exact quartic construction uses a correction on each pair of axes. |
| [Identical heights, pp. 47–49](statistics/indices.pdf#page=47) | The lowest stationary point changes from a strict local minimum to a saddle despite identical critical values, separate restriction tables and separate trace tables. [Exact test](../invariants/lab/marked_critical.py). |
| [Four real heights, pp. 50–54](statistics/indices.pdf#page=50) | Three real affine classes and an explicit projective equation of degree nine for four distinct values at a $D_4$ singularity. |
| [Analytic descent and recovery, pp. 55–59](statistics/indices.pdf#page=55) | The exact ramification for each class divides twelve. All projected colengths follow from consecutive height orders and the choice of extrema. |
| [Covariance realization and ambiguity, pp. 60–62](statistics/indices.pdf#page=60) | A single ten-variance model realizes all these classes. Even the full stationary height order can coincide. [Calculator](../invariants/lab/four_heights.py) and [independent checks](../invariants/lab/check_four_heights.py). |
| [Minimum model sizes, pp. 63–67](statistics/indices.pdf#page=63) | Five entries suffice for all three four-value classes with moving centers. A single six-entry model includes both real forms of each of $D_4,D_5,D_6$. [Exact constructions](../invariants/lab/minimal_models.py). |
| [The quartic obstruction, pp. 68–73](statistics/indices.pdf#page=68) | The sharp quartic inequality for five entries uses an [exact finite computation](../invariants/lab/quartic_obstruction.py). It distinguishes the two signs of a potential with identical critical action. |
| [All higher D types, pp. 74–80](statistics/indices.pdf#page=74) | For each $m\ge6$ one rational model of $m$ entries realizes both real forms of $D_m$ with all unfoldings. The lower bound is sharp. [Generator and integer interval tests](../invariants/lab/d_models.py). |
| [The A series, p. 81](statistics/indices.pdf#page=81) | A rational pencil with $m$ variances is optimal for unfolding control of $A_m$ for $m\ge4$. The smaller types have explicit exceptions. |
| [Exceptional forms, pp. 82–85](statistics/indices.pdf#page=82) | Exact positive samples for the remaining simple types with 6, 7 and 8 entries. [Rational rank tests](../invariants/lab/exceptional_models.py). |
| [One six-entry model, pp. 86–89](statistics/indices.pdf#page=86) | A single rational linear space realizes every two-variable isolated analytic germ with complex Milnor number at most six, with all its unfoldings. [Interval verification](../invariants/lab/exceptional_centers.py). |
| [Uniform size through eight, pp. 90–95](statistics/indices.pdf#page=90) | One rational model per bound, with sharp minima $4,4,5,5,6,6,7,8$. [Small cases](../invariants/lab/small_universal.py), [larger certificates](../invariants/lab/exceptional_centers.py) and [sample intervals](../invariants/checks/ade-centers.txt). |
| [The first continuous family, pp. 96–101](statistics/indices.pdf#page=96) | A single nine-entry model covers every plane germ of complex Milnor number at most nine, with unfoldings. [Exact path and inverse calculator](../invariants/lab/quartic_family.py). |
| [Unbounded ambiguity, pp. 102–109](statistics/indices.pdf#page=102) | Exact heights and all separate stationary restriction tables allow exponentially different minimum counts in products. [Two certified quartics](../invariants/lab/matched_quartics.py) and a simultaneous generic-rank proof. |
| [Fixed-pencil inverse, pp. 110–118](statistics/indices.pdf#page=110) | A sharp local real count with fixed slopes. At the maximum, real height gaps and a mean in one parity recover the sample on the indicated slice, including the contact tree of the nonreal sheets. |
| [Hidden contacts, pp. 119–120](statistics/indices.pdf#page=119) | Exact real critical positions and heights identify the sample if $2l>m-1$ for $l$ real points and $m$ slopes. [A seven-slope example](../invariants/lab/fixed_pencil.py) attains the obstruction at equality. |
| [Fixed-sample multiplicities, pp. 121–125](statistics/indices.pdf#page=121) | The reduced caustic, Maxwell and both Stokes loci of the fixed pencil have the versal multiplicities, even when there are too few parameters for versality. [Finite certificates](../invariants/lab/pencil_divisors.py). |
| [Cross sampling, pp. 126–139](statistics/indices.pdf#page=126) | A sufficient rule on an entire hyperbolic cross by independent sampling, using $O_k(M\log^k(2M))$ entries. [Rational moment checks](../invariants/lab/cross_design.py). |
| [Quintic jets, pp. 140–145](statistics/indices.pdf#page=140) | The monomial dimension is attained with positive rational baseline samples for every number of variables. [Exact rank tests and rational examples](../invariants/lab/quintic_design.py). |
| [General symmetric models, pp. 146–154](statistics/indices.pdf#page=146) | A separate proof of polynomiality and a calculation of 5,289 at size six and dimension seventeen via the trace of the adjugate. [Two torus actions](../invariants/lab/adjugate_smoothing.py) and [binomial Pfaffians](../invariants/lab/kernel_polynomial.py). |
| [Reflection construction at ten, pp. 155–163](statistics/indices.pdf#page=155) | Eleven rational rows suffice for all analytic unfoldings, including the complete $X_{10}$ and $J_{10}$ families. [Exact intervals and inverse](../invariants/lab/length_ten.py). |
| [Sharp minimum at ten, pp. 164–172](statistics/indices.pdf#page=164) | Ten rational rows suffice. The weighted cubic family needs centers off the reflection axis. [Validated arcs and sample reconstruction](../invariants/lab/weighted_cubic.py). |
| [Separate positive rules, pp. 173–183](statistics/indices.pdf#page=173) | A common set of $O_k(M\log(2M))$ random nodes with positive weights adapted to individual lower sets. [Exact examples](../invariants/lab/lower_sets.py) show why separate weights can be essential. The logarithm is necessary for the stated independent sampling problem. |
| [Sextic jets, pp. 184–191](statistics/indices.pdf#page=184) | The full monomial count suffices in every dimension. An asymmetric perturbation restores the mixed derivatives. [Exact inequalities and examples](../invariants/lab/sextic_design.py) include the complete 924-node system in dimension six. |
| [The real $D_n$ inverse, pp. 192–199](statistics/indices.pdf#page=192) | One fixed sample. Explicit exponential heights leave every separate stationary table unchanged between all the cells. The missing order is recoverable by positive probes on triples. [Foundation formulas](../foundation/evaluation.pdf#page=434). |
| [Labelled Morse indices, pp. 200–202](statistics/indices.pdf#page=200) | A criterion and recursion count the lists separately from the analytic classes. [Enumeration and interval certificates](../invariants/lab/d_inverse.py) cover 25,826 orders and three six-point examples. |
| [The inverse along a disk, pp. 203–210](statistics/indices.pdf#page=203) | Height germs with arbitrary contact orders, including identical pairs. [Contact recursion](../invariants/lab/d_contacts.py) computes both minimal covers, the opposite-side indices and every ordinary colength. [Checks](../invariants/lab/check_d_contacts.py) use independent elimination over rational functions. |
| [Signed recovery, pp. 211–218](statistics/indices.pdf#page=211) | The [decoder](../invariants/lab/d_orientation.py) recovers the complete real inverse from height germs and signed projections. With known sign it needs triples in even rank and at most one extra four-label test in odd rank. The [checks](../invariants/lab/check_d_orientation.py) include both sides of the sharp examples. |
| [Exceptional inverses, pp. 219–229](statistics/indices.pdf#page=219) | Analytic right classes and index lists for arbitrary distinct height germs. On explicit leading coefficient boxes [verified charts](../invariants/lab/exceptional_heights.py) separate the classes by signed projections through four labels. |
| [Arbitrary rates at $E_6$, pp. 230–232](statistics/indices.pdf#page=230) | The height order, the ordinary scalar readings through four labels and six binary answers suffice for every labelled index, even with ties. [Decoder](../invariants/lab/e6_orientation.py) and [exact checks](../invariants/lab/check_e6_orientation.py). |
| [First weighted separation, pp. 233–249](statistics/indices.pdf#page=233) | A colength criterion for curvilinear clusters. Under this condition numerical coefficients on at most four labels, the scalar table and the heights recover the full real right class. [Reconstruction and linear interpolation](../invariants/lab/exceptional_coefficients.py) and [checks](../invariants/lab/check_exceptional_coefficients.py). |
| [All real exceptional arcs, pp. 250–266](statistics/indices.pdf#page=250) | With numerical probe coefficients four labels recover all indices, also at points of corank two on later scales. Four suffice for the real right class through rank seven. At rank eight five are sharp. [Type test](../invariants/lab/exceptional_coefficients.py) and [checks](../invariants/lab/check_exceptional_clusters.py). |
| [Sharpness for all three types, pp. 267–272](statistics/indices.pdf#page=267) | The Morse indices require four labels, even with all integral triples, identical heights and arbitrary rational row probes on every stationary order. [Exact conjugate series](../invariants/lab/check_exceptional_triples.py) through order 47 at $E_6$. |
| [The simple real inverse, pp. 273–279](statistics/indices.pdf#page=273) | Exact cutoffs for all real simple singularities and descent to the original parameter. The hidden-form obstruction in every $D_n$ rank from five onward survives a preassigned countable coefficient field. [Rational checks](../invariants/lab/check_simple.py). |
| [The quartic inverse, pp. 280–296](statistics/indices.pdf#page=280) | A continuous modulus in two residual variables. Four labels are necessary and sufficient for the indices and right class throughout $X_9$. [Symbolic checks](../invariants/lab/check_quartic_inverse.py) cover the two-position charts, residual coefficients and lower example. |
| [The ternary cubic inverse, pp. 297–317](statistics/indices.pdf#page=297) | At $P_8$ the exact cutoff is five for indices and analytic right equivalence, allowing arbitrary contact orders and a hidden real form. An exterior label gives measurements in the kernel plane at $D_4,D_5,E_6$. [Complementary tests](statistics/indices.pdf#page=315) recover the last Hessian sign. |
| [A nested obstruction, pp. 318–322](statistics/indices.pdf#page=318) | Two arcs with identical height germs and integral orders on every four-set, with an $E_6$ and an $A_2$ cluster at first separation. All separate stationary scalar tables agree. [Exact lifting and tests](../invariants/lab/check_cubic_inverse.py) with optional CSV output. |
| [An optimal ternary cubic model, pp. 323–328](statistics/indices.pdf#page=323) | A rational space of eight variances realizes every real $P_8$ class. Analytic sample changes span the full deformation space. The [center solver](../invariants/lab/ternary_cubic.py) also verifies the sign and jet certificates. |
| [Odd ternary cubics, pp. 329–340](statistics/indices.pdf#page=329) | Three possible index lists, exact conditions for analytic extension and two binary tests on five labels. The [solver](../invariants/lab/odd_cubic.py) accepts ordered nonnegative heights or just their orders and gap orders. |
| [Eight rational heights, pp. 341–343](statistics/indices.pdf#page=341) | Three real embeddings of one degree-nine field. Even the central cubic forms differ over the complex numbers. [Exact certificates](../invariants/lab/check_odd_cubic.py). |
| [A given central form, pp. 344–348](statistics/indices.pdf#page=344) | A signed Hessian invariant orders the three real flexes. It selects the class when all normalized magnitudes stay nonzero and at least two have different limits. A fixed central cubic can still require one five-label bit. |
| [Heights and bits, pp. 349–351](statistics/indices.pdf#page=349) | Prepare the two tests without any preliminary scalar readings. The [decision procedure](../invariants/lab/odd_cubic.py) allows a list of candidate names restricted by prior knowledge. |
| [Optimal decision trees, pp. 352–356](statistics/indices.pdf#page=352) | On the certified height boxes count all positive two-entry comparisons, including triples. The [search](../invariants/lab/exceptional_search.py) attains the minimum worst depth and mean depth simultaneously. |
| [General symmetric models, pp. 357–361](statistics/indices.pdf#page=357) | Matrix size linear in the Milnor bound with positive diagonal samples. For all degree-$d$ jets and general positive definite samples the optimal growth is $d^{k/2}$ in fixed dimension $k\ge2$. |
| [The plane minimum, pp. 362–367](statistics/indices.pdf#page=362) | Matrix size exactly $d+1$ for general symmetric samples. A path at even sizes and a cycle at odd sizes give rank and positivity simultaneously. [Exact checks](../invariants/lab/check_symmetric_jets.py). |
| [The optimal growth rates, pp. 368–371](statistics/indices.pdf#page=368) | With $k\ge2$ fixed, $\Theta_k(M)$ for a diagonal covariance model and $\Theta_k(\sqrt M)$ for general symmetric covariances and samples. Only the positive scale square is added. |
| [Two real signs at size nine, pp. 372–373](statistics/indices.pdf#page=372) | Two positive rational samples realize both signs of $A_{27}$ with a positive transverse square. [Exact solver and determinant check](../invariants/lab/plane_sample.py). |

### General symmetric covariance models

The entries of the sample and the entries of the covariance matrix play different roles. For the [linear bound in the Milnor number](statistics/indices.pdf#page=361), the covariance space has a rational basis of generally noncommuting matrices. The sample stays diagonal with a fixed choice of variable entries. Changing the local coordinates first gives [linear growth even for diagonal covariance matrices](statistics/indices.pdf#page=368). The improvement to square-root growth with general samples in at least two variables uses their full symmetric variation space. In the [full jet problem](statistics/indices.pdf#page=358) all symmetric sample variations are allowed.

```sh
python3 -B invariants/lab/plane_sample.py --json Plane-A27.json
python3 -B invariants/lab/symmetric_jets.py 3 --json Four-by-four.json
python3 -B invariants/lab/tree_jets.py 3 6 --json Three-variable-jets.json
python3 -B invariants/lab/diagonal_samples.py 3 10 --json Ten-diagonal-samples.json
```

The first file contains the two directions $A,B$ for the three-dimensional space spanned by $I,A,B$ and two actual positive sample matrices. Use $r(I+X A+Y B)$ with $X=\epsilon x$, $Y=\epsilon(y+x^2+x^7)$ in the local calculation. The [verifier](../invariants/lab/plane_sample.py) checks both the linear system and an independent determinant expansion in a length-45 quotient. No floating-point comparison is used.

The [plane jet solver](../invariants/lab/symmetric_jets.py) writes the two rational matrices $A,B$ and the diagonal of the normalized sample $W$. Use covariances $r(I+xA+yB)$ and data $nW$. The function `fit` takes a rational polynomial and returns a positive factor and the actual symmetric sample for that scaled jet. It solves a square system and tests positive definiteness by leading principal minors. For larger sizes numerical proposals undergo exact rational verification. A failed finite search would not refute the existence proof.

The [tree file](../invariants/lab/tree_jets.py) records the edge to each vertex after the root as its parent, zero-based state label and side. Strengths multiply the blocks on [page 486 of the foundation](../foundation/evaluation.pdf#page=486) after division by 25. A vertex mass is shared equally among its block coordinates in $W$. With the [extra arm](../invariants/lab/diagonal_samples.py) the exported reflection vectors act in list order on the distinguished coordinates of the original blocks. If $Q$ is their composite, use $Q^T A_i Q$ and vary the listed zero-based diagonal entries, preserving their sum. The certificate uses all lower sets of the indicated cardinality.

### Replaying the inverse problems

For the odd inverse the input to `plan` is the list of four ordered nonnegative magnitudes. For example, run the following from the repository root.

```sh
PYTHONPATH=invariants/lab python3 -B - <<'PY'
from odd_cubic import plan, t
decision = plan([t**6, t**6+t**7, t**3, 2*t**3])
print(decision.ramification, decision.queries())
for answer in (False, True):
    family, indices = decision.select([answer])
    print(answer, family.name, indices)
PY
```

This case uses one test on labels $(2,-2,4,1,3)$ after cubic ramification. The row has two nonzero entries on the final two labels, with exponents nine and five. A positive coefficient selects Both. The [foundation solver](../foundation/README.md#14-an-action-on-the-solutions-of-an-inverse-problem) gives the corresponding algebraic construction for fixed values.

For the exceptional classes the following commands first certify the charts and build all decision trees, then inspect a partial path and replay the complete example on [page 356](statistics/indices.pdf#page=356).

```sh
python3 -B invariants/lab/exceptional_heights.py --csv Exceptional-inverses.csv --decisions Exceptional-decisions.json
python3 -B invariants/lab/exceptional_search.py Exceptional-decisions.json --type E8 --answers 110
python3 -B invariants/lab/exceptional_search.py Exceptional-decisions.json --type E8 --chart 643
```

The first query on the default $E_8$ tree uses the six labels $3,4,5,6,7,8$ and tests positive membership on entries 3 and 5 at exponent eight. A one records success, a zero failure. The default tree uses six labels twice, then at most four. With `--width 6-once` the first comparison uses six and all later comparisons use at most five. The alternatives `--width 4` and `--width 5` never exceed that width. For `--type E6` use the positive central form and its specified box. Both `E6` and `E7` default to four labels. These optima concern recovery of the right class from the specified tests in the certified boxes.

To reproduce the two statistical centers in the five-label example, run from the repository root

```sh
python3 -B invariants/lab/ternary_cubic.py --hesse=-2 --csv Hesse-minus2.csv
python3 -B invariants/lab/ternary_cubic.py --hesse=0 --csv Hesse-zero.csv
python3 -B invariants/lab/check_cubic_inverse.py --csv Cubic-inverse.csv
```

The first two commands print exact algebraic center descriptions and export decimal approximations of the positive samples. The last exports rational coefficients of the two scaled polynomial families in a shared root basis. These files concern different coordinates. The passage between the unfoldings is the local analytic existence argument on [page 328](statistics/indices.pdf#page=328).

The following small cases use the base parameter for valuations. The two middle columns refer to different measurements. The first uses the original order and the second lowers each column order by half its Hessian determinant order.

| First group size | Local sheets | Discriminant valuation | Centered second variation at the midpoint | Alternating Morse count |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 4 | 8 | 4 | −2 |
| 4 | 11 | 27 | 12 | −3 |
| 5 | 16 | 64 | 32 | 6 |
| 6 | 42 | 170 | 80 | 10 |

The underlying statistical arguments form three parts of a single story.

1. [Separated samples](../invariants/morse-recovery.pdf) realize polar coefficients by counting real critical points by index. Placement enters in a separate inverse problem.
2. [Moving the sample](../invariants/real-spectrum.pdf) uses simple branching to interpolate real counts. Comparing two evaluation orders distinguishes genuine branching from projection artifacts.
3. [Variance hyperplanes](../invariants/variance-modes.pdf) give sharp bounds by root counting and inertia. The symmetric collision supplies the germ for the application above.

### Sharp initial sizes and examples

For each bound in the table one rational three-dimensional model realizes all real analytic germs in two variables with isolated complex critical point through that Milnor number, including analytic unfoldings. The center and the positive sample may vary. The equivalence preserves the base and allows a parameter function and an extra positive square.

| Milnor bound | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum number of entries | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 8 | 9 | 10 |

[At ten](statistics/indices.pdf#page=164) the count is sharp even with the profile scale held fixed. The new quartic family is the first to have a nonzero centered height class. The [canonical socle generator](../foundation/evaluation.pdf#page=394) gives a signed real coordinate for that class. For example, run `python3 -B invariants/lab/length_ten.py --ten pn 3/7` for the original positive samples of a profile equivalent to $y^4-x^2 y^2+(3/7)x^5$.

The [ninth case](statistics/indices.pdf#page=96) covers the real modulus of every binary quartic with distinct complex projective roots. Run the following from the repository root to obtain the seven-entry and ten-entry models for the two signs of the D series, the recorded sample enclosures, and the center for $-(x^4-8x^2y^2+y^4)$. The last command gives enclosures of the ten variances for $x^3-y^6$. It uses Python-FLINT from the root requirements.

```sh
python3 -B invariants/lab/d_models.py 7 10
python3 -B invariants/lab/exceptional_centers.py --samples
python3 -B invariants/lab/quartic_family.py four -4
python3 -B invariants/lab/weighted_cubic.py --target 1 0 0 -1
```

### Try the pencil inverse

Run from the repository root with the paper dependencies installed.

```sh
python3 -B invariants/lab/pencil_solver.py locations -0.5 0 0.5
python3 -B invariants/lab/pencil_solver.py heights 0.1 0.1 0.2 0.2
python3 -B invariants/lab/pencil_solver.py heights 0.003 0.01 0.01 0.003 --groups 1 2 2 1
```

The first experiment returns the three slopes −1, 0, 1 and sample fractions 3/22, 8/11, 3/22 up to rounding. The second specifies three equal minima and two intervening saddles. The last varies the multiplicities. Heights are differences of the negative log likelihood profile in the normalization on page 28. The output masses are fractions of the total sample. The [numerical checks](../invariants/lab/check_pencil_solver.py) recompute the original score and test sensitivity. These residuals are not certified error bounds.

## 2. Curve singularities

[Branch filtrations](../invariants/branch-filtrations.pdf) and [copy budgets](../invariants/repetition-bounds.pdf) study the same order when entire branches must be queried together. The extra input is the partition into branches.

## 3. Sparse systems and other work

[Marked supports](../invariants/recovering-supports.pdf) uses coefficient deformations. The characteristic-zero rank criterion also follows from component counts and classical multiplication rank. [Real sign tests](../invariants/orthant-degree.pdf) and [binary determinants](../invariants/lab/binary_interval.py) remain independent studies. No dependency on the comparison theorem is asserted.

## Reproduction

Use the [root build instructions](../README.md#reproduce-the-current-papers). The [odd decoder](../invariants/lab/anchored_indices.py), [even decoder and centered Smith orders](../invariants/lab/centered_collision.py) and [two-path calculation](../invariants/lab/morse_separation.py) use exact arithmetic. For the slower 64- and 163-sheet tests, run `python3 -B invariants/lab/centered_collision.py --extended`.

The [quartic check](../invariants/lab/quartic_design.py) verifies the sign inequalities symbolically and solves rational systems in dimensions two through eight. The [jet and orientation example](../invariants/lab/covariance_jets.py) computes exact rational baseline samples, expands the profiled likelihood and checks the four real directions. The scripts check finite cases. The real critical curve and recovery arguments in the chapter are written proofs. The [Lean development](../invariants/lean/DegreeInvariants/CubeRecovery.lean) covers a related combinatorial inverse for projective signs.
