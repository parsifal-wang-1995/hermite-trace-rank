# Research log

The entries below follow the investigation in chronological order. For the current statements use the [foundation theorem index](foundation/README.md) and [applications guide](applications/README.md). Later results can settle questions recorded as open in earlier entries.

## 21 December 2026 · Real structure and critical orders

The starting point is [the two-path example](applications/statistics/indices.pdf#page=14). It has identical scalar restriction data and distinct absolute local degrees. The goal is to identify exactly what real data close the gap, and how often these phenomena arise in actual statistical models.

| Investigation | Test or obstruction | Status |
| --- | --- | --- |
| Orientation of the trace dual | Can one recover a sign relation at the conductor using positive row tests? | [Written proof and tests](foundation/evaluation.pdf#page=170) |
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

### Marked critical algebras, one arc and a joint comparison

[Theorems L and M](foundation/evaluation.pdf#page=330) compare the integral evaluation action with analytic right equivalence. The classical marked Milnor algebra criterion for a single complex germ and the comparison with critical charts are cited separately. The relative argument lifts a specified isomorphism by conormal injectivity and a flow. In several parameters the full centered polynomial identity plus one arc with distinct generic heights is enough. The sensitivity to a change of order is visible on the trace lattices over the original parameter disk.

The [ten-variance counterexample](applications/statistics/indices.pdf#page=47) gives two rational central samples with algebraic analytic lifts. The four critical values match exactly by an invertible system of nine equations. The [exact check](invariants/lab/marked_critical.py) verifies the two weight systems, Hessian signs, Jacobians, lifted rational objective and score equations through degree 11, and all 15 projected colengths in both sets of coordinates. The trace colengths are 23 separately and 22 after stacking. The degree-11 check supplements the analytic existence proof. Neither it nor the classification theorem is covered by the current formal verification.

### A positive-scale metric

[Theorem N](foundation/evaluation.pdf#page=335) develops the joint comparison into a metric on row modules. Its proof uses the interaction between row inclusion and the moving coordinate kernels, distinct from the earlier comparison of column subsets. The ordinary upper-valuation metric construction is classical. The Smith comparison gives sharp uniform constants and identifies the completion of the space of split orders.

The [exhaustive test](foundation/check_metric.py) uses all submodules containing the unit at depth three on three labels over the residue fields of sizes two and three. It checks 666 and 2,850 unordered pairs at each of three scales. The optimizer comes from the permutation formula reduced to a triangle by symmetry. Rational square-root enclosures and exact cancellation certify the comparisons. The [same-height example](applications/statistics/indices.pdf#page=49) has maximum midpoint distance one third at a specified scale.

### Formal checks of the metric argument

[JointMetric.lean](invariants/lean/DegreeInvariants/JointMetric.lean) adds 17 selected declarations. They include joint submodularity at a finite-dimensional threshold, sums with nonnegative weights, passage to the infimum, comparison of optimal prices, estimates from the two constant-price slices, the metric properties and contraction under a common join. The identification with the analytic price expression and the large-scale asymptotic remain written arguments.

The [updated verification](invariants/checks/README.md) covers all 560 selected declarations, 401 modules for each of the two replays, 75,717 declarations in the Nanoda dependency closure, and all 33 Mathlib-only files. A [reproduction script](invariants/lean/verify_standalone.py) excludes the compiled project library from the import path for each standalone check.

### Finite height data and full Morse indices

[Pages 340–353](foundation/evaluation.pdf#page=340) treat the critical order as input. The kernel of relative differentiation supplies all stationary values. The inverse Jacobian gives the exact conductor at any jet order. A linear matrix in the residue of the mark tests whether the state gradient generates the entire ideal. Its signed Smith blocks recover the integer Morse indices, including on ramified real branches.

The conductor itself becomes invisible to all indices at rank five and higher. The rank-four counterexample has four real sheets with distinct critical values and exchanges the minimum and maximum. The proof uses the symmetric residue pairing to show that a conductor change acts nilpotently on the central equations. The final real criterion keeps only the determinant factors that change a requested index. It presupposes the mark generates. The product theorem is conditional on knowing the factor labels and the real root orders.

[Exact checks](foundation/check_heights.py) compare 64 univariate conductors with independent Hermite interpolation through jet degree three, compute column deletions on multivariate cones up to 16 sheets, and compare the mixed Smith calculation with eight Sturm counts. These tests are separate from the Lean material on the metric.

### The four-value inverse at a real D4 point

The [four-point calculation](applications/statistics/indices.pdf#page=50) identifies the affine relation from a reciprocal-square equation. The affine inverse over the complex numbers is projective of degree nine. The count after choosing cubic coordinates agrees with the classical degree 162 of the Lyashko–Looijenga covering. The possible Morse counts are classical. Here the additional questions concern prescribed analytic heights, the least ramification, exact orders and statistical realization.

The [descent test](applications/statistics/indices.pdf#page=56) permits identical saddle heights. It separates the analytic potential from its individual sheets. When all three consecutive gaps have order three, the ordinary and centered scalar tables coincide across the three real answers. Even the entire stationary height order coincides when the leading heights are distinct and the outside gaps differ.

The [independent check](invariants/lab/check_four_heights.py) covers the symbolic cubic identities, 125 ninth-degree inverse fibers, 3,000 classes under parameter reversal, and all projected minors of 204 rational families. The proofs for arbitrary analytic arcs and the statistical realization are written arguments. This calculation assumes an isolated four-point collision of corank two with all four points simple and real on the specified side.

### Minimum variance counts for D4, D5 and D6

[Pages 63–73](applications/statistics/indices.pdf#page=63) use centered sample moments to separate the full jet problem from local realization up to right equivalence. A single five-variance model attains both real cubic types at two centers. Six entries are needed for both types at one center. With moving centers one rational six-entry model realizes both signs in each of the three degrees, including arbitrary analytic unfoldings. The [central sample calculations](invariants/lab/minimal_models.py) verify the moment identities, positivity and simple parameter zeros by exact root counts.

The [quartic lower bound](applications/statistics/indices.pdf#page=68) is computer-assisted. The [certificate](invariants/lab/quartic_obstruction.py) constructs the projection factors and checks 352 open cells. The 74 with five distinct real nodes are disjoint from the 100 with negative target. The singular parameter chart, reducible conics and repeated nodes are treated separately in the text. This proof uses SymPy rational polynomial arithmetic, not Lean. The equality case has a triple linear factor in the cubic.

A five-sheet family and its negative have identical integral critical algebras and the same Hessian determinants. Their minimum variance counts differ. This obstruction concerns positive data in linear diagonal covariance models. It does not bound general covariance models.

### Optimal unfolding size throughout the A and D series

The [existence proof](applications/statistics/indices.pdf#page=74) combines the pencil inverse with a bound on the middle group mass from arcsine quadrature. A moment differential separates the middle group and moves it away from the mean. A double zero in a single derivative then yields two centers of opposite sign in a common rational model. The parameter lower bound applies to the entire unfolding problem. For higher types it gives no lower bound of that size on a single germ considered in isolation.

The [model search](invariants/lab/d_models.py) uses mpmath for candidates. It verifies rational brackets using integer interval arithmetic with directed rounding, independently of the search recurrence. Both signs passed for each size 7 through 24. The seven-entry example is verified without numerical search. The [pencil corollary](applications/statistics/indices.pdf#page=81) treats the A series by the same coefficient equation.

### The exceptional types and uniform realization through length six

[Pages 82–89](applications/statistics/indices.pdf#page=82) give a rational six-entry model for every two-variable real analytic germ through complex Milnor number six. The center and sample vary. Realization is up to the parameter-preserving equivalence specified in the theorem. The argument uses six separate centers for the two transverse signs of the seventh power and the two real forms of each of D6 and E6. The lower types follow by deformation. The six-entry lower bound concerns all analytic unfoldings.

For the exceptional cases the [algebraic witnesses](invariants/lab/exceptional_models.py) are checked by exact rational minors after a change of columns. The [interval proof](invariants/lab/exceptional_centers.py) also checks rational node sets for the E7 and E8 cases at seven and eight entries. It encloses all eight solutions by contraction, with derivative norm below $10^{-26}$ and displacement below $10^{-61}$ in boxes of radius $10^{-36}$. The same boxes certify the strict signs and the unfolding ranks. These are computer-assisted arguments outside the Lean scope.

### Exact initial uniform sizes in two state variables

The [uniform theorem](applications/statistics/indices.pdf#page=90) now covers every bound from one through eight. Each bound has a single rational three-dimensional model, with the positive central configuration permitted to vary. The sequence of least sizes is $4,4,5,5,6,6,7,8$. Both transverse signs are required. [The four- and five-entry calculations](invariants/lab/small_universal.py) verify the scalar polynomial claims. In the seven- and eight-entry models the [interval argument](invariants/lab/exceptional_centers.py) checks twelve more centers, covering all types of those lengths. The script also reproduces the first eight enclosures. The [saved output](invariants/checks/ade-centers.txt) includes the observed diagonal entries in the original coordinates.

The first parameterized case beyond this table is the binary quartic with four distinct projective roots. A finite list of isolated centers no longer gives uniform coverage of every analytic class.

### The first continuous family and the ninth uniform minimum

[Pages 96–101](applications/statistics/indices.pdf#page=96) prove the uniform minimum is nine at Milnor bound nine. In one rational model, a path of positive samples gives even binary quartics with all real projective root types and every nonsingular real modulus. Two polynomial tests certify the last even and odd directions of the critical quotient along that path. Seven additional center certificates give the four pairs of signs for the tenth power with a transverse square, the two D9 forms and an E8 center. The lower bound already follows from arbitrary D9 unfolding control.

The [path verifier](invariants/lab/quartic_family.py) uses exact rational function arithmetic and Descartes variations. It includes a bisection routine for the three covering charts. The [27 center reports](invariants/checks/ade-centers.txt) include the seven additional boxes. An exploratory numerical search initially dropped a fifth power in a tenth-order coefficient. The interval program rejected a proposed sign. The corrected search provided another center and the independent full Taylor expansion certified all seven. No search output is used as a proof of a sign.

### How much ambiguity survives every stationary order

[Pages 102–109](applications/statistics/indices.pdf#page=102) use the nine-entry model in the inverse direction. One critical point of a limiting quartic escapes to infinity. Taking opposite sides and opposite signs matches an open set of heights in two different real chambers. The [independent rational certificate](invariants/lab/matched_quartics.py) gives an explicit pair for the ordinary and centered tables. It checks the two intermediate value arguments, two contractions in 27 variables, and every affine triple.

For $r$ blocks, arbitrary subsets can mix coordinates. Full symmetric monodromy gives simultaneous generic ranks for every subset and all orders of stationary interpolation. Exact matched values and those separate scalar observations then permit $2^{r-j}$ local minima and absolute alternating count $3^j$ for each $0\le j\le r$. The generic choice is an existence argument. The explicit pair alone does not certify these countably many ranks.

## 21 December 2026 · Generic gradient lines and bifurcation multiplicities

[Theorems V–Y](foundation/evaluation.pdf#page=354) tie the evaluation action to the caustic, the Maxwell set and generalized Stokes relations. A generic linear perturbation preserves both Hessian orders and pair contacts from a generic versal perturbation. The first two multiplicities follow from full and pair colengths. Linear combinations of columns on the versal line handle the remaining relations.

The [inequality asked by Vassiliev](https://arxiv.org/pdf/1701.03909#page=2) follows from differentiating a generic inverse branch with respect to its direction. An integrability argument gives the stronger per-sheet bound $n-\operatorname{lct}(\nabla f)$. The classical threshold estimates then give $C(f)\le n\mu(1-\mu^{-1/n})$, with equality exactly for an isolated initial homogeneous part.

The equal Maxwell counts for the simple types suggested comparing two parameters on the same polar curve. The change of projection expresses the difference from $\binom{\mu-1}{2}$ through a height discriminant. [Pages 365–366](foundation/evaluation.pdf#page=365) use interpolation on triples to control that difference, including closer groups of sheets. This proves the lower bound and gives all equality cases. The [resultant check](invariants/lab/bifurcation.py) computes 15 gradient lines and 10 polar projections with exact rational coefficients. These checks do not resolve priority.

### All Pham exponents

[Pages 368–372](foundation/evaluation.pdf#page=368) reduce generic linear relations to the first character with nonzero weighted sum. For four labels the only possible first weights come from one coordinate or two, with the same coordinate allowed twice. Counting the first nonconstant coordinate gives a formula for all derivative exponents without enumerating quadruples.

The [calculator](invariants/lab/pham_stokes.py) reproduced 199 one-variable and 231 odd two-variable formulas from [Vassiliev, Theorems 3–5](https://arxiv.org/pdf/1701.03909#page=3). Direct cyclotomic arithmetic checked all weight thresholds on 32 grids with 121,489 relations up to symmetry. The [Sylvester matrix check](invariants/lab/stokes_resultants.py) independently obtained the same answers on seven explicit perturbations. It avoids expanding the entire discriminant by extracting powers of the parameter from dependent rows.

### From a single special algebra to all four loci

[Pages 373–379](foundation/evaluation.pdf#page=373) start with a presentation of the Milnor algebra. The implicit change of direction preserves the leading spaces on every labelled subset. An identity for signed products preserves the mixed and pure contractions as well. This yields the four multiplicities from the full first variations of four constructed actions. The conclusion concerns multiplicities. Analytic recovery in Theorem L still requires a mark.

The [trace implementation](invariants/lab/four_readings.py) lifts the state multiplication matrices one coefficient at a time. It checks the same formulas in several presentations and detects the exceptional case of a linear probe on a rectangle. Direct rational-function elimination on the largest symbolic matrix was slow. Extracting powers according to the entry orders before the determinant expansion made the full five-parameter test at length four feasible.

[Pages 380–383](foundation/evaluation.pdf#page=380) address the [Newton diagram question on page 3](https://arxiv.org/pdf/1701.03909#page=3) by a finite rank formula over a rational function field. A separate argument gives a closed formula on the homogeneous simplex. The [diagram program](invariants/lab/newton_bifurcation.py) checks five Hilbert function plateaus and four exact pair-sum eliminations. These tests cover small examples. Large symbolic inputs can be costly.

### Local inverses with the slopes fixed

[Pages 110–120](applications/statistics/indices.pdf#page=110) hold the pencil fixed and vary only the normalized sample. For a collision of multiplicity $\mu$ let $r=\min(m-1,\mu)$ with $m$ slopes. The maximum real count is $r+((\mu-r)\bmod 2)$. A complete homogeneous polynomial controls the last interpolation constraint. A power sum argument rules out multiple nonreal leading roots at the maximum.

Real gaps, with the mean position when the maximum is $r$, give a local inverse on a transverse sample slice. This is the whole normalized space for $\mu\ge m-1$. Gap orders also recover the nonreal contacts. At lower counts a Hermite interpolation threshold determines when the real positions and heights specify the sample. [Exact checks](invariants/lab/fixed_pencil.py) include 78,696 contact inversions, 1,353 residual polynomials and the seven-slope obstruction at the threshold.

### Positive scales and sample restrictions

[Pages 384–386](foundation/evaluation.pdf#page=384) give a single-scale version of the four measurements, with absolute error tolerance, and a criterion for pulling the four loci back to a smaller family without adding divisor multiplicities. The proof uses only quotients of length at most eight even when the full critical algebra is much larger.

[Pages 121–125](applications/statistics/indices.pdf#page=121) apply this to fixed covariance pencils. At every isolated positive collision all four reduced complex multiplicities equal the versal ones, even for a growing deficit of sample parameters. The seven small cases use weighted initial equations and a squarefree degree check modulo 10009. The [certificate](invariants/lab/pencil_divisors.py) uses only Python integers for the proof. Two additional nodes per case were checked independently with resultants. An exploratory vectorized implementation gave the same seven degrees.

### Stationary values beyond first derivatives

[Pages 387–393](foundation/evaluation.pdf#page=387) extend the stationary order comparison using the relative de Rham complex on successive thickenings. The height discriminant has a holomorphic residual factor after dividing out the indicated power of the position discriminant. A real signed sum restricts the order of that factor further than the complex interpolation argument alone. The [verifier](invariants/lab/jet_contacts.py) computes five extremal triples by rational linear algebra and checks all their derivatives. Sharpness is proved through jet order three. The general estimates continue to apply beyond it.

### Uniform realization with almost linear growth

[Pages 126–139](applications/statistics/indices.pdf#page=126) replace full Taylor matching by the quotient by $\mathfrak m J(f)^2$. Diagonal scaling brings its basis into one hyperbolic cross. The positive moment rule needs to control the Dirichlet mean of the actual empirical distribution of the nodes. A boundary estimate for the product arcsine law and different degrees for different terms of the random convex combination give $O_k(M\log^k(2M))$ entries in one rational model, including all unfoldings at the identity. The lower bound is $M$. Whether the logarithms can be removed remains open in this argument.

The [exact program](invariants/lab/cross_design.py) verifies four rational cross designs in dimensions two through four. It also solves the projected matching equations for a rotated length-six critical point. The probabilistic existence proof supplies the asymptotic result independently of the examples.

### Sharp quintic control

[Pages 140–145](applications/statistics/indices.pdf#page=140) reach the full jet dimension bound in degree five for every number of state variables. A central configuration of four corners and six hexagon vertices loses one cubic condition. Moving the antipodal pairs together restores rank to first order. Prescribed axis velocities prevent a singular mass correction at the fifth point. The larger support blocks are introduced last.

The [verification](invariants/lab/quintic_design.py) checks the exact local determinants and the all-dimension inequalities. It also reconstructs the original moment systems after rational rounding in dimensions two through six, with 21, 56, 126, 252 and 462 nodes respectively. Exploratory choices with the final parameter too large gave a negative axis weight. The proof fixes each preceding scale before taking the next one sufficiently small. The five checked examples all pass with the values stated on page 145.

### Independent calculation of the disputed covariance degree

[Pages 146–154](applications/statistics/indices.pdf#page=146) replace the logarithmic integral on complete quadrics by smoothing the trace of the adjugate. A weighted homogeneous normal slice makes its local Milnor fiber Euler characteristic depend on the kernel dimension and one radical dimension. Both are available from one capped Smith measurement. The global count is unchanged if these ranks are taken by ordinary linear algebra.

[Two localization methods](invariants/lab/adjugate_smoothing.py) agree on all compact incidence numbers through matrix size six. At size six and dimension seventeen the degree is 5,289. This is the only disagreement with the 50 covariance entries of [Sturmfels, Timme and Zwiernik, Table 1](https://arxiv.org/pdf/1909.00566#page=9). The exact solver data were rechecked with [the integer Newton verifier](invariants/lab/certify_scores.py), giving 5,289 disjoint simple solutions for one rational instance. This last check alone certifies a lower bound. The [binomial Pfaffian calculation](invariants/lab/kernel_polynomial.py) compares 277 coefficient integrals in the polynomiality proof with Grassmannian localization.

### Reading and verification

The two active manuscripts now have guides, grouped bookmarks, internal page references and a return link on each page. The [verification runner](verify_papers.py) groups the 38 computation commands by question. All passed in the initial combined run. The full research bundle now includes both Typst sources, both PDFs, the build and check programs, and four earlier studies linked from the application guide. It checks local links inside both ZIP files. A fresh extraction passed the byte comparison for both manuscripts and the archive checks.

### What remains of a height at the special fiber

[The reconstruction theorem](foundation/evaluation.pdf#page=394) treats the real series $X_{9+k}$ and $J_{10+k}$ for positive $k$. In each case the unmarked Milnor algebra is independent of the magnitude of the last coefficient. Its multiplication nevertheless singles out a canonical socle generator. The centered height class in that coordinate recovers the full real normal form within the two series. The input can be obtained by reducing the lattice and the height mark of a generically simple splitting. The [rational decoder](foundation/check_socle.py) recovered the signs and modulus in 60 examples after nonlinear generator changes and a change of basis. The proof uses the two multiplication tables for arbitrary $k$.

[One eleven-entry model](applications/statistics/indices.pdf#page=155) realizes every analytic plane germ of Milnor number at most ten, with all unfoldings, preserving the objective scale of page 18. The fifth coefficient at a double line is essential in this convention. Two arcs on each of two intervals cover all its positive magnitudes and both quartic signs. Near a different crossing, factoring off a simple real root gives a local inverse for every weighted cubic. The [interval and polynomial verifier](invariants/lab/length_ten.py) checks the paths and includes an inverse for $X_{10}$. The [center reports](invariants/checks/ade-centers.txt) include the four additional A and D boxes. At this stage the bounds differed by one at ten. The lower bound uses the number of sample directions.

### The sharp minimum at length ten

[The ten-entry construction](applications/statistics/indices.pdf#page=164) keeps four singleton rows and three reflected pairs. The quotient of a symmetric weighted cubic needs four odd directions, so the seven-group argument on the axis cannot realize the entire unfolding. The solution uses a moving center and slope. A nonsingular Jacobian in the remaining variables gives all variations through weight five, and the velocity of the normalized cubic supplies the last class. The sequence of minimum numbers of entries from one through ten is now $4,4,5,5,6,6,7,8,9,10$.

The [continuous certificate](invariants/lab/weighted_cubic.py) covers three arcs by 47 complex disks. Full residual polynomials and a matrix inverse bound validate the approximate solutions. Cauchy estimates justify the derivative errors on smaller real intervals. All 74 sector and velocity tests pass. A separate thirteen-variable contraction recomputes particular solutions from the Taylor expansion and checks rank 28 through degree six. The [quartic inverse](invariants/lab/length_ten.py) also reconstructs the ungrouped likelihood and checks its quotient rank. A common rational normalization in polynomial evaluation avoids loss of fixed-point precision with large denominator coefficients. The [saved report](invariants/checks/ade-centers.txt) includes all 35 isolated boxes in both constructions and the earlier cases.

The [limit argument](applications/statistics/indices.pdf#page=172) uses the sample moment identities to keep a normalized zero-Hessian center strictly inside the model. Covering the two semidefinite quartic families at fixed scale then requires fourth powers or zero as limiting quartics. This explains the crossing conditions in the explicit construction.

### A single logarithm in all fixed dimensions

The [new uniform bound](applications/statistics/indices.pdf#page=173) is $O_k(M\log(2M))$, with a single rational covariance space at the identity. A fixed model permits the positive weights to vary after the initial ideal is known. Instead of matching one hyperbolic cross in all cases, use a common node set that admits a positive rule for each lower set separately.

The [weighted sampling proof](applications/statistics/indices.pdf#page=174) uses a bounded number of ranges of dyadic volumes. On one range, higher kernel moments and a product fractional integral reduce the envelope and the variance. This pays for the number of allowed subsets in the empirical process bound. The [finite checks](invariants/lab/lower_sets.py) reach the rank lower bound in the stated sign symmetry class on three examples. Even signed weights cannot solve all of their systems simultaneously.

The [gap argument](applications/statistics/indices.pdf#page=182) proves that independent arcsine samples need the logarithm for this positive moment problem, even on one axis. The test polynomial uses the conditional density of the Dirichlet mean. A deterministic linear bound for the general realization problem remains open here.

### The real right classes over a fixed Milnor algebra

[Pages 399–407](foundation/evaluation.pdf#page=399) give a finite classification. The nonsingular quadratic data are fixed. Over a mark the generating stationary lifts form a determinant complement, and the differential of the automorphism orbit is an isomorphism there. By [Schulze's solvability theorem](https://arxiv.org/pdf/0909.1471#page=2), the algebraic identity component has a unipotent radical and a torus quotient. Complex irreducible factors of the determinant are character coordinates. Their real fixed factors give all independent signs. Allowing all marked automorphisms then gives ordinary right equivalence.

There are at most $2^k$ classes in corank $k$. For a nonzero mark the torus loses at least two dimensions, giving $2^{k-2}$. Distinct even powers, with a length-ten factor for the second bound, attain both counts. The [examples](foundation/check_forms.py) compute the stationary directions and determinant on seven algebras. [Pages 408–409](foundation/evaluation.pdf#page=408) distinguish the two reductions of relative height data and give $2^r-1$ continuous parameters on a common critical family in $2r$ variables. The full unmarked action and real Morse indices stay fixed.

### One gradient line can lose a family of plane curves

The [plane calculation](foundation/evaluation.pdf#page=410) first shows that for a plane Milnor algebra with a nonconstant differential kernel, the generation test on marks is the square of one linear form. For $f=x^{2m}+2y^{2m}+(xy)^m(x+y)$, $m\ge4$, the centered kernel has dimension $(m-2)^2+1$ and its image in the Tjurina algebra has dimension $m-3$. Explicit lifts give a polynomial family of that latter size at the same derivative ideal. A logarithm in finite jets separates their complex contact orbits, even though their Tjurina numbers agree.

The [slope test](foundation/evaluation.pdf#page=419) makes the comparison relative. The unmarked integral action on the critical points of $f+t(x+a y)$ determines the central contact class for general $a$. At $a=1$ a subfamily with $\lfloor(m-2)/2\rfloor$ independent parameters has the same relative ideal. Even all labelled leading critical heights agree and separate the sheets. Their first difference is computed in the splitting parameter. The [checks](foundation/check_plane.py) include direct rational reductions at Milnor numbers 49, 81, 121, 169 and 225. The polynomial formulas and the rank proof cover every $m$ in the stated range.

### What an unmarked action determines about the central contact class

The [principal ideal criterion](foundation/evaluation.pdf#page=424) applies to any generically simple complete intersection order admitting a potential over a complex disk. The possible central marks form an open set in the centered reduction of the stationary order. Only finitely many of their principal ideals give any one contact class. Equality of all the ideals is equivalent to uniqueness. A determinant test and a comparison of two lattices decide this condition. When all admissible marks have the same ideal dimension, the maximum projected rank counts the contact parameters.

In the [plane family](foundation/evaluation.pdf#page=428), the full right and contact counts are $2m-4$ and zero for general slope, $3m-7$ and $\lfloor(m-2)/2\rfloor$ at slope one. The rank proof includes the high degrees of the special algebra. A formal lifting recursion shows that the necessary linear conditions suffice for analytic marks. [Three full readings](foundation/evaluation.pdf#page=433) at a prescribed scale compute both counts. At 49 sheets the colengths are 337, 336, 335 for slope one and 338, 336, 336 for slope two. The ordinary full Smith lists of the original orders are identical.

### Minimal sextic designs

The [open jet problem](applications/statistics/indices.pdf#page=184) now has the sharp answer $N_k(6)=\binom{k+6}{6}$ in every dimension. The proof uses classical moments and interpolation. The correction to the uniform baseline first needs triple supports in this degree. Exchange symmetry makes a nine-dimensional derivative singular. Independent variation of the axis moments allows a small perturbation preserving positivity and restoring that derivative.

The [check](invariants/lab/sextic_design.py) verifies a uniform polynomial positivity certificate, cancellations and local determinants. It independently reconstructs the rational weights in dimensions two to six, including all 924 equations in the last example. The minimum refers to a full neighborhood of zero in prescribed jet coordinates. Realizing individual germs up to analytic equivalence is a different size question.

### Stationary interpolation on a hyperbola

The [full list](foundation/evaluation.pdf#page=434) is explicit for the weighted $D_n$ family on real directions $(u_i,1/u_i)$ satisfying $\sum_i1/u_i=0$. The Laurent substitution $z=XY-1$ turns the jet constraints into divisibility and a single coefficient condition in ranks at least six. Two small ranks have separate formulas. The [reflection test](foundation/evaluation.pdf#page=439) uses one additional full reading per order, or a classical rank modulo the parameter.

The [independent check](foundation/check_reciprocal.py) gives 70 full lists and 6,037 maximal minors by direct differentiation. At general positions all projected lists depend only on the subset size, at every stationary order. The integral orders are different. [Three labels](foundation/evaluation.pdf#page=443) determine the affine configuration when $n\ge5$, while locating the pole requires exactly $\lfloor(n-2)/2\rfloor+3$.

### Many real inverses at one positive sample

The [$D_n$ inverse](applications/statistics/indices.pdf#page=192) uses the classical Laurent polynomial on the two sides of a simple pole. Goryunov studied this relation in [item 40](https://pcwww.liv.ac.uk/~goryunov/). [Vassiliev, §§2.2–2.3](https://journalofsing.org/volume27/vassiliev.pdf#page=5) gives the classical Morse counts. The ordered calculation fixes the height labels and the real right equivalence over a disk.

One rational model of size $n\ge6$ realizes all the cells for one sign through the same positive sample and critical point. Explicit heights with algebraically independent leading coefficients give identical scalar tables on every labelled subset for the critical order and all stationary orders. The [positive triple test](applications/statistics/indices.pdf#page=199) finds the missing order. Its bit cost for the full inverse is optimal to leading order.

The number of distinct labelled Morse lists over those observations grows as $(2\sqrt2)^n/\sqrt n$ up to the stated parity and sign factors. At six sheets of negative type there are 89 right classes, ten distinct index lists and three possible numbers of minima. The [program](invariants/lab/d_inverse.py) checks the list criterion against enumeration and verifies three solutions with outward rational intervals. It certifies the normal form parameters. Transfer to a fixed statistical sample uses the analytic argument on page 197.

### From height germs to the full real inverse in the D series

[Unequal rates](applications/statistics/indices.pdf#page=203) introduce a pole in the area formula. In the contact tree subtract two from the cluster denominator while both pole neighbors remain together. A cluster containing only one uses the ordinary denominator. The Jacobian of the gap map proves that the position denominators suffice. One square root completes the sheet cover. The potential can descend by another factor of two precisely under the stated symmetry and parity test.

Two six-point words give identical projected colengths and different minimal covers. [Exact verification](invariants/lab/check_d_contacts.py) includes 28,296 cluster patterns and elimination for all projections in five examples, including the vertical pair over the pole.

### A signed comparison for any real row lattice

The [comparison theorem](foundation/evaluation.pdf#page=286) identifies the ordinary scalar table with the unsigned lattice tropicalization. [Elmaazouz](https://arxiv.org/pdf/2512.12127#page=4) supplies the unsigned context. The additional binary probes determine the signed set. In the proof a maximum-cardinality entropy minimizer is a basis of an initial space. Minimal supports then give the orientation and the exact list of indispensable generators under minima with consistent signs. The [decoder](foundation/signed_lattice.py) uses no matrix entries.

Knowing all coefficients of probes with small support still has a [sharp limit](foundation/evaluation.pdf#page=293). Even after allowing the separate stationary orders at every jet level, an observation with one extra row supported on at most $k$ labels can miss $\binom{n-k}{2}$ parameters of a univariate critical order. Direct reduction compares 7,224 projected contractions in the [test cases](foundation/check_sparse_probes.py).

### One more bit at unequal rates

The [real $D_n$ recovery theorem](applications/statistics/indices.pdf#page=211) applies the general signed comparison to any real height germs on a splitting disk, including ties and unequal rates. The leading differences identify all but at most three positions by a common direction. In the three-position case one four-label sign locates the exterior points. For known central sign and even $n$ parity supplies that bit already.

[Sharpness](applications/statistics/indices.pdf#page=216) uses opposite sides of one analytic path. For every odd $n\ge5$ the same even heights and the same stationary scalar tables at every order allow a change from zero to $(n-3)/2$ minima. Even the integral projected orders on triples coincide. The unsigned [rotation test](foundation/evaluation.pdf#page=297) can detect inequivalence to reversal in the presence of the even height mark. The [checks](invariants/lab/check_d_orientation.py) include 7,884 patterns and seven independent rational examples.

### Signed projections in the exceptional real inverses

[Pages 219–229](applications/statistics/indices.pdf#page=219) distinguish right classes, index lists and the information left after a sign query. [Goryunov, Corollary A6](https://pcwww.liv.ac.uk/~goryunov/mors.pdf#page=10) supplies the classical component counts. A direct properness proof, the action on the miniversal base and the verified normal forms give 41, 768 and 4,056 right classes and 7, 24 and 70 labelled Morse lists for the three ranks. These counts apply to arbitrary distinct analytic height germs after allowing finite ramification.

The [certificate](invariants/lab/exceptional_heights.py) verifies 4,865 boxes using Arb enclosures from numerical starting points. One additional four-label bit after sorting the triples recovers the index list in each box. For the class itself the worst cost in rank eight is two bits. The proof uses [complementary minors](foundation/evaluation.pdf#page=299). For algebraically independent leading heights the entire separate stationary scalar hierarchies can be kept equal, by the ordered cover calculation.

Uniformity of the signed decoder over all exceptional height germs is a separate question. Relative determinant signs alone recover the six-point index list throughout the cone. The other two ranks can still have two and four possible lists under those signs.

### Four labels at every real E6 collision with simple sheets

For an order with invertible trace dual, [the scalar table through just over half the labels](foundation/evaluation.pdf#page=300) determines the full table. The cutoff is sharp. Equality of two ideals of the special algebra detects the positive conditional differences needed for complementary sign tests.

At $E_6$ the [four-label graph](applications/statistics/indices.pdf#page=230) is complete. A divided difference identity for two gradient equations excludes the simultaneous curvilinear triple quotients that a missing edge would require. The argument works at arbitrary rates and allows coincident generic projections to one coordinate. Height order and three relative determinant signs therefore recover all labelled Morse indices even at height ties. Four labels are necessary in general. The claim about right classes still uses the leading height box.

The [decoder](invariants/lab/e6_orientation.py) is checked on the 41 charts and separately on [71 exact families](invariants/lab/check_e6_orientation.py), including 50 with ties. On the latter, the [general algorithm](foundation/signed_lattice.py) also reproduces the full signed generators from four-label projections. The calculations use minors, with the scalar interpretation supplied by the comparison theorem.

### An inverse problem for the order itself

[Part XX](foundation/evaluation.pdf#page=301) asks for gradient origin before prescribing any critical heights. The motivation is the Smith profile of the reciprocal directions of Part XXXI, now imposed just as numerical data on a general order of rank at least five. Multiplication in the initial spaces gives two possibilities for the first additional row. In the polynomial case no potential works. In the reciprocal case a coefficient congruence gives an explicit potential, with a distinct rank-five term. For background on the homogeneous recognition problem see [Isaev and Kruzhilin, Remark 2.1 and §3](https://arxiv.org/pdf/1203.5549#page=6).

The scalar version uses [one full reading](foundation/evaluation.pdf#page=306) of the relative differential kernel. The classical calculation reads its second Smith exponent. Every exponent in the sharp interval occurs, and equality at the lower end characterizes gradient orders. Even the initial linear spaces of the ordinary order can miss this distinction. For the weaker question of compatibility with the signed observations, a [single comparison after sorting](foundation/evaluation.pdf#page=310) suffices. At rank six this gives a five-label obstruction invisible on every integral four-label projection and on every ordinary scalar reading.

The [implementation](foundation/recognition.py) verifies closure and leading minors before calculating the exponent by first jets. The [checks](foundation/check_recognition.py) include 98 exact jet eliminations, a rejection of an invalid basis, the mixed derivative identity and 672 signed minor examples. This is a recognition result under the specified profile. The general complete intersection test on page 344 still uses data from the integral algebra.

### Numerical probe coefficients in all three exceptional types

[Pages 233–249](applications/statistics/indices.pdf#page=233) retain the actual successful coefficients in the binary probes, allowing either sign. After the first weighted rescaling a [colength equality](applications/statistics/indices.pdf#page=234) detects whether all remaining clusters are curvilinear. When it holds, the ordinary table, labelled heights and coefficients through four labels recover the real right class after common ramification. For distinct first positions at most $2n-5$ ratios are needed. There is no restriction to a box of leading heights.

The proof reads confluent determinants of the original order. The first two nonconstant rows determine positions, tangents and selected quadratic terms. The local critical algebras and weighted polynomial division then restrict the remaining ambiguity to a five-dimensional space of vector fields. Separate calculations treat the aligned positions and high local lengths. At rank seven a four-label sign supplies a sign that directly would involve five labels.

The [code](invariants/lab/exceptional_coefficients.py) tests the colength equality and reconstructs the first polynomial by linear interpolation for lengths through five and at least two projected centers. [Exact checks](invariants/lab/check_exceptional_coefficients.py) include the quartic in rank eight, two complementary coefficients, five interpolations and a rejected cluster of corank two. The local analytic inverse, the cases outside the interpolation range and the full coefficient theorem are written arguments. Recovery from signs alone outside the earlier boxes is a different question.

### Removing the curvilinear hypothesis

The [full exceptional inverse](applications/statistics/indices.pdf#page=250) handles arbitrary real analytic height germs, even with ties and repeated higher collisions. With the numerical test coefficients the four-label observations of the original order give all labelled Morse indices. Four also suffice for the real right class at ranks six and seven. At rank eight one further binary answer on five labels can be necessary and always suffices.

The [pair and height test](applications/statistics/indices.pdf#page=252) distinguishes all possible local types. Real critical points of corank two require tracking the local symmetry in a common chart. The cubic case uses the affine relation, the double line uses a divided difference of the short coordinate, and the triple line reduces the exceptional rank. A pair of simultaneous $D_4$ points is possible in rank eight. All probes are read from the original order.

In the [sharp example](applications/statistics/indices.pdf#page=265) two sides of an analytic path have identical heights, every separate stationary scalar table and even all numerical coefficients through four labels. Their right classes differ. The [checks](invariants/lab/check_exceptional_clusters.py) include twelve concrete families, polynomial identities and the leading determinant calculation for the sign change. The extension of those terms to an analytic path is a proof using the local parameter charts. [Implemented steps](invariants/lab/exceptional_coefficients.py) include type detection, position recovery and linear interpolation in the range of page 248.

### Four labels are necessary in every exceptional type

The [conjugate pair](applications/statistics/indices.pdf#page=267) has the same labelled distinct heights and the same integral projections through triples. Even all the stationary scalar tables at all orders agree, including after appending any fixed rational series rows. A local minimum on one arc gives way to a local maximum on the other, at a different label. The distinguishing real coefficients on four labels are $1+\sqrt{3}$ and $1-\sqrt{3}$. These bounds complete the Morse and right class cutoffs in the [theorem on page 250](applications/statistics/indices.pdf#page=250).

The [verification](invariants/lab/check_exceptional_triples.py) checks the exterior polynomials for all ranks and lifts the two real branches over a biquadratic field in rank six. A calculation of 6,468 minors through precision 48 confirms the projections and the four-label comparison. The script can export the exact coefficients. The equality for every stationary order follows by field conjugation, independently of the truncation.

### One inverse theorem for all simple types

The [cutoff table](applications/statistics/indices.pdf#page=273) covers every simple central germ with all sheets real and simple on the specified side. The height and pair orders identify the complex type. The first terms of the labelled height differences suffice for indices, with exact ties distinguished. For the right class the entire height germs are given. Identification of the normal form parameters up to a constant central symmetry gives descent to the original parameter disk.

When the real form is hidden, even ranks of $D_n$ require four labels. The [scaled inverse](applications/statistics/indices.pdf#page=277) constructs two families over conjugate coefficient fields. They have the same heights, integral triples and all stationary scalar tables after any common rows over an arbitrarily preassigned countable field. The [rational calculation](invariants/lab/check_simple.py) verifies the two scaled charts through rank thirteen and the alternating examples up to one hundred. The proof of analytic lifting uses the invertible limiting derivative.

### Beyond the simple types at length nine

The [quartic inverse](applications/statistics/indices.pdf#page=280) assumes nine simple real points on the specified side and an ordinary quartic central germ with squarefree highest homogeneous part. The quartic and its modulus may be hidden. Four labels suffice for both indices and real right equivalence. This is sharp even with the same positive definite central form. In the plane the ratio of first height separation to least pair contact thus distinguishes all possibilities at length nine.

After the first rescaling, affine areas recover positions and calibrated differences. One must allow two-position configurations where the tangent slope at one position remains unknown. The quartic equations there give a pure power and one reflection decided by a real height comparison. At a center of corank two Euler's identity and the exterior directions give a different reconstruction. The affine slice provides descent of the full analytic answer. The [checks](invariants/lab/check_quartic_inverse.py) have a narrower scope, including exact polynomial eliminations and the exterior geometry of the five added positions in the example.

### Recovering the integral evaluation action from a marked configuration

[Part XXI](foundation/evaluation.pdf#page=315) applies in every residual dimension $k\ge2$ with a smooth projective tangent cone of degree $d$ and common pair contact $s$. The [Lê–Saito–Teissier criterion](https://arxiv.org/pdf/1202.5177#page=2) excludes a spurious rescaling with only one limiting point. The smallest projection cutoff is $k+2$ for the scalar readings and successful coefficients with height data. These give the affine configuration. Linear interpolation recovers indices, then the full action from a sharp finite height jet. A known action has an exact neighborhood of height changes preserving it, given by the stationary order.

The [realization criterion](foundation/evaluation.pdf#page=327) counts the independent conditions on proposed higher coefficients. The label lower bound uses symmetric monodromy on the residual critical points after imposing equality of two critical values. It persists with arbitrary fixed additional rows over a preassigned countable coefficient field. The [solver](foundation/ordinary_inverse.py) and [checks](foundation/check_ordinary_inverse.py) include reconstruction from rational data, three rejected height jets and six changes to the full order invisible on every proper projection. The general position argument is a written proof.

### The real inverse in three variables through length eight

The [cubic inverse](applications/statistics/indices.pdf#page=297) extends the common-rate argument to arbitrary contacts at a smooth ternary cubic. After the first scaling the multiple centers are curvilinear of length at most five, or have type $D_4,D_5,E_6$. The [exterior direction calculation](applications/statistics/indices.pdf#page=306) gives a plane polynomial together with a derivative factor for translating heights. One exterior label retains the needed local determinant ratios. In the triple-line case two [complementary tests](applications/statistics/indices.pdf#page=315) detect a missing transverse sign. The comparison with [Vassiliev, §8](https://arxiv.org/pdf/2404.17891#page=47) concerns possible configurations of singularities. Here the problem is to recover labelled real information and the analytic germ over the parameter disk.

The [sharp example](applications/statistics/indices.pdf#page=318) has pair orders one, four and five, all eight labelled heights distinct, and equal integral projections through four labels. Rotation of the parameter by a fourth root of unity preserves every stationary scalar table. The two exterior indices change from $(1,2)$ to $(2,3)$ in increasing height order there. [One five-label test](applications/statistics/indices.pdf#page=321) detects the change.

The [checks](invariants/lab/check_cubic_inverse.py) include rational Taylor lifting through degree seven in the auxiliary parameter and a separate finite specialization at 499. The argument for the analytic germs uses the implicit function theorem. Together with the [simple cutoff table](applications/statistics/indices.pdf#page=273) the result covers every finite critical germ through length eight with all its nearby sheets real and simple and the split quadratic ranks given.

### Realization of all real ternary cubics in an optimal model

The [eight-variance construction](applications/statistics/indices.pdf#page=323) realizes the whole $P_8$ family in one rational covariance space of dimension four. Two triples of rows implement the real Hesse pencil. The [classical classification by Bonifant and Milnor, Theorem 6.3](https://content.ems.press/assets/public/full-texts/serials/lem/63/1/15340/online/10.4171-lem-63-1-2-2.pdf#page=33) supplies coverage by that pencil. The model calculation gives a path through all smooth parameters with every normalized individual mass above $1/64$. The path supplies the last cubic class and variations away from the path supply the other directions. The lower bound counts nonconstant directions in the central gradient quotient.

The [exact center solver](invariants/lab/ternary_cubic.py) checks the rational signs, computes isolating intervals for rational Hesse parameters, and verifies two full jet ranks directly. The two signs on [page 318](applications/statistics/indices.pdf#page=318) occur at Hesse parameters $-2$ and $0$. The model is optimal for these versal germ realizations. Uniformity for all three-variable germs through length eight would additionally require the other types and quadratic signatures.

### Whole-branch observations and the cost of adaptation

The [multibranch theorem](foundation/evaluation.pdf#page=173) derives the price calculation from the general scalar comparison. At a tie, the scalar is a sum of radicals indexed by connected components of the active price comparisons. Congruences on the counts separate their labels and recover lists of possible slopes. [Monotone jumps](foundation/evaluation.pdf#page=180) drawn from finite lists, followed by a vertex calculation, give a bound on the number of queries independent of the normalization defect bound at any fixed indices. A separate [sparse separation argument](foundation/evaluation.pdf#page=182) gives a single discount and logarithmic precision.

For indices all at least two with some at least three, [one family of pairs](foundation/evaluation.pdf#page=185) gives the sharp list length in every branch count from two on and the sharp copy bound from three on. The [decoder](invariants/lab/adaptive_filtration.py) implements the exact alternative. [Independent checks](invariants/lab/check_adaptive_filtration.py) include three- and four-branch optimizers, two examples at 32 fractional bits and a pair of curves of defect nineteen.

### Optimal asymptotic costs at every fixed tuple of branch indices

[Pages 190–206](foundation/evaluation.pdf#page=190) classify the length of a preselected list for all tuples, allowing even a requirement of positive counts. The power of the defect bound is one less than the number of indices at least two, clipped to zero. If every index equals two there is a further saving of one power whenever possible. At the all-partial quota an exchange of optimal bases allows two real counts to coincide before rounding. The resulting list has lower dimension.

With omission allowed these pages also give sharp asymptotic copy budgets for both rules on the discount. In particular $(1,2,2)$ and $(2,2,2)$ both need a linear preselected list, but with varying discounts the first permits bounded counts and the second requires linear counts. The [five finite pairs](invariants/lab/check_branch_counts.py) check every power-column cost and expose every quota. They also test the special price comparisons in the proof. The lower bounds and general algorithms are written arguments.

### When the observer must retain all branches

[Pages 207–216](foundation/evaluation.pdf#page=207) treat the remaining copy budget problem. For three indices $(1,e,f)$ with $2\le e\le f$, changing the discount permits bounded positive counts exactly when $e=2$ or the two larger indices are coprime. Otherwise the budget grows as $D/\log D$. A common divisor gives equal relative multiplicities for low powers in two branches. That makes a small price interval expensive when the singleton must be kept. For the upper bound a conductor estimate permits effective deletion by a fixed ratio of counts. Compactness of the two normalized lists supplies a range of count ratios. At index two the needed range is obtained at a prescribed end of the exposure interval.

The [script](invariants/lab/check_retained_branch.py) tests all power sets for the four pairs in the paper, checks ring closure modulo the tails, and tests both endpoint choices in twelve additional examples. General separation and optimality are written proofs.

## 22 December 2026 · A projective reduction of the critical algebra

[Pages 445–454 of the foundation](foundation/evaluation.pdf#page=445) separate the affine blowup and polar quotient from the additional inverse problem for the action. In the ternary cubic case the union of any set of opposite pairs gives even and odd contributions with explicitly related prices. The fifteen readings are equivalent to the projected polar colengths and common scale. They determine the exponents for the two real tests when the representatives are aligned.

[Pages 329–340 of the statistics chapter](applications/statistics/indices.pdf#page=329) solve the odd inverse at all rates, including an exact zero pair. They classify the extensions of the three real answers, the polar contacts and both least ramifications. [The rational example](applications/statistics/indices.pdf#page=341) proves that three different central cubics can produce identical four-label orders and scalar data. The sign and field arguments are written proofs. The [finite checks](invariants/lab/check_odd_cubic.py) include 10,000 order patterns, determinants on 32 families and modular certificates for the degree-nine example. The [solver](invariants/lab/odd_cubic.py) uses the heights after centering and after choosing one nonnegative representative in each pair.

### The inverse algebra and the real choice of a flex

[Pages 455–466](foundation/evaluation.pdf#page=455) describe the degree-nine affine quotient of the classical $D_4$ Lyashko–Looijenga map. The numerical count and the invariant theory have classical precedents cited there. The comparison with marked actions uses an affine rigidity argument. Three explicit equations give a free basis, the trace discriminant, all special fiber lengths and the identification with flex tangents. The [solver](foundation/inverse_algebra.py) recovers the actual polynomials. The [checks](foundation/check_inverse_algebra.py) test the formulas symbolically and reconstruct 91 simple real classes on 72 ordered tuples.

[Pages 344–351](applications/statistics/indices.pdf#page=344) order the three real choices by a normalized Hessian coefficient and identify the precise central ambiguities. The example with a fixed central cubic and distinct heights still needs five labels. The decision procedure can now choose its probes using only the heights and no preliminary scalar table. The [tests](invariants/lab/check_odd_cubic.py) compare this procedure with the augmented minors of the original orders, including on a common splitting disk.

### From one critical action to all inverse classes

[Pages 467–482](foundation/evaluation.pdf#page=467) generalize the inverse algebra to every simple type. They compare its trace, graded basis and dual with the critical orders of the individual realizations. The labelwise conservation law is over all complex classes. A separate norm and specialization argument supplies common scalar tables even for suitable rational heights. The [checks](foundation/check_simple_inverse.py) verify the graded formulas through rank fifteen and the small explicit presentations. The group actions and the analytic and arithmetic comparisons are written arguments.

[Pages 352–356](applications/statistics/indices.pdf#page=352) optimize the total number of positive comparisons for the class on the exceptional height boxes. The revised [chart verification](invariants/lab/exceptional_heights.py) retains the fourth minors and verifies the [decision trees](invariants/lab/exceptional_search.py) on all 4,865 charts. At $E_8$ the larger child at the best first comparison has size 2,332 at four labels, 2,077 at five and 2,030 at six. This gives the jump from thirteen tests to twelve. A finite recursion checks that sizes bounded in succession by six, five and then four do not suffice for twelve tests. The counts of real components are classical and cited on [page 222](applications/statistics/indices.pdf#page=222).

### Symmetric matrix inverses and positive samples

[Pages 483–489 of the foundation](foundation/evaluation.pdf#page=483) realize evaluation rows using the entries of a symmetric matrix inverse. They connect the plane rank criterion to the classical symmetric minor resolution and the word counts to uniform determinantal representations. The arithmetic construction uses explicit edge blocks, whose products along a shortest path reduce to a single monomial modulo five. One orthogonal basis permits diagonal control on all lower sets of the prescribed size.

[Pages 357–367 of the application](applications/statistics/indices.pdf#page=357) solve the positive baseline problem for the same pencils. This gives the optimal order of growth for fixed dimension, separately for all jets with general symmetric samples and for a Milnor bound with diagonal samples. In two variables the open jet size is exactly $d+1$. The [script](invariants/lab/check_symmetric_jets.py) verifies the full plane matrix rank through size eighteen, three fitted positive samples, the block identities in two to six variables and 908 lower sets across the three examples. The all-degree claims are written proofs. The simultaneous diagonalization constraint on covariance directions is outside these new results.

### Nonlinear coordinates close the size gap

The [exact degree theorem](foundation/evaluation.pdf#page=490) uses maximal ranks of evaluation in changing local coordinates. At a maximum the derivative of a relation along every quadratic substitution belongs to the span at the old degree. On leading monomials this forces closure under replacing two letters by one. The extremal weighted quotient shows the bound is exact for general local algebras. The [plane profile](foundation/evaluation.pdf#page=498) optimizes even the intermediate dimensions. The [two-factor theorem](foundation/evaluation.pdf#page=494) treats a different recovery operation on the tensor itself.

[Pages 368–371](applications/statistics/indices.pdf#page=368) settle the earlier logarithmic gap for diagonal covariances and improve the symmetric size when arbitrary positive definite samples are allowed. The key is to choose coordinates of the small quotient before dilating, then divide each jet direction by its own power. This also explains why the independent grid sampling lower bound does not apply. The [degree checks](foundation/check_degree_coordinates.py) and [two rational samples](invariants/lab/plane_sample.py) supply finite illustrations and exact certificates. The all-size arguments are written proofs.

### What the third site adds under a partition

The [new comparison](foundation/evaluation.pdf#page=217) strengthens the matrix side of the observation model. Ordinary column duplication adds no nonzero Smith factors. Independent block shifts give a different result. They already determine every action value when a symmetry group is transitive within each block and preserves the minor table. Thus the information in the earlier branch result can also be described by shifted matrices. The [three-sheet separation](foundation/evaluation.pdf#page=224) survives these shifts, and the [partition theorem](foundation/evaluation.pdf#page=229) identifies the precise scope of such separations among orders.

The equivalence with [semistability of weighted flags](foundation/evaluation.pdf#page=222) comes from the actual conditional leading spaces. The [first discrepancy](foundation/evaluation.pdf#page=226) is a relative entropy. The inverse at one carefully chosen placement assumes exact observations and a supplied conductor bound. The [first checks](foundation/check_block_actions.py) cover the flags and separating counts on small inputs.

**Other directions retained for later.** For positive-dimensional families, compare the integral actions from different finite projections before proposing any projection-independent invariant. For the real inverse, the remaining uniform question is arbitrary separation rates beyond the classes on [pp. 273–322](applications/statistics/indices.pdf#page=273). No extension to either setting is claimed here.

The [finite inverse](foundation/evaluation.pdf#page=233) and [round-trip verification](foundation/check_block_inverse.py) separate the measurements from the decoder. The first implementation reversed the sign of the exponent used to design the price shifts. This was caught by checking length increments along different paths. Correcting the shift to the reciprocal discount raised to the offset restored every quota in the tests.

### Does the multiplication matter after all quadratic probes?

The [trace degree theorem](foundation/evaluation.pdf#page=234) allows the observer to keep the entire inclusion of modules. A reflection supplies a counterexample even when all invariant scalar probes through degree two agree in a common integral basis. The cubic trace closes the gap by the classical product identity. For a [monogenic order](foundation/evaluation.pdf#page=238) the contact formula gives a different answer already at the level of matrices. Arbitrary blocks of one or two roots permit reconstruction by orienting contacts using at most four blocks per query. The [checks](foundation/check_block_contacts.py) compare the decoder with within-pair permutations and check the integral interpolation changes in both directions.

### The residual flag with orthogonal blocks

The [first split](foundation/evaluation.pdf#page=246) of a monogenic order can be read from a single flag, including the entire filtered spaces on the children. Compressions of the block projections resolve the split through triples. The [decoder](foundation/flag_contacts.py) recovered all 67 tested trees after unknown rational orthogonal changes. An [improved lower bound](foundation/evaluation.pdf#page=243) now preserves every linear block trace on the same orders, so quadratic degree is exact at maximum size three. At four hidden roots, [matching Gram determinants](foundation/evaluation.pdf#page=251) permits attaching arbitrarily many further roots to two isometric examples while keeping the center local.

### The role of a diagonal across copies

A stronger comparison lets both observers ask about coincidences without naming a sheet. The [common frame](foundation/evaluation.pdf#page=255) gives a uniform bound on the cost of distinguishing a temporary labelling within the Cartesian product. Repeating tests in that frame recovers a support function whose vertices are exactly the labellings of a finite reading vector. This gives equality of the unlimited-power theories. For constant configurations the resulting invariant has a direct [arithmetic description](foundation/evaluation.pdf#page=257). It also gives an explicit finite gap. The midpoint property from the first example is detected by comparing three positions in the action or four in the matrix. The upper bound on the action side uses repetitions of whole equality patterns. The lower bound on the matrix side allows all shifts on those patterns.

### Unbounded arity with the same diagonal operations

The [moment theorem](foundation/evaluation.pdf#page=266) gives the exact information in every shifted matrix observation through a bounded arity on one family of local orders. The upper bound uses a direct character calculation in the stable range and the lower bound counts the final missing rank on words with one repeated letter. The [action formula](foundation/evaluation.pdf#page=271) separates moment-matched size lists, including a family with polynomial total rank and a [gap greater than one](foundation/evaluation.pdf#page=275). The distinction concerns arity, even with unrestricted numbers of allowed matrix queries and a common conductor exponent. This resolves the bounded-versus-unbounded issue left by the frame theorem under these observations.

### A classical alternative using the trace dual

The [bounded-letter comparison](foundation/evaluation.pdf#page=276) is unchanged in its qualitative conclusion by taking arbitrary linear combinations of evaluations using the letters at hand. Adding the trace dual changes the result. The two-letter calculation recovers all hidden sizes. The [canonical refinement](foundation/evaluation.pdf#page=281) makes the distinction between a true price obstruction and a convenient extra split explicit. A separate construction with projector diagonals gives an exact scalar simulation using linear equations and the trace dual. The [critical-level example](foundation/evaluation.pdf#page=280) keeps the geometric comparison on one whole marked level.

## 22 December 2026 · Existence and uniqueness at three sites

[The three-site theorem](foundation/evaluation.pdf#page=6) answers a question previously left as a hypothesis. On any three fixed collinear sites the functional exists and the rules force its value for every tensor. A minimization over endpoint bases and potentials agrees with two asymptotic matrix problems. [The weighted Hall argument](foundation/evaluation.pdf#page=12) is valid in arbitrary characteristic. [The power bounds](foundation/evaluation.pdf#page=15) lose at most the log of four times the number of pairs of endpoint types. They include dense value groups via leading coefficients along a sequence.

[The lattice formulation](foundation/evaluation.pdf#page=19) is unchanged by valued scalar extension. The disjoint middle labels of a split evaluation action then reduce it to the earlier minor formula by determinant expansion and row elimination. This proof is internal to three sites. It does not settle simultaneous extension to the plane or an adelic comparison.

## 22 December 2026 · From three sites to the entire line

[The line theorem](foundation/evaluation.pdf#page=22) extends the result to every finite ordered list. Each interior map has its own weighted Hall condition. A [projection inequality](foundation/evaluation.pdf#page=30) handles the diagonal shared by two consecutive maps. A [determinant argument](foundation/evaluation.pdf#page=31) turns lattice inclusions into one contraction, using the noncommutative rank theorem. [Combining lattice systems](foundation/evaluation.pdf#page=35) gives an error logarithmic in the power. The [compatibility proof](foundation/evaluation.pdf#page=40) permits inserting or deleting unused sites.

[The rigidity statement](foundation/evaluation.pdf#page=43) only requires the sum law on the full party set and minimum total adjacent wire cost. [The comparison](foundation/evaluation.pdf#page=45) with Vrana and Zuiddam identifies the trivial complex specialization. The argument for arbitrary characteristic and valuations uses no complex representation theory. Direct checks cover weighted Hall products over the binary field and propagation across a diagonal for three-dimensional binary lattices. They are finite tests of proof steps.

## 22 December 2026 · The intrinsic optimizer and the ideal theorem

[Canonical lattices](foundation/evaluation.pdf#page=46) are determined in the cut spaces up to simultaneous rescaling at each internal site. The first variations measure the entropies of their relative orders with the optimal weights. [The equality theorem](foundation/evaluation.pdf#page=54) determines when the simpler weighted cut bound is exact for every placement and scale.

[The ideal theorem](foundation/evaluation.pdf#page=56) identifies the optimizer for a multiplication tensor. Its coordinate-free constraint is stability under the acting order. A monogenic order gives the lattice condition for an affine Springer fiber. The optimization uses real lattice shifts. [The distance theorem](foundation/evaluation.pdf#page=61) recovers the Euclidean and spread distances to this locus from the small- and large-scale limits of a single tensor with identical endpoint lattices. [The quadratic excess](foundation/evaluation.pdf#page=65) detects failure of stability at the interpolated lattice for general endpoints.

## 22 December 2026 · When the integral model changes

[Module comparison](foundation/evaluation.pdf#page=66) is equivalent to super-multiplicativity of ideal norms with one factor fixed. The converse uses real shifts, rounding and the partial sums of Smith orders. [Full normalization](foundation/evaluation.pdf#page=70) strictly lowers the action value for a proper enlargement. A [ramified change of base](foundation/evaluation.pdf#page=71) separates extension of the existing tensor from renormalization. The normalized index gives the first loss. The [rank-four example](foundation/evaluation.pdf#page=74) reverses the comparison at a unique positive scale for every interior placement. The rank threshold adapts Marseglia's argument.

[Ordered branch prices](foundation/evaluation.pdf#page=76) give the original action before splitting. Allowing specified shifts of the input recovers the multibranch Hilbert function. The new midpoint checks cover 48 comparisons of the two normalizations, 316 feasible directions, 2,196 graded rank and rounding checks, and 25 independently truncated Hilbert values.

## 22 December 2026 · Foundation first

The [main manuscript](foundation/evaluation.pdf) now opens with the local rules and the [line theorem in cut coordinates](foundation/evaluation.pdf#page=3). The elementary three-site calculation precedes the general argument. The [ideal theorem](foundation/evaluation.pdf#page=56) and [normalization comparison](foundation/evaluation.pdf#page=66) give the connection to finite algebras before the specialized chapters begin. The [first index](foundation/evaluation.pdf#page=499) covers the theory and the evaluation problems. The [second](foundation/evaluation.pdf#page=500) covers real questions, singularities and inverse problems. Pointers to the foundation in earlier entries now use this pagination.

## 22 December 2026 · A finite polynomial description

[The polynomial measurement theorem](foundation/evaluation.pdf#page=81) fixes the probe list by format independently of the field and valuation. The [minor theorem](foundation/evaluation.pdf#page=87) tests simultaneous lower bounds on all edge minors. It uses power reductivity for liftable invariants. [The dual formula](foundation/evaluation.pdf#page=90) identifies the lower hull intrinsically. The [quadratic order example](foundation/evaluation.pdf#page=95) recovers a discriminant exponent invisible to all three flattening lists. [The degree obstruction](foundation/evaluation.pdf#page=96) works for every square size.

## 22 December 2026 · Branching and characters

The [tree theorem](foundation/evaluation.pdf#page=97) gives a largest value, with [flagged product stability](foundation/evaluation.pdf#page=104) and [descent by decompositions](foundation/evaluation.pdf#page=112). This includes any fixed triple with the Euclidean widths. The [tripod](foundation/evaluation.pdf#page=116) replaces a stable ideal by a multiplication constraint and detects the discriminant. The [character comparison](foundation/evaluation.pdf#page=121) and [mixed derivative](foundation/evaluation.pdf#page=124) derive the evaluation action from the original module. [Labelled inversion](foundation/evaluation.pdf#page=126) and [reconstruction](foundation/evaluation.pdf#page=130) give the precise relation to classical projected colengths.

Open directions include uniqueness at a branch and simultaneous extensions to configurations with crossing cuts. Further applications to likelihoods and individual real forms are deferred.

## 22 December 2026 · Inverting an edge

The [inverse theorem](foundation/evaluation.pdf#page=132) compares complete functions of one input lattice at two sites. The [determinant theorem](foundation/evaluation.pdf#page=138) recovers the normalized valuation on lattices of a determinant with matrix variables. For two representations of one algebra the [equivalence](foundation/evaluation.pdf#page=141) is exactly isomorphism after semisimplification. For arbitrary labelled matrix families the [enlarged test](foundation/evaluation.pdf#page=142) identifies the left-right orbit closure class up to a unit scalar. Unenlarged tests always identify a tuple with its pointwise transpose. The bound for the matrix size is sufficient and may be far from optimal.
