# Arithmetic tensor geometry on trees

**[Read the main paper](evaluation.pdf)** · [Source](evaluation.typ) · [Theory and evaluation](evaluation.pdf#page=499) · [Real questions and inverse problems](evaluation.pdf#page=500) · [Exact examples](check_orders.py)

Begin with the [main theorem in cut coordinates](evaluation.pdf#page=3), the [comparison with existing theory](evaluation.pdf#page=4) and [two roots](evaluation.pdf#page=5). The first 144 pages contain the core theory. The application chapters start with [evaluation on finite fibers](evaluation.pdf#page=145).

**[The line theorem](evaluation.pdf#page=22).** On any ordered list of sites the log value is the infimum of the total cost of a [tensor train](evaluation.pdf#page=23) with real potentials on its intermediate coordinates. The interval lengths weight the terms of the [entropy formula](evaluation.pdf#page=41). An independently defined contraction to two endpoints on $k$ copies comes within

$$
\frac{W}{k}\sum_i\log\binom{k+n_i-1}{n_i-1}
$$

per copy of the same value. Here $W$ is the span and $n_i$ are the successive flattening ranks. The [proof](evaluation.pdf#page=31) uses the noncommutative rank theorem. The [filtration inequality](evaluation.pdf#page=30) carries the local weighted subspace conditions across a shared interval. The [binary test](check_line_flags.py) checks 31,347 projection inequalities on all 129 lattices between $t^2 O^3$ and $O^3$ for $O=\mathbb F_2[[t]]$, with the three diagonal orders chosen from $\{0,1,2\}$.

**[Why only one value?](evaluation.pdf#page=43)** Even if addition is imposed only for disjoint sums at every party, the adjacent binary wire costs have a minimum possible total. Attaining it determines the value on all inputs from those costs. The resulting simplex is characterized by the [cut bound](evaluation.pdf#page=45). Over the complex numbers with trivial valuation the normalized exponential is the upper quantum functional on the consecutive cuts. [The corresponding identification for trees](evaluation.pdf#page=115) uses maximality under the bound.

**[Canonical lattices](evaluation.pdf#page=46)** identify the optimizer independently of a tensor train basis. The lattices are unique up to scalar at each interior site. They multiply under products. The [first derivatives](evaluation.pdf#page=52) recover interval entropies and the mean valuation cost. A [single criterion](evaluation.pdf#page=54) decides equality in the cut bound for every interior placement and every positive scale.

**[The ideal theorem](evaluation.pdf#page=56)** is the specialization to nonlinear algebra. Let an order $B$ act by multiplication from the lattice $A$ to the lattice $C$. The optimization reduces to the locus of stable lattices $J$ with $BJ\subseteq J$. For a split normalization the ideal is diagonal by the sheet idempotents, which explains the column prices. For a monogenic order over a Laurent series field the ordinary lattice condition defines an affine Springer fiber. The minimum allows real orders, and the infimum can be taken over finite ramified extensions.

**[The distance theorem](evaluation.pdf#page=61)** uses $A=C=L$. At scale $s$ write $P_s$ for the log value on this action, and $\mathcal S_B$ for the stable classes under homothety. For the two metrics on [p. 60](evaluation.pdf#page=60),

$$
\lim_{s\downarrow0}\frac{2na(1-a)}{s^2}(P_s-\log n)=d_2(L,\mathcal S_B)^2,\qquad
\lim_{s\to\infty}\frac{P_s-\log n}{s}=d_\infty(L,\mathcal S_B).
$$

The optimal projective ideal converges to the [unique nearest stable lattice](evaluation.pdf#page=63) in the Euclidean metric. The [three-sheet calculation](evaluation.pdf#page=64) shows that the finite-scale optimum can move. The [general endpoint formula](evaluation.pdf#page=65) detects a strict excess already in the quadratic term.

**[Module comparison](evaluation.pdf#page=66)** asks whether replacing the last two legs $B,B$ by $C,C$ decreases every action reading for every full input lattice. Here $B$ is an order and $C$ a fractional $B$-ideal. This is equivalent to the signed determinant inequality $d_C(CI)\ge d_B(I)$ for all fractional $B$-ideals $I$. The test reduces to [ideal lengths on an Artinian quotient](evaluation.pdf#page=69) for finite normalization in a product of separable fields. It holds for the full normalization, with a [strict loss](evaluation.pdf#page=70) for every proper enlargement to normality. For an intermediate order it can fail. The [rank threshold](evaluation.pdf#page=72) is four, with [one exact crossing](evaluation.pdf#page=75) in the sharp example. The [finite tests](check_ideal_norms.py) include all 193 full support binary subspaces through dimension five.

**[Before splitting](evaluation.pdf#page=76)** the normal action has a formula in ordered branch prices. The multibranch Hilbert function supplies all shifted readings. With an upper bound on the conductor, the [inverse](evaluation.pdf#page=79) uses one placement and scale and allows specified shifts of the input. The [midpoint solver](branch_lattice.py) takes the ordinary minor orders in the branch basis and a rational discount per splitting unit. The [comparison checks](check_branch_lattice.py) use actual sheet minors for the split result, feasible directions for the original prices and independent row truncation for the Hilbert function.

**[Polynomial measurements](evaluation.pdf#page=81)** give another answer to the comparison question. Fix just the format. One list of integer polynomials, each with a tuple of rational probability vectors, works across all characteristics. The [minor theorem](evaluation.pdf#page=87) identifies the possible simultaneous bounds on all edge minors by linear inequalities in the polynomial valuations. The [entropy dual](evaluation.pdf#page=89) uses the lower convex hull of the labelled valuations. For a fixed integral tensor the same finite set of bad primes suffices at every scale and collinear placement.

**[Endpoint dimensions two](evaluation.pdf#page=93)** admit an explicit formula. In addition to the two endpoint Smith lists one needs the least coefficient valuation of the determinant polynomial of the middle slices. In the [quadratic order example](evaluation.pdf#page=95) this recovers the discriminant order even when all three flattenings have identical Smith lists. [The code](pencil_value.py) handles polynomial entries over the rationals and prime fields. The [checks](check_pencil_value.py) cover all 65,535 nonzero binary pencils of degree at most one in the uniformizer.

**[The tree theorem](evaluation.pdf#page=97)** gives the largest functional for the width of a finite subtree over any real nonarchimedean valued field. [Uniqueness of the lattices](evaluation.pdf#page=100) yields the direct sum law. [The product lemma](evaluation.pdf#page=104) extends the determinant and permutation method of [Barez](https://hexagonmath.org/pdf/2612.01299v1) to prescribed flags. The [lifting argument](evaluation.pdf#page=106) works by extracting a coefficient of a triangular matrix polynomial. The [rank formula](evaluation.pdf#page=112) descends the bound to the original field. It gives the [spectral comparison](evaluation.pdf#page=115) for all non-crossing cuts.

**[On three positive arms](evaluation.pdf#page=116)** the multiplication tensor selects lattices subject to $IJ\subseteq L$. For the regular action of a generically étale order, the first-order loss in the scale is the [discriminant valuation](evaluation.pdf#page=117) divided by twice the rank. A nonempty [interval of scales](evaluation.pdf#page=118) has exactly diagonal optimizers in split coordinates.

**[The character comparison](evaluation.pdf#page=121)** works with every commutative order acting on a lattice. Passing to the direct sum of its characters with multiplicities decreases the largest tree value strictly unless the action splits integrally after extension. The [mixed limit](evaluation.pdf#page=124) takes the length of the algebra arm proportional to the scale. It agrees for both actions. The derivative on labelled representations is equivalent to [projected colengths](evaluation.pdf#page=126) at a single fixed ratio. Its two limiting regimes measure [generic and special multiplicities](evaluation.pdf#page=127). The [reconstruction](evaluation.pdf#page=130) gives the evaluation action value at every line placement.

**[Inversion across one edge](evaluation.pdf#page=132)** makes the relation between the two placements reversible when one input lattice can vary. Minimize the original value plus the cost of the new edge. Subtracting the same matrix cost and taking a supremum recovers the original function. The proof constructs a [supporting flag](evaluation.pdf#page=135) on the reduction of each lattice. It works for every function with the three convexity, order and scaling properties on [p. 133](evaluation.pdf#page=133).

**[A determinant with matrix variables](evaluation.pdf#page=138)** controls the mixed derivative for every square linear family with full noncommutative rank. Its normalized coefficient order on lattices is equivalent to the derivatives at one ratio. Over an algebraically closed field with all real orders, the derivatives for two representations of a fixed unital associative algebra agree exactly when their [semisimplifications](evaluation.pdf#page=141) are isomorphic. For general labelled matrix tuples the [orbit closure criterion](evaluation.pdf#page=142) uses arbitrary lattices after a fixed enlargement of the parameters. [Transposition](evaluation.pdf#page=144) shows why the distinction matters.

**For just three sites use the [three-site theorem](evaluation.pdf#page=6).** Put the legs of an arbitrary tensor $T$ at $0,a,1$ with $0<a<1$ and write $b=1-a$. Over any field with a real nonarchimedean valuation $v$, the local ATG rules determine exactly one log value at scale $s>0$. In the endpoint bases $U,V$ varying over integral invertible matrices, choose real potentials with $d_i+e_h\le v((U T_j V^{\mathsf T})_{ih})$ for every middle slice $T_j$. The value is

$$
\Pi(T)=\inf_{U,V,d,e}\left(a\log\sum_i\exp(-s d_i/a)+b\log\sum_h\exp(-s e_h/b)\right).
$$

[Two ordinary matrix optimizations](evaluation.pdf#page=7) sandwich this value on every power with [explicit logarithmic loss](evaluation.pdf#page=15). The proof uses a [weighted Hall condition](evaluation.pdf#page=10) and its [tensor product property](evaluation.pdf#page=12). For discrete and trivial valuations the condition on the initial array is necessary and sufficient for a feasible trial to minimize the expression. The [dense case](evaluation.pdf#page=16) uses leading coefficients along a sequence. [Scalar extension](evaluation.pdf#page=19) leaves the value unchanged, so one can equivalently optimize over two lattices after making all real valuations available.

A [Lean proof](lean/README.md) establishes the weighted Hall tensor product theorem for arbitrary fields by counting one rectangular subspace in two ways. The [binary check](check_weighted_hall.py) tests all 67 subspaces of the space of two by two matrices over $\mathbb F_2$ with both weight vectors in $\{(1,1),(1,2),(2,1)\}$ after normalization. The 331 passing triples give 54,946 unordered products including squares. Each is tested on all 67 subspaces of its input by enumerating coordinate bases directly.

The construction starts with [multiplication on the normalization](#1-why-an-action-appears). The [comparison theorem](#3-the-comparison-theorem) translates the placed scalar table into classical colengths. The [comparison for blocks](#18-which-observations-distinguish-an-action-from-a-matrix) allows a separate valuation shift on each block of columns. It identifies the exact obstruction to obtaining the action reading by minimizing over block prices.

For a first application follow the [numerical coefficient](evaluation.pdf#page=292) to the [marked reconstruction theorem](evaluation.pdf#page=315). With one common contact order, the sharp label cutoff is two more than the residual dimension. The [statistics chapter](../applications/statistics/indices.pdf#page=273) also treats unequal rates in the simple, plane quartic and [ternary cubic families](../applications/statistics/indices.pdf#page=297). Four other uses of the same action follow.

* [When do two analytic families agree?](evaluation.pdf#page=330) Keep the order, centered heights and nonsingular quadratic data. A joint test on one good arc suffices under the identity of the critical-value polynomials over the whole base. The [trace formulation](evaluation.pdf#page=334) uses the differential of the Lyashko–Looijenga map.
* [Which real indices are determined?](evaluation.pdf#page=344) The relative differential kernel gives admissible stationary heights. A determinant selects generating heights. The residue forms on the Smith blocks give the individual indices. [Separate observations can fail](../applications/statistics/indices.pdf#page=102) even with all the numerical heights.
* [Which multiplicities survive passage to the special algebra?](#9-removing-the-versal-family) A generic deformation of its equations and the symmetric and exterior squares of a probe recover the four principal bifurcation multiplicities.
* [How many real functions have a given marked special algebra?](evaluation.pdf#page=399) The stationary lifts carry a determinant. Its absolutely irreducible real factors give the independent signs before allowing marked automorphisms. The [unmarked example](evaluation.pdf#page=409) has exponentially many continuous parameters.

## Theorem index

### Line, ideals and normalization

| Result | What is observed | What it determines |
| --- | --- | --- |
| [Three sites, pp. 6–18](evaluation.pdf#page=6) | All tensors on the given three sites | Existence and uniqueness from the local rules with error bounds for each power |
| [Factorization, pp. 19–21](evaluation.pdf#page=19) | The integral module of middle slices | One factorization after base change and the reduction to minors for evaluation |
| [Line, pp. 22–40](evaluation.pdf#page=22) | Arbitrary tensors on any ordered list of sites | Unique value, successive matrix factorizations and contraction bounds |
| [Rigidity, pp. 41–45](evaluation.pdf#page=41) | Adjacent binary wires at minimum total cost | Every value, including the identification for complex tensors |
| [Lattices, pp. 46–55](evaluation.pdf#page=46) | The successive maps on the cut spaces | Canonical lattices, response to placement and the test for equality in the cut bound |
| [Ideals, pp. 56–59](evaluation.pdf#page=56) | Ordered module actions | A minimum over stable lattices and the criterion for a redundant acting order |
| [Distances, pp. 60–65](evaluation.pdf#page=60) | An action between fixed endpoint lattices | The stable locus, its metric projection and the quadratic excess over the direct matrix |
| [Norms, pp. 66–71](evaluation.pdf#page=66) | A replacement for the last two legs | A determinant criterion and the exact test for normalization after base change |
| [Reversal, pp. 72–75](evaluation.pdf#page=72) | Intermediate orders | A sharp rank threshold and one sign change at every interior placement |
| [Branch ideals, pp. 76–80](evaluation.pdf#page=76) | Shifted inputs before splitting | The Hilbert function, its inverse and the two midpoint optimizations |
| [Uniform measurements, pp. 81–89](evaluation.pdf#page=81) | Valuations of a fixed finite family of integer polynomials | All feasible bounds on matrix minors and the placed value at every scale |
| [Convex dual, pp. 90–92](evaluation.pdf#page=90) | Decreasing trial probabilities on the cuts | An intrinsic lower convex boundary and an entropy maximization |
| [Pencil, pp. 93–96](evaluation.pdf#page=93) | Two-dimensional endpoints | A degree-two formula and a degree lower bound in arbitrary square size |
| [Tree theorem, pp. 97–101](evaluation.pdf#page=97) | A tree metric and the lengths of the hulls | A largest functional and unique optimizing lattices up to scalars |
| [Flagged tensors, pp. 102–111](evaluation.pdf#page=102) | Leading tensors and dual flags | A local criterion stable under products in arbitrary characteristic |
| [Original field, pp. 112–115](evaluation.pdf#page=112) | Ranks and valuations of summands in powers | The same value and the non-crossing quantum comparison |
| [Tripod, pp. 116–120](evaluation.pdf#page=116) | Regular multiplication of an order | A discriminant and tests for both fibers |
| [Characters, pp. 121–124](evaluation.pdf#page=121) | A possibly nonsemisimple commutative action | A sharp comparison and an intrinsic derivative |
| [Recovery, pp. 125–131](evaluation.pdf#page=125) | Labelled mixed derivatives | Projected colengths, multiplicities and all split evaluation readings |
| [Moving one input, pp. 132–137](evaluation.pdf#page=132) | The full function of an input lattice at a new site | The original function and the best uniform comparison constant |
| [Matrix families, pp. 138–141](evaluation.pdf#page=138) | Derivatives over all parameter lattices | Normalized determinant valuations and semisimplification for representations |
| [Orbit closures, pp. 142–144](evaluation.pdf#page=142) | Derivatives with one fixed matrix size and arbitrary enlarged lattices | The affine left-right invariant quotient up to a unit scalar |

### Finite fibers and curve branches

| Result | What is observed | What it determines |
| --- | --- | --- |
| [A, p. 146](evaluation.pdf#page=146) | Integral restriction between equal-rank actions | Inclusion of split orders up to a permutation |
| [B, p. 150](evaluation.pdf#page=150) | Scalar readings on every labelled subset through a size cutoff | The projected colengths and Smith lists through that cutoff |
| [C, p. 151](evaluation.pdf#page=151) | A full reading before and after a specified row is appended | Membership of that row in the evaluation lattice |
| [D, p. 152](evaluation.pdf#page=152) | All subset readings including repeated sheets | These still miss affine moduli in a three-sheet family |
| [E, pp. 153–156](evaluation.pdf#page=153) | A single full reading as the scale varies near zero | Colength at first order and a quadratic optimization over permutations at second order |
| [F, pp. 157–158](evaluation.pdf#page=157) | The full scale dependence of two families of cones | A sharp separation threshold invisible to their common Smith list |
| [Symmetric collision, p. 159](evaluation.pdf#page=159) | The local variance model in odd group size | A closed formula from the Hilbert function of the sign cube |
| [G, p. 161](evaluation.pdf#page=161) | First variation for a reduced curve over a disk | Discriminant valuation and the curve Milnor number |
| [H, pp. 162–163](evaluation.pdf#page=162) | Second variation after centering by the relative Jacobian | An integral of the multibranch Hilbert function |
| [I, pp. 164–166](evaluation.pdf#page=164) | Centered analytic germ at an irrational site | The normalized Smith distributions of the residue flag components, merging identical distributions |
| [J, p. 167](evaluation.pdf#page=167) | Multiplicity of zero in the centered Smith list | A bound and parity for the alternating sum of Morse counts |
| [K, pp. 170–172](evaluation.pdf#page=170) | Testing whether an external row from a positive cone preserves a reading | Relative conductor signs, with an exact worst-case binary cost |
| [Whole branches, pp. 173–181](evaluation.pdf#page=173) | Integer repetitions and one fixed midpoint discount | A bounded adaptive query count for the entire multibranch Hilbert function at fixed indices. |
| [Finite precision, pp. 182–184](evaluation.pdf#page=182) | A defect bound and the branch indices | Logarithmic precision by a sparse polynomial separation argument. A separate exact decoder starts from the scalar's minimal polynomial. |
| [Lower bounds, pp. 185–189](evaluation.pdf#page=185) | Fixed indices at least two with some index at least three | Sharp preselected list length and, from three branches on, sharp copy growth. [Example](evaluation.pdf#page=189) and [direct checks](../invariants/lab/check_adaptive_filtration.py). |
| [All index tuples, pp. 190–206](evaluation.pdf#page=190) | Branch indices, with omission allowed for the optimal copy bounds | The exact asymptotic orders of the optimal list and repetition costs. [Checks of the small-index cases](../invariants/lab/check_branch_counts.py). |
| [Positive counts, pp. 207–216](evaluation.pdf#page=207) | Every branch must occur in each reading | A divisibility condition for bounded counts under varying discounts. [Explicit obstructions and price tests](../invariants/lab/check_retained_branch.py). |

### What the matrix comparisons detect

| Result | What is observed | What it determines |
| --- | --- | --- |
| [Blocks, pp. 217–232](evaluation.pdf#page=217) | All shifted block Smith lists compared with repeated actions | A [rank criterion](evaluation.pdf#page=218), [inverse at one placement](evaluation.pdf#page=227) and [classification of sufficient partitions](evaluation.pdf#page=229) |
| [Trace degree, pp. 234–237](evaluation.pdf#page=234) | The inclusion of modules with invariant polynomial probes | The minimum degree is zero, two or three, depending on the partition. |
| [One polynomial, pp. 238–244](evaluation.pdf#page=238) | Shifted Smith lists on blocks of one or two roots | The full contact tree up to within-block swaps. Four blocks per quota query are sufficient and sometimes necessary. |
| [One flag, pp. 245–252](evaluation.pdf#page=245) | Leading coefficient spaces with the unit and a quadratic form in each block | The full contact tree for a polynomial order with at most three sheets per block. Sharp for this observation. |
| [Equality, pp. 253–264](evaluation.pdf#page=253) | Compare coincidences within Cartesian powers | Matrix and action give the same full theory. The minimum arity can differ even on three roots. |
| [Arity, pp. 265–275](evaluation.pdf#page=265) | All equality patterns and all shifts through arity $k$ | Precisely the first moments of hidden cluster sizes in the stable range. One action reading can require unbounded arity to replace. |
| [Trace dual, pp. 276–285](evaluation.pdf#page=276) | Linear combinations of evaluations on bounded sets of sheets | The arity gap persists, while adding the trace dual permits recovery by projector diagonals. |

### Signed data and the marked inverse

| Result | What is observed | What it determines |
| --- | --- | --- |
| [Signed comparison, pp. 286–292](evaluation.pdf#page=286) | The ordinary scalar table and a finite set of positive binary tests, for a real lattice of any rank | The signed valuation set and its minimal generators. [Decoder](signed_lattice.py) · [Independent tests](check_signed.py) |
| [Support of a probe, pp. 293–296](evaluation.pdf#page=293) | All scalar tables after appending one row at a time with at most $k$ nonzero entries | Recovery for $k=n-1$. Below that, [continuous ambiguity](evaluation.pdf#page=296) even on all the stationary orders. [Checks](check_sparse_probes.py) |
| [Reversal, p. 297](evaluation.pdf#page=297) | Unsigned projected colengths | Whether any signed valuation projection changes under parameter reversal, and the smallest size of such a projection. |
| [Complementary probes, pp. 298–299](evaluation.pdf#page=298) | Pair ratios on complementary projections | A congruence for the trace dual and a graph criterion reducing the number of labels. Used in [the exceptional inverse](../applications/statistics/indices.pdf#page=223). |
| [Completing the table, p. 300](evaluation.pdf#page=300) | The scalar table through $\lfloor n/2\rfloor+1$ labels for an order with invertible trace dual | All colengths. The cutoff is sharp. [Decoder](signed_lattice.py) and [special algebra test at six points](../applications/statistics/indices.pdf#page=230). |
| [Gradient recognition, pp. 301–306](evaluation.pdf#page=301) | A specified ordinary Smith profile and one full reading of the stationary order | Whether the order admits a potential. The least pair difference of a stationary mark then tests generation. [Direct jet elimination](recognition.py). |
| [Integral obstruction, pp. 307–308](evaluation.pdf#page=307) | The coefficients of the node polynomial in reciprocal coordinates | The congruence for a potential, an explicit construction and the exact second stationary exponent, including the additional term at rank five. |
| [Signed recognition, pp. 309–310](evaluation.pdf#page=309) | After sorting, one binary test through $\lfloor n/2\rfloor+2$ labels | Whether any gradient fits the signed observations. Sharp even against integral projections. Exactly $n$ signed possibilities in a fixed order. |
| [The range of the scalar test, pp. 311–314](evaluation.pdf#page=311) | The polynomial branch of the same ordinary profile | Attainment of the opposite endpoint. Perturbations on the reciprocal branch attain every intermediate integer. [Exact examples](check_recognition.py). |
| [Marked reconstruction, pp. 315–319](evaluation.pdf#page=315) | Degree $d$ with smooth projective tangent cone in $k\ge2$ variables, equal pair contact $s$, scalar and numerical tests through $k+2$ labels | Indices, the central leading form and, with the height jet modulo $t^{(k(d-2)+d-1)s}$, the entire labelled order. [Reconstruction](ordinary_inverse.py). |
| [Height fibers, pp. 320–321](evaluation.pdf#page=320) | Fixed leading configuration and leading heights | The stationary order describes the exact freedom to change heights without changing the action. The height precision is sharp even with every proper integral projection. |
| [Label sharpness, pp. 322–326](evaluation.pdf#page=322) | Fixed heights and all integral projections through $k+1$ labels | Different labelled indices even with all scalar tables of all stationary orders and additional rows over a preassigned countable field. |
| [Realizability, pp. 327–328](evaluation.pdf#page=327) | A leading configuration and proposed height germs | A finite interpolation criterion and the exact number of constraints. [Examples and precision checks](check_ordinary_inverse.py). |

### Critical points and singularities

| Result | What is observed | What it determines |
| --- | --- | --- |
| [L, pp. 330–331](evaluation.pdf#page=330) | The critical algebra with centered critical values and central quadratic data | Analytic right equivalence over the base, up to addition of a parameter function |
| [M, pp. 332–333](evaluation.pdf#page=332) | A common generically separable critical-value polynomial, equal quadratic data and a joint test on one good arc | Equivalence over the entire smooth parameter germ |
| [Trace test, p. 334](evaluation.pdf#page=334) | Images of the moment differential | The joint test over the original disk without finding roots |
| [N, pp. 335–339](evaluation.pdf#page=335) | Two full readings and the reading after stacking their generators | A positive-scale metric, with sharp Smith bounds and the first precision of disagreement at large scales |
| [O, pp. 340–341](evaluation.pdf#page=340) | Relative differentials and first jets | The lattice of stationary heights and its colength |
| [P, pp. 342–343](evaluation.pdf#page=342) | Inverse branches of the equations through degree $m$ | Exact conductor for jets through degree $m$, with two sharp bounds |
| [Q, pp. 344–345](evaluation.pdf#page=344) | A residue mark and Smith bases of the equations | Generation of the entire gradient ideal and the integer Morse indices on real half-branches |
| [R, pp. 346–348](evaluation.pdf#page=346) | Heights modulo the conductor of the differential kernel | Every labelled index at a single collision of rank at least five, sharp at rank four |
| [T, pp. 350–351](evaluation.pdf#page=350) | A product presentation and one adjacent comparison per factor | All indices, also for coupled potentials, and the optimal height precision |
| [S and U, pp. 349, 352–353](evaluation.pdf#page=352) | The determinant of the gradient test and the real crossings where indices change | The smallest linear quotient for real index recovery among generating marks |
| [V, pp. 354–358](evaluation.pdf#page=354) | A generic gradient line and the full first variation | Caustic multiplicity and a sharp bound via the log canonical threshold |
| [W, pp. 359–361](evaluation.pdf#page=359) | The full and pair readings on that same line | Maxwell multiplicity and its bounds at fixed caustic multiplicity |
| [X, p. 362](evaluation.pdf#page=362) | Linear combinations of evaluation columns on a generic versal line | Multiplicities of generalized Stokes sets |
| [Y, pp. 363–367](evaluation.pdf#page=363) | Two projections of the polar curve and a stationary contact bound | The sharp Maxwell minimum at fixed Milnor number, with equality cases |
| [Z, pp. 368–372](evaluation.pdf#page=368) | The derivative exponents of a Pham germ | All four bifurcation multiplicities, including pure Stokes relations in arbitrary dimension and parity |
| [Four measurements, pp. 373–379](evaluation.pdf#page=373) | An abstract Milnor algebra, a generic deformation of its equations and a quadratic probe | Four intrinsic full first variations equivalent at fixed length to the four multiplicities |
| [Newton diagrams, pp. 380–383](evaluation.pdf#page=380) | The exponent vectors of a Newton polyhedron | A symbolic rank formula for generic coefficients and a closed formula for the homogeneous simplex |
| [One scale, p. 384](evaluation.pdf#page=384) | Four full readings with absolute error at most $s/16$ at a prescribed positive scale | The same four multiplicities by rounding |
| [Smaller deformations, pp. 385–386](evaluation.pdf#page=385) | Parameter directions surjective on every quotient through length four, six or eight | Equality of reduced multiplicities for the corresponding loci in the actual parameter space |
| [Stationary jets, pp. 387–393](evaluation.pdf#page=387) | The truncated de Rham complex and all triple depths | An exact colength formula and a height discriminant estimate with distinct real and complex constants |
| [Height class, pp. 394–398](evaluation.pdf#page=394) | A real special algebra with its centered height class in the $X_{9+k}$ or $J_{10+k}$ series, $k>0$ | A canonical socle generator and the continuous modulus with all signs. [Exact reconstruction](check_socle.py) from multiplication matrices. |
| [Real forms, pp. 399–407](evaluation.pdf#page=399) | A real Milnor algebra, its centered mark and nonsingular quadratic ranks | A finite classification by sign orbits, with sharp bounds $2^k$ and $2^{k-2}$ for nonzero mark at corank $k$. [Seven exact examples](check_forms.py). |
| [Reduction of the lift, pp. 408–409](evaluation.pdf#page=408) | The two reductions of the relative stationary height | A test for lifting a prescribed map, and the precise dimension of the freedom when the mark is forgotten. |
| [One plane algebra, pp. 410–418](evaluation.pdf#page=411) | The full special multiplication table with the mark omitted | $(m-2)^2+1$ independent mark parameters and a polynomial family of $m-3$ distinct analytic curve types at fixed gradient ideal. |
| [The slope test, pp. 419–423](evaluation.pdf#page=419) | The integral evaluation action along one gradient line in this family | The central contact class for general slopes, and an unbounded family with identical action at slope one. [Exact calculations](check_plane.py). |
| [Principal ideals, pp. 424–427](evaluation.pdf#page=424) | The attainable centered marks at an unmarked complex order | A uniqueness test and a finite procedure for counting contact classes when there are finitely many. |
| [Three full readings, pp. 428–433](evaluation.pdf#page=433) | The stationary order and the inverse image of a principal ideal with constants | The exact dimensions of right and contact ambiguity in the plane example, at one positive scale. |
| [Reciprocal directions, pp. 434–444](evaluation.pdf#page=434) | Real critical points scaling with weights $2,n-2$ in the $D_n$ series | The Smith lists of every stationary order, the exceptional coefficient, and a sharp subset size for finding the pole. [Exact tests](check_reciprocal.py). |

### Inverse algebras and generating rows

| Result | What is observed | What it determines |
| --- | --- | --- |
| [Scaling and the polar fiber, pp. 445–449](evaluation.pdf#page=445) | An integral action with a common pair depth and a cyclic symmetry | The scaled order by an affine blowup, its projective quotient and the full lattice before scaling. |
| [Opposite pairs, pp. 450–454](evaluation.pdf#page=450) | Fifteen midpoint readings on pair unions at a single discount | Exactly the common scale and the polar colengths. A [binary test on five labels](evaluation.pdf#page=451) compares two Hessian signs at any contact orders. |
| [The algebra of the inverse, pp. 455–460](evaluation.pdf#page=455) | The monic quartic of critical values | A finite free algebra of rank nine classifying the marked actions of plane cubic families after splitting. The [trace determinant](evaluation.pdf#page=460) is proportional to the fourth power of the quartic discriminant. |
| [Flex tangents, pp. 461–466](evaluation.pdf#page=461) | An affine relation in the original marked order | The corresponding flex tangent on the cubic defined by the values. [Exact reconstruction](inverse_algebra.py) includes repeated values. |
| [All simple types, pp. 467–474](evaluation.pdf#page=467) | Complex type and distinct height germs | A finite free inverse order, the discriminant exponent and a conservation law for deletion costs at every label. |
| [The dual, pp. 475–476](evaluation.pdf#page=475) | The ordinary inverse action and its own deletion costs | A sharp positive first variation after centering from rank four on. The inverse at complete collision is Gorenstein only for $A_2,A_3$. |
| [Arithmetic and real choices, pp. 477–482](evaluation.pdf#page=477) | Rational normalized height choices and a fixed number field for common rows | A dense set where all separate stationary scalar tables agree on every inverse class. The trace signature counts the real choices. |
| [Symmetric matrix inverses, pp. 483–489](evaluation.pdf#page=483) | The entries of the inverse of one fixed symmetric pencil | Rows for finite algebras after scaling their generators. Paths in a tree give a rank certificate modulo five. Diagonal differences in one orthogonal basis suffice on each small lower set. |
| [The sharp local degree, pp. 490–493 and 498](evaluation.pdf#page=490) | A local algebra of bounded length and a fixed number of state variables | The exact worst spanning degree after changing coordinates, a characterization of the optimized ranks and a [finite construction](degree_coordinates.py). |
| [Two factors, pp. 494–497](evaluation.pdf#page=494) | Selected action slices in unknown bases | Recover the complete integral action by composing two normalized slices. At bounded generator count the symmetric square dimension bound is attained for all sufficiently large ranks. |


The [plane cubic calculation](evaluation.pdf#page=329) completes the sharpness proof for two variables. It gives two local inverses of the same ordered heights. The full [ordinary inverse checks](check_ordinary_inverse.py) include the initial configurations and their rational coordinates.

## 1. Why an action appears

Start with a one-parameter family of polynomial systems. Select the admissible locus and a finite flat model over a discrete valuation ring $O$ with fraction field $K$. Assume its generic algebra is split and reduced, or pass to a finite splitting extension and track the valuation normalization. Write $A$ for the finite free algebra and $E$ for its geometric generic sheets. All statements below use the split base, with uniformizer of value one.

The regular representation sends a function to multiplication by that function. On the generic fiber the primitive idempotents give canonical eigenlines. The eigenvalue on sheet $i$ is evaluation at $i$. Integral elements have integral eigenvalues since $O$ is integrally closed. Thus the normalization $B=O^E$ carries the action

$$
A\otimes_O B\longrightarrow B,\qquad (f,b)\longmapsto (f(i)b_i)_{i\in E}.
$$

Choose generators $f_j$ of $A$ as a module and put $V_{ji}=f_j(i)$. In coordinates the structure tensor is

$$
C(V)=\sum_{i\in E} V_{\bullet i}\otimes e_i^*\otimes e_i .
$$

This explains the repeated label. It records the input and output of multiplication on the same eigenline. The first leg keeps the functions that extend across the special fiber. Passing immediately to the split generic algebra would discard that extension problem.

## 2. The intrinsic question

For $S\subseteq E$ let $A_S$ be the image in $O^S$. How far are integral functions from independently interpolating values on those sheets? Define

$$
\delta(S)=\operatorname{length}_O(O^S/A_S)
=\min_{|I|=|S|}v(\det V_{I,S}).
$$

The equality is Smith reduction. The empty value is zero. Changing module generators gives integral linear maps in both directions, so both the lattice and the placed value are unchanged. Relabelling permutes the subset coordinates. Changing the order changes the question.

**Example.** Take $A=O[x]/(x(x-t^m))$ over $O=k[[t]]$ with $m>0$. Its image consists of pairs congruent modulo $t^m$. Every member of this family has degree two and special fiber $k[x]/(x^2)$. The two-sheet colength is $m$. Normalization gives colength zero. The invariant detects the rate of collision relative to the chosen model even when both abstract fibers are fixed.

## 3. The comparison theorem

Place the three legs at $0,1/2,1$ and fix one positive scale $s$. Use the local rules of [Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026). Write $Z(S)$ for the exponential placed value after retaining exactly the sheets in $S$.

**Theorem.** For each size cutoff, the labelled tables of $Z$, of $\delta$, and of the Smith lists of $V_S$ determine each other through that cutoff.

**Tensor input.** Put $w(A)=\exp(-2s\delta(A))$. For $m=|S|>0$ and positive probabilities $b_i$ on $S$, define

$$
G_j=\max_{A\subseteq S,\ |A|=j}w(A)\prod_{i\in S\setminus A} b_i.
\qquad Z(S)^2=\inf_b\sum_{j=1}^m G_j/G_{j-1}.
$$

The second identity is the specialization of the [lattice optimization](evaluation.pdf#page=20). A second proof uses the rules directly. It groups tensor powers by multiplicities, applies the transitive action estimate on each group, and optimizes the column weights. See [the transitive estimate, pp. 4–6](../invariants/three-sites.pdf#page=4) and [the reduction, pp. 3–5](../invariants/hierarchy.pdf#page=3).

**Inverse.** Suppose all proper subset weights are known. Write $U$ for the first $m-1$ terms and $D=G_{m-1}$. The last term is $w(S)/D$. Hence

$$
w(S)=\sup_b D\left(Z(S)^2-U\right).
$$

Indeed each trial gives a lower bound and a trial within $\epsilon$ of the infimum loses at most $D\epsilon\le\epsilon$. This proves recovery by induction. Finally the first $j$ Smith orders on $S$ sum to the least $\delta(A)$ among its $j$-subsets, by the determinantal ideal formula. Taking $j=m$ recovers the colength.

In the two-sheet example the objective after sorting $b_1\le b_2$ is $1/b_1+e^{-2sm}/b_2$. Its minimum on that interval is at equality. Thus $Z^2=2(1+e^{-2sm})$.

## 4. Where the equivalence ends

The classical coordinates agree with [El Maazouz, equation (5)](https://arxiv.org/pdf/2101.00767#page=6) after transposition. With all labelled restrictions, the comparison identifies three presentations of the same information. It gives no general reconstruction of the original algebra or its real structure.

When only entire branches can be observed, repeating a column preserves its module span and nonzero Smith factors. In the action it adds a separate input and output label. This is where the comparison leads to a different inverse problem. The [whole-branch theorem](evaluation.pdf#page=173) develops that case. The [statistics application](../applications/statistics/indices.pdf) instead asks how few restrictions suffice and which real data must be supplied separately.

## 5. What one observation gains from varying scale

Keep the whole sheet set and the interior position $0<a<1$ fixed. The expansion of the exponential reading has the form

$$
Z_s=n-s\delta(E)+\frac{s^2}{2}K_a+O(s^3).
$$

On a cone of distinct points, let $\alpha$ be the list of Smith orders. For each permutation assign to every point the least degree of a polynomial separating it from its predecessors. Let $\mu_*$ be the shortest vector in the convex hull of these assignments. The second derivative is

$$
K_a=\frac{\lVert\alpha\rVert^2-(1-a)\lVert\mu_*\rVert^2}{a}.
$$

The second term records how evenly interpolation degrees can be distributed among the labels. This is the classical minimum-norm base problem after changing signs. [Theorem E](evaluation.pdf#page=154) gives the more general formula when the multiset of increments can vary.

For every $k\ge3$, two cones on $k+3$ sheets have the same full Smith list and agree on every restriction through size $k$. The difference in their second derivatives is $(1-a)/(a(k+2)(k+3))$. Their full readings agree exactly for $s\ge a\log 2$ among positive scales. This separates what is visible from one whole-set reading from what is available with unrestricted subset access.

[Exact checks](../invariants/lab/second_variation.py) include certificates on both sides of the threshold, symbolic differentiation and the symmetric collision examples.

## 6. From critical curves to real indices

For a reduced complex curve germ finite over a parameter $t$, use the original curve ring before normalization. Use the valuation with $v(t)=1$ on a common splitting extension. Write $N$ for the generic degree and $Z_s$ for the unweighted reading. Then

$$
-2Z'_0=v(\operatorname{disc} A)=\mu_C+N-1.
$$

Here $\mu_C$ belongs to the total curve. A critical locus also has a special critical algebra of length $N$. The two invariants need not coincide. The equality uses the [Buchweitz–Greuel formula](https://arxiv.org/pdf/1903.03661#page=52).

In the complete intersection case, let $J_j$ be the relative Jacobian determinant on sheet $j$. For gradient equations it is the Hessian determinant in model coordinates. Multiply each evaluation column by a scalar of valuation $-v(J_j)/2$. These weights can also be recovered from the change of the first variation on deleting the sheet. The resulting reading $Y_s$ is a separate measurement. The [different formula](https://stacks.math.columbia.edu/tag/0BWB) explains why this normalization gives a self-dual lattice up to units.

Let $\beta$ be the centered Smith list. If $H$ is the multibranch Hilbert function, $c_i$ the conductor exponents and $e_i$ the ramification indices, put $\ell_i(x)=\lceil(c_i+e_i-1)/2-e_i x\rceil$. With negative precisions treated as zero,

$$
aY''_0=\sum_j\beta_j^2=4\int_0^\infty\min(x,1)H(\ell(x))\,dx.
$$

The small-scale germ is even. The [block formula and its inverse](evaluation.pdf#page=165) explain why the entire germ can contain more than the pooled centered list, and the fourth-order example demonstrates strict separation. On a real critical locus, the multiplicity of zero in that list bounds the absolute local degree of the gradient. For a local real order with split real generic fiber, a generator of the trace dual determines all index parities up to common reversal. The integral tensor supplies this order. In the [two-path example](../applications/statistics/indices.pdf#page=14), the scalar tables miss even the absolute alternating count. [Exact checks](../invariants/lab/centered_orders.py) include 88 critical curves of the form $x^m=t^d$.

## 7. The extra real information

For a real singular curve with invertible trace dual, the top coefficient on each branch just before the conductor gives a supported row $f_i$. On two real branches ask whether some $z>0$ makes $f_i+z f_j$ belong to the order. By Theorem C this is equivalent to preserving one exact full action reading on appending that row. By the residue relation it is equivalent to the two corresponding coefficients having opposite signs.

With $r\ge3$ real branches, $r-1$ binary answers are necessary and sufficient in the worst case to recover every relative sign. This is an enriched observation, with real feasibility as an explicit additional operation. It is not a claim that ordinary scalar data can resolve orientation. [Exact checks](../invariants/lab/oriented_probes.py) · [Rational preprocessing obstruction](../applications/statistics/indices.pdf#page=24).

## 8. Multiplicities of bifurcation loci

Take a generic direction $a$ and solve $\nabla f=t a$ for one isolated holomorphic critical germ of Milnor number $\mu$. Use base units after splitting and let $Z_s(S)$ be the ordinary reading on each subset. Set $D=-Z'_0(E)$, $c_{ij}=-Z'_0(\{i,j\})$. Then the two reduced loci in a versal deformation have multiplicities

$$
C(f)=2D,\qquad M(f)=\binom{\mu}{2}+\sum_{i<j}c_{ij}-3D.
$$

The [proof for the caustic](evaluation.pdf#page=354) uses a generic inverse branch and a bound on its Jacobian. It answers the inequality in [Vassiliev, p. 2](https://arxiv.org/pdf/1701.03909#page=2). Equality in $C(f)\le n\mu(1-\mu^{-1/n})$ holds exactly when the first nonzero homogeneous part has an isolated critical point. The [Maxwell formula](evaluation.pdf#page=360) uses the classical multiplicities three and two of the critical-value discriminant. The additional step is to recover every pairwise height order from the critical positions.

For $\mu>1$ the [minimum Maxwell multiplicity](evaluation.pdf#page=363) is $\binom{\mu-1}{2}$. It is attained exactly at corank one or at corank two with nonzero cubic after splitting. [Exact checks](../invariants/lab/bifurcation.py) compute the two discriminants and Hessian norm from elimination and verify a second calculation in a different parameter.

For a general linear relation between heights the [contracted column formula](evaluation.pdf#page=362) uses the full versal line. This distinction matters when a perturbation by linear functions preserves extra cancellations.

For a Pham germ the order on that line is a product of univariate orders. The [counting formula](evaluation.pdf#page=370) handles the exceptional cancellation when two antipodal pairs have equal sum. The [calculator](../invariants/lab/pham_stokes.py) tests its counts against character sums in cyclotomic fields. A [second check](../invariants/lab/stokes_resultants.py) uses the discriminant of the polynomial of pair sums. Both inputs and outputs are exact.

## 9. Removing the versal family

The [four measurements theorem](evaluation.pdf#page=373) needs only the isomorphism class of the Milnor algebra. On a generic deformation of its equations let $T$ multiply by a generic quadratic probe. Form $T\otimes 1+1\otimes T$ on the exterior and symmetric squares, denoted by $T_-$ and $T_+$. Use $D$ for the colength of the original evaluation order and $S,L_-,L_+$ for the power orders of $T,T_-,T_+$. All are negative first variations. Then

$$
\begin{aligned}
C &=2D, & M &=\binom{\mu}{2}+S-3D,\\
\mathrm{mixed} &=3\binom{\mu}{3}+L_+-L_--3S, &
\mathrm{pure} &=3\binom{\mu}{4}+L_--(\mu-2)S.
\end{aligned}
$$

The [change of generators argument](evaluation.pdf#page=374) preserves all projected leading spaces under matched generic perturbations. The few contracted orders needed for these formulas require an additional quadratic identity. A linear probe alone can fail already for the four vertices of a rectangle.

The [trace implementation](../invariants/lab/four_readings.py) lifts multiplication matrices in a fixed basis. Coefficients through degree $\mu(\mu+1)-2$ suffice. The [Newton calculation](../invariants/lab/newton_bifurcation.py) stops adding terms to the function at the first plateau of the truncated quotient length. It uses independent coefficients for the allowed monomials. The general symbolic ranks can be expensive. The homogeneous simplex, corank one and length four at corank two have shortcuts.

## 10. Higher stationary values

For jet order $m$ on a complete intersection, the [truncated de Rham complex](evaluation.pdf#page=387) computes the correction to $(2m+1)\delta(A)$ in the colength of $P_m$. In two state variables the correction is the length of the first cohomology. It is positive for a minimal two-variable presentation and $m\ge1$.

For a particular stationary value vector, the [contact estimate](evaluation.pdf#page=390) bounds the remaining discriminant factor on every subset. A real triple has an extra restriction from adding the three signed differences. The [exact examples](../invariants/lab/jet_contacts.py) attain both the real and complex constants through order three. Optimality for larger orders is not established.

The [reciprocal family](evaluation.pdf#page=434) has sheets $(t^2u_i,t^{n-2}/u_i)$ where $\sum_i1/u_i=0$. For $n\ge6$ write $H(X)=\prod_i(1-X/u_i)$ and $r=n-2$. In stationary order $s\ge1$ the correction to $(2s+1)\delta(A)$ is

$$
(2s-1)r+2\mathbf 1_{\{[X^{2s-1}]H^s=0\}}.
$$

One additional full reading on a [lattice of differences](evaluation.pdf#page=439) detects the exceptional coefficient. The first few such tests characterize reflection symmetry. For general directions the scalar tables only see the size of the labelled subset at every stationary order. The [integral action on triples](evaluation.pdf#page=443) already recovers the directions up to an affine transformation for $n\ge5$. Locating the pole requires larger subsets.

## 11. From lattice entropy to signed tropicalization

The [signed comparison](evaluation.pdf#page=286) works for any row lattice over $\mathbb R[[t]]$, of rank $r$ on $n$ labels. It uses the entropy differences in [Elmaazouz, Theorems 1.10 and 1.12](https://arxiv.org/pdf/2512.12127#page=4). Force an independent set of coordinates $J$ to zero. Outside its closure, the minimum order of coordinate $i$ is $m_i=\delta(J+i)-\delta(J)$. Keep the closure precisely when every pair outside it satisfies

$$
\delta(J+i+j)>\delta(J)+m_i+m_j.
$$

The normalized leading terms then form a single line. Relative to one reference coordinate, a positive feasibility test on each other coordinate determines its sign. Use the complement of each retained closure as one support, allowing a simultaneous sign reversal, nonnegative shifts and coordinatewise minima with consistent signs at ties. Every such generator is needed. The largest projection used by a test is at most $\min(n,r+1)$, and this is sharp in general.

The [decoder](signed_lattice.py) takes a dictionary of colengths indexed by frozen label sets, using infinity for dependence, and a callback for the binary tests. It returns the minimal generators and answers signed membership queries. [Independent checks](check_signed.py) compare the output with direct real coefficient spaces on 2,099 price vectors.

The [sparse row theorem](evaluation.pdf#page=293) asks what is lost even if the actual coefficients of every probe are available. In the monogenic family with distinct generic first directions, the data on every stationary order, one query at a time, recover exactly the original order modulo $t^k$ when $2\le k\le n-1$. A family of dimension $\binom{n-k}{2}$ can still agree when $k<n-1$.

The [rotation test](evaluation.pdf#page=297) compares the parity of two finite conditional orders on a dependent leading pair. This unsigned test can decide [equivalence of a real family to its reversal](../applications/statistics/indices.pdf#page=218) in the $D_n$ series with distinct even height germs. The proof uses the [four-label inverse](../applications/statistics/indices.pdf#page=211). Outside the hypotheses the same parity information need not decide equality of orders.


## 12. Whole branches

In a split curve the labels above a single branch may have to be kept together. The observations then use the same positive number of copies of every sheet in a branch, with a separate input and output coordinate for each copy. The [price formula](evaluation.pdf#page=175) follows from the same permutation calculation as the ordinary scalar table. The missing data are encoded in how the optimum changes with these counts.

| Resource for fixed indices $e_1,\ldots,e_r$ | Bound at normalization defect at most $D$ |
| --- | --- |
| Adaptive readings at a single chosen discount | $O_e(1)$ for the entire function |
| Bits in the answers taken together | $O_e(\log(D+2))$, optimal in order for total rank at least two |
| Copies of one sheet in any reading | At most $O_e(D+1)$. See the [full table](evaluation.pdf#page=190) for the sharp rates with omission allowed. |
| Readings selected in advance | $\Theta_e(D^p)$ with the exponent below, for total rank at least two |

Let $m$ count the indices at least two. Then $p=\max(0,m-1)$ unless every index equals two. In the latter case $p=\max(0,m-2)$ by the [equal-count argument](evaluation.pdf#page=194). These list bounds hold even with all counts required positive.

For the optimal copy bounds allow omission of whole branches. At $p=0$ the required number is bounded. At $p>0$ it grows linearly except for $(a,b)$ and $(1,a,b)$ with $a,b\ge2$, up to permutation. In those cases [one chosen discount](evaluation.pdf#page=202) requires order $D/\log D$, while [varying the discount](evaluation.pdf#page=203) permits bounded counts. The [examples](evaluation.pdf#page=206) distinguish list length from the copy requirement.

If every branch must occur, only the varying-discount rule at $(1,e,f)$ with $2\le e\le f$ can change the growth. The [positive-count theorem](evaluation.pdf#page=207) gives a bounded budget when $e=2$ or $\gcd(e,f)=1$. Otherwise it takes order $D/\log D$ copies even with varying discounts. [Four pairs of rings](evaluation.pdf#page=216) illustrate the obstruction.

The constants can be large and the general decoder has classical cost polynomial in the numerical bound for fixed indices. [Pages 177–179](evaluation.pdf#page=177) explain how a single answer encodes multiple groups at an optimizer tie. [Pages 180–181](evaluation.pdf#page=180) recover the full piecewise linear function. For two branches the [earlier analysis](../invariants/repetition-bounds.pdf#page=25) gives sharper copy counts, including the effects of varying the discount.

The [exact decoder](../invariants/lab/adaptive_filtration.py) takes a minimal polynomial. A separate two-branch variant takes a fixed-point integer and rejects ambiguous answers. The [verification](../invariants/lab/check_adaptive_filtration.py) compares with truncation of the actual curves, including the three-branch example where every unpriced Smith list agrees. The supported algebraic oracle and the grid existence argument for logarithmic precision have different scopes.

## 13. From a homogeneous potential to a polar fiber

For a smooth homogeneous form $C$ of degree $d$ in projective space, solve the gradient equations of $L+C/d$ with $L$ linear. Dividing a position by its $L$ coordinate reduces the problem to the critical scheme of $C$ on $L=1$. The [projective version](evaluation.pdf#page=448) remains valid at zero heights. This is an ordinary change of coordinates followed by a cyclic cover. Over a disk one must also account for the powers of the parameter by which the positions were scaled.

For a ternary cubic the four polar directions each have two opposite lifts. On complete pairs the [one-discount theorem](evaluation.pdf#page=453) identifies the action measurements with the scale and the four-direction scalar table. It uses equality of the two optimal prices in each pair. The [five-label test](evaluation.pdf#page=454) reads a sign in the unique linear relation among representatives. Its exponents depend only on the orbit data once the representatives are aligned. See the [odd inverse](../applications/statistics/indices.pdf#page=329) for what the signs determine in a statistical model.

## 14. An action on the solutions of an inverse problem

Start from four critical heights with monic polynomial $P$. Each affine class of plane cubics with squarefree binary top and these heights gives a monic quadratic $Q$ for which $Q^2-P$ is the cube of an affine polynomial over the complex numbers. [Three minors](evaluation.pdf#page=457) express the condition without choosing a cube root. The resulting rank-nine algebra gives an explicit quotient of the $D_4$ Lyashko–Looijenga map. [Affine rigidity](evaluation.pdf#page=456) connects it to classes of marked actions over a disk, after any necessary ramification.

There are two actions to distinguish. On a simultaneous collision of the four critical points, the original marked integral action chooses one of the [nine flex tangents](evaluation.pdf#page=461). Its scalar table alone forgets the entire choice. On the nine choices themselves the action has colength twice the order of the quartic discriminant. The two kinds of [length-three collision](evaluation.pdf#page=465) show why the inverse needs two coordinates.

Run the [exact solver](inverse_algebra.py) at the repository root to obtain the cubics for four given values or the corresponding eight opposite heights.

```sh
python3 -B foundation/inverse_algebra.py 0 1 2 3
python3 -B foundation/inverse_algebra.py 1 2 3 5 --opposite --csv Odd-inverse.csv
python3 -B foundation/check_inverse_algebra.py
```

Each CSV row uses a real root $z$ of the polynomial in the indicated interval. For a rational root both endpoints coincide. The columns $a,b$ give $Q$, the next four coefficients give the plane polynomial on [page 341 of the statistics chapter](../applications/statistics/indices.pdf#page=341), and the final three entries give the remaining critical position and the numerator of the real invariant at zero. For general quartics the Python class `InverseAlgebra` returns multiplication matrices, the trace pairing, the reduced coordinates and their multiplicities. The [finite checks](check_inverse_algebra.py) also verify the universal Hessian and characteristic polynomial identities.

## 15. The inverse order in simple types

For heights $h_i$ in a simple type of Milnor number $n$ there are two questions. The critical action on the $n$ labels measures one realization. The inverse action on $N$ labels measures how the realizations themselves meet. Here the classes are taken over a common splitting disk, with the height germs pairwise distinct and the nondegenerate quadratic ranks specified.

For example the $E_8$ inverse has 2,531,250 complex classes. With all heights real and distinct, 4,056 are real. On the complex classes the [mean cost of deleting label $i$](evaluation.pdf#page=473) is

$$
\frac{2}{15}\sum_{l\ne i}\nu(h_i-h_l).
$$

This holds at arbitrary contact orders. For a [dense set of rational choices](evaluation.pdf#page=479) scaled by $t^{15}$ even the stationary tables with extra rows over a fixed number field agree across the classes. To separate the real answers the [decision trees](../applications/statistics/indices.pdf#page=352) use signed membership tests on a certified range of heights.

The [graded computation](simple_inverse.py) works directly with weights, including a cyclic quotient after removing the reflections. The output gives the rank, trace discriminant exponent and coefficient in the mean deletion cost. With `--csv` it gives the Smith list when all height differences have order $Ds$, recording an exponent $js$ by its weight $j$. With `--socle` it counts the generators of the trace dual at complete collision.

```sh
python3 -B foundation/simple_inverse.py A3 A4 D4 D5 E6 E7 E8 --csv Inverse-weights.csv --socle
python3 -B foundation/check_simple_inverse.py
```

The [checks](check_simple_inverse.py) test ranks, symmetry of the character tables and the count of dual generators through rank fifteen, including the exceptional types. They also use the two independent low-rank presentations for $A_3,D_4$.

## 16. Generating the rows from a symmetric pencil

For a matrix $K(x)=(I+\sum_i x_i A_i)^{-1}$ the coefficients of $\operatorname{Tr}(W K(x))$ can be prescribed on a lower set exactly when the corresponding coefficient matrices are independent. The [plane criterion](evaluation.pdf#page=484) tests this by cyclicity in every complex direction. More generally [one rational construction](evaluation.pdf#page=485) encodes products by the shortest paths in a tree. Its size is of order $d^{k/2}$ for all jets through degree $d$ in fixed dimension $k\ge 2$ and of order $N$ for the entire hyperbolic cross of product bound $N$.

This is a way to generate the evaluation rows. For any given local algebra of length at most $N$ scale its generators so that a basis of monomials can be detected by the independent coefficients. After this change the entries of $K$ span the algebra. The same rows generate on a finite flat deformation by Nakayama. The [statistical application](../applications/statistics/indices.pdf#page=358) adds a positive definite sample giving a prescribed determinant normalization. It also gives the exact minimum $d+1$ for two-variable open jet control. The [tree generator](../invariants/lab/tree_jets.py) and [finite checks](../invariants/lab/check_symmetric_jets.py) implement both coefficient and positivity calculations.

## 17. Optimal degree and short lists of rows

How many powers of the generators are needed after a nonlinear local change of coordinates? Let $W_k(d)$ count the monomials of weighted degree at most $d$ for weights $1,2,\ldots,2$. In length at most $N$ the exact worst ordinary degree of spanning is the largest $d$ with $W_k(d)\le N$. The proof [differentiates a relation](evaluation.pdf#page=491) along a quadratic substitution. A standard monomial in the resulting basis remains standard when two of its letters are replaced by any one variable. From one pure power the entire weighted list follows.

The [coordinate algorithm](degree_coordinates.py) accepts multiplication matrices in a fixed basis and the column of the unit. Running it on the example in that file takes the degree of spanning from 28 to 14 to 8. The general upper bound for that length and dimension is 11. A different chart of the same quotient gives the [two explicitly certified samples](../applications/statistics/indices.pdf#page=372).

There is a second way to reduce the number of rows. Retain $q$ integral slices, normalize by an invertible combination and take the span of their pairwise products. The [two-factor theorem](evaluation.pdf#page=494) shows that at fixed generator count the smallest $q$ satisfying $q(q+1)/2\ge n$ suffices for large rank $n$. This bound is for the stated operation. It does not limit other measurements of a known tensor.

The [checks](check_degree_coordinates.py) enumerate 13,493 lower sets, test the [sharp plane rank profile](evaluation.pdf#page=498), run coordinate changes and give two modular product certificates.

## 18. Which observations distinguish an action from a matrix?

The comparison on [pp. 217–233](evaluation.pdf#page=217) is the next step after the basic equivalence on [p. 150](evaluation.pdf#page=150). It applies to full lattices with a partition of the sheet set. Both observers get the partition. One may shift each block independently before taking a Smith list. The other may repeat sheets with counts constant on each block. Shifting columns is a stronger matrix operation than choosing unions or duplicating columns.

For an individual lattice, the block calculation gives an upper bound on every action reading. At fixed discount, this upper bound is attained for every count vector exactly when certain flags of leading coefficients satisfy the [rank criterion](evaluation.pdf#page=218). Prescribe additional vanishing orders on the other blocks and project each leading space to a subset of the distinguished block. The discounted sum of ranks per coordinate must be at least the corresponding average on the whole block. These are the [torus semistability inequalities](evaluation.pdf#page=222) of the weighted flag when the discount is rational and the residue field is complex. Symmetry of the minor orders with transitive action on each block is sufficient. This explains [why independent shifts close the gap for whole branches](evaluation.pdf#page=220).

The [endpoint formula](evaluation.pdf#page=226) identifies the first loss from imposing common prices as a weighted relative entropy. The [fixed-placement inverse](evaluation.pdf#page=227), with a supplied conductor bound and suitable parameters, recovers the shifted Smith data and the minimum-norm distributions by finitely many exact readings. Its copy counts may be large. The earlier [finite-precision theorem](evaluation.pdf#page=173) uses more structure.

For an entire class of orders, asking whether the shifted lists determine the action allows other possible formulas too. The [classification on p. 229](evaluation.pdf#page=229) treats this separate question. At every interior placement and discount, a mixed partition with at least two blocks and a nonsingleton block admits two local orders distinguished by the action alone among these observations. With a single block, multiplication forces sufficiency through three sheets. For local orders of size $n\ge4$, a single block suffices exactly at $q\le1/(n-1)$.

Run `python3 -B foundation/block_actions.py` for the [three-sheet example](evaluation.pdf#page=224). Run the [independent verification](check_block_actions.py) to compare projected coefficient ranks with all permutation slopes and to check explicit strict bounds. No implementation of an abstract placed functional is required.

The [inverse](block_inverse.py) on [p. 233](evaluation.pdf#page=233) uses block sizes and a conductor bound to choose the placement, discount and all count vectors before seeing any answers. Given certified scalar intervals it enumerates the possible conditional distributions and rejects ambiguity. The [round trip](check_block_inverse.py) independently generates 290 intervals from matrices using the original principal partition calculation. At 44 fractional bits it recovers 145 distributions and every quota minimum in these examples. No uniform 44-bit guarantee is assumed.

## 19. The least trace degree

Give the matrix observer the whole inclusion up to an integral change within each block fixing the unit. Add all polynomial probes through a given total degree invariant under relabelling the sheets in each block. The [degree theorem](evaluation.pdf#page=234) classifies the minimum degree determining all scalar action readings. For at least two blocks, sizes at most two need at most quadratic data. With a block of size three or larger the cubic trace is necessary in general. This holds even over the reals and for local orders. The lower bound uses a [reflection](evaluation.pdf#page=236) preserving the unit, block traces and Hermite forms simultaneously. The upper bound uses the classical identity pairing a product against a third argument by the cubic trace. The necessity concerns the stated invariant probes.

## 20. One polynomial and hidden pairs

For a [monogenic order](evaluation.pdf#page=238) every subset colength is a sum of pair contacts. With at least two blocks, shifted Smith lists determine all repeated action readings over this class exactly when every block has size at most two. For these sizes, the [reconstruction algorithm](block_contacts.py) actually recovers every contact up to exchanging the two roots of any pair. It uses quadratically many quota minima in the number of blocks and each quota has support at most four. The [eight-root example](evaluation.pdf#page=240) proves that three blocks per query can be insufficient. The [exact checks](check_block_contacts.py) exhaust 11,169 instances through six roots and verify the explicit changes of basis.

In the opposite direction, [four roots](evaluation.pdf#page=241) already separate two monogenic orders with the same matrix up to an integral change within a block of three preserving even the linear trace. The [padding argument](evaluation.pdf#page=242) works at every fixed discount and interior placement. These statements concern arbitrary prescribed groups of roots. Requiring groups to be full orbits of a symmetry preserving the contact matrix changes the problem.

## 21. Recovering the tree from one initial flag

For roots of one polynomial let $F_j$ be the space of coefficients at order $j$ of rows vanishing to order at least $j$ on every sheet. The [splitting formula](evaluation.pdf#page=246) recovers the first contact and reads all child flags from this single nested list. The [reconstruction theorem](evaluation.pdf#page=245) works after an unknown orthogonal change within every block fixing the constant vector, provided each block contains at most three sheets. The key is to end at the last member of each residual Smith tie. The resulting projections detect the proportions of each block in the children.

This sharpens the general trace comparison in the monogenic case. For several blocks the least degree of invariant polynomial probes needed with the unital inclusion is as follows.

| Maximum block size | Degree to recover all action readings |
| --- | ---: |
| One or two | 0 |
| Three | 2 |
| Four or more | 3 |

The lower bound at three uses a [simultaneous integral change preserving linear traces](evaluation.pdf#page=243). The [group of four](evaluation.pdf#page=250) can be hidden even from the block Hermite forms. Over all monogenic orders these degrees hold at every fixed discount and placement. The degrees also hold on local monogenic orders when all discounts must be covered. For the last row the attached local examples use discounts sufficiently close to one.

The [rational decoder](flag_contacts.py) uses the block projectors and the input row spaces. Its [independent tests](check_flag_contacts.py) first reduce the actual polynomial evaluations and then hide the coordinates by rational orthogonal maps. The reference tree comes directly from root coefficients. The same checks verify the leading Gram determinants of the four-root obstruction.

## 22. The diagonal on Cartesian powers

When copies are compared, the permitted operation matters. With independent relabellings of each position, the [integral counterexamples](evaluation.pdf#page=236) survive matrix observations on every product. With simultaneous relabellings the observer can also ask if two positions refer to the same sheet. The permitted subsets are all unions of equality and block patterns.

The [frame theorem](evaluation.pdf#page=254) identifies the complete information in this second model. For any full lattice, one fixed matrix scalar on every invariant subset of every power determines the entire labelled colength tables of every power, up to a common permutation. One fixed interior action scalar gives the same information. The proof uses a tuple of temporary labels. Lifting one coordinate supported on a particular frame costs a bounded number of orders independent of how many subsequent tests use it. The [finite bound](evaluation.pdf#page=256) is large.

For sections $t^b x_i$ from a constant configuration, the [equivalent invariant](evaluation.pdf#page=257) is the ideal of all rational polynomial relations after affine normalization, up to relabelling. The [word construction](coincidence.py) uses only subsets of Cartesian powers. Over the rationals this recovers the actual affine class. On moving directions it recovers [truncated orders of polynomial values](evaluation.pdf#page=259). Purely transcendental parameters need not be distinguished.

The [midpoint test](evaluation.pdf#page=260) returns to the first counterexample on [p. 152](evaluation.pdf#page=152). For the roots $(0,t,2t)$ and $(0,t,3t)$ the action needs three positions when repetitions of equality patterns are allowed. A matrix observer with arbitrary shifts on every pattern needs four. In the fourth power just one Smith order moves. The [checks](check_coincidence.py) compute every smaller pattern union, check the action formulas against every subset constraint, test the two colength formulas on arcs and verify polynomial relations by linear ranks.

## 23. How many matrix positions can one action replace?

**There is no universal arity bound.** Assume one observed block. The matrix observer may shift every equality pattern independently, read all Smith factors and make any number of queries on up to $k$ positions. For every $k$ the [unbounded arity theorem](evaluation.pdf#page=265) gives two local orders of conductor exponent two with identical answers. A single unshifted action reading on the original sheets separates them. This quantifies the [equivalence with all Cartesian powers](evaluation.pdf#page=254). It compares observations. The matrix computations that evaluate the action from an already given lattice have a different cost model.

In the examples the constant coefficient is shared, the first coefficient is constant on each hidden cluster, and the coefficients from degree two onward are free. The special algebra is always a square-zero extension of the residue field. When all cluster sizes are at least $2k-1$, the [moment theorem](evaluation.pdf#page=266) identifies exactly the information through arity $k$. It consists of the cluster count, the sheet count and the power sums of cluster sizes through degree $k-1$. Polynomiality follows by marking a few letters and averaging over the remaining permutations. To read each successive moment, use all words with exactly one duplicated letter. The [nonzero leading coefficient](evaluation.pdf#page=270) comes from the incidence matrix of a connected bipartite graph.

For a quick example use [54 sheets](evaluation.pdf#page=272), with cluster sizes $(6,9,9,30)$ or $(7,7,10,30)$. All shifted lists agree through three positions, while the last multiplicity in one four-position test is 94,116 or 94,118. The action distinguishes the orders directly at the midpoint with discount one half. The [robust separation](evaluation.pdf#page=275) handles any prescribed arity and a fixed absolute error with polynomial rank. The [example generator](cluster_moments.py) gives an explicit family with first matrix distinction exactly at the next arity. The [rational checks](check_cluster_moments.py) verify the 54-sheet ranks, compare 44 smaller ranks directly and certify a gap greater than one at 168,030 sheets.

## 24. Which classical operations remove the gap?

The [linear observation theorem](evaluation.pdf#page=276) lets the matrix observer combine arbitrarily many tensor inputs and evaluate them by arbitrary linear combinations using only the letters of an output tuple. With at most $k$ distinct letters in any tuple the data are precisely the power sums through degree $k$ when all hidden sizes are at least $2k$. The same hidden-cluster examples therefore apply. The [critical level construction](evaluation.pdf#page=280) realizes these orders on all sheets sharing one critical value of an explicit polynomial, with the same Morse index on that level.

Give the observer independent rows from the scaled trace dual. Now a [two-letter test](evaluation.pdf#page=278) recovers all cluster sizes. It measures rank defects at reciprocal integers. The [verification](check_cluster_dual.py) constructs the dual by matrix inversion and recovers both 54-sheet examples. It also checks all sign choices on five small critical levels. This is an exact limitation of the separation theorem. No cluster names are given to the matrix procedure.

## 25. A canonical partition for price minimization

The [coarsest refinement theorem](evaluation.pdf#page=281) finds the largest possible blocks, starting from a given partition, on which averaging prices always preserves the optimum. It works at one discount or simultaneously at every discount. The [algorithm](price_refinement.py) splits along minimum-norm points of exposed faces. Every such split is forced. The [leverage procedure](evaluation.pdf#page=282) is an alternative that can use more blocks. Its projector diagonals come from the trace dual. On general rational lattices the [linear simulation](evaluation.pdf#page=283) allows independent parameter substitutions on matched copies and uses at most one more position per pass. For lattices with independent coefficient spaces no substitutions are needed.

The [small checks](check_price_refinement.py) exhaust all competing partitions on 33 inputs with their discount choices. They compare 783 pairs of primal and dual leading spaces. They compute with the actual generators, and do not expand the full anonymous linear systems in the simulation theorem.
