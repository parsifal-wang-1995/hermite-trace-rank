# Lean proofs for the recovery hierarchy

This is a standalone Lake project. It pins Lean and mathlib to **v4.37.0**. All names below are in `DegreeInvariants`. The [project entry point](DegreeInvariants.lean) imports the proof modules for both original questions and the subsequent research collection. The [axiom audit](Check.lean) lists the results selected for a second check.

## Comparing orders

[JointMetric.lean](DegreeInvariants/JointMetric.lean) proves the joint submodularity of the finite-dimensional image size as both the input subspace and the kernel change. It covers modular lengths, finite weighted sums, passage to an infimum, monotonicity of unique minimizing prices, the comparison between two constant-price slices, the induced metric axioms and contraction under joining a common submodule. The [paper](../../foundation/evaluation.pdf#page=322) supplies the Smith integral, the price formula and boundary estimates required to apply these abstract results to evaluation actions.

## Positive probes and the ten-coordinate model

[PositiveProbes.lean](DegreeInvariants/PositiveProbes.lean) proves the scalar relation test and reconstruction up to reversal from comparisons with one reference. The reduction of the conductor calculation to this relation is in [the foundation paper](../../foundation/evaluation.pdf#page=157).

[CovarianceJets.lean](DegreeInvariants/CovarianceJets.lean) checks positivity, mass, the three homogeneous moment identities for the logarithm, the four leading critical directions, the relation coefficients and the two determinant sign chambers of [the statistical application](../../applications/statistics/indices.pdf#page=22). Substitute `u = c(1-c)` and `v = c²(1-c)t`. The positivity proof covers a box containing the whole parameter range. These results do not formalize local analytic finiteness, versality or the entire application.

To reproduce the [13 axiom reports](../checks/covariance-jets.txt) independently of other local modules, use the pinned toolchain and dependencies.

```sh
lake build DegreeInvariants.CovarianceJets
python3 -B standalone.py CovarianceJets > .lake/CovarianceJets.lean
lake env lean -DautoImplicit=false .lake/CovarianceJets.lean
```

## Run the checks

From this directory, with Lean available through [elan](https://github.com/leanprover/elan), run

```sh
lake exe cache get
bash verify.sh
```

Using the mathlib cache is optional. Without it, `lake build` can build the imported mathlib modules from source. The first run needs access to the dependencies in [lake-manifest.json](lake-manifest.json). The script runs `lake build` and `lake env lean Check.lean` and checks that each selected declaration depends only on a subset of the standard axiom list `propext`, `Classical.choice`, `Quot.sound`.

To also replay every project module with the kernel and the paranoid kernel, then check the selected theorems and their dependencies with the external Rust checker Nanoda, run

```sh
bash verify.sh --full
```

[verify.sh](verify.sh) calls `leanchecker`, `leanchecker-paranoid` and `leanexport` with explicit module or declaration names. It streams the export to `nanoda_bin` using [nanoda.json](nanoda.json). The configuration rejects unlisted axioms. The checks used the binaries supplied with the pinned Linux release. The external step can require several gigabytes of memory. The large export and compiled dependencies are excluded from the repository.

### Verification on 21 December 2026

The expanded project was built on Linux AArch64 with Lean 4.37.0 (`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`) and mathlib (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`). The dependency modules were built from source.

| Check | Result |
| --- | --- |
| Lake and `Check.lean` | All 560 selected declarations passed the axiom check |
| Kernel replay | 401 project modules passed in each of `leanchecker` and `leanchecker-paranoid`, including the entry point |
| Nanoda from the pinned toolchain | 75,717 declarations in the dependency closure of the selected results checked without error |

This run used the two Lean kernel replay executables and Nanoda. No result from the separate `lean4lean` executable is claimed.

## Where to start with the new work

Start with [ActionRecovery.lean](DegreeInvariants/ActionRecovery.lean). The theorem `Diagonal.placed_hierarchy` applies to two matrices on common column labels, with possibly different row types and tensor functionals. The two functionals obey the laws for the same integral norm.

$$
\left(Z_U(S)=Z_V(S)\text{ for nonempty }S,\ |S|\le k\right)
\Longleftrightarrow
\left(w_U(S)=w_V(S)\text{ for }|S|\le k\right).
$$

[IntegralGauge.lean](DegreeInvariants/IntegralGauge.lean) specifies the norm and divisibility, and [DiagonalRules.lean](DegreeInvariants/DiagonalRules.lean) gives the tensor laws at the midpoint. The laws include multiplicativity, integral restrictions, the two adjacent diagonal formulas and disjoint sums. Existence of such a tensor functional is an external input. The formula for arbitrary evaluation matrices is derived in Lean.

| Step in the [direct proof](../hierarchy.pdf#page=33) | Formal component |
| --- | --- |
| One pivot removes one term of the minor formula | [Upper bound](DegreeInvariants/PivotUpper.lean), [attainment](DegreeInvariants/PivotLower.lean), [triangular presentation](DegreeInvariants/PriceElimination.lean) |
| Two integral restrictions on powers | [Rounding the budgets](DegreeInvariants/RoundedSupply.lean), [extracting diagonals](DegreeInvariants/DiagonalExtraction.lean), [removing the height loss](DegreeInvariants/TriangularPowers.lean) |
| Finite brackets | [Iteration](DegreeInvariants/PivotIteration.lean), [unit weights](DegreeInvariants/PivotBounds.lean), [odd weights](DegreeInvariants/OddPrices.lean) and [relative width](DegreeInvariants/OddBounds.lean) |
| Direct and inverse formulas | [Price rule from tensor laws](DegreeInvariants/ActionRecovery.lean), [maximum minor weights](DegreeInvariants/MinorWeights.lean), [comparison from the infimum](DegreeInvariants/ExactPrice.lean) |

### From shifted pair values to the three-site reading

Start at [TwoToThree.lean](DegreeInvariants/TwoToThree.lean), the formal version of [the principal partition paper](../central-level.pdf#page=19). In namespace `DegreeInvariants.Grid`, the results `from_pair_values` and `repeated_from_pairs` identify the actual midpoint action with the sum of the central contributions, allowing arbitrary positive integer counts. Inputs are the two functionals satisfying the coordinate laws with the same discrete norm, the valuation step, a finite integral matrix with nonzero columns and an upper bound on the single-column increments. The proof of `depth_exists` also shows such a bound always exists. The finite levels use the prefix convention described on page 10.

| Part | What is proved |
| --- | --- |
| [Pair formula](DegreeInvariants/PairFormula.lean), [shifts](DegreeInvariants/ShiftedPairs.lean) | The ordinary two-site reading agrees with the unpriced minor sum. Integral column shifts supply the scores in the finite problem. |
| [Repetitions](DegreeInvariants/SpreadBounds.lean), [envelope](DegreeInvariants/PriceEnvelope.lean) | Linear lower bounds on the matrix cost, a tight bound at every price and convexity. |
| [Dual optimization](DegreeInvariants/DualOptimum.lean), [global price](DegreeInvariants/GlobalPrice.lean) | A unique minimizer on every box and a global minimizer, including cases where a coordinate of a supporting vector vanishes. |
| [Residual orders](DegreeInvariants/ResidualOrders.lean), [pivot comparisons](DegreeInvariants/PriceComparison.lean), [rectangle extension](DegreeInvariants/RectangleExtension.lean) | The increment bound passes through every elimination step. Compatible shifts admit a common elimination. |
| [Submodularity](DegreeInvariants/MatrixSubmodular.lean), [separation](DegreeInvariants/MatrixSeparation.lean), [assembly](DegreeInvariants/MatrixGeometry.lean) | The continuous conditions collected in [Grid.Data](DegreeInvariants/GridFamily.lean) follow from the matrix and tensor inputs. |
| [Cutoff](DegreeInvariants/BoxClipping.lean), [rounding](DegreeInvariants/GridTies.lean), [preserving support](DegreeInvariants/PriceCells.lean) | The box preserves the central level and the rounding convention preserves ties. |
| [Discrete minimum](DegreeInvariants/GridOptimum.lean), [splitting](DegreeInvariants/PrincipalCuts.lean), [termination](DegreeInvariants/GridPartition.lean) | The least grid minimizer detects the threshold. Recursion on a finite interval gives a ratio of increments at each central transition. |
| [Actual copies](DegreeInvariants/RepeatedValue.lean), [finite formula](DegreeInvariants/CentralTheorem.lean) | Single and repeated evaluation actions agree with the principal partition expression. |

The all-site formula, bit complexity, performance of the example solver and lower bound on the required range are separate from the midpoint formalization.

### Generate one file

[standalone.py](standalone.py) collects the required imports and proofs into one Mathlib-only file. Use Python 3.10 or later. For example, from this directory run

```sh
python3 -B standalone.py ThreeSiteHierarchy > ThreeSiteHierarchy.lean
lake env lean -DautoImplicit=false ThreeSiteHierarchy.lean
```

To check all packages from scratch with the compiled project library excluded, run `lake env python3 -B verify_standalone.py`. This requires the pinned dependencies. Each generated package is checked in its own Lean process.

The files are separate alternatives to using the project as a library. They declare overlapping names. Check them individually. For the full project just import `DegreeInvariants` and open the namespace of the same name. The [record](../checks/standalone.txt) is from checks with only Mathlib and its dependencies on the import path.

| Standalone choice | Entry point and scope |
| --- | --- |
| `CentralLevel` | [The full midpoint identity](DegreeInvariants/TwoToThree.lean) from the tensor rules, including unequal positive repetitions. |
| `ThreeSiteHierarchy` | [The direct midpoint theorem](DegreeInvariants/ActionRecovery.lean), [iteration bounds](DegreeInvariants/OddBounds.lean), [finite certificates](DegreeInvariants/HierarchyResults.lean), [submodularity](DegreeInvariants/Uncrossing.lean) and [chain comparisons](DegreeInvariants/ChainRecovery.lean). |
| `BranchFiltrations` | [Price duality](DegreeInvariants/BranchPrices.lean), [digits](DegreeInvariants/BranchDigits.lean), [coprime phases](DegreeInvariants/BranchPhases.lean), [selection with quotas](DegreeInvariants/BranchQuotas.lean) and Fourier minors. The passage from a curve ring to these data is a written proof. |
| `PrimeFourier` | [Chebotarev's prime Fourier-minor theorem](DegreeInvariants/PrimeFourier.lean) via [Euler derivatives](DegreeInvariants/EulerRemainders.lean). |
| `RepetitionBounds` | [Copy counts](DegreeInvariants/CopyBound.lean), [disjoint intervals](DegreeInvariants/CopyWindows.lean), [monotone prices](DegreeInvariants/PriceDescent.lean), [safe steps](DegreeInvariants/BudgetSteps.lean), [rational scales](DegreeInvariants/DoubledRational.lean), [wall moments](DegreeInvariants/AdaptiveWalls.lean), [sector changes](DegreeInvariants/SectorChanges.lean) and [two-by-two quotas](DegreeInvariants/PairBudgets.lean). The input constructions, coverage of sectors and assembly of the algorithms are in [the paper](../repetition-bounds.pdf#page=30). |
| `FivePointRoots` | [Sturm soundness](DegreeInvariants/SturmRoots.lean) and [all six real counts](DegreeInvariants/FiveCounts.lean). Inputs are the integer eliminants. Singular supplies these separately. Each calculation uses `decide +kernel`. |
| `StableReadings` | [Noise separation and midpoint inequalities](DegreeInvariants/StableReadings.lean). |
| `ConductorRecovery` | [Duality identities](DegreeInvariants/PolarizedCode.lean), [query bounds](DegreeInvariants/ComplementQueries.lean) and [adaptive reconstruction](DegreeInvariants/AdaptiveCharges.lean). Geometric realizations and the Jacobian input are separate. |
| `PlanePairs` and `PoincareRecovery` | [Pair profiles](DegreeInvariants/PairProfiles.lean), [odd packets](DegreeInvariants/OddPackets.lean), [smooth contacts](DegreeInvariants/SmoothContacts.lean) and [valuation histograms](DegreeInvariants/TwoGroups.lean). The topology and tree factorization are in the manuscripts. |
| `OverlapDegrees` | [Overlap comparisons](DegreeInvariants/EulerHierarchy.lean) and [the first missing moment](DegreeInvariants/MomentGap.lean), conditional on the algebraic degree formulas. |
| `SparseProjections` and `ImageDegrees` | [Projection labels](DegreeInvariants/SparseLabels.lean), [the exact power-sum cutoff](DegreeInvariants/SharpSite.lean) and [real module ranks](DegreeInvariants/FiberAction.lean). The generic sparse geometry is written mathematics. |
| `TropicalBound` and `LatticeRecovery` | [Transverse bound](DegreeInvariants/TropicalBound.lean), [product bound](DegreeInvariants/TropicalProduct.lean) and [finite lattice tests](DegreeInvariants/SignedTests.lean). The isolated-point extension uses a separate stability argument. |
| `PositiveSplitting` | [The limiting twenty-point system](DegreeInvariants/TwentyBranches.lean), with finite differences and the consecutive-zero test. Analytic lifting and the local length calculation are separate. |
| `RealPatchworking` and `RandomSigns` | [Cycle counts](DegreeInvariants/CyclePairs.lean), [moment separation](DegreeInvariants/SignMoments.lean) and [linear probes](DegreeInvariants/LinearProbes.lean). |
| `RandomZeros` and `RankInequalities` | [Modulus probabilities](DegreeInvariants/ProbabilityHierarchy.lean), [local moments](DegreeInvariants/MomentHierarchy.lean) and [an optimized Ingleton inequality](DegreeInvariants/IngletonValue.lean). |
| `AbelianSeparation` and `TwinPrices` | [An explicit eight-variable example and the closed-cone separation](DegreeInvariants/FourWitness.lean), and [the paired-price bound](DegreeInvariants/TwinMargin.lean). |
| `NewtonCertificates` | [The analytic certificate implication](DegreeInvariants/ScoreBalls.lean). The actual 5,289 boxes are checked in Python. The integral over complete quadrics is outside the Lean formalization. |

The full module tree also contains [genus separation](DegreeInvariants/GenusSeparation.lean), [reconstruction bounds](DegreeInvariants/Sublinear.lean), [real likelihood](DegreeInvariants/RealCritical.lean), [covariance pencils](DegreeInvariants/RealCovariance.lean) and [mixed powers](DegreeInvariants/MixedChains.lean). For exact hypotheses read the theorem statements and [the axiom list](Check.lean). The [verification record](../checks/lean.txt) includes each selected declaration, both kernel replays and the Nanoda result.

## 1. Inverse support

Start with [Profile.lean](DegreeInvariants/Profile.lean) and [Marked.lean](DegreeInvariants/Marked.lean).

| Declaration | What the statement checks |
| --- | --- |
| `Sheets.Data.rank_tests` | A rational torus point, splitting of the explicit algebra, and equality of its minimum multiplication rank with its degree are each equivalent to an integral rescaling. A failing test has rank at least three halves of the degree. |
| `Sheets.Data.recover_marked` | If two marked systems have the same minimum-rank locus, one integral linear equivalence identifies their exponent differences. The two fields may differ. |
| `Sheets.Data.lift_size` | If $D$ is the original count of distinct torus points, the power lift has dimension $h^nD$ for $h>0$, independently of the weights. |

The ground field of constants is algebraically closed of characteristic zero. The row index type also indexes the variables. Each row has a finite nonempty type of marked slots. The coefficient family is algebraically independent over $\mathbb Q$. The two inverse statements take $h\ge2$ and positive $D$. In [Torus.lean](DegreeInvariants/Torus.lean), `Torus` is a polynomial quotient with one variable for each coordinate and its inverse, with their product set to 1. `twist` gives the actual coefficient and exponent changes over `RatFunc F`. The rank is defined through arbitrary bilinear algorithms over that field.

Exponents and query weights are stored as nonnegative integers after translating each support and shifting each weight row separately. These operations multiply torus equations by units. `image_detected` proves that nonnegative queries cover the whole signed difference lattice. The final equivalence acts on the variable lattice. Changing a reference slot simply changes how the independent translations are written.

### Proof route

1. [Variations](DegreeInvariants/Variations.lean), [Linearization](DegreeInvariants/Linearization.lean), and [Face](DegreeInvariants/Face.lean) give independent coefficient changes into dual numbers, the logarithmic derivative of a cleared monomial, and generic simplicity. The same argument rules out a vanishing proper subsum.
2. [Initial](DegreeInvariants/Initial.lean), [NoPole](DegreeInvariants/NoPole.lean), [Monomial](DegreeInvariants/Monomial.lean), and [Rational](DegreeInvariants/Rational.lean) prove the rational-sheet obstruction at every finite nonzero parameter and the converse by rescaling. [Page 25 of the paper](../recovering-supports.pdf#page=25) explains the variation argument.
3. [Constant](DegreeInvariants/Constant.lean) and [Etale](DegreeInvariants/Etale.lean) deduce algebraicity of constant-system coordinates and finite étaleness from the equations. [BaseChange](DegreeInvariants/BaseChange.lean), [PointCount](DegreeInvariants/PointCount.lean), and [LiftSize](DegreeInvariants/LiftSize.lean) count the distinct points and their lifts.
4. [Multiplication](DegreeInvariants/Multiplication.lean) proves the lower bound over an infinite field. [Interpolation](DegreeInvariants/Interpolation.lean) constructs the matching upper bound for separable field factors. [Factors](DegreeInvariants/Factors.lean) and [Direct](DegreeInvariants/Direct.lean) connect this to the algebra of the equations.

**Boundary of this proof.** The identification of $D$ with the mixed volume is Bernstein's theorem, used outside this project. The algebra and lattice conclusions above do not assume Khovanskii's component count. The separate [Support.lean](DegreeInvariants/Support.lean) route has an explicit `ComponentCount` hypothesis for the numerical deduction in [pages 22–23](../recovering-supports.pdf#page=22). The geometric component theorem and the positive-characteristic argument are outside the formalization.

## 2. Grouped orders at three sites

Start with [Assembly.lean](DegreeInvariants/Assembly.lean). `Three.Reading s C x` connects **one input matrix** to the observed exponential value $x$ and the multiset $C$ of branch contact data. It requires an integral row change in both directions exhibiting the normalized blocks in their uniformizer power bases. It also requires the local discrete valuation and symmetry data in [Branch.lean](DegreeInvariants/Branch.lean) and a placed functional satisfying [Placed.lean](DegreeInvariants/Placed.lean).

| Declaration | What the statement checks |
| --- | --- |
| `Three.reading_value` | The value of the whole action tensor is the sum of the block contributions at placement $0,1/2,1$. |
| `Three.three_site_recovery` | At scale $s=1$, two such values agree exactly when their contact multisets agree, including repeats. |
| `Three.Branch.representative` | A recovered code determines all pairwise contact depths up to one relabeling on the block. |
| `Three.prime_three_site_recovery` | At $s=(\log p)/e$, a common ramification normalization and a degree bound $N$ suffice if $p>(2N)^{2^N}$. |
| `midpoint_injective` | The scalar map on all multisets of rational order lists with distinct entries, minimum zero, is injective at $s=1$. It has no placed-functional hypothesis. |
| `small_prime_collision` | The two explicit order profiles of sizes 4 and 3 agree at the usual prime scale for $p=2$. |

### Proof route

- [Labelling](DegreeInvariants/Labelling.lean) constructs simultaneous residue labels for nested homogeneous partitions. [Hierarchy](DegreeInvariants/Hierarchy.lean) and [Branch](DegreeInvariants/Branch.lean) derive them from congruences between conjugates. [Residues](DegreeInvariants/Residues.lean) and [Newton](DegreeInvariants/Newton.lean) construct the integral row operations and compute the orders. No Smith list is supplied to `Reading`.
- [Placed](DegreeInvariants/Placed.lean) works with $q=\exp(2\Pi)$ at the midpoint. It uses scalar values, the adjacent two-site rules on diagonals, products, integral maps, and the width-one disjoint sum rule on evaluation actions. It derives the rules for the auxiliary tensors. [Wire](DegreeInvariants/Wire.lean), [Threshold](DegreeInvariants/Threshold.lean), [Inertia](DegreeInvariants/Inertia.lean) and [Price](DegreeInvariants/Price.lean) prove the two inequalities and the limiting formula. `Three.block_price` allows general normalized weight and distance parameters.
- [Binary](DegreeInvariants/Binary.lean), [Radicals](DegreeInvariants/Radicals.lean), [Midpoint](DegreeInvariants/Midpoint.lean), and [Recovery](DegreeInvariants/Recovery.lean) prove square-class separation, radical independence, and recovery with multiplicities. [Contacts](DegreeInvariants/Contacts.lean) inverts the floor sums. [Evaluation](DegreeInvariants/Evaluation.lean) and [ThreeSites](DegreeInvariants/ThreeSites.lean) connect the calculation to individual blocks.
- [SignProduct](DegreeInvariants/SignProduct.lean) and [Eliminant](DegreeInvariants/Eliminant.lean) construct an integer polynomial from all sign choices. [PrimeLead](DegreeInvariants/PrimeLead.lean), [PrimeBlocks](DegreeInvariants/PrimeBlocks.lean), and [PrimeRecovery](DegreeInvariants/PrimeRecovery.lean) prove the leading-coefficient obstruction and the uniform bound.

**Boundary of this proof.** The project does not construct the normalization or a splitting field from an arbitrary polynomial, prove the local-field results that give the block presentation, or prove existence of an arithmetic tensor functional. These are genuine mathematical inputs. The Lean theorems also leave the rational-placement extension on page 16 and the separate variational formula on page 12 to the paper. No assertion about numerical conditioning follows from exact injectivity.
