# Lean proofs for the two recovery questions

This is a standalone Lake project. It pins Lean and mathlib to **v4.37.0**. All names below are in `DegreeInvariants`. The [project entry point](DegreeInvariants.lean) imports the two proof chains. The [axiom audit](Check.lean) lists the results selected for a second check.

## Run the checks

From this directory, with Lean available through [elan](https://github.com/leanprover/elan), run

```sh
lake exe cache get
bash verify.sh
```

Using the mathlib cache is optional. Without it, `lake build` can build the imported mathlib modules from source. The first run needs access to the dependencies in [lake-manifest.json](lake-manifest.json). The script runs `lake build` and `lake env lean Check.lean` and checks that each selected declaration has exactly the standard axiom list `propext`, `Classical.choice`, `Quot.sound`.

To also replay every project module with the kernel and the paranoid kernel, then check the selected theorems and their dependencies with the external Rust checker Nanoda, run

```sh
bash verify.sh --full
```

[verify.sh](verify.sh) calls `leanchecker`, `leanchecker-paranoid` and `leanexport` with explicit module or declaration names. It streams the export to `nanoda_bin` using [nanoda.json](nanoda.json). The configuration rejects unlisted axioms. The checks used the binaries supplied with the pinned Linux release. The external step can require several gigabytes of memory. The large export and compiled dependencies are excluded from the repository.

### Verification on 18 December 2026

The clean project was built on Linux AArch64 with Lean 4.37.0 (`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`) and mathlib (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`). The dependency modules were built from source.

| Check | Result |
| --- | --- |
| Lake and `Check.lean` | All 27 selected declarations passed the axiom check |
| Kernel replay | 44 project modules passed in each of `leanchecker` and `leanchecker-paranoid`, including the entry point |
| Nanoda 0.4.31 | 63,954 declarations in the dependency closure of the selected results checked without error |

The separate `lean4lean` executable bundled for this platform rejected the format of the 4.37 object files. It is outside the verification procedure above. No result from that executable is claimed.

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
