# Formal results for the line theorem

[Weighted Hall theorem](ATG/TensorHall.lean) · [Axiom audit](Verify.lean) · [Written argument](../evaluation.pdf#page=362)

## What is checked

Work over any field $K$ with finite coordinate sets. A family of linear maps $f_a:K^I\to K^M$ has the weighted Hall property for nonnegative weights $p,q$ if

$$
p_-(S)\le q_+(T)
\quad\text{whenever}\quad
f_a(S)\subseteq T\text{ for all }a .
$$

The theorem `ATG.Hall.tensor` proves that the family of all pairwise Kronecker products has the same property with product weights. The formal statement places no bound on the cardinality of the map families. It has no probability normalization hypothesis. [The coordinate formula](ATG/TensorHall.lean) gives the action on every array.

For a threshold $t$ put $E_t=\{i:p_i\ge t\}$. In the formalization, the minimum weight is the sum over distinct levels of the gap from the preceding level times $\dim(S\cap K^{E_t})$. The maximum uses $\dim(\mathrm{pr}_{E_t}S)$. These are the flag expressions in the manuscript. Coordinate basis selection and the passage from a valued field to the initial array are separate steps of the written proof.

## A second proof of the interchange inequality

[Levels](ATG/Levels.lean) constructs nonnegative threshold coefficients. [Flags](ATG/Flags.lean) counts dimensions by successive row spaces after setting earlier rows to zero. [Weighted](ATG/Weighted.lean) proves the two outer estimates of the tensor product argument.

[Interchange](ATG/Interchange.lean) orders the first coordinates by increasing weight and the second by decreasing weight. Let $A$ be a suffix of rows and $B$ a prefix of columns. In a subspace $Y$ of the array space, first set all rows outside $A$ to zero and then project onto columns $B$. Counting this one space by rows and columns gives

$$
\sum_{i\in A}\dim(\mathrm{pr}_B Y_i)
\le \dim\mathrm{pr}_B(Y\cap K^{A\times J})
\le \sum_{j\in B}\dim(Y^j\cap K^A).
$$

Summing with the two sets of nonnegative gap coefficients gives the weighted interchange. This proof uses no adjacent swaps.

## Reproduce

Use Lean 4.37.0 and the Mathlib revision in the [shared project](../../invariants/lean/lakefile.toml). On a fresh checkout prepare the Mathlib dependencies in that project. The commands below run from the repository root.

```sh
(cd invariants/lean && lake exe cache get)
bash foundation/lean/verify.sh --full
```

The verification script compiles the sources in a temporary directory, treating warnings as errors. It checks the selected axiom lists. The full option also runs Lean kernel replay, paranoid replay and Nanoda on the selected exports. The audit permits only propositional extensionality, choice and the quotient soundness axiom.

The complete line theorem, including the determinant argument and valuation bounds, remains a written proof. The [older formal library](../../invariants/lean/README.md) has its own audit.

## A bound for a chain of intervals

The [argument combining the lattice systems](../evaluation.pdf#page=385) has a second formulation. For a monotone modular function $v$ on a lattice define

$$
d(A,B)=v(A\vee B)-v(B).
$$

For full lattices take $v$ equal to minus the determinant valuation. Then $d(A,B)$ measures the part of $A$ missing from $B$. [LatticeSize](ATG/LatticeSize.lean) proves the triangle inequality, a bound under simultaneous joins, and a bound for the meet of finitely many targets.

[Composition](ATG/Composition.lean) proves that the estimate for a finite set of possible orders composes along a chain. For an incoming object $x$ and candidate outputs $y_{ct}$ indexed by order $c$ and continuation $t$, it requires a common intermediate point below $\bigvee_c y_{ct}$ for every $t$. [Interval](ATG/Interval.lean) takes $\bigvee_c\bigwedge_t y_{ct}$ and pays for the missing parts by the one-sided differences. This gives a separate proof of the simultaneous choice argument.

[Profiles](ATG/Profiles.lean) uses interval integrals of the two weighted dimensions. For the lattice model it requires monotonicity of graded spaces and the integral dimension bound from Smith reduction. The diagonal projection inequality is proved for arbitrary valuation subrings below. For an interior family it assumes the weighted Hall property and compatibility with the graded spaces. [PathBound](ATG/PathBound.lean) proves that the sum of all path costs is at least the prescribed length $b$ when the input is full and the output is zero throughout the open interval $(0,b)$. The theorem `ATG.one_path` gives a tuple whose infimum cost is at least $b$ divided by the number of tuples.


## The diagonal projection inequality

[Residues](ATG/Residues.lean) constructs reduction of the integral part of a submodule over a valuation subring and proves the coordinate detection and normalization lemmas. [Diagonal](ATG/Diagonal.lean) proves the projection inequality of [the manuscript](../evaluation.pdf#page=380). The theorem uses the multiplicative valuation convention of Mathlib. The coordinates in the prefix have diagonal absolute value at least one after shifting. All others have absolute value less than one.

The proof kills fewer coordinates than the projected dimension by exact linear equations over the field. Normalizing the coefficients preserves a nonzero input projection. A second normalization after applying the diagonal gives a nonzero output residue supported on the desired prefix. [DiagonalBound](ATG/DiagonalBound.lean) supplies this comparison to the interval estimate by identifying the graded spaces with such reductions.

## Verification record

The Linux AArch64 run on 22 December 2026 checked the 18 listed declarations, replayed 14 modules in each of the two kernel modes, and checked 37,815 declarations in the Nanoda export including dependencies. The run used the pinned Lean and Mathlib revisions. These counts concern the formal results in this folder.
