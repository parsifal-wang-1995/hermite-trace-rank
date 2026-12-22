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
