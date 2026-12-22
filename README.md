# Arithmetic tensor geometry on trees

[**Paper** · 29 pages](paper.pdf)  ·  [**Application notes** · 21 pages](notes.pdf)

What does the position of a tensor index tell us about a finite algebra? Start with the multiplication tensor of an order $B$ of rank $n$ with étale generic fiber. On a line with one input between the other two sites, the log value is the span times $\log n$. Move that input out along a third arm. For fixed positive arm lengths of total length $W$, every functional satisfying the local rules on the tree obeys

$$
\lim_{s\downarrow 0}\frac{W\log n-\Pi_s(B\times B\to B)}{s}
=\frac{v(\operatorname{disc} B)}{2n}.
$$

If the new arm shrinks proportionally to $s$, a different limit gives the evaluation data on the generic points. [Two colliding roots](notes.pdf#page=2) illustrate both calculations.

The junction matters. Over the integers localized at $2$, the equation $X(X-2)=0$ has discriminant $4$. With $v(2)=1$, the first loss is $s/2$ on a tripod. On a planar triangle with the same pairwise distances the loss is exactly zero for every scale. [Corollary 10.2](paper.pdf#page=28) gives a family for every prime.

## The argument

| Question | Main result |
| --- | --- |
| Which value do the local rules determine? | [Theorem A](paper.pdf#page=4) gives a largest functional on a metric tree and uniqueness on a line. Its matrix factorization selects canonical lattices. [Koszul flattenings](paper.pdf#page=15) recover three-site line values from explicit matrices. |
| Can a change of position be reversed? | [Theorem B](paper.pdf#page=18) recovers the original function of an input lattice from the new one at a single positive edge length. |
| Which classical invariant does the derivative recover? | [Theorem C](paper.pdf#page=20) gives the coefficient valuation of a determinant with matrix variables. For representations of a fixed algebra, varying the parameter lattice determines exactly the semisimplification. |
| What detects a nonsplit action? | [Theorem 8.3](paper.pdf#page=22) combines two positions on one line. Varying the module lattice as well recovers the action up to integral conjugacy on any prescribed lattice. [A square-zero operator](notes.pdf#page=21) illustrates the difference. |
| How does this apply to a finite scheme? | [Theorem D](paper.pdf#page=25) gives the discriminant formula. [Theorem E](paper.pdf#page=27) identifies the derivatives on labelled subsets with the projected colengths of the order. |

The inverse over all lattices uses an algebraically closed extension with real value group. The labelled inverse requires separate observations on the chosen subsets. Uniqueness on a branching tree is open here. A triangle and its matching tripod agree on all subset widths. [Theorem 6.3](paper.pdf#page=16) distinguishes them on the action of an order on just two points. At large valuation scale the exponential decay rate is their contact order divided by the distance from the parameter site to the opposite segment. This distance is different in the two geometries.

## Applications

The notes develop [integral actions and their scalar readings](notes.pdf#page=4), [normalization](notes.pdf#page=6), [curve singularities](notes.pdf#page=10) and [real critical points](notes.pdf#page=12). The [covariance model](notes.pdf#page=14) shows both recovery and a limitation. Two positive sample paths give equal scalar readings on every labelled subset, but their absolute alternating Morse counts are 2 and 0.

## Sources and reproduction

The [paper source](paper.typ) and [notes source](notes.typ) are self-contained Typst files. These are research drafts with written proofs. To reproduce the PDFs using Python 3.11, run

```sh
python -m pip install typst==0.15.2 PyMuPDF==2.3
python build.py
python build.py --check
```

The [build script](build.py) uses a fixed timestamp and bundled fonts, checks internal link destinations and verifies that the notes cite the correct theorem pages. The check compares both PDFs byte for byte. Earlier manuscripts, calculation scripts and partial formal proofs remain available in [the previous revision](https://github.com/parsifal-wang-1995/hermite-trace-rank/tree/582d5fb57f743db55da4a3f7e14b3ecb0ef0dc10).
