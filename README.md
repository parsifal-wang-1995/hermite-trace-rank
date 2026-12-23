# Arithmetic tensor geometry and nonlinear algebra

[**Paper** · 126 pages](paper.pdf)  ·  [**Application notes** · 30 pages](notes.pdf)

The minors of a matrix determine its Smith orders. What can we recover by extending this measurement to tensors?

Start with the [three formulas on page 1](paper.pdf#page=1). Page 2 connects them to multiplication in a finite algebra. Page 3 explains the connection to marginal spectra and gives a proof guide.

## One theorem, three descriptions

In the [local rules of arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L238), the positions of the indices determine the cost of sharing a label. On a metric tree, the **largest local value** admits three equivalent descriptions.

| Starting point | Construction |
| --- | --- |
| Lattices | [Theorem A](paper.pdf#page=5) minimizes a sum of matrix costs. In a fixed minimal representation the optimizing lattices are unique up to rescaling. |
| Polynomials | [Theorem 3.5](paper.pdf#page=15) interpolates the matrix metrics on the cuts by maximal plurisubharmonic segments. [Theorem 3.6](paper.pdf#page=16) shows that this interpolation respects products exactly for noncrossing cuts. |
| Tensor powers | [Theorem 6.9](paper.pdf#page=34) recovers the minima from growth rates of decompositions into summands, each measured across one cut, and proves the converse. With trivial valuation a star gives [weighted slice rank](https://hexagonmath.org/pdf/2612.01299v1). |

The rules force this value on a line. **Uniqueness on branching trees is open.** In equal characteristic [Theorem 6.12](paper.pdf#page=39) reduces it to the residue field. In mixed characteristic, assuming residue-field uniqueness, it remains to test lifts of full diagonals. On stars [Theorem 6.13](paper.pdf#page=42) reduces the question to semistable tensors with equal dimensions and equal arms. For such $n\times n\times n$ tensors on unit arms, [Corollary 6.14A](paper.pdf#page=45) raises the lower bound from $2\log n$ to $2\log n+\log\log n-O(1)$. The largest value is $3\log n$.

[Theorem 6.16](paper.pdf#page=48) shows that any two choices of functional on trees meeting at one vertex extend together. [Theorem 6.17](paper.pdf#page=49) gives a continuous path from every local functional to the largest one. The values on each tensor increase weakly along the path. The tree, field and scale stay fixed. For a leaf tensor, [Theorem 6.11](paper.pdf#page=37) and Theorem A give the endpoints of the full interval of values. [Corollary 6.19](paper.pdf#page=52) calculates both endpoints by integral comparisons, even if values on a subtree are prescribed.

## What finite algebras tell us

Over a nontrivially valued field, the actions $B \times I \to I$ of split orders on their ideals determine every tripod value. To test equality with the largest functional, regular multiplication alone suffices. [Theorem 6.15](paper.pdf#page=46) also covers higher products on trees and Gorenstein orders over discrete valuation rings.

How much information survives evaluation on the individual points?

* **One copy.** [Theorem E](paper.pdf#page=62) and [Proposition 9.4](paper.pdf#page=63) identify the labelled readings at one placement and scale with projected minor orders, the tropical entropy polynomial and the set of valuation vectors. [Theorem 9.13](paper.pdf#page=75) gives identical data with an arbitrarily large gap in regular multiplication values.
* **Tensor powers.** [Theorem 9.14](paper.pdf#page=76) recovers the largest regular value at every scale from one finite power depending on rank and tree shape. Two orders agree on all powers exactly when isometric field embeddings identify them over a common extension. Over $\mathbb Q_p$ all powers recover the labelled order itself. In the [four-point example](notes.pdf#page=29) the square already separates the orders.
* **Real signs.** In [one covariance model](notes.pdf#page=21), positive sample paths with absolute alternating Morse counts **2 and 0** have identical data on [every tensor power](notes.pdf#page=30). [Theorem 9.15](paper.pdf#page=79) shows that keeping signs recovers the labelled order up to order-preserving isometric embeddings. For arbitrary labelled lattices one also allows positive units on the coordinates. In this model one signed test distinguishes the paths, and the signed data on all powers determine the parameter.

## Two roots, two geometries

Take $X(X-2)=0$ over the integers localized at $2$, with $v(2)=1$. Put the three indices at pairwise distance one. The [worked example](notes.pdf#page=4) explains why these placements give different first losses $\lim_{s\downarrow0}((3/2)\log 2-f_s)/s$.

| Action | Tripod | Equilateral triangle in the plane |
| --- | ---: | ---: |
| Multiplication on the order | 1/2 | 0 |
| Evaluation on the normalization | 1/2 | 1/3 |

[Theorem D](paper.pdf#page=60) recovers the trace discriminant on a tripod. For a monogenic order with étale generic fiber, [Theorem 10.2](paper.pdf#page=86) gives zero planar loss for regular multiplication at every scale. On the normalization of a split monogenic order, [Theorem 11.8](paper.pdf#page=102) multiplies the mean Smith order by the exterior angle divided by $\pi$, even for uneven clusters. It also gives a sharp lower bound on the loss at every scale.

## Other consequences

* For labelled vector configurations, [Theorem 9.16](paper.pdf#page=79) reconstructs projective equivalence after field embeddings from the linear dependencies in all tensor powers. Over any valued field the projected minor orders of the powers recover a finitely generated lattice up to isometric field embeddings and rescaling the coordinates by units.
* [Theorem C](paper.pdf#page=55) expresses the derivative from moving an input in terms of a determinant with matrix variables. The resulting function of the input lattice determines the semisimplification.
* [Theorem 9.6](paper.pdf#page=67) relates the first two terms of a maximum of Tor lengths for Gorenstein orders to the discriminant and distance to diagonal lattices.
* [Theorem I](paper.pdf#page=115) identifies the support of the Monge–Ampère measure with the feasible joint marginal spectra of a complex pure state. A Gauss evaluation gives the minimum weighted relative entropy to feasibility. On orbit closures over trivially valued $\mathbb C$, [Theorem 14.4](paper.pdf#page=123) gives the distribution of spectra. [Corollary 14.5](paper.pdf#page=124) gives two orbit closures with the same moment polytope and different normalized energies.

## Reproduction and history

The [paper source](paper.typ) and [notes source](notes.typ) are self-contained Typst files. With Python 3.11, run

~~~sh
python -m pip install typst==0.15.2 PyMuPDF==2.3
python build.py
python build.py --check
~~~

The [build script](build.py) checks links, theorem pages and byte-for-byte reproduction. These are research drafts with written proofs. Earlier drafts, calculation scripts and partial formal proofs remain available in [the previous revision](https://github.com/parsifal-wang-1995/hermite-trace-rank/tree/582d5fb57f743db55da4a3f7e14b3ecb0ef0dc10).
