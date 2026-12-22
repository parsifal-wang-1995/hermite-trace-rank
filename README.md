# Arithmetic tensor geometry and nonlinear algebra

[**Paper** · 111 pages](paper.pdf)  ·  [**Application notes** · 30 pages](notes.pdf)

For a matrix the orders of the minors determine its Smith orders. How much of nonlinear algebra can we recover by extending this measurement to tensors?

Start with the [three formulas on page 1](paper.pdf#page=1). Page 2 connects them to multiplication in a finite algebra. Page 3 explains the connection to marginal spectra and gives a proof guide.

## One theorem, three descriptions

In the [local rules of arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L238), the positions of the indices determine the cost of sharing a label. On a metric tree, the **largest local value** admits three equivalent descriptions.

| Starting point | Construction |
| --- | --- |
| Lattices | [Theorem A](paper.pdf#page=5) minimizes a sum of matrix costs. In a fixed minimal representation the optimizing lattices are unique up to rescaling. |
| Polynomials | [Theorem 3.5](paper.pdf#page=15) interpolates the matrix metrics on the cuts by maximal plurisubharmonic segments. [Theorem 3.6](paper.pdf#page=16) shows that this interpolation respects products exactly for noncrossing cuts. |
| Tensor powers | [Theorem 6.9](paper.pdf#page=34) recovers the minima from growth rates of decompositions into summands, each measured across one cut, and proves the converse. With trivial valuation a star gives [weighted slice rank](https://hexagonmath.org/pdf/2612.01299v1). |

**Do the local rules force this value?** They do on a line. The question is open on branching trees. For stars, [Theorem 6.13](paper.pdf#page=40) reduces it to semistable tensors of equal dimensions on equal arms. Even dimensions that are powers of two suffice. [Proposition 6.14](paper.pdf#page=42) bounds any gap on a tripod by the three marginal entropies. [Theorem 6.11](paper.pdf#page=37) gives a test using asymptotic subrank and auxiliary tensors.

## Why finite algebras suffice

Over a nontrivially valued field, [Theorem 6.15](paper.pdf#page=43) recovers every tripod value from actions $B \times I \to I$ of split orders on their ideals. To test equality with the largest functional, regular multiplication $B \times B \to B$ alone suffices. Both tests can be restricted to Gorenstein orders over a discrete valuation ring. The regular product test extends to any finite tree.

**Which classical data are enough?** In a [four-point example](notes.pdf#page=29), the labelled valuation vectors agree and the regular values differ. [Theorem 9.13](paper.pdf#page=67) makes the gap arbitrarily large, even for Gorenstein orders. [Theorem 9.14](paper.pdf#page=68) proves that the valuation vectors of the tensor powers recover the largest regular value at every scale. Over $\mathbb Q_p$ they recover the labelled order itself. In the four-point example the square already suffices.

## Two roots, two geometries

Take $X(X-2)=0$ over the integers localized at $2$, with $v(2)=1$. Put the three indices at pairwise distance one. The [worked example](notes.pdf#page=4) explains why these placements give different first losses $\lim_{s\downarrow0}((3/2)\log 2-f_s)/s$.

| Action | Tripod | Equilateral triangle in the plane |
| --- | ---: | ---: |
| Multiplication on the order | 1/2 | 0 |
| Evaluation on the normalization | 1/2 | 1/3 |

[Theorem D](paper.pdf#page=52) recovers the trace discriminant on a tripod. For a monogenic order with étale generic fiber, [Theorem 10.2](paper.pdf#page=71) gives zero planar loss for regular multiplication at every scale. On the normalization of a split monogenic order, [Theorem 11.8](paper.pdf#page=87) multiplies the mean Smith order by the exterior angle divided by $\pi$, even for uneven clusters. It also gives a sharp lower bound on the loss at every scale.

## What the measurements recover

* **Representations.** Move an input as the valuation scale shrinks. [Theorem C](paper.pdf#page=47) identifies the derivative with a transform of a determinant with matrix variables. Varying the input lattice determines the semisimplification.
* **Labelled points.** [Theorem E](paper.pdf#page=54) and [Proposition 9.4](paper.pdf#page=55) identify the table of subset readings at one placement and scale with projected minor orders, the tropical entropy polynomial and the set of valuation vectors. [Theorem 6.5](paper.pdf#page=30) tests lattice membership with [one extra slice](notes.pdf#page=22).
* **Tensor powers of orders.** [Theorem 9.6](paper.pdf#page=59) relates the first two terms of a maximum of Tor lengths for Gorenstein orders to the discriminant and distance to diagonal lattices. [Theorem 9.11](paper.pdf#page=63) distinguishes the two convergence rates.
* **Marginal spectra.** [Theorem I](paper.pdf#page=100) identifies the support of the Monge–Ampère measure with the feasible joint spectra of a complex pure state. A Gauss evaluation gives the minimum weighted relative entropy to feasibility in every residue characteristic. Over trivially valued $\mathbb C$, [Corollary 14.3](paper.pdf#page=107) recovers the moment polytope of an orbit closure. [Theorem 14.4](paper.pdf#page=108) identifies the distribution of spectra on it. In [Corollary 14.5](paper.pdf#page=109) the same polytope gives different normalized energies, $1/3$ and $127/360$.

## What they miss

In a [covariance model](notes.pdf#page=17), two positive sample paths have absolute alternating Morse counts **2 and 0**. The [regular](notes.pdf#page=19) and [normalized](notes.pdf#page=20) actions give identical values across the paths on every labelled subset at every planar placement and scale. A marked linear relation distinguishes them. [Centered Smith orders](notes.pdf#page=16) give a bound and parity constraint. [One family in each degree](notes.pdf#page=26) attains all allowed counts with the same labelled colengths.

## Reproduction and history

The [paper source](paper.typ) and [notes source](notes.typ) are self-contained Typst files. With Python 3.11, run

~~~sh
python -m pip install typst==0.15.2 PyMuPDF==2.3
python build.py
python build.py --check
~~~

The [build script](build.py) checks links, theorem pages and byte-for-byte reproduction. These are research drafts with written proofs. Earlier drafts, calculation scripts and partial formal proofs remain available in [the previous revision](https://github.com/parsifal-wang-1995/hermite-trace-rank/tree/582d5fb57f743db55da4a3f7e14b3ecb0ef0dc10).
