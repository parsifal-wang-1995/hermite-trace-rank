# Arithmetic tensor geometry and nonlinear algebra

[**Paper** · 98 pages](paper.pdf)  ·  [**Application notes** · 29 pages](notes.pdf)

What can the multiplication tensor of a finite algebra tell us about the solutions of its defining equations? We start from the [local rules of arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L238). Moving an index changes the cost of sharing a summand label. On a metric tree, we give three equivalent descriptions of the **largest local value**.

* [Theorem A](paper.pdf#page=4) minimizes a sum of matrix costs over lattices on the edges. In a fixed minimal representation the optimal lattices are unique up to rescaling.
* [Theorem 3.5](paper.pdf#page=14) starts with the matrix metric on each cut. Geodesic interpolation of these metrics on projective tensor space gives exactly the lattice minimum. [Theorem 3.6](paper.pdf#page=15) shows that this interpolation respects tensor products exactly for noncrossing cuts. Two crossing cuts already fail on a product of two identity matrices.
* [Theorem 6.9](paper.pdf#page=33) decomposes tensor powers into summands, each charged on one cut of the tree. Varying the charges recovers the lattice minima from the growth rates of these costs.

With trivial valuation this gives asymptotic weighted partition rank for noncrossing cuts. A star gives the [weighted slice rank formula of Barez](https://hexagonmath.org/pdf/2612.01299v1). Over a discretely valued field the costs use the Smith orders of the matrices.

## Start with two roots

Take $X(X-2)=0$ over the integers localized at $2$, with $v(2)=1$. Put the three indices at pairwise distance one. For each action the table gives the first loss $\lim_{s\downarrow0}((3/2)\log 2-f_s)/s$.

| Action | Tripod | Equilateral triangle in the plane |
| --- | ---: | ---: |
| Multiplication on the order | 1/2 | 0 |
| Evaluation on the normalization | 1/2 | 1/3 |

The [worked example](notes.pdf#page=4) explains why identical distances allow different answers. [Theorem D](paper.pdf#page=46) recovers the trace discriminant on a tripod. [Theorem 10.2](paper.pdf#page=61) proves that regular multiplication for monogenic orders with étale generic fiber has zero planar loss at every scale.

## From the tree formula to nonlinear algebra

| What varies? | What can we recover? |
| --- | --- |
| Move an input along an edge | [Theorem B](paper.pdf#page=39) recovers the original function of the input lattice from one positive edge length. |
| Shrink the edge with the valuation scale | [Theorem C](paper.pdf#page=41) gives a determinant with matrix variables. For representations, varying the parameter lattice determines the semisimplification. |
| Vary one extra slice at a leaf | [Theorem 6.5](paper.pdf#page=29) tests membership in the integral span of the slices. |
| Choose subsets of labelled points | [Theorem E](paper.pdf#page=48) and [Proposition 9.4](paper.pdf#page=49) identify measurements at one placement and scale with projected minor orders, the tropical entropy polynomial and the set of coordinatewise valuation vectors. Over local fields these also determine the joint valuation law for Haar-uniform input, and conversely. |
| Change scale on one triangle | [Theorem F](paper.pdf#page=63) recovers the Smith orders of evaluation under a group law hypothesis. [Theorem 11.7](paper.pdf#page=77) recovers the contact tree under uniform branching. |
| Sum over places | [Theorem G](paper.pdf#page=80) gives a height bound with an entropy correction, sharp for multiplication on a finite étale algebra. |

**Tensor powers.** For the roots $0,t$ over $k[[t]]$, let $B_N$ be the $N$th tensor power of the order. Maximize the length of $\mathrm{Tor}_1^{B_N}(B_N/I_S,B_N/I_R)$ over disjoint sets of points, with $I_S,I_R$ their vanishing ideals. The maximum $b_N$ satisfies

$$
\frac{b_N}{2^N}=\frac{N}{2}-\sqrt{N\log N}+o(\sqrt{N\log N}).
$$

[Theorem 9.5](paper.pdf#page=51) and [Theorem 9.6](paper.pdf#page=53) relate these terms for Gorenstein orders to the discriminant and the distance to diagonal lattices. The first loss for the slice cost has the same leading term and a smaller error of order $\sqrt N$ by [Theorem 9.11](paper.pdf#page=57).

## Metrics and marginal spectra

By [Theorem 2.7](paper.pdf#page=8) every local functional over an algebraically closed field defines a continuous plurisubharmonic metric on projective tensor space. [Theorem H](paper.pdf#page=85) identifies the limiting relative spectrum of two tree metrics with a weighted sum of cut entropies of one Haar-random complex tensor. Its mean gives the Monge–Ampère energy.

[Theorem I](paper.pdf#page=90) identifies the support of the Monge–Ampère measure with the set of feasible joint marginal spectra. Given candidate spectra, form one tensor using Gauss variables. Its tree value is zero exactly for feasible data. Otherwise its negative is the least weighted relative entropy to feasibility. This test works in every residue characteristic.

For a prescribed tensor [Theorem 14.1](paper.pdf#page=93) and [Corollary 14.3](paper.pdf#page=96) recover the moment polytope of its orbit closure over the trivially valued complex field. With a valuation they recover a convex function of the spectra. For a nonsingular matrix this function gives back the entire Smith list.

**Uniqueness.** [Theorem 6.6](paper.pdf#page=30) characterizes all tree functionals by their restrictions to the leaves. In equal characteristic [Theorem 6.12](paper.pdf#page=38) reduces uniqueness on any fixed tree to uniqueness over the residue field with trivial valuation. Its proof uses [Theorem 2.6](paper.pdf#page=7) on specialization at a differentiable Gauss value. [Theorem 6.11](paper.pdf#page=36) reduces uniqueness on stars with trivial valuation, including contractions, to an identity between slice rank growth and asymptotic subrank with an auxiliary tensor. The general identity remains open here. [Corollary 13.2](paper.pdf#page=91) gives an energy test for equality in each format.

## What the measurements miss

In a [covariance model](notes.pdf#page=17), two positive sample paths have absolute alternating Morse counts **2 and 0**. The [regular](notes.pdf#page=19) and [normalized](notes.pdf#page=20) actions give identical scalar values across the two paths on every labelled subset, at every planar placement and scale. A marked linear relation distinguishes them.

[Centered Smith orders](notes.pdf#page=16) still give a bound and a parity constraint. For every $n\ge2$, [one model with $n^2$ real critical sheets](notes.pdf#page=26) realizes every allowed count up to $n$ with the same labelled colengths. The [plane comparison for this family](notes.pdf#page=27) concerns the whole fiber for a fixed functional.

## Reproduction and history

The [paper source](paper.typ) and [notes source](notes.typ) are self-contained Typst files. To reproduce these research drafts with Python 3.11, run

~~~sh
python -m pip install typst==0.15.2 PyMuPDF==2.3
python build.py
python build.py --check
~~~

The [build script](build.py) checks links and theorem pages and compares both PDFs byte for byte. Earlier drafts, calculation scripts and partial formal proofs are available in [the previous revision](https://github.com/parsifal-wang-1995/hermite-trace-rank/tree/582d5fb57f743db55da4a3f7e14b3ecb0ef0dc10).
