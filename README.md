# Arithmetic tensor geometry and nonlinear algebra

[**Paper** · 244 pages](paper.pdf) · [**Application notes** · 32 pages](notes.pdf)

**Which matrix measurements fit together to give an intrinsic value of a tensor?**

A cut groups the indices of a tensor into two sets and gives a matrix. Over a valued field, the Smith orders of that matrix measure rank and the cost of changing lattices. The paper compares two ways of combining these measurements across cuts.

Start with the [Contents and proof guide](paper.pdf#page=3). The paper opens with the complete foundation article. [Proofs, extensions and applications](paper.pdf#page=54) follow it, with their own guide. The [short edition](#building-the-manuscripts) has the same text, page numbers and result numbers through the conclusion, followed by its own references.

## The two main results

**The noncrossing criterion.** Polynomial interpolation tests a single homogeneous form against every cut. Charged rank growth allows each summand of a tensor power to use its own cut. For fixed positive weights summing to one and a fixed positive scale, the two values agree in every format exactly when the cuts are pairwise noncrossing. The same condition characterizes additivity, closedness of sums of determinantal cones with prescribed ranks, and integral lifting with those bounds. The common value is the largest local log functional of arithmetic tensor geometry on the corresponding tree.

**The arithmetic height.** Before taking the entropy maximum, the theory assigns a cost to each compatible tuple of decreasing probability lists. On a star its domain over the complex numbers is the entanglement polytope. For a primitive tensor the zero set is the domain of the residue tensor. On a fixed tree the cost also accounts for the actual pairings of the internal spaces.

$$
S_w(T)=D_w(T)=\Pi_{w,s}(T)
=\max_q\left(\sum_e w_e H(q_e)-s\,\mathcal C_T(q)\right).
$$

Here $q_e$ is the list on edge $e$, $H$ is Shannon entropy with natural logarithms, and $s$ is the valuation scale. The height $\mathcal C_T$ is independent of $w$ and $s$. On a general tree its domain can be larger than the convex hull of simultaneous spectra on the physical orbit closure.

| Question | Result |
| --- | --- |
| What do the local rules imply on a tree and on a line? | [Theorem A](paper.pdf#page=5) |
| Which cuts admit the two equivalent descriptions? | [Theorem 3.6](paper.pdf#page=13) |
| What goes wrong on four sites? | [Proposition 3.8](paper.pdf#page=15) |
| How are the heights constructed on a star? | [Theorem 6.11A](paper.pdf#page=32) |
| Which five orders determine a binary tripod? | [Theorem 6.12](paper.pdf#page=36) |
| What can all unfiltered values miss in dimension three? | [Theorem 6.15](paper.pdf#page=39) |
| When is matching the spectra sufficient for generic contraction? | [Theorem 6.17](paper.pdf#page=43) |
| How are fixed pairings incorporated? | [Theorem 6.19](paper.pdf#page=46) |
| Which measurements recover the height? | [Theorem 6.20](paper.pdf#page=49) · [Theorem 6.21](paper.pdf#page=50) · [Theorem 6.22](paper.pdf#page=52) |

### A calculation over the dyadic field

Normalize $v(2)=1$ in $\mathbb Q_2$. The two orders defined by $u(u-4)=0$ and $u(u-8)=0$ have the same reduction. In the integral bases of Corollary 6.13 their multiplication tensors take the form

$$
X_\lambda=e_{000}+e_{011}+e_{101}+\lambda e_{110}+(\lambda-1)e_{111},
\qquad \lambda=3,7.
$$

In these bases the labelled minor orders on each separate flattening agree on every tensor power. The common value distinguishes the two tensors. The contact orders are $2$ and $3$, and at the uniform spectrum the heights are $1$ and $3/2$. See [Contact of two roots](paper.pdf#page=38) and [Corollary 6.13](paper.pdf#page=38).

This inverse has limits. In larger formats a whole family of tensors can have identical unfiltered values and different heights. Generic diagonal filters restore recovery on a star. On a fixed tree one also optimizes over the internal bases. A finite set of targets suffices, but universal recovery requires access to scales approaching zero. Uniqueness of the local functional on general branching trees remains open.

## Relation to prior work

The proof uses the local rules of [arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex). Three comparisons explain the scope of the results.

- **Rank growth.** Over trivially valued $\mathbb C$, [Vrana and Zuiddam, Theorem 1.9](https://arxiv.org/pdf/2611.34664#page=12), give the largest spectral point below a weighted product of ranks for noncrossing cuts. Their [Corollary 6.12](https://arxiv.org/pdf/2611.34664#page=52) charges the weighted product on each summand. Here a summand pays for one cut. The four-site obstruction gives the converse in [Theorem 3.6](paper.pdf#page=13).
- **Valuations.** At a finite place, the formula on a star agrees after normalization with the support function of [Yan and Gan](https://arxiv.org/pdf/2612.27001#page=19). [A second route to the three formulas](paper.pdf#page=88) explains how their product theorem enters a derivation of the numerical identity on trees.
- **Heights.** [Walter, Doran, Gross and Christandl](https://arxiv.org/abs/1208.0365) recover the complex entanglement polytope from covariants. The paper keeps the least normalized order at each mean shape. This connects the [highest weight semigroup](https://arxiv.org/pdf/1001.4830#page=10) and [filtered convex bodies](https://arxiv.org/pdf/0911.2923#page=9) with the entropy formula. [From minor orders to a height](paper.pdf#page=31) gives the one-matrix calculation.

The paper closes with [Questions left by the correspondence](paper.pdf#page=241), including uniqueness, explicit tests in dimension three, and convergence at a fixed charge for crossing cuts.

## Applications

The [notes](notes.pdf) follow the evaluation tensor of a finite flat family. The main paper contains the general statements and proofs.

| Start in the notes | Continue in the paper |
| --- | --- |
| [Two roots, three experiments](notes.pdf#page=2) | [Corollary 6.13](paper.pdf#page=38) · [Theorem D](paper.pdf#page=137) |
| [The same three distances](notes.pdf#page=4) | [Theorem F](paper.pdf#page=175) · [Theorem 13.8](paper.pdf#page=189) |
| [Real roots and real stationary points](notes.pdf#page=15) | [Theorem 11.15](paper.pdf#page=156) |
| [Two intervals in one covariance model](notes.pdf#page=21) | [A real four-sheet family](paper.pdf#page=164) · [Theorem 11.17](paper.pdf#page=162) |

For the distribution of marginal spectra see [Theorem I](paper.pdf#page=203). For unrestricted partition rank and the choice of a minimizing tree see [Theorem J](paper.pdf#page=213) and [Theorem K](paper.pdf#page=222). For the remaining inverse problems see [What the correspondence recovers](paper.pdf#page=53).

## Building the manuscripts

The two Typst sources are [paper.typ](paper.typ) and [notes.typ](notes.typ). With Python 3.11 or later, run the following commands from this directory.

~~~sh
python -m pip install typst==0.15.2 PyMuPDF==2.3
python build.py --check
python build.py --foundation ../foundation.pdf
~~~

After editing, run `python build.py` to regenerate both PDFs and refresh the page references here and in the notes. The check runs without writing. It verifies the two PDFs against their sources, compares text and word positions throughout the common article, and checks bookmarks, internal destinations, numbered results and citations in both editions. It does not verify the mathematical proofs.

These are research drafts. Earlier manuscripts, calculations and partial formalizations remain available in the [pre-consolidation revision](https://github.com/parsifal-wang-1995/hermite-trace-rank/tree/582d5fb57f743db55da4a3f7e14b3ecb0ef0dc10).
