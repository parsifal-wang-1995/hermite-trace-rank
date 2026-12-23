# Arithmetic tensor geometry and nonlinear algebra

[**Paper** · 175 pages](paper.pdf) · [**Application notes** · 30 pages](notes.pdf)

The minors of a matrix determine its Smith orders. What is the corresponding measurement for a tensor? In [arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L238) the indices have positions. Put them on a metric tree. Each edge then gives a matrix by grouping the indices on either side.

## One theorem, three descriptions

[The main theorem](paper.pdf#page=1) gives three formulas for the same quantity, the **largest local log value** $\Pi$. The [proof guide](paper.pdf#page=2) leads through the argument in Sections 2–6. Begin the applications with [two roots, 0 and 2](notes.pdf#page=4).

| Starting point | How to obtain $\Pi$ |
| --- | --- |
| Lattices | Minimize a sum of matrix costs over integral representations on the tree. The optimizing lattices are canonical up to rescaling. [Theorem A](paper.pdf#page=6) |
| Polynomials | Interpolate the matrix metrics by maximal plurisubharmonic segments. This respects products exactly for noncrossing cuts. [Theorem 3.5](paper.pdf#page=16) · [Theorem 3.6](paper.pdf#page=17) |
| Tensor powers | Measure growth rates of decompositions into summands, each charged on one cut. The converse recovers those rates from $\Pi$. [Theorem 6.2](paper.pdf#page=26) |

Over trivially valued $\mathbb C$, the normalized exponential agrees with the [upper quantum functional for noncrossing cuts](https://arxiv.org/abs/2611.34664). On a star with trivial valuation the third description recovers [weighted slice rank asymptotics](https://hexagonmath.org/pdf/2612.01299v1).

**Why measure all cuts together?** On a three-site path two tensors have Smith orders $0,1$ on each cut. Require error of order greater than $N/2$ on $N$ copies. The minimum sums of cut ranks have different log rates, $\log 2$ and $H(3/4,1/4)$. [Theorem 6.4](paper.pdf#page=29) and [Theorem 6.5](paper.pdf#page=30) give the precision curve and this calculation.

## From a tensor to a finite algebra

[Theorem E](paper.pdf#page=77) recovers the orders of projected minors from labelled evaluations. Over a nontrivially valued field, the actions of split orders on their ideals determine every tripod value. Regular multiplication alone tests equality with $\Pi$. [Theorem 7.15](paper.pdf#page=54)

For the roots $0,2$ normalize $v(2)=1$ and put the indices at pairwise distance one. The table gives the first loss $\lim_{s\downarrow0}((3/2)\log 2-f_s)/s$.

| Action | Tripod | Equilateral triangle in the plane |
| --- | ---: | ---: |
| Multiplication on the order | 1/2 | 0 |
| Evaluation on the normalization | 1/2 | 1/3 |

[Theorem D](paper.pdf#page=75) explains the tripod column through the trace discriminant. In the plane, see [Theorem 12.2](paper.pdf#page=109) for multiplication and [Theorem 13.8](paper.pdf#page=126) for the exterior angle.

* **Reconstruction.** [One copy](notes.pdf#page=29) can miss an unbounded difference in multiplication values. [Theorem 11.14](paper.pdf#page=91) recovers the largest regular value at all scales from one finite power. [Theorem 11.16](paper.pdf#page=94) treats arbitrary labelled configurations.
* **Definability.** Over an algebraically closed valued extension, each first-order question about a labelled split order reduces to comparisons of projected determinant orders on a single finite power. Over a real closed valued extension one adds sign tests. One extra label per lattice extends this to full integral lattices. [Theorem 11.20](paper.pdf#page=106) · [Corollary 11.21](paper.pdf#page=107)
* **Real statistics.** In [one covariance model](notes.pdf#page=21), two positive sample paths have absolute alternating Morse counts **2 and 0**. Unsigned valuation vectors agree on [every power](notes.pdf#page=30). One sign test separates the paths. Finite powers decide rational semialgebraic tests on the residue flag. [Theorem 11.17](paper.pdf#page=100) · [Corollary 11.18](paper.pdf#page=103)
* **Related results.** [Theorem C](paper.pdf#page=70) recovers semisimplification through matrix semi-invariants. [Theorem 11.6](paper.pdf#page=82) relates Tor lengths to the discriminant. [Theorem I](paper.pdf#page=139) identifies feasible joint marginal spectra with the support of a Monge–Ampère measure.

## Which tree, and which values?

* **All cuts.** In characteristic zero [Theorem J](paper.pdf#page=149) computes the unrestricted partition rank and border partition rank growth rates in every order. [Theorem K](paper.pdf#page=157) identifies their common value with the minimum of tree rates. In fixed dimensions only finitely many rates occur.
* **Precision.** One tree still attains the rate for prescribed valuation error in residue characteristic zero and for Frobenius error over $\mathbb C$. [Theorem 17.3](paper.pdf#page=154) · [Theorem 17.4](paper.pdf#page=156). [Theorem 19.2](paper.pdf#page=165) gives a strict improvement criterion over every valued field. The optimal split can change with precision even over $\mathbb Q_p$.
* **Comparison.** On four sites, testing six identity matrices and a diagonal tensor decides whether one tree value is bounded by a sum of others on **every tensor**, with scales adding up. [Theorem L](paper.pdf#page=168). When the trees on the right admit a common cyclic order, pair distances alone suffice for any number of sites. [Theorem M](paper.pdf#page=169).
* **Five sites.** [Theorem 19.6](paper.pdf#page=172) extends [Cohen’s Schmidt-rank cone](https://arxiv.org/abs/2612.33726) to arbitrary valued fields at fixed precision. It concerns the fifteen separate matrix rates.
* **Uniqueness is open on branching trees.** The rules force $\Pi$ on a line. [Theorem 7.10](paper.pdf#page=46) reduces uniqueness on every finite tree to contractions with a common edge dimension and semistable vertex reductions. [Corollary 7.11](paper.pdf#page=49) restricts the tests to invariant spaces of polynomial dimension. [Theorem 8.2](paper.pdf#page=57) connects each functional continuously to $\Pi$.

For a trilinear tensor over any field, [Theorem 7.13](paper.pdf#page=51) bounds ordinary asymptotic subrank using the one-copy slice rank $S$ over the algebraic closure,

$$\widetilde Q(T)^3\ge (1/2-o(1))S^2\log S.$$

## Sources and history

The [paper](paper.typ) and [notes](notes.typ) are self-contained Typst sources. To rebuild and check both PDFs with Python 3.11, run

~~~sh
python -m pip install typst==0.15.2 PyMuPDF==2.3
python build.py
python build.py --check
~~~

These are research drafts with written proofs. The [build script](build.py) verifies links, theorem pages and byte-for-byte reproduction. Earlier drafts, calculations and partial formal proofs remain in the [pre-consolidation revision](https://github.com/parsifal-wang-1995/hermite-trace-rank/tree/582d5fb57f743db55da4a3f7e14b3ecb0ef0dc10).
