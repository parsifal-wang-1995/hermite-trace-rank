# Arithmetic tensor geometry and nonlinear algebra

[**Paper** · 158 pages](paper.pdf) · [**Application notes** · 30 pages](notes.pdf)

The minors of a matrix determine its Smith orders. What is the corresponding measurement for a tensor? In [arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L238) the indices have positions. Put them on a metric tree. Each edge then gives a matrix by grouping the indices on either side.

## One theorem, three descriptions

[Page 1](paper.pdf#page=1) gives three formulas for the same quantity, the **largest local log value** $\Pi$. The [proof guide](paper.pdf#page=3) separates the foundations in Sections 2–6 from the consequences in Sections 7–14.

| Starting point | How to obtain $\Pi$ |
| --- | --- |
| Lattices | Minimize a sum of matrix costs over integral representations on the tree. The optimizing lattices are canonical up to rescaling. [Theorem A](paper.pdf#page=5) |
| Polynomials | Interpolate the matrix metrics by maximal plurisubharmonic segments. This respects products exactly for noncrossing cuts. [Theorem 3.5](paper.pdf#page=15) · [Theorem 3.6](paper.pdf#page=16) |
| Tensor powers | Measure growth rates of decompositions into summands, each charged on one cut. The converse recovers those rates from $\Pi$. [Theorem 6.9](paper.pdf#page=34) |

Over trivially valued $\mathbb C$, the normalized exponential agrees with the [upper quantum functional for noncrossing cuts](https://arxiv.org/abs/2611.34664). On a star with trivial valuation the third description recovers [weighted slice rank asymptotics](https://hexagonmath.org/pdf/2612.01299v1).

**How does the geometry affect all tensors at once?** On four labelled sites [Theorem L](paper.pdf#page=147) compares the value on one tree with the sum of values on several others, with the valuation scales adding up. The comparison holds for every tensor over any valued field exactly when it holds on **seven tensors**. Six identity matrices test the pair distances. A four-way diagonal tests total tree length. For two trees on the right the distance tests suffice.

[Theorem M](paper.pdf#page=148) gives a distance test for **any number of sites** when the trees on the right admit a common cyclic order. The tree on the left can have any topology. The proof uses the distances on a polygon triangulation as coordinates in which $\Pi$ is convex.

For tree cuts at power $N$ the error in the normalized log cost is $O(\log(N+1)/N)$ over fields of characteristic zero, including $p$-adic fields, and for stars in every characteristic. [Proposition 6.20](paper.pdf#page=57)

**Why use the whole tree?** On a three-site path two tensors have Smith orders $0,1$ on *both* cuts. Require the error on $N$ copies to have order greater than $N/2$. The least sum of cut ranks grows at different exponential rates, $\log 2$ and $H(3/4,1/4)$. [Theorem 6.21](paper.pdf#page=59) describes the simultaneous constraints. [Theorem 6.22](paper.pdf#page=61) recovers the precision curve and gives the calculation, extending the finite-place [slice rank formula of Yan and Gan](https://arxiv.org/abs/2612.27001) to tree cuts.

On a line the rules force $\Pi$. **Uniqueness on branching trees is open.** [Theorem 6.17](paper.pdf#page=51) gives a continuous path from every functional to $\Pi$ at fixed field, tree and scale. [Corollary 6.19](paper.pdf#page=56) computes the interval of possible values.

[Theorem 6.12](paper.pdf#page=39) tests reduction to the residue field. [Theorem 6.13](paper.pdf#page=42) reduces star uniqueness to semistable tensors. In characteristic zero it suffices to test nonzero invariant tensors on rectangular Specht modules. [Corollary 6.13A](paper.pdf#page=44)

For a trilinear tensor over any field, let $S$ be the slice rank of one copy over the algebraic closure. [Theorem 6.14A](paper.pdf#page=46) gives a lower bound for ordinary asymptotic subrank with a logarithmic gain over [Briët et al., Remark 6.11](https://arxiv.org/pdf/2306.01718#page=45).

$$\widetilde Q(T)^3\ge (1/2-o(1)) S^2\log S.$$

For an ordinary semistable $n\times n\times n$ tensor on a tripod with unit arms, the resulting bounds are

$$2\log n+\log\log n-O(1)\le 3\log\widetilde Q(T)\le f(T)\le\Pi(T)=3\log n.$$

[Corollary 6.14B](paper.pdf#page=47) treats higher orders and allows crossing cuts. It bounds the growth of unrestricted partition rank by asymptotic subrank without assuming the partition rank limit exists.

**All cuts.** Over a field of characteristic zero, [Theorem J](paper.pdf#page=127) computes the unrestricted partition rank limit in every tensor order by the same interpolation of matrix metrics. Border partition rank has the same limit. [Theorem K](paper.pdf#page=136) reduces the answer to the minimum of tree rates, so a single tree attains it. In fixed dimensions there are only finitely many possible rates. For the four-site determinant, one copy has partition rank three and the exponential growth rate is four. [Corollary 13.5](paper.pdf#page=132)

When the *residue field* has characteristic zero, [Theorem 13.6](paper.pdf#page=132) also computes the growth rate at prescribed precision, allowing crossing cuts. [Theorem 13.7](paper.pdf#page=134) treats Frobenius error over $\mathbb C$ using the same constraints on polynomial coefficients. **At each precision, one tree still attains the rate** in both settings. The optimal split can change with precision, as the four-site example after Theorem K shows. In residue characteristic zero a single tree also attains the minimum at a fixed valuation scale. Thus the unrestricted Smith cost is computed directly by the lattice formula of Theorem A.

**Changing a tree over any valued field.** At a vertex with four branches, at most one of the three resolutions strictly improves the rate. When it does, that resolution attains the rate even if all three are allowed. [Theorem 13.12](paper.pdf#page=143) includes a $p$-adic example where the necessary split changes with precision. [Theorem 13.13](paper.pdf#page=144) gives an entropy inequality for two resolutions and its equivalent form in terms of tree lengths.

## From the theorem to examples

[Theorem E](paper.pdf#page=71) recovers the orders of projected minors from labelled evaluations. Over a nontrivially valued field, the actions of split orders on their ideals determine every tripod value. Regular multiplication alone tests equality with $\Pi$. [Theorem 6.15](paper.pdf#page=48)

Start with [two roots, 0 and 2](notes.pdf#page=4). Normalize $v(2)=1$ and put the indices at pairwise distance one. The table gives the first loss $\lim_{s\downarrow0}((3/2)\log 2-f_s)/s$.

| Action | Tripod | Equilateral triangle in the plane |
| --- | ---: | ---: |
| Multiplication on the order | 1/2 | 0 |
| Evaluation on the normalization | 1/2 | 1/3 |

[Theorem D](paper.pdf#page=69) explains the tripod column through the trace discriminant. In the plane, see [Theorem 10.2](paper.pdf#page=95) for multiplication and [Theorem 11.8](paper.pdf#page=111) for the exterior angle.

* **Reconstruction.** [One copy](notes.pdf#page=29) can miss an unbounded difference in multiplication values. [Theorem 9.14](paper.pdf#page=85) recovers the largest regular value at all scales from one finite power. [Theorem 9.16](paper.pdf#page=88) treats arbitrary labelled configurations.
* **Real statistics.** In [one covariance model](notes.pdf#page=21), two positive sample paths have absolute alternating Morse counts **2 and 0**. The unsigned valuation vectors agree on [every power](notes.pdf#page=30). One signed test separates the paths. [Theorem 9.15](paper.pdf#page=88)
* **Other links.** [Theorem C](paper.pdf#page=64) recovers semisimplification through matrix semi-invariants. [Theorem 9.6](paper.pdf#page=76) relates Tor lengths to the discriminant. [Theorem I](paper.pdf#page=124) identifies feasible joint marginal spectra with the support of a Monge–Ampère measure.

## Sources and history

The [paper](paper.typ) and [notes](notes.typ) are self-contained Typst sources. To rebuild and check both PDFs with Python 3.11, run

~~~sh
python -m pip install typst==0.15.2 PyMuPDF==2.3
python build.py
python build.py --check
~~~

These are research drafts with written proofs. The [build script](build.py) verifies links, theorem pages and byte-for-byte reproduction. Earlier drafts, calculations and partial formal proofs remain in the [pre-consolidation revision](https://github.com/parsifal-wang-1995/hermite-trace-rank/tree/582d5fb57f743db55da4a3f7e14b3ecb0ef0dc10).
