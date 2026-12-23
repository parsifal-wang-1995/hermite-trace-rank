# Arithmetic tensor geometry and nonlinear algebra

[**Paper** · 193 pages](paper.pdf) · [**Application notes** · 32 pages](notes.pdf)

**First reading.** The [31-page foundation edition](#sources-and-history) collects the main theorem and proof. In the full paper read Sections 2–6, then the [path argument](paper.pdf#page=40). Start the notes with [two roots, 0 and 2](notes.pdf#page=4).

Matrix minors determine the Smith orders. What measures a tensor? In [arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L238) the indices have positions. Put them on a metric tree. Each edge then gives a matrix by grouping the indices on either side.

## One theorem, three descriptions

[The main theorem](paper.pdf#page=1) gives three formulas for the same quantity, the **largest local log value** $\Pi$. The [proof guide](paper.pdf#page=2) links each step.

| Starting point | How to obtain $\Pi$ |
| --- | --- |
| Lattices | Minimize a sum of matrix costs over integral representations on the tree. Optimizing lattices are canonical up to rescaling. [Theorem A](paper.pdf#page=6) |
| Polynomials | Interpolate the matrix metrics by maximal plurisubharmonic segments. This respects products exactly for noncrossing cuts. [Theorem 3.5](paper.pdf#page=15) · [Theorem 3.6](paper.pdf#page=17) |
| Tensor powers | Measure decomposition growth with each term charged on one cut. $\Pi$ recovers those rates in turn. [Theorem 6.2](paper.pdf#page=31) · [Proposition 6.6](paper.pdf#page=37) |

Over trivially valued $\mathbb C$, the normalized exponential agrees with the [upper quantum functional for noncrossing cuts](https://arxiv.org/abs/2611.34664). On a star with trivial valuation the third description recovers [weighted slice rank asymptotics](https://hexagonmath.org/pdf/2612.01299v1).

At a finite place, the star formula equals the [support function of Yan and Gan](https://arxiv.org/pdf/2612.27001#page=19) after rescaling. [Proposition 5.5](paper.pdf#page=28) shows why this case matters on larger trees. Their product theorem on stars over $\mathbb Q_\ell$ implies the product rule on every valued tree of residue characteristic $\ell$.

**Which proofs are needed?** [Proposition 6.7](paper.pdf#page=38) recovers the polynomial formula from the rank limit and gives a second derivation of the three equalities. The invariant proof supplies one finite set of integer polynomials for the whole format. [Lemma 6.3](paper.pdf#page=32) controls each decomposition before taking a limit.

**Can one polynomial attain the supremum?** This happens exactly when the optimizing probabilities on every edge are rational. [Proposition 3.7](paper.pdf#page=19) bounds the loss in each degree. For the unit binary diagonal on a tripod, degree four always works. Degree two works precisely when $s v(2) \ge 2\log 2$. [Theorem 3.8](paper.pdf#page=20) gives the formula for every degree on any tree.

**Why noncrossing cuts?** They also characterize when the tensors admitting specified rank bounds on the individual cuts form a Zariski-closed set in every format. On a tree, any poles in a decomposition of an integral tensor can be removed without increasing its ranks. With two crossing cuts, bounds of one on each already permit a failure. [Theorem 3.6](paper.pdf#page=17)

**Why measure cuts together?** Two tensors have Smith orders $0,1$ on each cut of a path. At error order greater than $N/2$ on $N$ copies, the minimum sums of cut ranks have different log rates, $\log 2$ and $H(3/4,1/4)$. [Theorem 6.4](paper.pdf#page=35) and [Theorem 6.5](paper.pdf#page=36) give the precision curve and this calculation.

**Computing the line profile.** For three sites on a line, $O(m)$ generic slice matrices at power $m$ recover the value as the middle site moves, with uniform error $O(\log(m+1)/m)$. The matrices have at most singly exponential dimensions. [Theorem 8.11](paper.pdf#page=79)

**Stable rank.** A choice of bases turns the decomposition problem at fixed precision into a cover of index tuples. Its fractional relaxation recovers [Derksen’s weighted $G$-stable rank](https://arxiv.org/abs/2002.08435) on ordinary stars over perfect fields. On powers, simultaneous min-entropy bounds recover the full entropy region on every tree. [Theorem 8.9](paper.pdf#page=76) · [Corollary 8.10](paper.pdf#page=77)

**Uniqueness is open on branching trees.** [Theorem 7.10](paper.pdf#page=54) reduces the question to contractions with equal edge dimensions and semistable vertex reductions. [Corollary 7.11](paper.pdf#page=58) restricts the tests to invariant spaces of polynomial dimension. [Theorem 8.2](paper.pdf#page=65) connects each functional continuously to $\Pi$.

## From a tensor to a finite algebra

[Theorem E](paper.pdf#page=89) recovers the orders of projected minors from labelled evaluations. Over a nontrivially valued field, the actions of split orders on their ideals determine every tripod value. Regular multiplication alone tests equality with $\Pi$. [Theorem 7.15](paper.pdf#page=62)

For the roots $0,2$ normalize $v(2)=1$ and put the indices at pairwise distance one. Compare the first loss $\lim_{s\downarrow0}((3/2)\log 2-f_s)/s$.

| Action | Tripod | Equilateral triangle in the plane |
| --- | ---: | ---: |
| Multiplication on the order | 1/2 | 0 |
| Evaluation on the normalization | 1/2 | 1/3 |

[Theorem D](paper.pdf#page=88) explains the tripod column through the trace discriminant. In the plane, see [Theorem 12.2](paper.pdf#page=123) for multiplication and [Theorem 13.8](paper.pdf#page=139) for the exterior angle.

* **Reconstruction.** [One copy](notes.pdf#page=31) can miss an unbounded difference in multiplication values. [Theorem 11.14](paper.pdf#page=103) recovers the largest regular value at all scales from one finite power. [Theorem 11.16](paper.pdf#page=107) treats arbitrary labelled configurations.
* **Definability.** Over an algebraically closed valued extension, each first-order question about a labelled split order reduces to comparisons of projected determinant orders on a single finite power. Over a real closed valued extension one adds sign tests. One extra label extends the test to full integral lattices. [Theorem 11.20](paper.pdf#page=118) · [Corollary 11.21](paper.pdf#page=120)
* **Recovery over $\mathbb Q_p$.** With $n\ge3$ labels and $p^H\mathbb Z_p^n\subseteq B$, the least tensor exponent for uniform recovery grows as $\Theta_{p,n}(\log(H+2))$. At that scale adaptivity reduces the number of projections from exponential to polynomial in $H$. [Theorem 11.22](paper.pdf#page=121) · [Corollary 11.23](paper.pdf#page=122)
* **Real statistics.** In [one covariance model](notes.pdf#page=21), two positive sample paths have absolute alternating Morse counts **2 and 0**. Unsigned valuation vectors agree on [every power](notes.pdf#page=32). One sign test separates the paths. Finite powers decide rational semialgebraic tests on the residue flag. [Theorem 11.17](paper.pdf#page=113) · [Corollary 11.18](paper.pdf#page=115)
* **Model construction.** For fixed $k$, matching all small profile jets of degree $d$ in fixed coordinates requires $\Theta_k(d^k)$ diagonal variances. [The construction](notes.pdf#page=23) uses classical moment methods. For $k=2$ the [exact minimum](notes.pdf#page=27) is $\binom{d+2}{2}$.
* **Related results.** [Theorem C](paper.pdf#page=82) recovers semisimplification through matrix semi-invariants. [Theorem 11.6](paper.pdf#page=94) relates Tor lengths to the discriminant. [Theorem I](paper.pdf#page=152) identifies feasible joint marginal spectra with the support of a Monge–Ampère measure.

## Which tree?

| Question | Result |
| --- | --- |
| Can crossing cuts improve asymptotic partition rank? | In characteristic zero one tree attains the unrestricted exact and border rates. [Theorem J](paper.pdf#page=162) · [Theorem K](paper.pdf#page=172) |
| What if every term must separate two fixed sites? | In every characteristic a generic contraction to those sites determines the exact, border and precision rates. [Theorem 17.5](paper.pdf#page=170) |
| What changes with precision? | One tree still suffices for valuation error in residue characteristic zero and for Frobenius error over $\mathbb C$. The best split can change over $\mathbb Q_p$. [Theorem 17.3](paper.pdf#page=167) · [Theorem 17.4](paper.pdf#page=169) · [Theorem 19.2](paper.pdf#page=179) |
| Which comparisons hold for every tensor? | With scales adding up, test six wires and one diagonal on four sites. A common cyclic order on the right reduces the test to distances. For compatible refinements in residue characteristic zero, shared labels suffice at degrees up to five. [Theorem L](paper.pdf#page=183) · [Theorem M](paper.pdf#page=184) · [Corollary 19.8](paper.pdf#page=189) |
| What do separate matrix rates satisfy? | On five sites [Cohen’s Schmidt-rank cone](https://arxiv.org/abs/2612.33726) persists over any valued field at fixed precision. [Theorem 19.6](paper.pdf#page=186) |

## Sources and history

The [paper](paper.typ) and [notes](notes.typ) are self-contained Typst sources. To rebuild and check both PDFs with Python 3.11, run

~~~sh
python -m pip install typst==0.15.2 PyMuPDF==2.3
python build.py
python build.py --check
~~~

The foundation shares the proof and result numbers with the paper. The full paper adds the field extension results 2.4–2.8, Corollary 3.4 on real parameter lines and Proposition 6.7 on the alternative proof. The short edition keeps the references it cites. Export it locally with

~~~sh
python build.py --foundation ../foundation.pdf
~~~

These are research drafts with written proofs. The [build script](build.py) verifies links, theorem pages and byte-for-byte reproduction. Earlier drafts, calculations and partial formal proofs remain in the [pre-consolidation revision](https://github.com/parsifal-wang-1995/hermite-trace-rank/tree/582d5fb57f743db55da4a3f7e14b3ecb0ef0dc10).
