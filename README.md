# Arithmetic tensor geometry on a line

[Main manuscript](foundation/evaluation.pdf) · [Ten-page guide](reading-guide.pdf) · [Statistical application](applications/statistics/indices.pdf) · [Reproduce the papers](#reproduce-the-current-papers)

**What connects a placed tensor to a system of polynomial equations?** The [local rules of arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L171) determine a unique functional on collinear sites. It selects canonical lattices in the spaces of partial contractions. When the tensor represents multiplication, the selected lattice is a fractional ideal.

Start with the [main theorem](foundation/evaluation.pdf#page=3), its [relation to existing work](foundation/evaluation.pdf#page=4) and [two colliding roots](foundation/evaluation.pdf#page=5). The first 96 pages develop the theory. The rest of the manuscript derives consequences for finite fibers. [Critical points of linear covariance models](applications/statistics/indices.pdf) applies this framework to likelihoods.

## The central formula

Let an order $B$ act by multiplication between full lattices $A,C$ over a discrete valuation ring. Place the input, action and output at $0,a,1$, with $0<a<1$. The [ideal theorem](foundation/evaluation.pdf#page=56) gives

$$
\Pi(A\times B\to C)=\min_{BJ\subseteq J}\left(L_a(A,J)+L_{1-a}(J,C)\right),
\qquad
L_w(P,Q)=w\log\sum_j \exp(-s\alpha_j(P,Q)/w).
$$

Here $s>0$ is the scale and the $\alpha_j(P,Q)$ are the relative Smith orders. The minimum allows real lattice shifts after valued scalar extension. The optimal $J$ is unique up to homothety. In the monogenic Laurent series case the stability condition on ordinary lattices is the one defining the [affine Springer fiber](foundation/evaluation.pdf#page=57).

With the same lattice at both endpoints, the minimum is $\log n$ exactly when that lattice is stable under $B$. The [small-scale quadratic term and the large-scale slope](foundation/evaluation.pdf#page=61) measure respectively squared Euclidean distance up to a known factor and spread distance to the stable locus.

## How the theory is proved

| Argument | Result |
| --- | --- |
| [Three sites, pp. 6–21](foundation/evaluation.pdf#page=6) | Two matrix bounds meet in tensor powers. A weighted Hall condition on leading coefficients certifies a minimum. |
| [The line, pp. 22–45](foundation/evaluation.pdf#page=22) | The functional exists over any field with a real nonarchimedean valuation, including the trivial valuation. Its value comes from a chain of matrix factorizations. |
| [Canonical lattices, pp. 46–55](foundation/evaluation.pdf#page=46) | Uniqueness up to rescaling, the entropy derivative of each gap and the exact criterion for equality with the flattening bound. |
| [Orders and ideals, pp. 56–65](foundation/evaluation.pdf#page=56) | Stable lattice constraints, metric projection and detection of the acting order. |
| [Normalization, pp. 66–80](foundation/evaluation.pdf#page=66) | A comparison at all scales is equivalent to a classical ideal norm inequality. Full normalization gives strict loss whenever it enlarges the acting order. An intermediate order can reverse the comparison in rank four. |
| [Polynomial data, pp. 81–96](foundation/evaluation.pdf#page=81) | One finite list of integer polynomials per format determines all the values. With endpoint dimensions two the extra invariant is the determinant of the middle pencil. |

For complex tensors with the trivial valuation, [Vrana and Zuiddam, Theorem 1.9](https://arxiv.org/pdf/2611.34664#page=12) give the largest spectral point below the weighted geometric mean of the cut ranks for a noncrossing family. For successive cuts the [rigidity theorem](foundation/evaluation.pdf#page=43) gives uniqueness under that bound and identifies the answer with the upper quantum functional. The line theorem makes no claim of simultaneous extension to the plane.

## Consequences for nonlinear algebra

For a finite flat system with split generic sheets $E$, the normalization is $O^E$. Its idempotents force $J$ to be diagonal. This yields the column prices in the [evaluation action](foundation/evaluation.pdf#page=97)

$$
C(A)=\sum_{i\in E}\operatorname{ev}_i\otimes e_i^*\otimes e_i.
$$

The full action recovers the order up to relabelling. Its scalar readings on all labelled subsets are equivalent to [ordinary projected colengths](foundation/evaluation.pdf#page=102). The distinction is visible on [three sheets](reading-guide.pdf#page=3).

* **Curves.** [Normalization after ramified base change](foundation/evaluation.pdf#page=71) detects failure of normality. [Branch shifts](foundation/evaluation.pdf#page=79) recover the multibranch Hilbert function.
* **Real geometry.** The full table recovers [unsigned valuation vectors](foundation/evaluation.pdf#page=238). Positive row tests add signs. Keeping the successful coefficient can distinguish [a minimum from a saddle](reading-guide.pdf#page=4).
* **Statistics.** The [score algebra](applications/statistics/indices.pdf#page=2) supplies $A$. Marking critical values leads to inverse questions about positions and Hessians.
* **Limits of classical observations.** For groups of sheets an [exact rank criterion](foundation/evaluation.pdf#page=170) decides when block shifts suffice. Simulating a single action by comparisons across Cartesian powers can require [arbitrarily many positions](foundation/evaluation.pdf#page=217).

The [foundation index](foundation/README.md) and [application index](applications/README.md) give the remaining results, hypotheses and computational checks. Earlier papers and proofs are retained in the [technical archive](invariants/RESEARCH.md).

## Reproduce the current papers

Use Python 3.11 in a virtual environment at the repository root.

```sh
python3 -m pip install -r paper-requirements.txt
python3 -B build_papers.py --check
python3 -B build_reader.py
python3 -B verify_papers.py --list
python3 -B verify_papers.py
```

The [reader builder](build_reader.py) writes the guide and a single volume at `invariants/.build/reading/Evaluation-actions-and-statistics.pdf`. The guide is the opening of that volume. Its standalone links point to the proof sources on GitHub. In the combined PDF the same links jump to pages labelled F and S. Use `--out` and `--guide-out` for custom destinations. Both builders accept `--check` for a byte comparison with the same compiler and fonts.

For a shorter run choose a [check group](verify_papers.py), for example `python3 -B verify_papers.py marks`. To export the rational samples run `python3 -B invariants/lab/plane_sample.py --json samples.json`.

These are research drafts. The [formal proof map](foundation/lean/README.md) specifies the checked parts of the weighted Hall, projection and path arguments. Run the separate audit with the pinned Lean toolchain using `bash foundation/lean/verify.sh --full`. The complete line and ideal theorems remain written proofs. The [older Lean library](invariants/lean/README.md) has its own audit. No claim of priority is made.

[Guide source](reader.typ) · [Foundation source](foundation/evaluation.typ) · [Statistics source](applications/statistics/indices.typ) · [Research log](RESEARCH-LOG.md) · [Technical archive](invariants/RESEARCH.md) · [Background](BACKGROUND.md) · [Proof audit](invariants/AUDIT.md)
