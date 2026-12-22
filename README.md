# Arithmetic tensor geometry on trees

[Main manuscript](foundation/evaluation.pdf) · [Ten-page guide](reading-guide.pdf) · [Statistical application](applications/statistics/indices.pdf) · [Reproduce the papers](#reproduce-the-current-papers)

**What connects a placed tensor to a system of polynomial equations?** The [local rules of arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L171) determine a unique functional on collinear sites. On a metric tree with subtree length as width there is a [largest functional](foundation/evaluation.pdf#page=97). Both select canonical lattices in the spaces of partial contractions. Multiplication on a line selects a fractional ideal. At a branch it selects three lattices related by their product.

Start with the [main theorem](foundation/evaluation.pdf#page=3), its [relation to existing work](foundation/evaluation.pdf#page=4) and [two colliding roots](foundation/evaluation.pdf#page=5). The first 144 pages develop the theory. The rest of the manuscript derives consequences for finite fibers. [Critical points of linear covariance models](applications/statistics/indices.pdf) applies this framework to likelihoods.

## The central formula

Let an order $B$ act by multiplication between full lattices $A,C$ over a discrete valuation ring. Place the input, action and output at $0,a,1$, with $0<a<1$. The [ideal theorem](foundation/evaluation.pdf#page=56) gives

$$
\Pi(A\times B\to C)=\min_{BJ\subseteq J}\left(L_a(A,J)+L_{1-a}(J,C)\right),
\qquad
L_w(P,Q)=w\log\sum_j \exp(-s\alpha_j(P,Q)/w).
$$

Here $s>0$ is the scale and the $\alpha_j(P,Q)$ are the relative Smith orders. The minimum allows real lattice shifts after valued scalar extension. The optimal $J$ is unique up to homothety. In the monogenic Laurent series case the stability condition on ordinary lattices is the one defining the [affine Springer fiber](foundation/evaluation.pdf#page=57).

With the same lattice at both endpoints, the minimum is $\log n$ exactly when that lattice is stable under $B$. The [small-scale quadratic term and the large-scale slope](foundation/evaluation.pdf#page=61) measure respectively squared Euclidean distance up to a known factor and spread distance to the stable locus.

## Why the character spaces appear

Take the regular action of a commutative order $B$ of rank $n$ with étale generic fiber. On a line with one input in the middle, the value is the span times $\log n$. On a tripod with all arm lengths $a,b,c>0$ the [first loss](foundation/evaluation.pdf#page=117) is

$$
\lim_{s\downarrow0}\frac{(a+b+c)\log n-\Pi_s(B\times B\to B)}{s}
=\frac{v(\operatorname{disc}(B/O))}{2n}.
$$

What connects this regular action with the evaluations on separate sheets? For an arbitrary commutative action the [comparison theorem](foundation/evaluation.pdf#page=121) gives a lower bound by its characters, with equality precisely for integral splitting after extension. If the algebra arm shrinks as $b=st$, the two actions have the [same first-order term](foundation/evaluation.pdf#page=124). On labelled subsets, one fixed $t>0$ gives exactly the [ordinary projected colengths](foundation/evaluation.pdf#page=126). The [two-sheet calculation](foundation/evaluation.pdf#page=131) follows one equation through these operations.

## What is intrinsic to the tensor reading?

Moving a leg to a new branch is [reversible](foundation/evaluation.pdf#page=132) if one can measure the function of **all lattices on that leg** over an algebraically closed valued extension with real value group. This gives precise comparisons with invariant theory at one fixed positive ratio $t$ of arm length to scale.

| Permitted observations of the mixed derivative | Equivalent classical data |
| --- | --- |
| [One copy of each chosen character on every labelled subset](foundation/evaluation.pdf#page=126) | The determinant orders of the projected lattices |
| [All parameter lattices for a linear matrix family of full noncommutative rank](foundation/evaluation.pdf#page=138) | The normalized coefficient valuation of a determinant with matrix variables, as a function of those lattices |
| [All parameter lattices for a representation of a fixed associative algebra](foundation/evaluation.pdf#page=141) | Its semisimplification |
| [Arbitrary lattices after enlarging the parameters by a fixed matrix space](foundation/evaluation.pdf#page=142) | The affine left-right invariant quotient of a labelled matrix tuple of full noncommutative rank, up to a unit scalar |

The hypotheses on the observations matter. For example, [a tuple and its transpose](foundation/evaluation.pdf#page=144) always agree in the second test and can be separated in the fourth.

## How the theory is proved

| Argument | Result |
| --- | --- |
| [Three sites, pp. 6–21](foundation/evaluation.pdf#page=6) | Two matrix bounds meet in tensor powers. A weighted Hall condition on leading coefficients certifies a minimum. |
| [The line, pp. 22–45](foundation/evaluation.pdf#page=22) | The functional exists over any field with a real nonarchimedean valuation, including the trivial valuation. Its value comes from a chain of matrix factorizations. |
| [Canonical lattices, pp. 46–55](foundation/evaluation.pdf#page=46) | Uniqueness up to rescaling, the entropy derivative of each gap and the exact criterion for equality with the flattening bound. |
| [Orders and ideals, pp. 56–65](foundation/evaluation.pdf#page=56) | Stable lattice constraints, metric projection and detection of the acting order. |
| [Normalization, pp. 66–80](foundation/evaluation.pdf#page=66) | A comparison at all scales is equivalent to a classical ideal norm inequality. Full normalization gives strict loss whenever it enlarges the acting order. An intermediate order can reverse the comparison in rank four. |
| [Polynomial data, pp. 81–96](foundation/evaluation.pdf#page=81) | One finite list of integer polynomials per format determines all the values. With endpoint dimensions two the extra invariant is the determinant of the middle pencil. |
| [Tree theorem, pp. 97–115](foundation/evaluation.pdf#page=97) | A largest functional on a metric tree. A residue test with flags proves the product rule. An equivalent formula uses decompositions over the original field. |
| [Multiplication, pp. 116–120](foundation/evaluation.pdf#page=116) | Three positive arms give a product constraint on lattices. At small scale a generically étale order detects its discriminant. |
| [Characters, pp. 121–131](foundation/evaluation.pdf#page=121) | A sharp comparison with the split action. A derivative recovers the projected colengths on labelled subsets and determines the evaluation value on a line. |
| [Inversion, pp. 132–137](foundation/evaluation.pdf#page=132) | When the input lattice is allowed to vary, moving that leg out along an edge preserves the entire comparison, with the same best additive error. |
| [Matrix families, pp. 138–144](foundation/evaluation.pdf#page=138) | Determinants with matrix variables, semisimplification of algebra representations and an orbit closure criterion for labelled tuples. |

For complex tensors with the trivial valuation, [Vrana and Zuiddam, Theorem 1.9](https://arxiv.org/pdf/2611.34664#page=12) give the largest spectral point below the weighted geometric mean of the cut ranks for a noncrossing family. For successive cuts the [rigidity theorem](foundation/evaluation.pdf#page=43) gives uniqueness under that bound and identifies the answer with the upper quantum functional. The [tree theorem](foundation/evaluation.pdf#page=115) identifies the largest point under that bound for every non-crossing family. A tripod realizes the required widths on any one triple in the plane. Simultaneous extension to the plane remains open here.

## Consequences for nonlinear algebra

For a finite flat system with split generic sheets $E$, the normalization is $O^E$. Its idempotents force $J$ to be diagonal. This yields the column prices in the [evaluation action](foundation/evaluation.pdf#page=145)

$$
C(A)=\sum_{i\in E}\operatorname{ev}_i\otimes e_i^*\otimes e_i.
$$

The full action recovers the order up to relabelling. Its scalar readings on all labelled subsets are equivalent to [ordinary projected colengths](foundation/evaluation.pdf#page=150). The distinction is visible on [three sheets](reading-guide.pdf#page=3).

* **Curves.** [Normalization after ramified base change](foundation/evaluation.pdf#page=71) detects failure of normality. [Branch shifts](foundation/evaluation.pdf#page=79) recover the multibranch Hilbert function.
* **Real geometry.** The full table recovers [unsigned valuation vectors](foundation/evaluation.pdf#page=286). Positive row tests add signs. Keeping the successful coefficient can distinguish [a minimum from a saddle](reading-guide.pdf#page=4).
* **Statistics.** The [score algebra](applications/statistics/indices.pdf#page=2) supplies $A$. Marking critical values leads to inverse questions about positions and Hessians.
* **Limits of classical observations.** For groups of sheets an [exact rank criterion](foundation/evaluation.pdf#page=218) decides when block shifts suffice. Simulating a single action by comparisons across Cartesian powers can require [arbitrarily many positions](foundation/evaluation.pdf#page=265).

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
