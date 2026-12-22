# Arithmetic tensor geometry of finite fibers

**[Main paper · Evaluation actions on finite fibers](foundation/evaluation.pdf)**

[Theorem guide](foundation/README.md) · [Statistics chapter](applications/statistics/indices.pdf) · [Applications and examples](applications/README.md) · [Verification](#reproduce-the-current-papers)

A family of polynomial equations can have the same number of solutions on every nearby fiber and still have very different collisions. Which information about a collision is intrinsic to the algebra of the family? How much can we read from a tensor, and how much survives a scalar measurement?

## The common construction

Start with a finite flat algebra $A$ on a disk, with distinct generic solutions labelled by $E$ after splitting. An integral function acts by multiplication on each eigenline in the normalization. Put the input and output of that multiplication at separate sites. If $v_i$ is the column of function values on sheet $i$, the resulting action is

$$
C(A)=\sum_{i\in E} v_i\otimes e_i^*\otimes e_i.
$$

The first leg remembers which functions extend across the collision. For example, for roots $0,t^m$ the allowed pairs of values are exactly those congruent modulo $t^m$. Both the generic algebra and the special fiber are independent of $m$. The order detects $m$.

## From the action to nonlinear algebra

The external starting points are [Arithmetic tensor geometry](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026) and the [local collinear comparison rules](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L171). The main paper assumes these rules for the placed functional. The classical computations use multiplication, minors and traces directly.

| Observation | Equivalent information or first use |
| --- | --- |
| [Full integral action](foundation/evaluation.pdf#page=2) | The split order, up to relabelling. |
| [One scalar on each labelled subset](foundation/evaluation.pdf#page=7) at a fixed interior placement and scale | Exactly the projected colengths, equivalently all restricted Smith lists. Over the real disk these give exactly the [unsigned valuation vectors](foundation/evaluation.pdf#page=145). |
| Add [positive feasibility tests](foundation/evaluation.pdf#page=146) | Exactly the signed valuation vectors. |
| Record the [successful real coefficient](foundation/evaluation.pdf#page=151) of each admissible two-entry test | Ratios of leading minors. These recover affine coordinates at the first separation. |
| [Append a specified row](foundation/evaluation.pdf#page=8) or [stack two actions](foundation/evaluation.pdf#page=35) | Membership in the order or a distance between orders. |
| [Fifteen readings on unions of opposite pairs](foundation/evaluation.pdf#page=241) for an odd ternary cubic | Exactly the common scale and the scalar table of the four projective directions. |

The [three-sheet example](foundation/evaluation.pdf#page=9) separates the first two rows. The roots $(0,t,2t)$ and $(0,t,3t)$ have identical scalar tables and nonisomorphic orders. The same extra row distinguishes them.

**What if the heights are known and the algebra is missing?** For four given critical values of a plane cubic, the [inverse algebra](foundation/evaluation.pdf#page=243) parametrizes the possible marked actions. With distinct heights there are nine choices over the complex numbers. They are exactly the [flex tangents](foundation/evaluation.pdf#page=249) of a plane cubic constructed from the heights. For ordered real heights three are real. The [solver](foundation/inverse_algebra.py) gives exact equations for them. The inverse algebra remains finite free of rank nine at collisions.

The [inverse order theorem](foundation/evaluation.pdf#page=255) treats every simple type. The action on the solutions of the inverse problem measures how the possible realizations meet each other. For every height label, the [average deletion cost](foundation/evaluation.pdf#page=261) over the complex realizations depends only on its height contacts. The [graded solver](foundation/simple_inverse.py) computes the rank and Smith multiplicities at a common scale without listing the realizations.

**What does the tensor contribute?** With unrestricted labelled projections the scalar information is already classical. A difference appears when a measurement must preserve entire branches. Repeating a column preserves all nonzero Smith factors. Repeating its input and output at separate sites changes the action reading. In a [three-branch example](foundation/evaluation.pdf#page=205) even the Smith lists on every branch union agree, yet the Hilbert values at $(3,5,17)$ are 9 and 8.

The [whole-branch theorem](foundation/evaluation.pdf#page=189) recovers the entire multibranch Hilbert function. For fixed labelled branch indices and a supplied normalization defect bound $D$, a bounded number of adaptive scalar readings suffices at one chosen discount, with $O(\log(D+2))$ bits per answer. The [classification for every index tuple](foundation/evaluation.pdf#page=206) gives the exact growth of the preselected list. For $(2,2,2)$ it is linear in $D$. For $(2,2,3)$ it is quadratic. [Proof and computation guide](foundation/README.md#12-whole-branches).

## The inverse from small projections

The [marked reconstruction theorem](foundation/evaluation.pdf#page=174) starts with $k\ge2$ residual variables and a degree $d\ge3$ tangent cone smooth in projective space. Suppose all $(d-1)^k$ critical points are real and simple with a common pair contact $s$. The ordinary scalar readings and the actual successful two-entry coefficients through **$k+2$ labels** recover the leading configuration. This cutoff is sharp even when the full labelled heights are given. With the split quadratic ranks and heights through order $ds$ one obtains every Morse index. With heights modulo $t^{(k(d-2)+d-1)s}$ one recovers the entire integral action.

The [solver](foundation/ordinary_inverse.py) uses affine determinant ratios and successive interpolation. A [degree-five example](foundation/evaluation.pdf#page=187) separates existence of the proposed heights from recovery of the order. The [exact checks](foundation/check_ordinary_inverse.py) change a single last coefficient while preserving every proper integral projection. See the [statistical results](#real-algebraic-geometry-and-statistics) for arbitrary rates in the simple types, plane quartics and cubics in three variables.

## Real algebraic geometry and statistics

**[Critical points of linear covariance models](applications/statistics/indices.pdf)** applies the same construction to a score algebra. All statements about recovery below concern real, simple critical points on a specified side. Give the ranks of the nonsingular quadratic directions and keep the labels, even at height ties.

* [A failure of scalar observations](applications/statistics/indices.pdf#page=267) occurs in each exceptional simple type. Two arcs have identical critical heights, identical integral triples and identical scalar tables at every stationary order. The numbers of minima differ. The coefficient on [four labels](applications/statistics/indices.pdf#page=271) is $1+\sqrt{3}$ on one arc and $1-\sqrt{3}$ on the other. A positive feasibility test separates them.
* On [certified height boxes](applications/statistics/indices.pdf#page=352), identifying the complete real class by positive two-entry tests takes at most six answers at $E_6^+$ and ten at $E_7$. At $E_8$ the optimum for 4,056 classes is 13 tests when at most four or five labels may be used. [Two initial six-label questions](applications/statistics/indices.pdf#page=355) lower the optimum to 12. The [decision trees](invariants/lab/exceptional_search.py) count every comparison.
* [The sharp cutoff table](applications/statistics/indices.pdf#page=273) treats arbitrary collision rates. In the simple types and the [plane quartic family](applications/statistics/indices.pdf#page=280), scalar and numerical tests through four labels recover every Morse index with the first terms of the height differences. With the full height germs they also recover the analytic right class, except at $E_8$ where five labels can be necessary.
* [The cubic inverse](applications/statistics/indices.pdf#page=297) gives a sharp cutoff of **five labels** for both problems at $P_8$, the first continuous family in three variables. This completes the [uniform result through Milnor number eight](applications/statistics/indices.pdf#page=322). In a [pair of explicit families](applications/statistics/indices.pdf#page=318) all eight heights are distinct, every four-label integral projection agrees and the Morse indices differ. A single five-label sign separates them.
* For an [odd ternary cubic](applications/statistics/indices.pdf#page=329) the [polar comparison](foundation/evaluation.pdf#page=234) reduces eight heights to four. [**Two binary tests on five labels**](applications/statistics/indices.pdf#page=349) suffice at arbitrary contact orders without preliminary scalar readings. A [known central form](applications/statistics/indices.pdf#page=346) reduces the worst case to one bit. Both bounds are sharp. The [rational example](applications/statistics/indices.pdf#page=341) gives three different central cubic forms with identical heights, full four-label projections and all separate stationary scalar tables.
* [Positive realization](applications/statistics/indices.pdf#page=17) places all these local problems in rational linear covariance models at the identity. The [optimal size theorem](applications/statistics/indices.pdf#page=368) uses the [sharp local degree](foundation/evaluation.pdf#page=278). In fixed dimension $k$ the minimum order of a universal diagonal model through Milnor number $M$ is $\Theta_k(M)$. With general symmetric matrices and samples it is **$\Theta_k(\sqrt M)$ for $k\ge2$**. For $k=1$ both orders are linear. The statement includes all analytic unfoldings and adds only one positive square.
* In a [single nine by nine model](applications/statistics/indices.pdf#page=372), two positive rational samples give the two real signs of $A_{27}$ with a positive transverse square. For the separate problem of controlling all jets through degree $d$ in fixed coordinates, the [symmetric matrix minimum](applications/statistics/indices.pdf#page=358) is $d+1$ for one or two variables and of order $d^{k/2}$ in higher fixed dimension. [Generators and exact certificates](applications/README.md#general-symmetric-covariance-models).

For the ternary cubic result a [single rational model with eight variances](applications/statistics/indices.pdf#page=323) is optimal. It realizes the entire real $P_8$ family with its analytic unfoldings. The [center solver](invariants/lab/ternary_cubic.py) takes a rational Hesse parameter and returns a polynomial and an isolating interval for the required center.

## Other consequences of the same construction

The [stationary order](foundation/evaluation.pdf#page=40) is the kernel of relative differentiation. Its scalar [detects gradient origin](foundation/evaluation.pdf#page=160) in a prescribed Smith family. On a generic arc, [four readings from a Milnor algebra](foundation/evaluation.pdf#page=73) recover the caustic, Maxwell and two Stokes multiplicities. For a central real function the [height mark](foundation/evaluation.pdf#page=94) can recover a continuous parameter invisible in the unmarked algebra.

Use the [foundation index](foundation/README.md) for the hypotheses, proofs and algorithms. The [application index](applications/README.md) covers covariance pencils, positive jet designs, the disputed complex degree at size six, curve singularities and sparse systems.

## Reproduce the current papers

Use Python 3.11 in a virtual environment at the repository root. Both PDFs have a linked guide on page one, nested bookmarks and return links in the footer.

```sh
python3 -m pip install -r paper-requirements.txt
python3 -B build_papers.py
python3 -B build_reader.py
python3 -B verify_papers.py --list
python3 -B verify_papers.py action bifurcations
```

The [reader builder](build_reader.py) combines the two papers and a [four-page guide](reader.typ) in `invariants/.build/reading/Evaluation-actions-and-statistics.pdf`. It links references across the papers, keeps the page labels F and S and checks the text against the standalone PDFs. Use `--out path.pdf` for a different destination.

Run `python3 -B verify_papers.py` for all computational checks or add `--verbose` for individual results. Use `python3 -B build_papers.py --check` to compare rebuilt PDFs byte for byte when the compiler and fonts match. [Main source](foundation/evaluation.typ) · [Statistics source](applications/statistics/indices.typ) · [Check groups](verify_papers.py).

The [Lean proof map](invariants/lean/README.md) and [verification records](invariants/checks/README.md) identify the formalized statements. They cover selected results. Most geometric proofs are written arguments. These are research drafts and no claim of priority is made.

[Research log](RESEARCH-LOG.md) · [Earlier articles and open questions](invariants/RESEARCH.md) · [Background](BACKGROUND.md) · [Original proof audit](invariants/AUDIT.md)
