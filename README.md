# Arithmetic tensor geometry of finite fibers

**[Start with the ten-page guide](reading-guide.pdf)** · [Foundation](foundation/evaluation.pdf) · [Statistical application](applications/statistics/indices.pdf) · [Reproduce the papers](#reproduce-the-current-papers)

When solutions of polynomial equations collide, which functions on the separate sheets still come from one regular function? For a likelihood, how much of that information detects the difference between a minimum and a saddle?

## One construction

Take a finite flat algebra $A$ on a splitting disk with parameter ring $O$ and distinct generic sheets $E$. A function $f$ acts by multiplication on the normalization $O^E$. Record which function acts, which sheet is read and which sheet receives the result.

$$
C(A)=\sum_{i\in E}\operatorname{ev}_i\otimes e_i^*\otimes e_i.
$$

The [main paper](foundation/evaluation.pdf#page=2) starts with this action. It determines the order $A\subseteq O^E$ up to relabelling. The [statistics chapter](applications/statistics/indices.pdf#page=2) uses the score algebra for $A$ and marks the critical values. All other investigations are indexed in the [foundation guide](foundation/README.md) and [applications guide](applications/README.md).

## Which information is classical?

The placed scalar uses the [local collinear rules](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L171) of [arithmetic tensor geometry](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026) as hypotheses. With arbitrary labelled projections the resulting data have an exact description by ordinary linear algebra.

| Observation | Equivalent information or consequence |
| --- | --- |
| [One scalar per subset](foundation/evaluation.pdf#page=7) at fixed interior placement and scale | The projected colengths, equivalently the restricted Smith lists. Over the real disk the full table gives the [unsigned valuation vectors](foundation/evaluation.pdf#page=145). |
| Add [positive row tests](foundation/evaluation.pdf#page=146) | The signed valuation vectors. Each question allows a positive real coefficient. |
| Keep [the actual successful coefficient](foundation/evaluation.pdf#page=151) | Leading determinant ratios that can recover affine coordinates. |
| [Append a specified row](foundation/evaluation.pdf#page=8) and compare the full reading | Membership in the order. |

The roots $(0,t,2t)$ and $(0,t,3t)$ have [the same scalar table](reading-guide.pdf#page=2). A single extra row distinguishes their nonisomorphic orders. The [next example](reading-guide.pdf#page=3) has identical critical heights and different numbers of minima.

## When can a matrix reproduce the action?

Suppose the labels can be accessed only in blocks. A matrix observer may shift each block independently by any valuation and read all Smith factors. An action observer may repeat each block independently, with a separate input and output for every copy. This is a stronger comparison than simply duplicating matrix columns.

* **For symmetry orbits the two descriptions are equivalent** at suitable measurement parameters. This includes whole branches of a complex curve. In the [branch example](foundation/evaluation.pdf#page=205) the two unshifted Smith tables agree on every union, while the repeated readings differ. Allowing independent shifts recovers the missing information.
* **For an arbitrary partition there is an exact test.** The matrix calculation gives an upper bound on every repeated reading. Equality for all counts is equivalent to [torus semistability of conditional flags](foundation/evaluation.pdf#page=292) for rational discounts over the complex numbers. The [rank inequalities](foundation/evaluation.pdf#page=288) apply over any residue field.
* **Three sheets suffice for strict separation.** Two [local orders](foundation/evaluation.pdf#page=294) have identical shifted Smith lists for every block shift, yet differ after repeating one sheet four times. The [classification](foundation/evaluation.pdf#page=299) describes precisely which partitions can exhibit this difference.

**Why degree three matters.** Even an integral change of basis preserving the unit, all block traces and every Hermite pairing can change the reading. The [least trace degree](foundation/evaluation.pdf#page=304) needed to determine every reading with two or more blocks is zero for named sheets, two for maximum block size two, and three for larger blocks. The cubic trace recovers multiplication by polarization.

**What changes for one polynomial?** For blocks of one or two roots the [reconstruction theorem](foundation/evaluation.pdf#page=308) obtains the whole contact tree from the shifted Smith lists alone. With the unit and the Hermite form, a [single flag of leading coefficients](foundation/evaluation.pdf#page=315) suffices even for triples. [Four hidden roots](foundation/evaluation.pdf#page=320) can defeat that stronger observation.

[Proof from first principles](foundation/evaluation.pdf#page=287) · [Conditional distributions and the inverse](foundation/evaluation.pdf#page=296) · [Exact certificates](foundation/block_actions.py)

## What changes if we can compare copies?

On a Cartesian power, allow the question “Do these two positions contain the same sheet?” without supplying its name. Then a [single matrix scalar at fixed scale](foundation/evaluation.pdf#page=324) and a single interior action scalar give exactly the same information when all powers are available. For constant configurations the common invariant is the [ideal of rational polynomial relations](foundation/evaluation.pdf#page=327) after affine normalization. In particular it identifies rational configurations up to affine change and relabelling.

The number of positions can differ. Return to $(0,t,2t)$ and $(0,t,3t)$. With repetitions of whole equality patterns, the action distinguishes them at [three positions](foundation/evaluation.pdf#page=330). Even with independent valuation shifts on every pattern the matrix needs [four positions](foundation/evaluation.pdf#page=333).

**The gap in the number of positions is unbounded.** For every $k$ there are [two local orders of conductor exponent two](foundation/evaluation.pdf#page=335) with identical shifted Smith data on every union of equality patterns through arity $k$. One action reading on the original sheets separates them. In this family the matrix data are exactly [a finite list of moments](foundation/evaluation.pdf#page=336) of the hidden cluster sizes in the stated range. See the [54-sheet example](foundation/evaluation.pdf#page=342) or the [version with a fixed absolute error](foundation/evaluation.pdf#page=345).

**A classical alternative and its scope.** The gap persists with [linear combinations on bounded sets of letters](foundation/evaluation.pdf#page=346). Once independent rows of the trace dual are allowed, [two letters recover all cluster sizes](foundation/evaluation.pdf#page=348). More generally, conditional projectors give a [classical simulation](foundation/evaluation.pdf#page=353) under explicit assumptions. The key question is which geometric operations the observer can perform.

## From the action to a statistical model

1. **Recover a configuration.** For a leading form of degree $d\ge 3$ smooth in projective space in $k\ge2$ residual variables, suppose all critical points are real and simple on one side with a common pair contact. With the marked heights, scalar and numerical tests on [at most $k+2$ labels](foundation/evaluation.pdf#page=174) suffice and the cutoff is sharp. Include the ranks of the split squares for Morse indices. With unequal rates see [simple types](applications/statistics/indices.pdf#page=273), [plane quartics](applications/statistics/indices.pdf#page=280) and [ternary cubics](applications/statistics/indices.pdf#page=297).
2. **Start with the heights instead.** Four distinct real critical values of a plane cubic give [nine complex flex tangents](foundation/evaluation.pdf#page=249), three real. This also solves the [odd ternary cubic inverse](applications/statistics/indices.pdf#page=349) with at most two binary tests on five labels, including ties and unequal rates. The [inverse order](foundation/evaluation.pdf#page=255) treats all simple types. On specified [exceptional height boxes](applications/statistics/indices.pdf#page=352) the decision trees count the tests needed to distinguish the real classes.
3. **Realize the examples with positive data.** The [sharp degree bound](foundation/evaluation.pdf#page=278) for a finite local algebra gives the [optimal growth](applications/statistics/indices.pdf#page=368) of one rational covariance model realizing all analytic unfoldings up to Milnor number $M$. For fixed $k\ge2$ shape variables the matrix order is $\Theta_k(M)$ for diagonal models and $\Theta_k(\sqrt M)$ for symmetric models with general positive definite samples. The [nine by nine example](applications/statistics/indices.pdf#page=372) supplies both real signs of $A_{27}$.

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

These are research drafts with written proofs and computational checks. The [Lean proof map](invariants/lean/README.md) identifies selected formal results. No claim of priority is made.

[Guide source](reader.typ) · [Foundation source](foundation/evaluation.typ) · [Statistics source](applications/statistics/indices.typ) · [Research log](RESEARCH-LOG.md) · [Technical archive](invariants/RESEARCH.md) · [Background](BACKGROUND.md) · [Proof audit](invariants/AUDIT.md)
