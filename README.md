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

**An advantage under restricted observations.** Suppose a whole branch can be retained or repeated only as a unit. Copying columns preserves the nonzero Smith factors. Giving each copy a separate input and output changes the tensor reading. For two [explicit curve rings](foundation/evaluation.pdf#page=205) every branch union has the same Smith list, yet the Hilbert values at $(3,5,17)$ are 9 and 8. The [whole-branch theorem](foundation/evaluation.pdf#page=189) recovers the entire multibranch Hilbert function using a bounded number of adaptive readings at fixed indices and a supplied defect bound.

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
