# Can tensor rank recover the exponents?

**[Start with two pages](start-here.pdf)** · **[Read the main paper](recovering-supports.pdf)** · [Collected reading edition](reading-edition.pdf) · [Exact checks](study-verification.txt)

A degree counts the sheets of a map. A family lets us ask which sheets move together. For generic sparse equations, a particularly useful question is which changes of the coefficients can be undone by rescaling the variables. The answer is an integer lattice. A basis recovers the original supports up to a common unimodular monomial substitution and translation within each equation.

The first example uses two lines. Their intersection always has degree one. Taking square roots of the parameter and the two coordinates gives four sheets. Multiplying both coefficients of $x$ by the parameter leaves the four sheets separate. Multiplying only the first constant joins all four in one orbit. A third change gives the same orbit and a different genus.

## The proposed recovery theorem

Fix labeled coefficient slots and their grouping into $n$ equations. Assume independent generic coefficients and positive mixed volume $D$. For an integer weight $w_{i\alpha}$ on each slot, consider

$$
\sum_{\alpha\in A_i}c_{i\alpha}z^{2w_{i\alpha}}y^{2\alpha}=0
\qquad (1\le i\le n).
$$

Let $\mu_w$ be multiplication in its finite torus algebra of degree $N=2^nD$ over $K=\overline{\mathbb Q(c)}(z)$. Only the **constants** have been algebraically closed. Then the main draft proves

$$
R_K(\mu_w)=N
\quad\Longleftrightarrow\quad
w_{i\alpha}=b_i+\langle v,\alpha\rangle
\quad\text{for some } b,v\in\mathbb Z^n .
$$

Every other rank is at least $3N/2$. One can also use $n$ tests of dimension $2D$ each. Under additional support hypotheses, [page 18](recovering-supports.pdf#page=18) gives a comparison on the original equations without any square substitution.

The inverse data are ranks **as the marked coefficient powers vary**. An isolated rank cannot determine an arbitrary presentation. In a critical-point system the coefficients may satisfy relations. [Page 26](recovering-supports.pdf#page=26) gives an explicit failure in that setting.

For arbitrary generically finite covers inside a torus, [pages 19–21](recovering-supports.pdf#page=19) give a separate power-map result using [Kummer theory](https://arxiv.org/abs/1112.6012). The ranks determine how many components are translates of subtori. For the actual twelve-root likelihood family, one moving datum gives rank $24h^2-h$ under the indicated coordinatewise power map, while moving both by a common factor gives $12h^2$. Here $h$ is any positive integer.

## Why the local tensor calculation agrees

Normalize the parameter line in the solution algebra. At a parameter value $P$, let $e_1,\ldots,e_r$ be the sheet counts on the branches above it. The three-site action of functions on their local pieces has exponential geometric value $Z_P(a)=\sum_j e_j^{1-a}$ at positions $0,a,1$. For a characteristic-zero cover over an algebraically closed constant field,

$$
\sum_{P\in\mathbb P^1}\big(N-Z_P(1)\big)
       =2\big(R_K(\mu)-N\big)+2\sum_i g_i .
$$

Here $g_i$ are the genera of the connected components. This combines the rank formula for products of fields with Riemann–Hurwitz. It makes the minimum-rank test equivalent to absence of ramification, including over infinity. Ordinary tensor rank and the placed values of arithmetic tensor geometry are distinct operations.

## Routes through the proofs

| Question | Where to read |
| --- | --- |
| What survives a change of equations? | [Two-page study guide](first-reading.pdf) and [Beyond degree, pp. 3–8](beyond-degree.pdf#page=3) |
| Can I tell which roots are real after they collide? | [Beyond degree, pp. 9–15](beyond-degree.pdf#page=9) gives the first-order trace calculation and a proof by ordinary ranks |
| What does a prime actually measure? | [Beyond degree, pp. 16–19](beyond-degree.pdf#page=16) and [the mean-square identity](recovering-supports.pdf#page=12) |
| How does mixed volume resolve into local cycles? | [The main paper, pp. 15–17](recovering-supports.pdf#page=15), including the twelve-root likelihood example |
| What does the third tensor index reveal? | [Evaluation tensors at three sites, pp. 1–10](three-sites.pdf) gives an exact formula and a pair of degree-eight covers with identical pooled Smith orders |
| Which coefficient changes preserve all generic real counts? | [Symmetries of real root counts, pp. 1–6](real-symmetries.pdf) treats the global question. [Pages 7–10](real-symmetries.pdf#page=7) show why even all fine limits can miss a change |
| Can finite-field counts recover supports? | [Symmetries, pp. 11–14](real-symmetries.pdf#page=11) gives two versions, including one restricted to good fibers |
| Are likelihood and distance dual? Why did 19 become 10? | [One normal or two?](one-normal.pdf) distinguishes two incidence problems and accounts for all nine points at infinity |

## Checking the arguments

These are research drafts for discussion. The classical inputs include [Bernstein's theorem](https://www.mathnet.ru/eng/faa2258), multiplication rank for separable algebras, Hermite's signature theorem, orbit counting, Chebotarev and [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B). The placed tensor rules come from OpenAI's [December 14 preprint](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf). [Lindberg, Nicholson, Rodriguez and Wang](https://arxiv.org/abs/2105.07449) supply the starting likelihood example. Related work on monodromy includes [Esterov and Lang](https://arxiv.org/abs/1812.07912) and [Duff, Korotynskiy, Pajdla and Regan](https://arxiv.org/abs/2312.12685).

The arguments most worth checking are the boundary proof on [page 4](recovering-supports.pdf#page=4) and its valuation version on [page 14](recovering-supports.pdf#page=14), the [three-site lower bound](three-sites.pdf#page=5) and [midpoint inversion](three-sites.pdf#page=8), and the [real discriminant argument](real-symmetries.pdf#page=4). Priority has not been established. Comments, corrections and references to earlier formulations are welcome.

## Reproduce the calculations

Use Python 3.10 or later with SymPy 1.14. From this directory run

```sh
python3 -m pip install -r requirements.txt
python3 -B verify_study.py
```

The four suites check their assertions and compare the output with [study-verification.txt](study-verification.txt). To print a fresh run, use `python3 -B verify_study.py --print`. The examples compute field factors, valuations, signs, orbits and eliminants. They use proved formulas to infer ranks. They provide checks on examples and do not constitute a symbolic proof of the general results.

- [check_recovery.py](check_recovery.py) includes direct factorization, 625 changes of two lines and 12,400 binomial cases.
- [check_invariants.py](check_invariants.py) uses [local_fibers.py](local_fibers.py) for exact normalization and trace forms and [tensor_data.py](tensor_data.py) for rank and cycle calculations.
- [check_evaluation.py](check_evaluation.py) gives rational bounds for the midpoint separation, tests contact lists, and checks the positive-characteristic examples.
- [check_geometry.py](check_geometry.py) checks sign symmetries, good finite fibers and the conormal calculations.

For instance, this computes the cycle lengths and the real counts on the negative and positive sides without solving the quartic.

```python
import sympy as sp
from local_fibers import analyze_polynomial

x, t = sp.symbols("x t")
result = analyze_polynomial(x**4 - t*x**2 + t**4, x, t)
print(result.permutation)  # (2, 2)
print(result.real_counts)  # (0, 4)
```

The local algorithm assumes a finite free integral order regular at $t=0$ and a separable generic algebra. It uses exact rational functions, and it reports local real counts. A real interval for a specific input requires a separate discriminant or continuity check.

The PDFs are included. To rebuild the seven standalone PDFs with a recent TeX Live installation, use `make -B -f study.mk all`. The shared style uses the New PX, Source Sans and Inconsolata fonts. The two introductions share the opening pages of their respective full texts.

The [reading edition](reading-edition.pdf) collects all five articles without duplicating the introductions. Its opening page links to each article. To rebuild it, install PyMuPDF in the same Python environment and run `make -B -f study.mk reader`. The optional [assembly script](assemble.py) preserves source hyperlinks, adds bookmarks and checks the navigation.
