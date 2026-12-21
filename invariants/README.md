# Technical archive

[Current foundation](../foundation/evaluation.pdf) · [Statistical application](../applications/statistics/indices.pdf) · [Repository guide](../README.md)

This directory preserves earlier article paths, computations and formal proofs. The common construction and active development are in the two linked drafts.

## What does a degree leave out?

**Earlier collection** · [What three sites recover](research-guide.pdf) · [All papers and scope](RESEARCH.md) · [The hierarchy](hierarchy.pdf) · [Exact computation](central-level.pdf) · [Branch filtrations](branch-filtrations.pdf) · [Sharp copy budgets](repetition-bounds.pdf) · [Lean](lean/README.md) · [Checks](checks/README.md)

The extension compares the information in a single degree, labelled restrictions and repeated whole branches. In the [five-point example](research-guide.pdf#page=3), changing one triple changes three complex critical degrees by 1, 4 and 9. For two branches of fixed indices an adaptive design needs only a bounded number of scalar queries to recover the entire multibranch Hilbert function.

## The two original recovery questions

**A family of ranks recovers the exponent lattice. One exact three-site value recovers how the local orders are grouped.** Both assertions need structure beyond the number of roots. The first uses marked coefficients. The second uses the action of integral functions on the individual sheets.

[Two-page introduction](start-here.pdf) · [Inverse support paper](recovering-supports.pdf) · [Three-site paper](three-sites.pdf) · [Proof and literature review](AUDIT.md) · [Lean proofs](lean/) · [Exact examples](verification.txt)

These are research notes for discussion. The characteristic-zero rank test follows from published component and rank theorems. The specific three-site recovery statement is a candidate for further comparison with the literature. No priority claim is made.

## 1. Which coefficient changes preserve the sheets?

Fix $n$ generic Laurent equations with labeled coefficient slots, positive mixed volume $D$, and independent coefficients $c_{i\alpha}$. For each integer weight vector $w$, set

$$
\sum_{\alpha\in A_i} c_{i\alpha} z^{h w_{i\alpha}} y^{h\alpha}=0,
\qquad h\ge 2.
$$

Work over $K=\overline{\mathbb Q(c)}(z)$, so that the parameter remains transcendental. The solution algebra has degree $N=h^nD$. Its **ordinary multiplication rank** $R(w)$ satisfies

$$
R(w)=N \quad\Longleftrightarrow\quad
w_{i\alpha}=b_i+\langle v,\alpha\rangle
\quad\text{for some } b,v\in\mathbb Z^n.
$$

Otherwise $R(w)\ge 3N/2$. Subtracting one marked weight per equation leaves an integer lattice. A basis recovers the exponent differences up to one common unimodular coordinate change. Passing to the rational span loses divisibility information. For the support $\{0,2,6\}$ at $h=2$, weights $(0,2,6)$ give rank 12 and $(0,1,3)$ give rank 18.

| Read in the [support paper](recovering-supports.pdf) | Question |
| --- | --- |
| [Pages 1–6](recovering-supports.pdf#page=1) | How do two moving lines illustrate the test, and how does a single rational sheet force all of them to split? |
| [Pages 7–9](recovering-supports.pdf#page=7) | Why do local evaluation losses detect the same lattice via Riemann–Hurwitz? |
| [Pages 15–16](recovering-supports.pdf#page=15) | How do mixed cells give cycles, and what happens to the twelve roots in the [original likelihood example](https://arxiv.org/abs/2105.07449)? |
| [Pages 22–24](recovering-supports.pdf#page=22) | How does [Khovanskii's component theorem](https://www.mathnet.ru/eng/im8307) give the exact rank for every weight, and when does $h=1$ suffice? |
| [Pages 25–26](recovering-supports.pdf#page=25) | How does the direct Lean argument work? What breaks if the coefficients satisfy relations? |

## 2. Which sheets meet at the same center?

Let $V$ be the matrix whose columns evaluate an integral basis at the sheets of a normalized finite cover. A two-site calculation sees the pooled Smith orders. Keeping the action of each function on its own sheet gives the tensor

$$
C(V)=\sum_j V_{\bullet j}\otimes e_j\otimes e_j .
$$

For a functional satisfying the placed-tensor rules, put these legs at $0,1/2,1$. Use valuation scale $s=1$ with a base uniformizer of value one. The single **exact** exponential value is

$$
\exp\Pi_1(C(V))=\sum_B\sqrt{n_B\sum_{j=0}^{n_B-1}\exp(-2\alpha_{B,j})}.
$$

It determines the multiset of order lists, including repeated lists, and their nested contact partitions up to relabeling. It does not identify a local field or an inertia action. The [degree-eight example](three-sites.pdf#page=9) has identical block sizes and identical pooled orders on the two sides.

| First cover | Second cover |
| --- | --- |
| $(0,1,2,3)$ | $(0,2,4,6)$ |
| $(0,4)$ | $(0,1)$ |
| $(0,6)$ | $(0,3)$ |

The common pool is $0,0,0,1,2,3,4,6$. The three-site values differ. See [pages 4–6](three-sites.pdf#page=4) for the two matching inequalities and [pages 7–8](three-sites.pdf#page=7) for the inverse.

**The scale matters.** At the usual finite-place scale $s=(\log p)/e$ with $e=v(p)$, two copies of $\mathbb Q_2(\sqrt 2)$ and three split singletons both give 3. On the other hand, for total size at most $N$ on each side and a common $e$, the sufficient bound $p>(2N)^{2^N}$ rules out collisions. [Pages 16–17](three-sites.pdf#page=16) explain both results and an equal-degree example at another scale. The bound is large and concerns exact equality.

## Reproduction

The two principal results have [Lean 4 proofs](lean/) with the mathematical inputs listed there. The separate [audit](AUDIT.md) covers scope, proof routes, prior work and examples. Run the three exact Python suites with Python 3.10 or later and SymPy 1.14.

```sh
python3 -m pip install -r requirements.txt
python3 -B verify.py
```

[check_recovery.py](check_recovery.py) tests sparse systems and the likelihood cover. [check_evaluation.py](check_evaluation.py) checks contact lists, square classes, and a separation using rational intervals. [check_audit.py](check_audit.py) checks component counts, integral tensor maps, a prime-scale obstruction and actual wild minors. Their combined output must match [verification.txt](verification.txt). They compute ranks on examples using proved formulas.

With TeX Live and `latexmk` installed, `make -B all` rebuilds the PDFs. The sources are [recovering-supports.tex](recovering-supports.tex), [three-sites.tex](three-sites.tex), [start-here.tex](start-here.tex), and [style.tex](style.tex). Run `make proofs` to build Lean and audit the axiom lists, or `make full` to include the Python suites, kernel replays and Nanoda.
