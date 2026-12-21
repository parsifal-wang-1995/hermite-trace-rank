# Background on real tensor rank

The [current foundation](foundation/evaluation.pdf) studies actions throughout a collision. The example below concerns one reduced fiber and explains the original connection with counting real solutions.

## Can tensor rank count real roots?

One integer tensor has rank **12 over the complex numbers** and **17 over the real numbers**. The difference counts five conjugate pairs. That leaves $12-2\cdot5=2$ real solutions of a likelihood system. The two solutions can also be read off from a shortest real decomposition.

**[Read the five-page note](hermite-trace-rank.pdf)** · [Run the exact checks](check.py) · [See the output](expected-output.txt)

> This is an expository connection between Hermite's theorem and known multiplication and tensor rank formulas. No priority is claimed. References to earlier explicit statements of the signature identity are welcome.

## A hierarchy of three-site measurements

**[Read the short guide](invariants/research-guide.pdf)** · [Research index](invariants/RESEARCH.md) · [Lean proof map](invariants/lean/README.md) · [Verification](invariants/checks/README.md)

One triple in two five-point configurations changes three algebraic degrees by 1, 4 and 9. The [restriction theorem](invariants/hierarchy.pdf) explains why the whole action can miss it. A [weighted principal partition](invariants/central-level.pdf) computes the contribution of each column. With access limited to whole branches, [repeated actions](invariants/branch-filtrations.pdf) recover the Hilbert function of a reduced complex curve. [How many copies recover a curve?](invariants/repetition-bounds.pdf) studies what the reconstruction costs. These are research drafts with separate written proofs, formal results and exact examples.

## Two inverse questions about polynomial systems

**[Start with two pages](invariants/start-here.pdf)** · [Reading guide](invariants/) · [Proof and literature review](invariants/AUDIT.md) · [Lean proofs](invariants/lean/) · [Exact examples](invariants/verification.txt)

**[Can tensor rank recover the exponents?](invariants/recovering-supports.pdf)** For a generic sparse system of positive mixed volume, a family of ordinary multiplication ranks detects exactly which coefficient changes can be undone by integral rescaling. A basis of the resulting lattice recovers the marked exponent differences. In characteristic zero this follows from [Khovanskii's component theorem](https://www.mathnet.ru/eng/im8307) and the classical multiplication-rank formula. A direct proof is also formalized in Lean.

**[Evaluation tensors at three sites](invariants/three-sites.pdf)** Two covers can have the same pooled Smith orders and the same block sizes. Keeping the action on each sheet distinguishes them. Under the stated arithmetic tensor rules, one exact midpoint value at normalized scale one determines the grouped contact profiles. The note gives a small-prime counterexample at another normalization and a sufficient large-prime bound.

These are research drafts for discussion. The literature review identifies published ingredients and states the remaining question about priority. Corrections and earlier references are welcome.

## Degrees before solving

These follow-up research drafts explore how arithmetic tensor geometry relates to BKK, real roots, and critical-point counts. They include proofs and reproducible examples. No priority is claimed.

- **[Two-page overview](degrees-before-solving/first-reading.pdf)** introduces the main conclusions with two examples.
- [Degrees Before Solving](degrees-before-solving/degrees-before-solving.pdf) develops the connection between mixed volume, tensor ranks, and likelihood, distance, optimization, and polar degrees.
- [When Mixed Critical Degrees Change](degrees-before-solving/mixed-critical-degrees.pdf) follows solutions that escape to infinity as the data vary and counts the real branches.

The [reading guide and code](degrees-before-solving/) include the LaTeX sources, Python checks, and [recorded results](degrees-before-solving/verification.txt).

## One tensor, two ranks

Let $A$ be a finite-dimensional commutative real algebra with unit, such as the coordinate algebra of a zero-dimensional polynomial system. Let $M_a$ denote multiplication by $a$. The Hermite matrix is the slice at $1$ of a symmetric cubic tensor.

$$
T(a,b,c)=\operatorname{Tr}(M_{abc}), \qquad
B(a,b)=T(1,a,b).
$$

Write $R_K$ for ordinary tensor rank over $K$, the least number of terms $u(a)v(b)w(c)$ with linear forms over $K$. Complex rank is taken after extending scalars. Then

$$
\boxed{\displaystyle
\operatorname{sig} B
= 3R_{\mathbb C}(T)-2R_{\mathbb R}(T)
= \#\{\text{distinct real points}\}.}
$$

The signature is the positive index minus the negative index. For $r$ distinct real points and $s$ nonreal conjugate pairs the three quantities come from the same two integers.

| Contribution | Complex rank | Real rank | Signature |
| --- | ---: | ---: | ---: |
| One real point | 1 | 1 | 1 |
| One nonreal conjugate pair | 2 | 3 | 0 |
| Total | $r+2s$ | $r+3s$ | $r$ |

**Why does the last row hold?** Over the complex numbers, evaluation at the distinct points diagonalizes the trace tensor. Multiple roots give positive multiplicity weights. The tensor descends to the reduced algebra, and a linear section of the quotient shows that its rank is unchanged. The resulting real algebra is $\mathbb R^r\times\mathbb C^s$ with a nondegenerate weighted trace pairing.

Represent this product as $\mathbb R[t]/(q)$ with $q$ squarefree. It has degree $r+2s$ and $\tau(q)=r+s$ irreducible real factors. At order three, [Jianze Li's Proposition 3.5](https://arxiv.org/pdf/2611.13823v1#page=7) gives

$$
R_{\mathbb R}(T)=2\deg(q)-\tau(q)=2(r+2s)-(r+s)=r+3s.
$$

The [direct proof on page 2](hermite-trace-rank.pdf#page=2) explains the lower bound. Simply concatenating decompositions of the blocks would only prove an upper bound.

## The twelve-point example

Take the curve $2x^4+3y^3=5$ from [Lindberg, Nicholson, Rodriguez and Wang, Example 2.4](https://arxiv.org/pdf/2105.07449v2#page=5). Their [Example 2.17](https://arxiv.org/pdf/2105.07449v2#page=11) gives mixed volume and maximum likelihood degree 12. For the data $(8,9)$ chosen here, the likelihood equations reduce to $x^4=y^3=1$ with multiplier $1$. Set $z=xy$. Then $z^{12}=1$, $x=z^9$ and $y=z^4$.

In the power basis from $1$ to $z^{11}$ the trace tensor is particularly simple.

$$
T_{ijk} =
\begin{cases}
12 & i+j+k\equiv0\pmod{12},\\
0 & \text{otherwise}.
\end{cases}
$$

The Hermite matrix is 12 times the permutation $i\mapsto -i\bmod 12$. Two fixed indices and five swaps give seven positive and five negative eigenvalues. This independently verifies the signature $7-5=2$.

**Recovering the roots.** For each first-slot form $u$ in a shortest real decomposition with $u(1)\ne0$, test whether $\ell=u/u(1)$ satisfies $\ell(ab)=\ell(a)\ell(b)$ on basis elements. Precisely the real blocks pass. In the example this returns $(-1,1)$ and $(1,1)$. Only the second point has both coordinates positive.

**Changing fields.** The same tensor has rank 18 over the rationals. Its ranks modulo $5,7,11,13$ are $16,15,17,12$, respectively. At $11$, Frobenius acts on the twelfth roots by inversion, exactly as complex conjugation does. [Page 4](hermite-trace-rank.pdf#page=4) explains how Chebotarev gives matching primes and why no fixed finite list works for all systems.

## Reproduce the calculation

With Python 3.10 or later, run the following in this directory.

```sh
python -m pip install -r requirements.txt
python check.py
```

The script compares the two likelihood ideals using Gröbner bases. It constructs rank-one terms by interpolation on the irreducible factors, verifies all 1,728 entries per field, checks the Hermite inertia and recovers the real points. For the real and complex decompositions it uses exact subfields $\mathbb Q(\sqrt 3)$ and $\mathbb Q(\sqrt 3,i)$. It also checks a double root and a quartic with different factor degrees giving equal ranks.

The computations certify **upper bounds**. The matching lower bounds come from the proof. Computing matrix inertia is usually simpler than finding a shortest tensor decomposition. The script is specific to these examples.

The [LaTeX source](hermite-trace-rank.tex) is self-contained. With a full TeX Live installation, run `latexmk -pdf -halt-on-error hermite-trace-rank.tex`.

## Sources and discussion

- [Patil and Verma, Theorem 4.5](https://arxiv.org/pdf/1901.08364v2#page=14) give the finite-algebra form of Hermite's theorem. See also [Theorem 5.5(b)](https://arxiv.org/pdf/1901.08364v2#page=18) for weights in the reduced setting.
- [Winograd](https://research.ibm.com/publications/some-bilinear-forms-whose-multiplicative-complexity-depends-on-the-field-of-constants) relates multiplication modulo a polynomial to factorization over the ground field. [Alder and Strassen](https://doi.org/10.1016/0304-3975(81)90070-0) give the general algebra bound.
- [Bläser, Mayer and Shringi, STACS 2023, Theorem 8 and Section 5.3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol254-stacs2023/LIPIcs.STACS.2023.12/LIPIcs.STACS.2023.12.pdf#page=8) give the product-of-fields lower bound and interpolation argument.
- [Li, *Rank Additivity and Comon's Conjecture for Real Hankel Tensors*](https://arxiv.org/abs/2611.13823v1), equations (3.1)–(3.2) and Proposition 3.5, treats complete moment tensors of all orders at least three.
- [Spiizer, *Partial Homogenization and the Structure of Optimal Algebraic Algorithms*](https://arxiv.org/pdf/2611.23622v1#page=15), Theorem E.11, gives the $r+3s$ bound and describes optimal real multiplication circuits.

**Where has the Hermite signature formula itself appeared?** A reference in real algebraic geometry, tensor decomposition or algebraic complexity would be helpful. Examples where a structured decomposition helps find real critical points are also welcome. Please open an issue with a citation or a small system to try.

This exposition and its computational checks were prepared with assistance from OpenAI Codex.
