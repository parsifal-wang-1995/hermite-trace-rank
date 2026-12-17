# Degrees before solving

**Start with [the two-page overview](first-reading.pdf).** A graph can record different ways of asking for critical points of the same variety. Its multidegrees count how many points meet general conditions in the data spaces. A real count also needs the actual input, the open set and the signs.

This directory is a research draft. The earlier expository note on [Hermite signatures and exact tensor rank](https://github.com/parsifal-wang-1995/hermite-trace-rank) is a separate publication.

## Reading paths

| Question | Where to look |
| --- | --- |
| Why does BKK come from an alternating sum of ranks? | [Guide, pp. 3–5](degrees-before-solving.pdf#page=3) |
| What can a particular prime detect? | [Guide, pp. 6–7](degrees-before-solving.pdf#page=6) |
| Can a finite test certify every real root, including its orthant? | [Guide, pp. 8–10](degrees-before-solving.pdf#page=8) |
| How do ML, distance, optimization and the different polar degrees fit together? | [Guide, pp. 11–14](degrees-before-solving.pdf#page=11) |
| Why do three sites produce an entropy integral over a Newton polytope? | [Guide, pp. 15–17](degrees-before-solving.pdf#page=15) |
| How can the mixed count change while the individual degrees stay fixed? | [Research note, pp. 1–6](mixed-critical-degrees.pdf) |
| At what rates do the missing solutions escape? Which ones are real? | [Research note, pp. 7–9](mixed-critical-degrees.pdf#page=7) |
| What happens at a finite parameter, or modulo 29? | [Research note, pp. 10–14](mixed-critical-degrees.pdf#page=10) |
| What changes when the rates tie? | [Research note, pp. 15–17](mixed-critical-degrees.pdf#page=15) |
| Is there one operator for both mixed degrees and a real lower bound? | [Research note, pp. 18–19](mixed-critical-degrees.pdf#page=18) |

## The result to investigate

Consider two maps with one component per variable. The first uses $x_i^{a_i}/(1+h x_i^{a_i})$. The second uses a univariate polynomial of degree $c_i$ in each $x_i$. Take $m$ general hyperplanes in the first target and $n-m$ in the second. Form the integral diagonal operator $K_m$ on the codimension-$m$ classes of $(\mathbb P^1)^n$ with entries

$$
d_I=\prod_{i\in I}a_i\prod_{j\notin I}c_j,\qquad |I|=m.
$$

In this family the generic mixed degree is the trace of $K_m$ for $h\ne0$, and its spectral radius at $h=0$. These numbers are the two endpoint values of the same placed tensor. For distinct ratios $c_i/a_i$, each nonmaximizing subset gives a separate group of escaping solutions. Every odd-sized group contributes exactly one real branch. Even groups require sign tests. Equal ratios require the grouped calculation.

On the surface $(x,y,1-x^2,1-y^3)$, the likelihood and distance degrees are 6 and 15. For $m=1$, the entries are 10 and 9. The transition from 19 to 10 loses nine complex branches, including one real branch. For the fixed real equations on page 10, the split into ten bounded and nine escaping solutions is certified throughout $0<|h|\le 10^{-4}$. The hypotheses on the family and the data matter.

The classical inputs are identified in the notes. The results concerning the chosen family and the finite tests are presented with proofs and computational checks. No claim of priority or peer review is made.

## Exact checks

Use Python 3.10 or later and SymPy 1.14.0. From this directory run

```sh
python -m pip install -r requirements.txt
python check_examples.py
python check_more.py
```

[Full recorded checks](verification.txt) · [Additional consistency checks](additional-checks.txt)

- [check_examples.py](check_examples.py) verifies the degree tables, all 128 sign choices in the coupled example and the small and large eliminants. The `--quick` option skips the interval proof and the largest eliminants. The final convergence table is numerical.
- [real_cells.py](real_cells.py) tests fixed rational Laurent systems. The return value `None` means the exact total has not been certified. Use `lower_counts()` for the guaranteed simple roots. The code enumerates tuples of pairs and is intended for small supports.
- [degree_tensors.py](degree_tensors.py) builds monomial and boundary matrices for intervals and polygons. The local routine computes Smith orders modulo a given prime power. An order equal to the precision means “at least this large.”
- [escape.py](escape.py) computes the degree table for all $m$ without listing subsets. It also lists branch groups, tests signs when the ratios are distinct, and performs the two- and three-variable eliminations. It checks the two-dimensional parameter interval by exact coefficient inequalities.
- [check_more.py](check_more.py) compares finite tests with Sturm counts, independent mixed-volume computations and Smith normal forms using reproducible small inputs.

For example, the first result below lists the trace, spectral radius and rank modulo two at $m=1$. The second counts real and positive torus solutions.

```python
from fractions import Fraction
from escape import degree_profile
from real_cells import certify

assert degree_profile([2, 3], [3, 5])[1] == (19, 10, 1)
d = Fraction(1, 16)
test = certify([
    {(2, 0): 1, (0, 0): -1, (0, 1): d},
    {(0, 3): 1, (0, 1): -1, (0, 0): d, (1, 0): d**2},
])
assert test.counts() == (6, 2)
assert test.mean_variance() == (2, 6)
```

To rebuild all PDFs with a full TeX Live installation, run

```sh
latexmk -pdf -halt-on-error degrees-before-solving.tex mixed-critical-degrees.tex first-reading.tex
```

The supplied LaTeX sources use [notes-style.tex](notes-style.tex). The primary starting points are [Lindberg, Nicholson, Rodriguez and Wang](https://arxiv.org/abs/2105.07449) and OpenAI’s [December 11](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) and [December 14](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf) preprints. The two notes were prepared with assistance from OpenAI Codex.
