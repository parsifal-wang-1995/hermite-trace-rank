# Arithmetic tensor geometry of finite algebras

[**Paper** · 44 pages](paper.pdf)  ·  [**Application notes** · 22 pages](notes.pdf)

Which invariants of a finite algebra can we read by moving one tensor index? We start with the local rules of arithmetic tensor geometry. On a line they force a unique value, computed by optimizing over lattices. This connects changes of position to matrix semi-invariants, representations and finite schemes. In the plane a class of evaluation tensors can be reconstructed by integrating measurements on lines.

## Two roots, two geometries

Take $X(X-2)=0$ over the integers localized at $2$, with $v(2)=1$. The order acts on itself and on its normalization. Put the three tensor indices at pairwise distance one, either on a tripod or on a planar equilateral triangle. For each action the table gives the first loss, $\lim_{s\downarrow 0} ((3/2)\log 2-f_s)/s$.

| Action | Tripod | Plane |
| --- | ---: | ---: |
| Regular multiplication | 1/2 | 0 |
| Evaluation on the two points | 1/2 | 1/3 |

The [worked example](notes.pdf#page=4) explains all four entries. For regular multiplication in the plane the loss vanishes at **every** scale. [Theorem 10.2](paper.pdf#page=29) proves the same phenomenon for every monogenic order with étale generic fiber, including collisions over $\mathbb R[[t]]$. For evaluation on the normalization the coefficient is the mean Smith order times the exterior angle at the parameter site divided by $\pi$. This holds under the group law hypothesis of [Theorem F](paper.pdf#page=32). [Theorem 11.1](paper.pdf#page=36) gives the same first-order formula for monogenic orders with equal root contacts, and an exact formula at every scale for split pairs of points, including real ones.

## The argument

| Question | Main result |
| --- | --- |
| What do the local rules determine? | [Theorem A](paper.pdf#page=4) constructs a largest functional on each metric tree and proves uniqueness on a line. Its optimal lattices are canonical up to homothety. [Koszul flattenings](paper.pdf#page=15) recover three-site line values. |
| Can moving an index be reversed? | [Theorem B](paper.pdf#page=18) recovers the original function of an input lattice using one positive edge length. |
| What does a derivative measure? | [Theorem C](paper.pdf#page=20) gives the coefficient valuation of a determinant with matrix variables. For representations of a fixed algebra the measurements determine exactly the semisimplification. |
| What detects an extension? | [Theorem 6.3](paper.pdf#page=16) gives a decay rate at large scale. [Theorem 8.3](paper.pdf#page=22) combines two positions on one line and varies module lattices to recover integral conjugacy on a prescribed lattice. |
| What survives on a finite scheme? | [Theorem D](paper.pdf#page=25) detects the trace discriminant on three positive arms. [Theorem E](paper.pdf#page=27) identifies labelled derivatives with projected colengths. |
| What does one triangle determine? | For an order of functions on a finite group whose group law extends over the base, [Corollary 10.4](paper.pdf#page=35) recovers the complete Smith list of evaluation from the normalized action at all scales. |

The inverse over all lattices uses an algebraically closed extension with real value group. The labelled inverse requires a separate observation for each chosen subset. Uniqueness on branching trees remains open here.

## Applications

The notes cover [integral actions](notes.pdf#page=5), [normalization](notes.pdf#page=7), [curve singularities](notes.pdf#page=11) and [real critical points](notes.pdf#page=13). The [covariance model](notes.pdf#page=15) shows a limit of the scalar data. Two positive sample paths give equal line readings on every labelled subset, yet their absolute alternating Morse counts are 2 and 0. [Regular multiplication in the plane](notes.pdf#page=17) also agrees on every subset.

## Sources and reproduction

The [paper source](paper.typ) and [notes source](notes.typ) are self-contained Typst files. These are research drafts with written proofs. To reproduce the PDFs using Python 3.11, run

```sh
python -m pip install typst==0.15.2 PyMuPDF==2.3
python build.py
python build.py --check
```

The [build script](build.py) uses a fixed timestamp and bundled fonts, checks internal link destinations and verifies that the notes cite the correct theorem pages. The check compares both PDFs byte for byte. Earlier manuscripts, calculation scripts and partial formal proofs remain available in [the previous revision](https://github.com/parsifal-wang-1995/hermite-trace-rank/tree/582d5fb57f743db55da4a3f7e14b3ecb0ef0dc10).
