# Arithmetic tensor geometry of finite algebras

[**Paper** · 79 pages](paper.pdf)  ·  [**Application notes** · 29 pages](notes.pdf)

Which invariants of a finite algebra can we read by moving one tensor index? In arithmetic tensor geometry the positions of the indices specify how much it costs to share a label. On a tree we can calculate the largest value in two equivalent ways.

* [Theorem A](paper.pdf#page=4) minimizes matrix costs over lattices on the edges.
* [Theorem 6.9](paper.pdf#page=28) decomposes tensor powers into summands, each measured as a matrix across one cut. Varying the costs recovers every lattice minimum, and conversely. With the trivial valuation these are asymptotic weighted partition ranks for noncrossing cuts. A star gives slice rank.

The [calculation for colliding roots](notes.pdf#page=5) gives the decomposition rate of a multiplication tensor and the exact scale at which it becomes constant.

For a direct connection to nonlinear algebra, [Theorem E](paper.pdf#page=42) and [Proposition 9.4](paper.pdf#page=43) identify three equivalent data sets. They are the readings on all labelled subsets at one placement and scale, the projected minor orders and the set of coordinatewise valuations of integral functions. Over a local field these also determine the joint law of the valuations of the linear forms on a Haar-uniform input, and conversely. The [two-variable calculation](notes.pdf#page=7) illustrates the equivalence.

One can recover the lattice itself by varying a specified extra slice at a leaf. [Theorem 6.5](paper.pdf#page=23) says that the largest tree value stays fixed exactly when that slice lies in the integral span of the original slices. The theorem also measures the rate at which a small extra slice changes the value.

## Two roots, two geometries

Take $X(X-2)=0$ over the integers localized at $2$, with $v(2)=1$. The order acts on itself and on its normalization. Put the three tensor indices at pairwise distance one, either on a tripod or on a planar equilateral triangle. For each action the table gives the first loss, $\lim_{s\downarrow 0} ((3/2)\log 2-f_s)/s$.

| Action | Tripod | Plane |
| --- | ---: | ---: |
| Regular multiplication | 1/2 | 0 |
| Evaluation on the two points | 1/2 | 1/3 |

The [worked example](notes.pdf#page=4) explains all four entries. The same numbers hold for the roots $0,t$ over $\mathbb R[[t]]$ with $v(t)=1$. [Theorem 10.2](paper.pdf#page=55) gives zero planar loss for regular multiplication at **every** scale for monogenic orders with étale generic fiber.

If all the roots coincide on reduction, regular multiplication on the tripod becomes constant above a [scale threshold](notes.pdf#page=5). The threshold uses the arm lengths, the number of roots and their minimum contact order.

For evaluation on the normalization the coefficient is the mean Smith order times the exterior angle at the parameter site divided by $\pi$. This holds under the group law hypothesis of [Theorem F](paper.pdf#page=57) and for a common root contact by [Theorem 11.1](paper.pdf#page=61). In the latter case one measurement at any positive scale on a fixed noncollinear triangle determines the contact order.

The same discriminant coefficient can be read without specifying sites. [Theorem 9.5](paper.pdf#page=44) recovers it from lengths of quotients of ideal products in tensor powers. For Gorenstein orders these are lengths of $\mathrm{Tor}_1$ groups. In the [two-root example](notes.pdf#page=10) the one-copy slice cost is constant, while the tensor square already detects the collision.

The sharp second term holds in every residue characteristic. For example, let $b_N$ be the largest such length for the two roots $0,t$ over $k[[t]]$. Then

$$
\frac{b_N}{2^N}=\frac{N}{2}-\sqrt{N\log N}+o(\sqrt{N\log N}).
$$

More generally the correction coefficient is twice the distance from the evaluation lattice to the diagonal lattices divided by $\sqrt n$. [Theorem 9.6](paper.pdf#page=47) recovers the same distance from the mixed derivative. The [centered calculation](notes.pdf#page=14) explains its relation to the Jacobian.

[Theorem 9.11](paper.pdf#page=51) distinguishes the two approximations to the discriminant. For the first loss of the slice cost, the error relative to $N$ times the limiting coefficient grows as $\sqrt{N}$ for a ramified order. For the maximum ideal-product length divided by the rank of the tensor power, the error grows as $\sqrt{N\log N}$. Dividing once more by $N$ gives the same limit.

For a complete intersection, the [half-Jacobian shift](notes.pdf#page=14) computes the distance. The one-third shift in [Corollary 9.10](paper.pdf#page=50) gives the entire slice cost rate near scale zero. [Theorem 9.9](paper.pdf#page=50) explains when a shared label at the junction adds no cost to the largest functional.

## The argument

| Question | Main result |
| --- | --- |
| What do the local rules determine? | [Theorem A](paper.pdf#page=4) constructs a largest functional on each metric tree and proves uniqueness on a line. Its optimal lattices are canonical up to homothety. [Koszul flattenings](paper.pdf#page=18) recover three-site line values. |
| Can moving an index be reversed? | [Theorem B](paper.pdf#page=33) recovers the original function of an input lattice using one positive edge length. |
| What does a derivative measure? | [Theorem C](paper.pdf#page=35) gives the coefficient valuation of a determinant with matrix variables. For representations of a fixed algebra the measurements determine exactly the semisimplification. |
| What detects an extension? | [Theorem 6.3](paper.pdf#page=19) gives a decay rate at large scale. [Theorem 8.3](paper.pdf#page=37) uses a single placement and scale. Individual matrices suffice to compare the readings over all parameter and module lattices. Agreement tests integral conjugacy on every prescribed lattice. |
| What survives on a finite scheme? | [Theorem D](paper.pdf#page=40) detects the trace discriminant on three positive arms. [Theorem E](paper.pdf#page=42) identifies labelled derivatives with projected colengths. All tree functionals agree on this derivative for commutative actions. |
| How do the local measurements fit together? | [Theorem G](paper.pdf#page=74) bounds the sum over finite places by the archimedean height with an entropy correction. For multiplication on a finite étale algebra the optimized bound is exact. The [cyclic algebra example](notes.pdf#page=13) has equality even with the original basis. |
| What does one triangle determine? | For an order of functions on a finite group whose group law extends over the base, [Corollary 10.4](paper.pdf#page=60) recovers the complete Smith list of evaluation from the normalized action at all scales. |

For roots that split into equally sized classes at each height, [Theorem 11.7](paper.pdf#page=70) recovers the whole contact tree up to relabelling from one triangle over all scales. For uneven clusters [a four-root example](paper.pdf#page=72) shows that the Smith list $0,1,3,6$ can give two different readings. Their squared distances to the diagonal lattices divided by four are $5$ and $37/8$ respectively.

By [Theorem 2.4](paper.pdf#page=5) every local functional extends to any valued field extension with all original measurements preserved. This justifies passing to a splitting field. For a Gauss valuation [Corollary 2.5](paper.pdf#page=6) constructs a largest extension from coefficients of tensor powers. The inverse over all lattices uses an algebraically closed extension with real value group.

The labelled inverse requires a separate observation for each chosen subset. [Theorem 6.4](paper.pdf#page=21) proves uniqueness for several observations of the same label along separate branches. Each observation contributes a matrix formula, and one common probability distribution combines them. This includes evaluation on the normalization.

[Theorem 6.6](paper.pdf#page=25) characterizes every functional on a finite tree by its restriction to the leaves. A spectral point extends uniquely exactly when it satisfies the weighted flattening-rank bound. For a star, [Theorem 6.8](paper.pdf#page=27) reduces the question over all valued fields of a given residue characteristic to ordinary tensors in that characteristic.

[Theorem 6.11](paper.pdf#page=31) gives a converse test using subrank. For example, on a star with trivial valuation, uniqueness for all arm lengths including contractions is equivalent to the following identity for every leaf tensor $T$.

$$
\lim_{N\to\infty} \mathrm{SR}(T^{\boxtimes N})^{1/N}
=\sup_{A\ne 0} \frac{\widetilde Q(T\boxtimes A)}{\max_i \mathrm{rank}_i(A)}.
$$

Here $\mathrm{SR}$ is slice rank, $\widetilde Q$ is asymptotic subrank, and the denominator is the largest one-leg flattening rank of the auxiliary tensor. The equivalence is proved. The identity for general tensors remains open here.

## Applications

The notes cover [integral actions](notes.pdf#page=7), [normalization](notes.pdf#page=9), [curve singularities](notes.pdf#page=13) and [real critical points](notes.pdf#page=15).

In a [covariance model](notes.pdf#page=17) two positive sample paths have absolute alternating Morse counts **2 and 0**. [Regular multiplication](notes.pdf#page=19) and [evaluation on the normalization](notes.pdf#page=20) give identical scalar values on every labelled subset, for every planar placement and scale. [Corollary 11.6](paper.pdf#page=70) explains the four-point calculation. Even the sets of valuation vectors agree. A linear relation retained by the integral action distinguishes the two cases.

A [six-variance model](notes.pdf#page=21) gives a stronger limitation. The alternating count differs on two intervals of a real parameter. By [Corollary 3.4](paper.pdf#page=10), any countable adaptive sequence of scalar tests on meromorphic tensor families gives the same answers outside a countable exceptional set, for fixed local functionals on trees or in the plane. The [whole family of marked rows](notes.pdf#page=22) recovers the parameter. Direct access to the sample gives additional information.

The [centered Smith orders](notes.pdf#page=16) bound the absolute alternating count by the multiplicity of zero, with the same parity. For every $n\ge 2$ a [single model](notes.pdf#page=26) has $n^2$ real critical sheets with the same labelled colengths and realizes **every allowed count** up to $n$. The construction uses [positive interpolation](notes.pdf#page=25) with the minimum number of variances needed for arbitrary small plane jets of the given degree in fixed coordinates.

[Theorem 11.9](paper.pdf#page=73) compares both actions for a complete intersection using the initial equations. In the [same covariance family](notes.pdf#page=27), for a fixed plane functional the values on the whole fiber agree across the different counts at every triangle outside a countable exceptional set of parameters.

## Sources and reproduction

The [paper source](paper.typ) and [notes source](notes.typ) are self-contained Typst files. These are research drafts with written proofs. To reproduce the PDFs using Python 3.11, run

```sh
python -m pip install typst==0.15.2 PyMuPDF==2.3
python build.py
python build.py --check
```

The [build script](build.py) uses a fixed timestamp and bundled fonts, checks internal link destinations and verifies that the notes cite the correct theorem pages. The check compares both PDFs byte for byte. Earlier manuscripts, calculation scripts and partial formal proofs remain available in [the previous revision](https://github.com/parsifal-wang-1995/hermite-trace-rank/tree/582d5fb57f743db55da4a3f7e14b3ecb0ef0dc10).
