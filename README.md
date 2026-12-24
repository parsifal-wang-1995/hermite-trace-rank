# Arithmetic tensor geometry and nonlinear algebra

[**Paper** · 239 pages](paper.pdf) · [**Application notes** · 32 pages](notes.pdf)

The [54-page foundation edition](#sources-and-history) and the paper share the [two main statements](paper.pdf#page=1) and the [proof guide](paper.pdf#page=2). The application notes start with [two roots, 0 and 2](notes.pdf#page=4).

| Question | Foundation pages | Full paper |
| --- | ---: | --- |
| When do polynomial interpolation and charged ranks agree? | 9–13 | [Theorem 3.6](paper.pdf#page=18) |
| How do valuations enter an entanglement polytope? | 32–35 | [Theorem 6.11A](paper.pdf#page=63) |
| Why do five orders suffice for a binary tripod? | 36–39 | [Theorem 6.12](paper.pdf#page=66) |
| What information is lost in higher dimensions? | 40–41 | [Theorem 6.15](paper.pdf#page=70) |
| Can heights at ordinary vertices determine the value? | 42–43 | [Theorem 6.16B](paper.pdf#page=73) |
| Which contractions can be computed by matching local spectra? | 44–46 | [Theorem 6.17](paper.pdf#page=74) |
| How does a fixed tensor retain the correlations along a tree? | 47–50 | [Theorem 6.19](paper.pdf#page=78) |
| Can one scale recover all heights? | 51–53 | [Theorem 6.21](paper.pdf#page=82) |

## Which tensor flattenings give one value?

Each bipartition of the sites turns a tensor into a matrix. Take the matrix cost to be the rank, or the sum of $\exp(-s\alpha_j)$ over its Smith orders at a valued place. Fix a positive scale $s$ and positive weights $w$ of sum one on the cuts.

* **Polynomial interpolation** $S_w$ uses the norms of the same homogeneous form in all the matrix metrics.
* **Charged decompositions** $D_w$ split a tensor power into summands. Each summand pays one matrix cost and a charge for its cut. Take the upper exponential rate in log units, subtract the mean charge and optimize the charges.

The [main theorem](paper.pdf#page=1) says $S_w=D_w$ in all formats precisely when the cuts are **pairwise noncrossing**. Two cuts cross if all four intersections of sides are nonempty. The same criterion governs the product law for either formula, exact scaling of $S_w$ on squares, Zariski closedness of sums of determinantal cones with prescribed rank bounds, and removal of poles without increasing those bounds.

Compatible cuts form a tree. On that tree the common value is the largest local functional $\Pi$ of [arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L238) with subtree length as the width. [Theorem A](paper.pdf#page=7) minimizes a sum of matrix costs over integral representations. [Theorem 3.5](paper.pdf#page=16) interpolates the matrix metrics. [Theorem 6.2](paper.pdf#page=50) gives the rank limit and its inverse over the original field.

## Arithmetic heights on entanglement polytopes

On a star take independent generic integral changes of basis $G$ on the active legs. A highest weight polynomial $P$ of degree $N$ records its normalized shape $q$ and the least coefficient order of $P(GA)$ divided by $N$. Write $c_A(q)$ for the lower convex hull of these costs. [Theorem 6.11A](paper.pdf#page=63) proves

$$
\Pi_{w,s}(A)=\max_{q\in\Delta_A}\left(\sum_i w_i H(q_i)-s\,c_A(q)\right).
$$

Over the complex numbers the domain is the [entanglement polytope of the orbit closure](https://arxiv.org/pdf/1208.0365#page=9). Over a valued field the zero set for a primitive tensor is the polytope of its reduction. In each format one finite list of integral tests of one common degree suffices to describe the entire height function. Attainment of the entropy optimum by a single form is a separate question.

**What do the values recover?** [Corollary 6.11B](paper.pdf#page=65) gives an inverse from generic diagonal filters. Only finitely many target spectra are needed for a fixed format, with a scale limit at each target. [Proposition 6.11C](paper.pdf#page=66) computes the same heights by lower triangular changes of bases.

* On binary tripods the unmodified values at all lengths and scales already suffice. The calculation is below.
* In every format $n\times n\times n$ with $n\ge3$, [Theorem 6.15](paper.pdf#page=70) gives tensors with identical generic orbit closure, reduction and unfiltered values for every local functional. A height equals $v(z)/n$ and varies freely with the order of the parameter.
* For four binary sites [Theorem 6.16](paper.pdf#page=71) computes the full height on the crossing family placed on a star. It detects $v(\lambda-1)$. The polynomial value on the crossing pair and the tripod obtained by joining two sites detect $v(\lambda+1)$.

## Why the lower hull matters

Even the exact heights at all vertices of the ordinary polytope can miss an additional corner. [Proposition 6.16A](paper.pdf#page=72) gives a transportation formula for a tensor with a distinct passive label for every supported index tuple.

[Theorem 6.16B](paper.pdf#page=73) takes two active spaces of dimensions two and three and a passive space of dimension six. The two tensors have the same reduction, the same three Smith lists and the same heights at all six vertices. On the edge with uniform ternary spectrum, the heights are $\max(1,3x)$ and $1+x$, where $x$ is the smaller binary probability. At $x=1/3$ they differ by $1/3$. This changes the common value at every positive scale for equal arm lengths.

## How do the heights compose?

[Theorem 6.17](paper.pdf#page=74) gives a second graph criterion. Put a tensor at each vertex and pair internal legs with prescribed Smith orders $\alpha_e$. For generic pairings the output height is given by

$$
c_Y(p)=\min_{(q_e)}\left(\sum_x c_{A_x}(p_x,q_{\partial x})+\sum_e q_e\cdot\alpha_e\right)
$$

in all formats exactly when the graph is a **forest**. Each internal edge uses the same probability list at both ends. On an arbitrary graph, or for fixed special pairings, the right side is always a lower bound. On a cycle the formula can predict zero while the actual height of an invertible output matrix is $v(z)/3$.

The graph here records contractions. The noncrossing criterion in Theorem 3.6 concerns a family of flattenings. [Theorem 16.1](paper.pdf#page=202) connects the two results by placing the physical legs at the vertices of the same metric tree. Each internal spectrum then contributes its edge length times its entropy.

[Proposition 6.18](paper.pdf#page=77) gives a sufficient residue-field size for realizing the full generic height by a single choice of pairings. The example over $\mathbb Q_2$ explains why a residue extension can be necessary even for one edge. In characteristic zero [Corollary 16.2A](paper.pdf#page=204) reads each rational height as an asymptotic valuation of Schur projections.

## How do fixed pairings enter?

When the tensor is given, changing an internal basis and applying the inverse transpose at the other end keeps every physical entry fixed. [Theorem 6.19](paper.pdf#page=78) takes the supremum, over these simultaneous changes, of the sum of local heights at matching lists. This gives one intrinsic height on edge lists, computed by finitely many integral polynomials in the physical tensor. Maximizing weighted entropy less the scaled height gives exactly the common value of Theorem 3.6.

[Theorem 6.20](paper.pdf#page=80) recovers the height by inserting generic filters **after** the basis changes and taking the infimum of the resulting values. Its finite list of targets still requires a scale limit and an optimization over internal bases.

The distinction already matters on a path. Put the same matrix $\operatorname{diag}(1,t)$ at both ends and use the identity or the swap in the middle. All vertex heights agree across the examples. The actual products have Smith orders $(0,2v(t))$ and $(v(t),v(t))$ for $v(t)>0$. On trees larger than stars the domain of the fixed height can exceed the convex hull of the simultaneous cut spectra of physical orbit states. The paper gives a two-wire example.

## Is one scale enough?

[Theorem 6.21](paper.pdf#page=82) describes the exact information at a fixed positive scale. Even on the binary tripod below, all generic filters and all positive weights of sum one together determine only $\min(v(1+\lambda),\log(2)/(3s))$. Scales approaching zero are necessary for universal recovery when the tensor is unknown and these filtered values are the only observations.

[Theorem 6.22](paper.pdf#page=83) gives a stopping criterion. Given the polytope and a known discrete value group, a finite-scale reading bounds the true height in an explicit interval. Decrease the scale until a unique allowed value remains. The [example and two plots](paper.pdf#page=84) show the certification at $s=1/64$ and compare which orders survive when two sites are joined.

**Scope.** The recovery results with filters concern the largest functional. [Corollary 7.10A](paper.pdf#page=102) shows that extending the filtered inverse to every choice of local functional would settle uniqueness on stars. The unfiltered result for binary tripods below uses their special structure.

## Does the valuation survive in the common value?

**Yes, even when every flattening minor order agrees on every tensor power.** On a binary tripod, normalize a tensor by an entry of least order. Contract at each of the three sites and take the determinant on the other two. This gives [Bhargava’s three binary quadratics](https://annals.math.princeton.edu/wp-content/uploads/annals-v159-n1-p03.pdf#page=3). Their common discriminant is Cayley’s hyperdeterminant.

[Theorem 6.12](paper.pdf#page=66) gives a formula and its inverse. Five orders determine the common value for all positive weights and scales, and those values recover the five orders. They are the order removed in normalization, the three minimum coefficient orders of the quadratics, and half the order of the discriminant. These give heights to the vertices of the [classical three-qubit polytopes](https://arxiv.org/pdf/1208.0365#page=9).

[Corollary 6.13](paper.pdf#page=68) joins two sites of the crossing family below by a fixed integral map, giving
$X_\lambda=e_{000}+e_{011}+e_{101}+\lambda e_{110}+(\lambda-1)e_{111}$.
For a unit $\lambda$ the discriminant is $(\lambda+1)^2$. Each separate flattening, up to diagonal unit changes, depends only on $v(\lambda-1)$. Over $\mathbb Q_2$ with $v(2)=1$ compare the following at equal weights and $s=\log(2)/8$.

| Parameter | $v(\lambda-1)$ | $v(\lambda+1)$ | Common value in bits | Least attaining degree |
| --- | ---: | ---: | ---: | --- |
| 3 | 1 | 2 | 0.923198 | No finite degree |
| 7 | 1 | 3 | 0.918296 | 6 |

Both reductions and all one-copy charged costs agree. The values in the table are already the asymptotic rates with all charges set to zero. They differ even though every labelled minor of each separate flattening has the same order on every tensor power.

After a change of integral bases this is multiplication in the quadratic order with equation $u(u-(1+\lambda))=0$. The order $v(1+\lambda)$ measures how closely the roots agree. At $\lambda=1$ the tensor records addition modulo two. [Yan and Gan, Section 6.3](https://arxiv.org/pdf/2612.27001#page=29) already compute the precision curve for that case. The cube formula and its inverse give the dependence on all five orders for an arbitrary binary cube.

**How much depends on choosing the largest functional?** [Theorem 6.14](paper.pdf#page=70) recovers all five orders even if an arbitrary local functional is chosen separately at each length and scale. At $s=\log(2)/18$ every such reading in bits on $X_3$ is at least $17/18$, while every reading on $X_7$ is strictly less. Uniqueness on branching trees remains open.

## What fails on four sites?

[Theorem 3.7](paper.pdf#page=19) proves that for **any two cuts** the polynomial value per copy converges to $D_w$. For the crossing pair $12\mid34$ and $13\mid24$, put a binary identity matrix on $14$ and another on $23$. Write $W$ for their product.

In the wire bases, every flattening minor of every power of $W$ is zero or a signed unit. All the charged growth rates are independent of the valuation. [Theorem 3.8A](paper.pdf#page=23) nevertheless recovers $\min\{s\,v(2),\log 3\}$ from polynomial interpolation on one copy. Here are the values in bits for equal weights and $s=1$.

| Valuation | Polynomial value on one copy | Value per copy in the limit | Sum of the wire values |
| --- | ---: | ---: | ---: |
| Trivial on $\mathbb Q$, or any odd prime | 1.726029 | $\sqrt{2}$ | 2 |
| $2$-adic with $\lvert2\rvert=1/2$ | 1.635717 | $\sqrt{2}$ | 2 |
| $2$-adic with $v(2)=1$ | 1.623289 | $\sqrt{2}$ | 2 |
| Characteristic two | 1.622556 | $\sqrt{2}$ | 2 |

The formula depends on the product $\rho=s\,v(2)$. The two dyadic rows illustrate different normalizations. The function of $\rho$ is affine up to $0.2122711552\ldots$, strictly convex until $\log 3$, and constant thereafter. Its slope is minus the optimal exponent of the [Luque–Thibon sextic](https://arxiv.org/pdf/quant-ph/0212069#page=2) divided by the total degree, in natural log units.

**A single polynomial attains the supremum exactly when $s\,v(2)\geq\log 3$.** The possible degrees are then precisely the multiples of $16$. Requiring invariance under all four local $\mathrm{SL}_2$ actions restricts them to multiples of $32$. Thus even knowing only whether a finite certificate exists at each scale recovers $v(2)$. At the dyadic place with $\lvert 2\rvert=1/2$, the first such scale is $\log_2 3$. All odd places have the same answer at every scale.

[Proposition 3.8](paper.pdf#page=20) proves strict separation even with extra cuts and unequal positive weights. [Proposition 12.1A](paper.pdf#page=168) computes the charged rate. The other endpoint of the same family gives a three-term tensor outside the sum for two prescribed rank-one cuts.

**Why the threshold?** [Theorem 6.11](paper.pdf#page=60) uses probability lists to bound every homogeneous polynomial at once. A tree uses one list per cut. The equal-weight crossing pair needs a unique mixture of two distinct lists before the threshold. They merge at the threshold, even though the rank limit remains strictly smaller.

**When does the value agree with reduction modulo two?** [Theorem 3.8C](paper.pdf#page=33) gives the exact threshold for arbitrary positive weights. With relative weights $1:2$ the value agrees with the residue value once $\rho$ reaches about $1.008410$, yet no finite degree attains it in that range. Agreement for every choice of weights starts at $\log 3$.

## Which arithmetic data disappear in the matrices?

In the two-wire product replace its last nonzero entry by a unit $\lambda$. [Theorem 3.8D](paper.pdf#page=35) computes two measurements on this family at equal weights. The entire one-copy charged cost, as the prices vary, depends on $v(\lambda-1)$. The polynomial value follows the same curve as above with argument $s\,v(\lambda+1)$.

Over $\mathbb Q_2$ with $v(2)=1$, take $\lambda=3,7$. These two arrays reduce to the same tensor. Every minor of every flattening has the same order, and the one-copy charged costs agree at all prices and scales. At scale $1/2$ only the second array has a polynomial attaining the supremum. Conversely $\lambda=5,9$ give the same polynomial value at every scale and different one-copy charged costs. This comparison concerns decompositions before passage to powers. The Smith lists agree on every power for $3$ and $7$, but individual minors can differ on the square. The classical quadratic invariant already evaluates to $1+\lambda$. The new issue is how that valuation governs the supremum over all degrees.

These examples persist on open sets. [Theorem 6.8](paper.pdf#page=58) gives an explicit neighborhood preserving the value and all attaining forms for any family of cuts at full matrix rank. [Corollary 6.9](paper.pdf#page=59) proves a strict decrease under tensor powers on a whole ball. In [Proposition 6.10](paper.pdf#page=59) every flattening minor is nonzero.

**Allowing the two summands to change cuts separates closedness from integral lifting.** [Theorem 3.8B](paper.pdf#page=31) treats any list of allowed pairs of cuts. For a crossing pair, call the four intersections of sides its cells. The union is closed in all formats exactly when each crossing pair on the list has an allowed pair isolating two diagonally opposite cells. Integral lifting in all formats requires that every allowed pair be noncrossing. Taking all pairs recovers [closedness for partition rank at most two](https://arxiv.org/abs/2610.28792).

## Relation to prior work

The [highest weight semigroup](https://arxiv.org/pdf/1001.4830#page=10) and [concave transforms of filtrations](https://arxiv.org/pdf/0911.2923#page=9) give related convex constructions. Our heights record the least coefficient order at each mean shape. The [transfer principle and power reductivity of Franjou and van der Kallen](https://arxiv.org/pdf/0806.0787#page=13) allow the proofs to work in arbitrary characteristic. For earlier separations of moment polytopes for cycle networks see [van den Berg and collaborators](https://arxiv.org/pdf/2503.22633#page=6).

The [upper quantum functional of Vrana and Zuiddam](https://arxiv.org/pdf/2611.34664#page=12) already gives the largest spectral point under the weighted rank bound for noncrossing cuts over trivially valued $\mathbb C$. Their [Corollary 6.12](https://arxiv.org/pdf/2611.34664#page=52) uses a geometric mean of ranks on each summand. The comparison with separate charges in Theorem 3.7 uses [real interpolation](https://doi.org/10.1007/BF02417949). The rank input for the crossing example comes from [integral shifted crossing](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex#L21-L39). [Zhu, Ren and Liu](https://arxiv.org/pdf/2612.31998#page=6) give the sharp ordinary two-cut trade-off.

On a trivially valued star the rank formula recovers [weighted slice rank asymptotics](https://hexagonmath.org/pdf/2612.01299v1).

At a finite place, the star formula equals the [support function of Yan and Gan](https://arxiv.org/pdf/2612.27001#page=19) after rescaling. [Proposition 5.5](paper.pdf#page=47) shows why this case matters on larger trees. Their product theorem on stars over $\mathbb Q_\ell$ implies the product rule on every valued tree of residue characteristic $\ell$.

## Reading further

**Which proofs are needed?** [Proposition 6.7](paper.pdf#page=57) recovers the polynomial formula from the rank limit and gives a second derivation of the tree formulas. [Proposition 6.6](paper.pdf#page=56) gives a proof using simultaneous rank bounds. The invariant proof supplies one finite set of integer polynomials for the whole format. [Lemma 6.3](paper.pdf#page=50) controls each decomposition before taking a limit.

**When can one polynomial attain the tree formula?** On a tree this happens exactly when the optimizing probabilities on every edge are rational. [Proposition 3.9](paper.pdf#page=38) bounds the loss in each degree. For the unit binary diagonal on a tripod, degree four always works. Degree two works precisely when $s v(2) \ge 2\log 2$. [Theorem 3.10](paper.pdf#page=39) gives the formula for every degree on any tree.

**Why measure cuts together?** Two tensors have Smith orders $0,1$ on each cut of a path. At error order greater than $N/2$ on $N$ copies, the minimum sums of cut ranks have different log rates, $\log 2$ and $H(3/4,1/4)$. [Theorem 6.4](paper.pdf#page=53) and [Theorem 6.5](paper.pdf#page=54) give the precision curve and this calculation.

**Computing the line profile.** For three sites on a line, $O(m)$ generic slice matrices at power $m$ recover the value as the middle site moves, with uniform error $O(\log(m+1)/m)$. The matrices have at most singly exponential dimensions. [Theorem 8.11](paper.pdf#page=124)

**Stable rank.** A choice of bases turns the decomposition problem at fixed precision into a cover of index tuples. Its fractional relaxation recovers [Derksen’s weighted $G$-stable rank](https://arxiv.org/abs/2002.08435) on ordinary stars over perfect fields. On powers, simultaneous min-entropy bounds recover the full entropy region on every tree. [Theorem 8.9](paper.pdf#page=121) · [Corollary 8.10](paper.pdf#page=123)

**Uniqueness is open on branching trees.** [Theorem 7.10](paper.pdf#page=99) reduces the question to contractions with equal edge dimensions and semistable vertex reductions. [Corollary 7.11](paper.pdf#page=103) restricts the tests to invariant spaces of polynomial dimension. [Theorem 8.2](paper.pdf#page=111) connects each functional continuously to $\Pi$.

## From a tensor to a finite algebra

[Theorem E](paper.pdf#page=135) recovers the orders of projected minors from labelled evaluations. Over a nontrivially valued field, the actions of split orders on their ideals determine every tripod value. Regular multiplication alone tests equality with $\Pi$. [Theorem 7.15](paper.pdf#page=108)

For the roots $0,2$ normalize $v(2)=1$ and put the indices at pairwise distance one. Compare the first loss $\lim_{s\downarrow0}((3/2)\log 2-f_s)/s$.

| Action | Tripod | Equilateral triangle in the plane |
| --- | ---: | ---: |
| Multiplication on the order | 1/2 | 0 |
| Evaluation on the normalization | 1/2 | 1/3 |

[Theorem D](paper.pdf#page=133) explains the tripod column through the trace discriminant. In the plane, see [Theorem 12.2](paper.pdf#page=169) for multiplication and [Theorem 13.8](paper.pdf#page=186) for the exterior angle.

* **Reconstruction.** [One copy](notes.pdf#page=31) can miss an unbounded difference in multiplication values. [Theorem 11.14](paper.pdf#page=149) recovers the largest regular value at all scales from one finite power. [Theorem 11.16](paper.pdf#page=152) treats arbitrary labelled configurations.
* **Definability.** Over an algebraically closed valued extension, each first-order question about a labelled split order reduces to comparisons of projected determinant orders on a single finite power. Over a real closed valued extension one adds sign tests. One extra label extends the test to full integral lattices. [Theorem 11.20](paper.pdf#page=164) · [Corollary 11.21](paper.pdf#page=165)
* **Recovery over $\mathbb Q_p$.** With $n\ge3$ labels and $p^H\mathbb Z_p^n\subseteq B$, the least tensor exponent for uniform recovery grows as $\Theta_{p,n}(\log(H+2))$. At that scale adaptivity reduces the number of projections from exponential to polynomial in $H$. [Theorem 11.22](paper.pdf#page=166) · [Corollary 11.23](paper.pdf#page=167)
* **Real statistics.** In [one covariance model](notes.pdf#page=21), two positive sample paths have absolute alternating Morse counts **2 and 0**. Unsigned valuation vectors agree on [every power](notes.pdf#page=32). One sign test separates the paths. Finite powers decide rational semialgebraic tests on the residue flag. [Theorem 11.17](paper.pdf#page=158) · [Corollary 11.18](paper.pdf#page=161)
* **Model construction.** For fixed $k$, matching all small profile jets of degree $d$ in fixed coordinates requires $\Theta_k(d^k)$ diagonal variances. [The construction](notes.pdf#page=23) uses classical moment methods. For $k=2$ the [exact minimum](notes.pdf#page=27) is $\binom{d+2}{2}$.
* **Related results.** [Theorem C](paper.pdf#page=128) recovers semisimplification through matrix semi-invariants. [Theorem 11.6](paper.pdf#page=140) relates Tor lengths to the discriminant. [Theorem I](paper.pdf#page=199) identifies feasible joint marginal spectra with the support of a Monge–Ampère measure.

## Which tree?

| Question | Result |
| --- | --- |
| Can crossing cuts improve asymptotic partition rank? | In characteristic zero one tree attains the unrestricted exact and border rates. [Theorem J](paper.pdf#page=208) · [Theorem K](paper.pdf#page=217) |
| What if every term must separate two fixed sites? | In every characteristic a generic contraction to those sites determines the exact, border and precision rates. [Theorem 17.5](paper.pdf#page=216) |
| What changes with precision? | One tree still suffices for valuation error in residue characteristic zero and for Frobenius error over $\mathbb C$. The best split can change over $\mathbb Q_p$. [Theorem 17.3](paper.pdf#page=213) · [Theorem 17.4](paper.pdf#page=214) · [Theorem 19.2](paper.pdf#page=225) |
| Which comparisons hold for every tensor? | With scales adding up, test six wires and one diagonal on four sites. A common cyclic order on the right reduces the test to distances. For compatible refinements in residue characteristic zero, shared labels suffice at degrees up to five. [Theorem L](paper.pdf#page=228) · [Theorem M](paper.pdf#page=229) · [Corollary 19.8](paper.pdf#page=234) |
| What do separate matrix rates satisfy? | On five sites [Cohen’s Schmidt-rank cone](https://arxiv.org/abs/2612.33726) persists over any valued field at fixed precision. [Theorem 19.6](paper.pdf#page=232) |

## Sources and history

The [paper](paper.typ) and [notes](notes.typ) are self-contained Typst sources. To rebuild and check both PDFs with Python 3.11, run

~~~sh
python -m pip install typst==0.15.2 PyMuPDF==2.3
python build.py
python build.py --check
~~~

The foundation contains the proofs of the noncrossing criterion and the arithmetic height results. It gives statements and proof summaries for the longer crossing calculations in Theorems 3.8A, 3.8C, 3.8D and 6.11. The full paper supplies those proofs, the path uniqueness theorem, precision curves, the sharp plane bound and the applications. The two editions keep the same result numbers. Export the short edition with

~~~sh
python build.py --foundation ../foundation.pdf
~~~

These are research drafts with written proofs. The [build script](build.py) verifies links, theorem pages and byte-for-byte reproduction. Earlier drafts, calculations and partial formal proofs remain in the [pre-consolidation revision](https://github.com/parsifal-wang-1995/hermite-trace-rank/tree/582d5fb57f743db55da4a3f7e14b3ecb0ef0dc10).
