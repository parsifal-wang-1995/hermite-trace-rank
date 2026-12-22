#set document(title: "Arithmetic tensor geometry on a line", keywords: ("arithmetic tensor geometry", "finite algebras", "Smith normal form"))
#let ink = rgb("#162e43")
#let teal = rgb("#00665f")
#let warm = rgb("#924523")
#set page(paper: "a4", margin: (x: 22mm, top: 23mm, bottom: 22mm),
 header: [#text(size: 9pt, fill: teal)[ARITHMETIC TENSOR GEOMETRY   /   NONLINEAR ALGEBRA #h(1fr) RESEARCH DRAFT]],
 footer: context [#line(length: 100%, stroke: 0.5pt + rgb("#c7d9d6"))
 #text(size: 9pt)[Arithmetic tensor geometry on a line #h(1fr) #link(<contents>)[Contents]  ·  22 December 2026    /    #counter(page).display()]])
#set text(font: "Libertinus Serif", size: 11.8pt, fill: ink)
#set par(leading: 0.61em, justify: true)
#show heading: set text(fill: teal, size: 14pt)
#show heading.where(level: 1): set text(size: 22pt, fill: ink)
#show link: set text(fill: teal)
#let band(body) = block(width: 100%, fill: rgb("#eaf5f2"), inset: 10pt, radius: 3pt, body)
#let tag(body) = text(size: 10pt, weight: "bold", fill: warm, body)
#tag[FOUNDATIONS   /   01]
= Arithmetic tensor geometry on a line <contents>
#text(size: 15.5pt, fill: teal)[Canonical lattices and finite algebras]
#v(6pt)
What do the local rules of arithmetic tensor geometry force? On a line there is exactly one value for every tensor. Its definition uses restrictions and direct sums. Its computation uses a sequence of ordinary matrices. The optimization selects canonical lattices in the spaces of partial contractions.

#band[*The connection to nonlinear algebra.* Let an order $B$ act by multiplication between lattices $A$ and $C$. Place the three indices at $0,a,1$. The intermediate lattice is a fractional ideal and the log value is
$ Pi(A times B arrow.r C)=min_(J:B J subset.eq J) (L_a (A,J)+L_(1-a) (J,C)). $
The interval costs use the relative Smith orders. Allow real lattice shifts. With the same lattice at both ends, the value detects stability and measures two distances to the stable locus.]

For a finite system of equations the normalization of its solution algebra supplies the acting order. When the generic fiber splits, the idempotents make the ideal diagonal. This explains the independent column prices and the recovery of projected colengths.

== Reading the argument
#table(columns:(14%,86%),stroke:none,inset:5pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [#link(<axioms>)[2]], [The local rules, their origin and the matrix value.],
 [#link(<principal>)[3]], [The main theorem in intrinsic coordinates.],
 [#link(<position>)[4]], [Relation to existing theory and the limits of the claims.],
 [#link(<first-pair>)[5]], [One finite algebra, from the equation to a distance.],
 [#link(<three-sites>)[6]], [An elementary proof on three sites over arbitrary fields.],
 [#link(<line-theorem>)[22]], [The line theorem, its chain of contractions and rigidity.],
 [#link(<canonical>)[46]], [Canonical lattices, first variations and equality at the cuts.],
 [#link(<ideal-theorem>)[56]], [Stable ideals, affine Springer fibers and metric projection.],
 [#link(<norm-criterion>)[66]], [Ideal norms, normalization and the first reversal.],
 [#link(<polynomial-data>)[81]], [Determine all readings from finitely many polynomial valuations.],
 [#link(<pencil>)[93]], [See the missing quadratic invariant and a sharp degree obstruction.],
 [#link(<action>)[97]], [Evaluation actions and the inverse from projections.],
 [#link(<routes>)[451]], [A two-page index to the theory and applications.])

#text(size:10.8pt)[For the central argument read through *A finite family of polynomial measurements*. The subsequent chapters develop the consequences for finite fibers. The companion paper treats real critical points of likelihoods.]
#pagebreak()
#set heading(offset: 1)
// A nonbreaking space keeps references to the companion outside this rule.
// The title page has one level-two entry. Each subsequent page has one too.
#show regex("[Pp]ages? [0-9]+(–[0-9]+)?"): it => context {
 let n = int(it.text.split(" ").last().split("–").first())
 let dest = query(heading.where(level: 2)).at(n - 1).location()
 link(dest, it)
}
#show heading.where(level: 2): set text(size: 22pt, fill: ink)
#show heading.where(level: 3): set text(size: 14pt, fill: teal)
#let part(title, running) = {
 show heading.where(level: 1): it => tag(running)
 heading(level: 1, title)
}


#part[Introduction   /   From tensor rules to lattice geometry][LOCAL RULES   /   02]
= What is measured? <axioms>
Fix a field $K$ with a real additive nonarchimedean valuation $v$, possibly trivial. Use $v(0)=+infinity$, $O={c:v(c)>=0}$ and scale $s>0$. A placed tensor is a finite array with each index assigned to a point on the real line. Group indices at the same point in the product basis. One-dimensional factors may be inserted or omitted. For a polynomial system the field may be the fraction field of a disk, with $v$ recording orders of vanishing during a collision.

== Three rules from arithmetic tensor geometry
A log functional $Pi$ has a finite real value on nonzero tensors and is $-infinity$ on zero.
+ *Product.* Tensor products add values, with the sites retained. On scalars $Pi(c)=-s v(c)$.
+ *Restriction.* An integral linear map on the grouped space at one site cannot increase the value. Invertible integral changes with integral inverse preserve it.
+ *Direct sum.* Choose any nonempty finite set of points containing the occupied sites. Insert trivial factors where needed. Take disjoint coordinate blocks at every chosen point. If the span is $w>0$, then $exp(Pi/w)$ adds over the summands. On one site use the maximum of the log values.

These are the local rules of #link("https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L171")[*Simultaneous adelic comparison and arithmetic tensor geometry*, Definitions 1.1–1.2], restricted to a line. The width of a finite subset here is the distance between its extreme sites. The choice of summation set matters because it specifies where a summand label is present.

== The matrix case is forced
Smith reduction works over the valuation ring by using an entry of least valuation as pivot. A nonzero matrix between two sites at distance $w$ becomes a disjoint sum of scalars with finite orders $alpha_j$. Thus
#band[$ L_w (M)=w log sum_j exp(-s alpha_j/w). $]
An identity matrix of size $m$, called a wire, costs $w log m$. At one site integral equivalence to an entry of least valuation determines the value. The problem begins when two or more intervals share a site.

#pagebreak()
#tag[MAIN THEOREM   /   03]
= One object at each successive cut <principal>
Place a nonzero tensor $T$ at $x_0<dots<x_r$ with $r>=1$. Let $w_i=x_i-x_(i-1)$. Cut between consecutive sites. Contract all indices to the left of cut $i$ against arbitrary covectors. The results span a space $V_i$ of arrays on the right, of dimension equal to the flattening rank. There is a family of maps from $V_i$ to $V_(i+1)$, given by contracting the next physical index against each coordinate covector. Denote them by $M_i (j)$.

Work after a valued field extension allowing every real order and an optimal factorization. Page 29 constructs one. A lattice is the span of a vector space basis over the valuation ring. Write $L_w (P,Q)$ for the matrix value on page 2 of the identity written from a lattice basis of $P$ to one of $Q$.

#band[*Line theorem in lattice form.* There exists exactly one functional with the rules on page 2. It is invariant under valued scalar extension and
$ Pi(T)=min sum_(i=1)^r L_(w_i) (P_i,Q_i). $
At cut $i$ the two variables are lattices in $V_i$. Fix $P_1$ to be the image of the integral covectors on the first site, and $Q_r$ to be the intersection with the coordinate lattice of the last site. The constraints are
$ M_i (j)Q_i subset.eq P_(i+1) quad "for all" i<r " and all " j. $
The solution is unique up to scaling the two lattices at each interior site by a common scalar. In fact $P_(i+1)=sum_j M_i (j)Q_i$.]

== Why the optimization is intrinsic
Every trial constructs the tensor from matrices by integral maps. The converse is harder. Attach auxiliary matrices, contract the interior sites, and subtract their costs. Over tensor powers this recovers the minimum per copy with a logarithmic loss before division. The proof is on pages 22–40. The uniqueness of the minimizing lattices is a separate convexity argument on pages 46–51.

For multiplication by a unital order the family of maps includes the identity and is closed under products after taking its integral span. The two lattices at this site must agree. This is the ideal theorem on page 56.

#pagebreak()
#tag[RELATION TO EXISTING WORK   /   04]
= What comes from classical theory? <position>
The matrix calculation is ordinary Smith reduction. The proof for three sites identifies the scalar with a minimum over endpoint bases and potentials. With trivial valuation its exponential at unit width is Strassen’s upper support functional with weights $(a,0,1-a)$. For the trivial valuation on three sites the edge case and its rigidity over arbitrary fields are due to #link("https://arxiv.org/pdf/2604.01386#page=9")[Alman, Li and Pratt, Theorems 1.5–1.6]. Over $CC$, #link("https://arxiv.org/abs/2601.21553v2")[Sakabe, Doğan and Walter] identify upper support and quantum functionals for singleton weights.

== The spectral comparison
For a line with several cuts and trivial valuation, the natural upper bound is a weighted geometric mean of flattening ranks. #link("https://arxiv.org/pdf/2611.34664#page=12")[Vrana and Zuiddam] give the largest complex spectral point under such a bound for a noncrossing family of cuts. For successive cuts we prove that just one spectral point satisfies it. In fact a minimum total cost on adjacent binary wires determines every tensor value once the individual wire costs are fixed. Pages 43–45 give the precise comparison.

The line proof includes arbitrary characteristic and valuation costs. Its external algebraic input is the full rank criterion for matrix spaces recalled on page 32. For the three-site case the elementary argument on pages 6–18 avoids this input. No extension theorem for a simultaneous functional on the plane or for adelic comparisons is asserted.

== The geometric comparison
For multiplication the stable lattice condition is classical. For a monogenic order over a Laurent series field it is the lattice condition for an affine Springer fiber. The minimization also allows real orders. When the two end lattices coincide, its small-scale quadratic term and its large-scale slope measure different distances to stability. Pages 60–65 give the formulas. Pages 81–92 prove that a finite list of integer polynomials controls all collinear values in a fixed format, using power reductivity.

For a split evaluation action the entire labelled scalar table has a classical description by projected colengths. It can be computed from determinantal ideals. Stronger access to the action is a separate question. The comparisons in the later chapters specify which observations are allowed on each side.

#band[*Proof status.* This is a research draft. The weighted Hall product theorem, diagonal projection inequality and composition of the path estimates have Lean proofs with their scope specified in #raw("foundation/lean/README.md"). The full line theorem and the ideal theorem are written proofs. No priority claim is intended.]

#pagebreak()
#tag[ONE CALCULATION   /   05]
= From two roots to a distance <first-pair>
Over $O=CC[[t]]$ take the equation $X(X-t^m)=0$, $m>=1$. Evaluation at zero and $t^m$ identifies its order with
$ A=O(1,1)+O(0,t^m) subset N=O^2. $
For every $m$ the special algebra is the dual numbers and the generic algebra is a product of two fields. The inclusion of the integral model into its normalization has Smith orders $0,m$. This is where the rate of collision enters.

== The action on the normalization
Put $A$ at zero, $N$ at $a$ and the output $N$ at one. Write $b=1-a$. On the middle leg multiplication by the two coordinate idempotents forces any stable lattice $J$ to be diagonal. The symmetry interchanging the roots preserves $A$ and $N$. By uniqueness up to scaling it preserves the optimal class. Hence $J$ is homothetic to $N$. The ideal theorem gives
$ Pi(A times N arrow.r N)=a log(1+exp(-s m/a))+b log 2. $
The first derivative at zero of its exponential is $-m$. More generally the first loss on a split family is the length of the quotient by the integral functions.

== Use the original lattice at both endpoints
Keep the same multiplication operators but write their outputs in the basis of $A$. The entries may now have poles. Symmetry again selects $N$ up to scaling. The orders from $N$ back to $A$ are $-m,0$, so
#band[$ Pi(A times N arrow.r A)-log 2 =
 a log cosh(s m/(2a))+ b log cosh(s m/(2b)). $]
In the Euclidean metric of page 60 the squared distance from $A$ to the stable locus is $m^2/2$. The spread distance is $m$, the exponent needed to clear the denominators of the two idempotents. The formula displays both numbers in the same function of scale.

This calculation uses the deciding symmetry. The general theorem derives the stable lattice constraint from the placement itself. Page 64 shows what happens to the optimizing lattice when a third, separate sheet is present.

#pagebreak()
#part[I   /   The functional on three collinear sites][LOCAL EXISTENCE AND UNIQUENESS   /   06]
= Why three sites have one value <three-sites>
Start with an arbitrary field $K$ with a real additive nonarchimedean valuation $v$, possibly trivial. Use $v(0)=+infinity$ and put $O={x:v(x)>=0}$. Fix $0<a<1$, $b=1-a$ and a scale $s>0$. Keep exactly the sites $0,a,1$, allowing legs of dimension one at unused sites. Tensor products group all legs at each site. Direct sums use any nonempty subset of sites containing the occupied ones, with a separate summand index at every chosen site.

#band[*Three-site theorem.* The three rules on page 2 determine exactly one functional on this system. For every tensor its value is an infimum over two integral changes of basis and real potentials on their coordinates. The infimum is attained for discrete or trivial $v$.]

Write the middle slices of a nonzero tensor $T$ as $m times n$ matrices $T_j$. First remove zero directions at the two endpoints as on page 7. For $U in "GL"_m (O)$ and $V in "GL"_n (O)$ let
$ c_(i h) = min_j v((U T_j V^"T")_(i h)). $
A feasible pair $d in RR^m$, $e in RR^n$ satisfies $d_i+e_h<=c_(i h)$. Then
#band[$ Pi(T)=inf_(U,V,d,e) Phi(d,e), quad
Phi(d,e)=a log sum_i exp(-s d_i/a) + b log sum_h exp(-s e_h/b). $]
Set $Pi(0)=-infinity$. The middle leg enters only through the $O$-module spanned by its slices.

At fixed bases one can equivalently maximize $a H(p)+b H(q)-s 𝔼 c$ over joint laws on the finite entries of $c$ with marginals $p,q$ (page 9). With the trivial valuation this specializes to the log upper support functional with weights $(a,0,b)$.

== What the assertion covers
For a segment of length $w>0$ use the relative position, replace $s$ by $s/w$ and multiply the answer by $w$. Thus every functional on a larger system with the stated laws must agree on each such triple. Page 22 extends the result to every finite set on a line. Simultaneous extension to the plane is a separate question.

The proof sandwiches a tensor between two operations on ordinary matrices. After taking powers the two bounds coincide. A weighted subspace inequality on leading coefficients supplies the lower bound. It also gives a way of verifying a proposed answer without taking powers.

#pagebreak()
#tag[TWO MATRIX BOUNDS   /   07]
= What the rules already force
For a matrix $P$ over $K$ let $alpha_i (P)$ be its increasing finite Smith valuations. Valuation rings suffice. Pivot at a least valuation, clear that row and column by integral operations and repeat. The sum of the first $r$ orders is the least valuation of an $r$-minor by Cauchy–Binet, with missing orders $+infinity$. In particular integral multipliers cannot decrease any of these sums.

Apply the row operations of Smith reduction to the flattening with the first endpoint as row index. Delete the zero rows. Do the same for the other endpoint. These operations are integral restrictions in both directions and leave both endpoint flattenings of full row rank. We call this the reduced format. The two bounds below also work before this reduction.

A matrix between sites at distance $w>0$ has forced value
$ L_w (P)=w log sum_i exp(-s alpha_i (P)/w). $
Indeed it is integrally equivalent to the disjoint sum of its nonzero diagonal entries. Define
#band[$ D(T)=sup_(u,v',X) ( L_1 (sum_j T_j ⊗ X_j)-a log u-b log v'). $]
Use positive integers $u,v'$ and arbitrary $u times v'$ integral matrices $X_j$. Attach identity wires of sizes $u,v'$ on the successive intervals. At the middle contract the three indices against the array $X$. The rules force $D(T)<=Pi(T)$.

== A cover by two successive matrices
Allow finite representations $T_j=sum_l P_l S_(l j) Q_l^"T"$ for all $j$, where $P_l,Q_l$ are matrices over $K$ and each $S_(l j)$ is integral of compatible size. Put
#band[$ cal(C)(T)=inf log sum_l exp(L_a (P_l)+L_b (Q_l)). $]
For each summand the middle map on the product of the two matrices uses precisely the coefficients $S_(l j)$. Fold the disjoint blocks at all three sites by integral maps. Thus $Pi(T)<=cal(C)(T)$. These bounds make sense without any existence assumption. For $T!=0$ a single nonzero slice gives a finite lower trial, and factoring out a scalar of least valuation gives a finite cover.

#pagebreak()
#tag[THE UNCONDITIONAL INEQUALITY   /   08]
= A comparison without any functional
Suppose $P,S,Q$ are compatible matrices with $S$ integral. Write $rho,eta,gamma$ for the respective Smith lists of $P,Q,P S Q^"T"$, filled out by infinities. Cauchy–Binet gives
$ sum_(i<=r) gamma_i >= sum_(i<=r) (rho_i+eta_i). $
For real $z$, maximize $r z$ minus a partial sum, allowing $r=0$. This gives
$ sum_i (z-gamma_i)_+ <= sum_i (z-rho_i-eta_i)_+. $
Integrate against $s^2 exp(-s z) dif z$ on the line. Hölder with exponents $1/a,1/b$ now gives
$ exp L_1 (P S Q^"T") &<= sum_i exp(-s rho_i-s eta_i) \
&<= exp(L_a (P)+L_b (Q)). $
The same partial sum argument shows $L_w$ is monotone under integral restriction, using $s/w$. The exponential of $L_1$ is subadditive on ordinary matrix sums by folding a block diagonal.

Apply this inequality to each term in a cover after a contraction as on page 7. The outside factors are $P_l ⊗ I_u$ and $Q_l ⊗ I_(v')$, and the inner matrix $sum_j S_(l j) ⊗ X_j$ is integral. Repeating the Smith lists adds precisely $a log u+b log v'$ to the bound. Summing and taking the two extrema proves
#band[$ D(T)<=cal(C)(T). $]

== Products and restrictions
Both bounds are monotone under integral restrictions. For $D$ pull a middle map back to $X$ and apply endpoint maps to the contracted matrix. For $cal(C)$ absorb all three maps into the displayed factors. Tensoring trials and using additivity of matrix log values on products gives
$ D(T ⊗ T')>=D(T)+D(T'), quad cal(C)(T ⊗ T')<=cal(C)(T)+cal(C)(T'). $
The regularized lower and upper bounds therefore exist by the superadditive and subadditive limit lemmas. They bound every possible log value. We will prove that they coincide with the expression on page 6.

#pagebreak()
#tag[ENDPOINT POTENTIALS   /   09]
= The upper bound and its entropy dual
Write $F(T)$ for the infimum on page 6. Fix a trial $U,V,d,e$ there and work in these bases. In $T^(⊗ k)$ split the words at each endpoint into types by their multiplicity vectors. There are at most $(k+1)^(m+n)$ pairs of types. On a pair $I,J$ let $D_I,E_J$ be the respective sums of potentials along a word. All entries have valuation at least $D_I+E_J$.

Factor a nonzero entry of least valuation out of this rectangle. The remaining integral array is covered by two identity matrices, padded back into the full format. Put the scalar on one matrix. The log cost is at most
$ a log abs(I)+b log abs(J)-s(D_I+E_J)<=k Phi(d,e). $
Indeed $abs(I)exp(-s D_I/a)$ is a contribution to the $k$th power of the first sum in $Phi$, and likewise for $J$. Sum over the rectangles and undo the bases integrally. This proves
#band[$ cal(C)(T^(⊗ k))<=k F(T)+(m+n)log(k+1). $]

== What is optimized at fixed bases?
Every endpoint coordinate occurs. Fix the gauge $min d=0$ by opposite translations. A bound above on $Phi$ bounds $min e$ below. Since every coordinate meets some finite $c_(i h)$, all entries of $d,e$ are bounded above too. A minimum exists. Put
$ p_i = exp(-s d_i/a) slash sum_l exp(-s d_l/a), quad
q_h=exp(-s e_h/b) slash sum_l exp(-s e_l/b). $
At the minimum these are the marginals of a joint law supported on the tight pairs $d_i+e_h=c_(i h)$. Indeed $(p,q)$ belongs to the cone generated by the constraint normals of the tight pairs. Otherwise separation gives a direction nonpositive against those normals and positive against $(p,q)$, decreasing the objective whose gradient is $-s(p,q)$. The coefficients sum to one by the first marginal.

For any law $w$ on the finite pairs, with marginals $p',q'$, the Gibbs inequality bounds $a H(p')+b H(q')-s sum w_(i h)c_(i h)$ above by $Phi(d,e)$. The tight law attains this bound. The support of each pair can be lifted to a middle index of minimum valuation.

#pagebreak()
#tag[THE INITIAL ARRAY   /   10]
= Which subspaces can carry the mass?
Work first with a discrete valuation, or the trivial valuation. There is an optimum even when the integral bases vary. In the reduced format, for every $U,V$ each row contains some entry in some slice of valuation at most the largest finite Smith order of the first flattening. Indeed an integral primitive row stays primitive in Smith coordinates, and the right basis operation preserves the minimum valuation of its image. The column bound follows from the other flattening.

Thus the compact bounds of page 9 are uniform. In a bounded sublevel one may replace all sufficiently large costs by infinity. The remaining entries take only finitely many values. Pass to constant truncated costs and convergent potentials in a minimizing sequence. Any bases from this subsequence realize its limiting optimum.

== The weighted Hall condition
For a feasible trial form the initial array $A_j$ over the residue field $kappa$. Keep only entries of $U T_j V^"T"$ of valuation exactly $d_i+e_h$. Divide each by the corresponding integer power of a uniformizer and take its residue. For the trivial valuation use the entries themselves on the tight pairs. Regard $A_j$ as a bilinear form and put $cal(M)="span"_(kappa){ A_j^"T" }$. For a subspace $S$ of the first coordinate space let $cal(M) S$ be the span of all images.

For weights $p$, write $p_- (S)$ and $p_+ (S)$ for the smallest and largest sums of weights of coordinate functionals restricting to a basis of $S^*$. Greedy elimination in increasing or decreasing weight order realizes the two extremes. Indeed independent greedy selections span each prefix, hence optimize the counts there. Complementary minors, or elimination, give $q_+ (Y)+q_- (Y^perp)=1$ for probability weights $q$.

#band[*Criterion.* With $p,q$ from page 9, require
$ p_- (S)<=q_+ (cal(M) S) quad "for every subspace" S. $
Equivalently $p_- (S)+q_- (R)<=1$ whenever all $A_j$ vanish on $S times R$.]

The equivalence uses $R subset.eq (cal(M) S)^perp$ and monotonicity of the minimum under inclusion. An independent coordinate basis of a larger space restricts to a spanning family on the smaller one. The maximum is monotone as well by extension of independent sets.

#pagebreak()
#tag[OPTIMALITY   /   11]
= Why a missing rectangle lowers the cost
Let $Gamma=v(K^times)$. Group the row coordinates by $d_i$ modulo $Gamma$ and the columns by $-e_h$ modulo $Gamma$, including empty partners. The initial arrays are block diagonal for this pairing. Fix a row subspace $S$ in a single block and a column subspace $R$ in the matching block, with all forms zero on $S times R$. Enlarge $R$ by all columns outside this block.

Choose a reduced echelon basis of $S$ by pivoting in order of decreasing $d_i$, hence increasing $p_i$. Put the basis vectors at their pivot indices $I$ and leave all nonpivot coordinate vectors in place. Do the same on the column side with decreasing $e_h$ and pivots $J$, including the extra columns. Thus $p(I)=p_- (S)$ and $q(J)$ is the minimum weight of the enlarged space.

== Lifting the two operations
Each row operation mixes a source $i'$ into $i$ with $d_(i')<=d_i$ in the same class. Lift its coefficient to $O$ and multiply by the power of the uniformizer of valuation $d_i-d_(i')$. At trivial valuation all such differences are zero. The resulting matrix is integral with unit determinant up to sign, as is the analogous column operation. Every term reaching $(i,h)$ has valuation at least $d_i+e_h$, and division at equality implements precisely the residue operations.

There is now strict slack everywhere on $I times J$. Increase $d$ on $I$ by $epsilon>0$ and decrease $e$ off $J$ by $epsilon$. No other rectangle needs slack. For small $epsilon$ feasibility persists, and the derivative at zero is
$ -s p(I)+s(1-q(J)). $
At a global optimum it is nonnegative. Taking $R$ to annihilate the image within the matching block gives $p_- (S)<=q_+ (cal(M) S)$.

== Combining the blocks
Order the classes alike on both sides. For a general $S$, let $S_i$ be its projection to block $i$ after imposing zero in all earlier blocks. These dimensions sum to $dim S$. Coordinate bases on the $S_i$ concatenate to one on $S$ by triangularity. The corresponding image projections contain $cal(M) S_i$, since the slices respect the blocks. Consequently $p_- (S)<=sum_i p_- (S_i)<=sum_i q_+ (cal(M) S_i)<=q_+ (cal(M) S)$. This proves necessity.

#pagebreak()
#tag[TENSOR PRODUCTS   /   12]
= A weighted Hall inequality under products
Suppose matrix spaces $cal(M),cal(N)$ satisfy page 10 for probability weights $(p,q)$ and $(r,t)$ respectively. Then the span of their tensor products satisfies it for $(p ⊗ r,q ⊗ t)$.

*Proof.* View a subspace $S$ of the product input as a space of arrays. Put $Y=(I ⊗ cal(N))S$ and $Z=(cal(M) ⊗ I)Y$, taking spans. Order the first input coordinates by increasing $p_i$ and the second output coordinates by decreasing $t_j$. Write $S_i,Y_i$ for successive row projections after imposing zero in earlier rows, and $Y^j,Z^j$ for the analogous column projections. As in the block argument,
$ cal(N) S_i subset.eq Y_i, quad cal(M) Y^j subset.eq Z^j. $
We claim
#band[$ (p ⊗ r)_- (S) &<= sum_i p_i r_- (S_i) <= sum_i p_i t_+ (Y_i) \
 &<= sum_j t_j p_- (Y^j) <= sum_j t_j q_+ (Z^j) \
 &<= (q ⊗ t)_+ (Z). $]
The outer steps concatenate coordinate bases. The second and fourth steps apply the two hypotheses. All that remains is the middle interchange on $Y$.

== Two orders on the same coordinates
Select independent coordinate functionals on $Y$ greedily, first in row order with columns breaking ties. Once earlier rows have been processed, testing independence in row $i$ is precisely testing the coordinate restrictions on $Y_i$. Thus the selected weight, using $p_i t_j$ on coordinate $(i,j)$, is $sum_i p_i t_+ (Y_i)$. Taking columns first gives $sum_j t_j p_- (Y^j)$.

Sort the first list into the second by adjacent swaps of inverted pairs. In such a pair $(i,j),(i',j')$ the first row precedes the second and the second column precedes the first. Hence $p_i<=p_(i')$ and $t_j<=t_(j')$. The weight moves up or stays fixed. Indeed the span after processing both positions is unchanged, and a different choice is possible only when both classes modulo the previous span are nonzero and proportional. Then the newly earlier coordinate is selected. This proves the interchange and the assertion. #h(1fr) □

#pagebreak()
#tag[SELECTING A RECTANGLE   /   13]
= A finite bound for each power
Assume a feasible trial has the weighted Hall property. Take $k$ copies of its initial array. The input and output weights are the product probabilities by page 12. On a type $I$ every input word has the same individual probability $P_I$, and on a type $J$ each output word has probability $Q_J$. Let $B$ be the number of pairs of types. Write $cal(M)_(I J)$ for the powered space, restricted to input $I$ and projected onto output $J$.

#band[*Lemma.* Some pair satisfies for every subspace $S$ of its input
$ P_I ("codim" S) + Q_J dim(cal(M)_(I J) S)>=1/B. $]

*Proof.* Otherwise choose a violating $S_(I J)$ for every pair. For each $I$ intersect these spaces over $J$ and take the direct sum over $I$. Its minimum input weight is at least $1-sum_(I,J) P_I "codim" S_(I J)$ by the codimension bound on intersections. Its image has maximum output weight at most $sum_(I,J) Q_J dim(cal(M)_(I J) S_(I J))$, by summing the dimensions of the containing spaces on each output type. The two bounds contradict the weighted Hall inequality. #h(1fr) □

== Converting the two weights to dimensions
For this pair put $P=P_I,Q=Q_J$ and $cal(L)=cal(M)_(I J)$. Choose positive integers $u,v'$ with $u/P$ and $v'/Q$ within a factor of two, for example by rounding large common multiples upward. Put $c=min(u/P,v'/Q)$. Take the tensor product of $cal(L)$ with all linear maps from dimension $u$ to dimension $v'$.

For any subspace $W$ of the enlarged input, let $S$ be the span of its input components along the auxiliary basis. Then $W subset.eq S ⊗ kappa^u$, while its image span is exactly $(cal(L) S) ⊗ kappa^(v')$ by the auxiliary matrix units. Hence
$ "codim" W + dim "image"(W) >= u "codim" S + v' dim(cal(L) S)>=c/B. $
Thus attaching two wires converts an inequality about probabilities to an ordinary inequality about dimensions.

#pagebreak()
#tag[ORDINARY RANK   /   14]
= From dimensions to an actual contraction
For the enlarged matrix space of page 13 take an element $M$ of maximum rank $R$. Over an infinite field, or one larger than the two dimensions, every element $N$ sends $ker M$ into $im M$. Indeed, reduce $M$ to an identity block and zeros. Each minor of order $R+1$ of $M+x N$ vanishes identically, by degree. The minor extending the identity block by one row and column has linear coefficient the corresponding entry of the complementary block of $N$. This proves the assertion, including the immediate full rank cases.

Apply the dimension bound to $ker M$. We obtain $2R>=c/B$.

== Finite fields
Over a finite field extend to a finite field of degree $l$ large enough for this argument. The minimum of $"codim" W+dim "image"(W)$ cannot decrease. Indeed the objective on subspaces is submodular, since image spans commute with sums and the image of an intersection lies in the intersection of the images. Minimizers are closed under sums. The largest minimizer over the extension is unique and therefore fixed by Frobenius. Its reduced echelon basis has entries in the ground field by uniqueness. This subspace and the dimension of its image descend.

Expand the coefficients of $M$ over the extension in the regular representation. Over the ground field the new matrix has rank $l R$ and lies in $cal(L)$ tensored with all maps from dimension $l u$ to $l v'$. The factor $l$ cancels in the log cost, because $a+b=1$. For a large enough ground field use $l=1$.

== The price of choosing just one pair
We have obtained a middle contraction of the powered initial array on the selected types, with the two indicated auxiliary dimensions. Its log rank after paying for the wires is at least
#band[$ log(l R)-a log(l u)-b log(l v') >= -a log P - b log Q - log(4 B). $]
Indeed $u<=2 c P$ and $v'<=2 c Q$. The same estimate holds for rectangular slices, over every field and without any assumption on characteristic.

#pagebreak()
#tag[LIFTING THE CONTRACTION   /   15]
= Why the valuation cost cancels
Return to the original tensor in the chosen bases. On the types $I,J$ from page 13 each entry of its $k$th power has valuation at least $D_I+E_J$ in the notation of page 9. An entry of the powered initial array is nonzero there, so the sum lies in the value group. Divide by the corresponding uniformizer power, or by one for the trivial valuation. The reduction is exactly the powered initial array on these types. Indeed every entry before contraction is a product and equality requires tightness in each position.

Lift the auxiliary matrices of page 14 entrywise to $O$, transposing them for the convention of page 7. Contract with them and keep the same type pair. After division, the matrix is integral with a unit minor of size $l R$. At least $l R$ Smith orders of the restricted contraction therefore equal $D_I+E_J$ before division. Endpoint projection cannot increase its matrix log value. Consequently
$ D(T^(⊗ k))>= -a log P_I-b log Q_J-s(D_I+E_J)-log(4 B). $
The product probabilities of page 9 give the identity
$ -a log P_I-b log Q_J = k Phi(d,e)+s(D_I+E_J). $
Thus every trial satisfying the weighted Hall condition is optimal by page 9 and $D<=cal(C)$, on letting $k$ tend to infinity. Conversely every optimum satisfies that condition by page 11.

#band[*Quantitative comparison.* Put $B_k=binom(k+m-1,m-1)binom(k+n-1,n-1)$. For every $k>=1$,
$ k F(T)-log(4 B_k) &<= D(T^(⊗ k)) <= cal(C)(T^(⊗ k)) \
 &<= k F(T)+log B_k . $]
The last inequality keeps the exact number of pairs in the type argument. Thus two operations on ordinary matrices determine the same log value per copy, with error at most $log(4 B_k)/k$.

This proves the comparison in the discrete and trivial cases. The remaining issue for a dense value group is that the optimum may have been approached in many different bases. The next two pages need only one limit of leading coefficients and do not require compactness of the valuation ring.

#pagebreak()
#tag[DENSE VALUE GROUPS   /   16]
= Leading coefficients along a sequence
A nonzero subgroup of $RR$ is discrete or dense. In the dense case use the uniform bounds of page 10 to take minimizing bases $U_r,V_r$ and feasible potentials converging to $d,e$. Thus $Phi(d,e)=F(T)$, without asserting that the limiting potentials are feasible in a single basis. Choose diagonal $X_r,Y_r$ with nonzero entries of valuations tending coordinatewise to $d,e$. Form
$ Z_(r j)=X_r^(-1) U_r T_j V_r^"T" Y_r^(-1). $
Each entry has nonnegative lower limiting valuation.

== A field for the limiting calculation
By countable diagonal extraction suppose the valuations of every integer polynomial in these entries converge in $[0,+infinity]$ in the limit, allowing slightly negative terms along the sequence. Polynomials with strictly positive limit form a prime ideal by the valuation rules. Take the fraction field $L$ of the quotient. Denote the images of the entries by $A_j$.

A rational expression over the integers with nonzero denominator in $L$ can be evaluated for all large $r$. Its valuation tends to zero for nonzero image and to a strictly positive limit, possibly infinite, for zero image. We can represent an identically zero coefficient by the zero sequence. This applies to every finite list of calculations over $L$ by clearing denominators.

== A useful bound for a single factorization
If $T_j=P S_j Q^"T"$ with $P,Q$ invertible and $S_j$ integral, then $F(T)<=L_a (P)+L_b (Q)$. Reduce the outer matrices by Smith operations, absorbing inner integral changes into $S_j$. The two lists of diagonal valuations are feasible in the resulting endpoint bases.

#band[If a sequence of such factorizations has inner entries of nonnegative lower limiting valuation, the same upper bound holds with the lower limit of the costs. Multiply the inner matrices by a common scalar of valuation tending to zero to make them integral, and cancel this scalar on one outer factor.]
In the last assertion one can use the largest shortfall among the finitely many entries, or zero if there is none. This is itself a value in the group.

#pagebreak()
#tag[DENSE VALUE GROUPS   /   17]
= Perturbation and lifting at the limit
The array $A_j$ on page 16 satisfies the weighted Hall condition over $L$ for the limiting Gibbs weights. To see this, take an annihilating pair of subspaces. Use the echelon operations of page 11, now for all rows and columns together. Lift their matrices to $G_r,H_r$ by rational expressions, preserving zeros. Their determinants have limiting valuation zero. In $G_r Z_(r j) H_r^"T"$ all lower limiting valuations are nonnegative and those on the pivot rectangle are strictly positive.

Let $Delta,Theta$ be the shifts of page 11, positive $epsilon$ on pivot rows and negative $epsilon$ off pivot columns respectively, with zeros elsewhere. For small fixed $epsilon>0$ take diagonal $D_r,E_r$ with valuations tending to the shifts. Divide the transformed array on the two sides by these diagonals. The inner entries still have nonnegative lower limiting valuations. The first outer factor for $T$ is
$ U_r^(-1) X_r G_r^(-1) D_r
 =U_r^(-1) (X_r G_r^(-1) X_r^(-1)) X_r D_r . $
The parenthesized matrix and its inverse have entries of nonnegative lower limiting valuation. Indeed the echelon operations and their inverses mix only from lower or equal $d$ to higher $d$, and their coefficients have nonnegative lower limiting valuations. Hence the Smith valuations converge to the sorted list $d+Delta$ by Cauchy–Binet in both directions. The other list tends to sorted $e+Theta$. Page 16 gives $F(T)<=Phi(d+Delta,e+Theta)$. Differentiating as on page 11 proves the claim.

== Lift after fixing the power
Apply pages 12–14 over $L$ for fixed $k$. Lift the resulting auxiliary matrices to sequences, making them integral by a common scalar of valuation tending to zero. The selected minor of the contracted normalized arrays has valuation tending to zero, and every entry has nonnegative lower limiting valuation. Thus the first $l R$ Smith orders tend to zero by the minor formula.

Within each selected type the product of the corresponding diagonal entries of $X_r$ or $Y_r$ is constant across words. Undoing normalization adds a valuation tending to $D_I+E_J$. Since $D(T^(⊗ k))$ bounds every lifted trial, taking the limit in $r$ proves the same lower bound as on page 15. This proves the quantitative comparison for every real valuation.

#pagebreak()
#tag[THE THREE RULES   /   18]
= Existence as well as uniqueness
By pages 7–17 the common limit of $D(T^(⊗ k))/k$ and $cal(C)(T^(⊗ k))/k$ is $F(T)$. This forces uniqueness. It also gives monotonicity under integral restrictions, and the two product inequalities on page 8 in the limit give exact additivity. We check all direct sums to prove existence.

== Matrices and unused sites
On a matrix at $0,1$ the lower bound takes the matrix itself. In Smith coordinates choose $d_i=a alpha_i,e_i=b alpha_i$ for the upper bound. Both give $L_1$. On a matrix at $0,a$ the upper trial is $d_i=alpha_i,e_1=0$, giving $L_a$. For the lower bound take powers of the Smith diagonal. Keep one type $I$ of its labels, with total order $D_I$. Attach a wire of size $abs(I)$ at $a,1$ and contract at $a$ by matching the labels. This produces a matrix at $0,1$ with $abs(I)$ orders $D_I$. Thus
$ k F(T)>=a log abs(I)-s D_I. $
Choose the largest term $abs(I) exp(-s D_I/a)$ in the expansion of the $k$th power of the Smith sum. Only polynomially many types occur. This proves equality. Reflection handles $a,1$. A single leg has the value of an entry of least valuation by integral equivalence. These formulas give the rules for scalars and for every subset of one or two sites.

== All three sites
The common diagonal on $l$ labels has value $log l$, by contracting the middle with ones and using zero potentials for the upper bound. For $T ⊕ T'$ discard any zero summand by integral equivalence. In the $k$th power, project onto all words using the first tensor exactly $j$ times. After separate permutations within each block this is the product of a common diagonal of size $binom(k,j)$ and the corresponding powers. Hence
$ k F(T ⊕ T')>= log binom(k,j)+j F(T)+(k-j)F(T'). $
Maximize, losing at most $log(k+1)$ against the log of the sum of the exponentials. For the reverse inequality translate each summand’s trial potentials oppositely until both exponential sums in $Phi$ equal $exp Phi$. Concatenate the bases and potentials. Off the diagonal blocks there are only zeros. Taking infima gives equality with $log(exp F(T)+exp F(T'))$. Induction completes the proof. #h(1fr) □

#pagebreak()
#tag[THE INTRINSIC OPTIMIZATION   /   19]
= One factorization after scalar extension <one-factor>
Let $K'$ be any valued field extension preserving $v$ on $K$. Every contraction and cover over $K$ remains a valid one over $K'$, with the same Smith valuations. Thus the lower bound can only increase and the upper bound can only decrease. Apply this observation to all powers and use page 15.

#band[*Base change.* The three-site value is unchanged by every such extension. If the new value group is dense, then
$ Pi(T)=inf_(P,Q) (L_a (P)+L_b (Q)), $
where $P,Q$ are invertible over $K'$ in the reduced format and $P^(-1) T_j Q^(-"T")$ is integral for every $j$.]

*Proof.* A single factorization gives an upper bound by page 16. Conversely approximate any feasible potentials from below by elements of the dense group. Use diagonal elements of these valuations after applying the endpoint bases. Undo the bases on the outside. The resulting single factorization has cost arbitrarily close to the trial value. #h(1fr) □

One may always work over a field with value group $RR$. Take the fraction field of the group algebra with formal monomials $z^r$ for real $r$, giving a nonzero finite sum $sum c_r z^r$ valuation $min_r (v(c_r)+r)$. The least exponent among the minimizing terms adds under products, which proves multiplicativity. In the discrete and trivial cases a minimizing trial over the original field therefore gives a single exact factorization after extension.

== What depends on the middle site?
Let $cal(L)$ be the integral span of the slices. The constraint above is exactly
$ cal(L) subset.eq P "Mat"_(m times n)(O') Q^"T". $
Thus the problem is to enclose one matrix module in the tensor product of two lattices with minimum total log cost. Even when the slices are linearly dependent, replacing the middle by any integral generating list leaves the constraint unchanged.

This statement concerns the tensor obtained by extending its coefficients. Replacing either lattice in a multiplication map by a new normalization is a different operation and requires a separate comparison.

#pagebreak()
#tag[RETURN TO EVALUATION   /   20]
= Why ordinary minors appear
Suppose $T=C(V)$ as on page 97. Write $v_h$ for column $h$ of $V$, using nonzero columns, and let $f_h$ be the coordinate vectors of the last leg. The slices are exactly $v_h f_h^"T"$. Delete redundant rows by integral reduction as before.

#band[*Elimination of the last basis.* For every left basis $U$ it suffices to use the coordinate basis on the right. For prescribed last potentials $e$, the optimized first cost is the matrix value $M(V;s e)$ on page 101.]

*Proof.* For any integral invertible last operation $W$, some permutation $pi$ has every $W_(pi(h),h)$ a unit, by the determinant. Every feasible trial therefore satisfies
$ d_i+e_(pi(h))<= v((U V)_(i h)). $
It remains feasible in the original last basis after permuting the potentials, with unchanged costs. The separate middle labels are essential here.

Give the entries of column $h$ their adjusted valuations $v(x)-e_h$. Apply the same adjustment to minors by subtracting the sum of their column potentials. The least adjusted minor orders at each size are invariant under integral invertible row operations by Cauchy–Binet. They are at least the corresponding partial sums of sorted $d$ by expansion.

At each step choose a least adjusted entry in the remaining rectangle. Use integral row operations to clear its column below it and continue on the remaining rows and columns. This is possible because the adjustment is constant down each column. The successive adjusted pivot orders increase weakly and are feasible row potentials, since the earlier columns vanish below their pivots. Each prefix gives a triangular minor, so the bounds by partial sums are attained simultaneously. These pivot orders are the differences on page 101 divided by $s$. Page 8 shows that their exponential sum is minimal. #h(1fr) □

Use the gauge in which $sum_h exp(-s e_h/b)=1$ and put $p_h=exp(-s e_h/b)$. The general theorem now reads
$ Pi(C(V))=inf_(p>0, sum p_h=1) M(V;-b log p). $
This is the formula of page 101. The evaluation action turns the two lattice choices into column prices and a single Smith reduction. For full rank the triangular inverse on page 102 then recovers every projected colength. This derivation uses neither transitivity nor a prior choice of a functional on any larger set of points.

#pagebreak()
#tag[MATRIX SPACES   /   21]
= An example with only singular slices
Use the trivial valuation, $m=n=3$ and $a=b=1/2$. Consider two three-dimensional spaces of matrices. Their full row and column spans both have dimension three. The largest ordinary matrix rank in either space is two.

#table(columns: (60%,40%), stroke: none, inset: 6pt,
  fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [*Middle slice space*], [*Exponential value*],
 [Alternating $3 times 3$ matrices], [$3$],
 [Span of $E_(12),E_(21),E_(13)+E_(31)$], [$2 sqrt(2)$])

For alternating matrices, the image span of any nonzero vector is its annihilating hyperplane. Two independent vectors give distinct hyperplanes, together spanning the target. Thus the weighted Hall test with uniform probabilities holds and zero potentials are optimal. This also works in characteristic two, with alternating meaning zero quadratic form.

In the second space the input plane spanned by the last two coordinates goes into the first output line under the transposed slices. Thus every matrix is singular. Uniform probabilities fail the test. Set $d=e=(-c,c,c)$ with $c=log(2)/(4s)$. All supported pairs are tight and $p=q=(1/2,1/4,1/4)$. A nonzero subspace of that plane has input weight at most $1/2$ and its image has weight $1/2$. A line off the plane has image dimension at least two. A plane off it has full image, since it also contains a nonzero vector in the first plane. This verifies the test. Substitution gives the second value.

== Relation to existing theory
Under the trivial valuation page 9 gives Strassen’s upper support functional after exponentiation. For complex tensors see Sakabe, Doğan and Walter, #link("https://arxiv.org/abs/2601.21553v2")[*Strassen’s support functionals coincide with the quantum functionals*]. The independent-pair inequalities on page 10 are the specified-marginal inequalities in #link("https://arxiv.org/pdf/1801.01412#page=7")[Franks, Definition 11] over $CC$, up to dual conventions. Indeed in decreasing order of $p$,
$ p_- (S)=sum_i (p_i-p_(i+1)) dim(S ∩ F_i), $
where $F_i$ is the first $i$ coordinates and $p_(m+1)=0$. This follows by greedy elimination from the other end. For the uniform dimension obstruction see #link("https://www.mat.univie.ac.at/~slc/s/s52reut.pdf#page=4")[Fortin and Reutenauer]. Pages 6–19 give a direct proof with valuation costs and arbitrary residue characteristic.

#pagebreak()
#part[II   /   The functional on a line][FROM THREE SITES TO A LINE   /   22]
= A unique value on the whole line <line-theorem>
Fix any field $K$ with a real nonarchimedean valuation $v$, including the trivial one, and a scale $s>0$. Use the rules on page 2 for every finite collection of sites on $RR$. Group legs at the same point. A direct sum may use any nonempty finite set containing the occupied sites. In particular, it may put a summand label at a previously unoccupied site.

#band[*Line theorem.* There exists exactly one such functional. It is unchanged by every valued field extension preserving $v$. On any finite list of sites it is given by an optimization on the successive flattenings of the tensor. The formula is compatible with inserting or deleting unused sites and moving to a larger interval.]

A scalar $c$ has value $-s v(c)$, the zero tensor has value $-infinity$, and an array at one point has the largest of its entry values. For the other cases fix $x_0<dots<x_r$ with $r>=1$. Put
$ w_i=x_i-x_(i-1), quad W=sum_i w_i. $
For a nonzero tensor $T$, the rank $n_i$ of the flattening separating sites $0,dots,i-1$ from $i,dots,r$ determines the size of an intermediate space on interval $i$. Factor the tensor through these spaces in a chain. Each interval contributes a weighted log sum of exponentials of orders. Minimize the total over factorizations.

== Why a line matters
The successive cuts are nested. A subspace entering one interval must pass through its diagonal matrix before it reaches the next local map. The proof compares its maximum coordinate weight before this passage with its minimum weight afterwards. This is the step missing from an argument that simply applies the three-site result independently at each point.

For three sites pages 6–18 give an elementary proof. Here we use the noncommutative rank theorem over an infinite field to turn simultaneous dimension bounds into a single contraction. All other steps of the extension are given below. The width used here is length on a line. The theorem does not determine prices for noncollinear configurations.

#pagebreak()
#tag[THE FACTORIZATION   /   23]
= A matrix for each physical index
Delete redundant endpoint directions by integral equivalences as on page 7. For fixed interior indices $j_1,dots,j_(r-1)$, view $T$ as a matrix from the first endpoint to the last. Factor it over $K$ as
$ T_(j_1 dots j_(r-1))=V A_(r-1)(j_(r-1)) dots A_1 (j_1) U, $
where $A_i (j)$ maps $K^(n_i)$ to $K^(n_(i+1))$. Take $U,V$ integral invertible of sizes $n_1,n_r$. For now suppose $r>=2$.

Such a tensor train exists. Cut after the first index and use a basis of the resulting space of suffix arrays. Each basis array at cut $i$ expands, for each fixed next index, in the suffix basis at cut $i+1$. The coefficient matrices give the $A_i$. At the two ends one may arrange identities, because the endpoint flattenings have full row rank and the two cut spaces are distinct positions. Minimality of the dimensions implies that the images of all $A_i (j)$ together span the next space. Otherwise the corresponding cut rank would drop.

== Two potentials on each interval
For its coordinate $h$ give interval $i$ a left potential $l_(i h)$ and a right potential $rho_(i h)$, both real. Write $d_(i h)=l_(i h)+rho_(i h)$. Require $l_1=rho_r=0$ as vectors and
$ v(A_i (j)_(h k))>=l_(i+1,h)+rho_(i k) quad "for all" i,j,h,k. $
All bases of the intermediate spaces may vary, subject to the displayed factorization.
#band[$ F(T)=inf sum_(i=1)^r Phi_i (d_i), quad
 Phi_i (d_i)=w_i log sum_(h=1)^(n_i) exp(-s d_(i h)/w_i). $]
The infimum runs over all these data. Trials exist by taking sufficiently low potentials at each internal site. For one interval take $F(T)=L_W (T)$ in the matrix notation of page 7. For two intervals this is exactly page 6 after rescaling the distances.

A simultaneous choice of the intermediate bases is essential. The coordinate on interval $i$ is summed over just once, identifying the output of one matrix and the input of the next.

#pagebreak()
#tag[EXTRACTING A MATRIX   /   24]
= What can be read at the endpoints? <line-bounds>
Attach an identity wire of size $u_i>=1$ along each interval. At every interior point choose an integral array of matrices $X_i (j)$ of size $u_(i+1) times u_i$. Contract the three legs there. The resulting endpoint matrix is
$ Y=sum_(j_1,dots,j_(r-1)) T_(j_1 dots j_(r-1)) ⊗
 (X_(r-1)(j_(r-1)) dots X_1 (j_1)). $
In this display use the original endpoint format, so projection or expansion there acts by the same integral maps on $Y$. Put
$ D(T)=sup_(u,X) (L_W (Y)-sum_i w_i log u_i). $
For $r=1$ the empty product is the identity of size $u_1$. This bound is monotone under integral restrictions, by pulling back the interior arrays. It is superadditive on products on this list of sites, by tensoring trials. Every functional obeying the rules is at least $D$.

== An unconditional bound in the other direction
Use a trial of page 23. In a valued extension providing monomials $z^c$ of all real valuations as on page 19, write
$ T=V D_r M_(r-1) dots M_1 D_1 U, quad D_i="diag"(z^(d_(i h))), $
where $M_i (j)_(h k)=z^(-l_(i+1,h)-rho_(i k)) A_i (j)_(h k)$ is integral. The notation for $D_i$ uses a subscript and denotes a diagonal matrix. The identity follows by cancelling the powers at each coordinate.

After the contraction each middle matrix is $sum_j M_i (j)⊗X_i (j)$ and each diagonal is repeated $u_i$ times. Cauchy–Binet bounds the partial sums of the increasing Smith orders below by those of the sum of the sorted repeated lists. As on page 8, integration and Hölder with weights $w_i/W$ give
#band[$ L_W (Y)<=sum_i (Phi_i (d_i)+w_i log u_i), quad D(T)<=F(T). $]
In forming the sum of sorted lists, pad by infinity and compare through the rank of the product. The original matrix $Y$ has unchanged Smith valuations on extension. No extension of a functional was assumed.

#pagebreak()
#tag[THE COST OF FACTORIZATION   /   25]
= Why the upper bound is forced
Take $k$ copies of a trial on page 23, over the original field. At each cut $i$ split words of length $k$ according to multiplicities of their $n_i$ letters. There are at most
$ B_k=product_i binom(k+n_i-1,n_i-1) $
simultaneous choices of types. For a choice $I_1,dots,I_r$, restrict the internal sums of the factored expression to those words. Every nonzero array at an interior site has minimum entry valuation at least the sum of the right potentials along the incoming word plus the left potentials along the outgoing word. Those sums are constant on the chosen types.

Remove an entry of least valuation at each interior site. The remaining integral chain is obtained by placing identity wires of sizes $abs(I_i)$ on the consecutive intervals and applying integral maps at all sites, including the endpoint embeddings. Restore the scalars. A nonzero contribution has forced upper bound
$ sum_i (w_i log abs(I_i)-s d_i (I_i)) <= k sum_i Phi_i (d_i) $
where $d_i (I_i)$ is the total potential of a word of that type. This uses the single type contribution to the $k$th power of each exponential sum. Ordinary addition costs at most $W log B_k$ over the maximum since we can fold a disjoint sum. Divide by $k$ and pass to the limit. Thus every possible functional has value at most $F(T)$.

== The estimate to prove
Products of trials remain trials because ranks across the same cut multiply. Therefore $F(T ⊗ T')<=F(T)+F(T')$. Together with page 24 the missing estimate is
#band[$ k F(T)-W log B_k <= D(T^(⊗ k))<= F(T^(⊗ k))<= k F(T). $]
It suffices to prove the lower bound for one factorization that minimizes the cost and passes a weighted test at each interior point, over a suitable extension. We first produce such a factorization. We then show how the tests control all intervening diagonal matrices simultaneously.

#pagebreak()
#tag[ATTAINMENT   /   26]
= Bounding the intermediate orders
Opposite translations of $rho_i$ and $l_(i+1)$ by the same constant preserve the constraints and the total cost. Use them to make $min d_i=0$ for every $i>1$. Put $m_i=min d_i$. Every entry of $T$ has valuation at least $sum_i m_i$ by expansion. A cost bounded above bounds $sum_i m_i$ below since $Phi_i (d_i)>=-s m_i$. Thus all minima are bounded in a minimizing sequence.

Let $c_i$ be the least valuation of a maximal nonzero minor across cut $i$. Factor the flattening there using the diagonal model on page 24. All other diagonal factors contribute their minima to the entry bounds on the two sides. By Cauchy–Binet,
$ c_i>=sum_h d_(i h)+n_i sum_(j!=i)m_j. $
Hence every $d_(i h)$ is bounded. The objective is bounded below and finite.

== Discrete or trivial valuation
For a discrete value group $g ZZ$, $g>0$, at every intermediate cut $1<i<r$ multiply each output coordinate of $A_(i-1)$ by a power of a uniformizer and the corresponding input coordinate of $A_i$ by its inverse. Add that valuation to $l_(i h)$ and subtract it from $rho_(i h)$. Thus $0<=l_(i h)<g$, and both lists at each cut are bounded. The two outer cuts already have one zero list. All entry valuations in the constraints are bounded below, and sufficiently large ones can be replaced by infinity. Only finitely many truncated patterns occur. Pass to one such pattern and convergent potentials to obtain an optimum.

For the trivial valuation there are finitely many support patterns. For each, the possible total lists $d$ form a closed polyhedron by elimination of $l,rho$ in the linear constraints. Again a convergent minimizing subsequence gives an optimum.

== Residues of a trial
For the discrete case use symbols $z^a$ with $z^g$ equal to a chosen uniformizer. Take finite sums with exponents in $[0,g)$, carrying powers of the uniformizer in products. The least valued term is unique, so the minimum defines a valuation on this domain and hence on its fraction field. The residue field is unchanged, since equal leading valuations require equal exponents. For the trivial valuation use the construction on page 19, also with unchanged residue field.

#pagebreak()
#tag[INTERIOR MAPS   /   27]
= Each local map must pass the test
In the normalized representation on page 24 let $cal(M)_i$ be the span of the reductions of the integral matrices $M_i (j)$, mapping from interval $i$ to interval $i+1$. Put
$ p_(i h)=exp(-s d_(i h)/w_i) slash sum_k exp(-s d_(i k)/w_i). $
At a minimizing trial with discrete or trivial valuation we claim
#band[$ (p_i)_- (S)<=(p_(i+1))_+ (cal(M)_i S) quad "for every" S "and every" i<r. $]
Use the coordinate basis weights defined on page 10. Conversely these conditions will suffice for optimality.

== A change that respects both neighbours
Fix the interior point $i$. The incoming coordinates split by $rho_(i k)$ modulo the value group of $K$, and the outgoing ones by $-l_(i+1,h)$. The reductions vanish across unmatched classes. As on page 11 consider an annihilating pair in matching classes, extending the outgoing annihilator by all the other classes. Choose echelon bases by decreasing *total* $d_i,d_(i+1)$ with pivots $I,J$. Let $G,H$ be the corresponding changes, so the intended new arrays over the residue field are $H bar(M)_i (j) G^"T"$.

Lift the incoming operation $G$ by multiplying the lift of its $(k,k')$ entry by $z^(rho_(i k)-rho_(i k'))$. These powers lie in $K$ on every allowed entry. Call the result $G'$. Apply its transpose on the right of $A_i (j)$ and the inverse transpose on the left of the preceding matrices. At the current site this preserves all constraints and implements $G$ after normalization. At the preceding site the coefficient from $k'$ to $k$ has valuation at least $rho_(i k')-rho_(i k)$ and can occur only if $d_(i k')>=d_(i k)$. Its sum with $l_(i k')$ is therefore at least $l_(i k)$. At the first endpoint the operation and its inverse are integral.

The outgoing operation uses $l_(i+1)$ in the same way, acting on the left and undone on the right at the next site. There is strict slack on $I times J$. Raise $rho_i$ on $I$ by $epsilon$ and lower $l_(i+1)$ off $J$ by $epsilon$. The derivative is $s(1-p_i (I)-p_(i+1)(J))$. Optimality and the block argument on page 11 prove the claim.

#pagebreak()
#tag[REAL ORDERS   /   28]
= An exact chain in a valued extension
For dense $v(K^times)$ one can approximate each trial by factorizations over $K$ of the form
$ V D_r M_(r-1) dots M_1 D_1 U $
with invertible diagonal $D_i$ and integral middle arrays. Indeed approximate all potentials from below by valuations of scalars, leaving required zeros unchanged. Divide each local entry by the two incident scalars and put their products on the diagonals. Conversely any such chain gives a trial of equal cost. Split each diagonal entry into two scalars in any way compatible with the zero end potentials and absorb these into the adjacent arrays.

Choose a minimizing sequence of these chains with convergent diagonal valuations, using the bounds of page 26. The gauge translations there can be taken in the value group. We use one valued extension to retain the limiting matrices.

== A field of sequences
Fix a nonprincipal ultrafilter on the positive integers. Take sequences in $K$ whose valuations have ultralimit greater than $-infinity$ in the extended real line. This ring modulo those of ultralimit $+infinity$ is a field. Indeed a sequence of finite limiting valuation is invertible on a set in the ultrafilter with inverse of finite limiting valuation. The valuation on the field is the ultralimit, by the valuation rules. Constants embed and all real values occur by density.

The chains give an exact factorization of $T$ in this field with integral middle entries, integral invertible endpoints and diagonal orders $d_i$ giving cost $F(T)$. Matrix identities hold on passing to classes. Write $z^c$ for an arbitrary scalar of valuation $c$ when needed below. A multiplicative section is unnecessary.

== Why no further choice of bases is needed
An arbitrary factorization of $T$ by integral local arrays and invertible interval matrices over $K$ also gives an upper bound for $F(T)$ by the sum of interval matrix values. Use Smith reduction and absorb integral invertible changes into the local arrays. At endpoints we require integral invertible matrices as before. This observation allows us to test the limiting chain by varying two of its interval matrices on the original sequence.

#pagebreak()
#tag[THE LIMITING WEIGHTS   /   29]
= Testing the limiting chain
For any annihilating pair over the residue field of the extension on page 28, choose the echelon operations $G,H$ of page 27, now across all coordinates, in decreasing total order. Lift their coefficients to integral elements of the extension, preserving the echelon zeros and ones. Represent the lifts by sequences over $K$ with nonnegative lower valuation in the ultralimit. The inverse matrices obey the same bounds and pattern, since the operations add nonpivot coordinates to pivot coordinates.

For clarity, suppress the sequence index. At site $i$ replace $M_i (j)$ by
$ E^(-1) H M_i (j) G^"T" D^(-1), $
where $D,E$ are diagonal over $K$ with valuations tending to the two shifts on page 27. On the vanishing rectangle every transformed entry before division has strictly positive limiting valuation. For a small fixed positive shift the new entries have nonnegative limiting valuation everywhere. Clear any shortfall by a common scalar of valuation tending to zero and compensate on one of the adjacent matrices.

== What happens to the Smith lists?
Before this negligible scalar correction the two new interval matrices are
$ D G^(-"T") D_i, quad D_(i+1) H^(-1) E. $
They restore the product exactly over $K$. The matrices $D_i^(-1) G^(-"T") D_i$ and $D_(i+1) H^(-1) D_(i+1)^(-1)$ and their inverses have nonnegative limiting entry valuations by the echelon orders. Thus the new Smith lists converge to the sorted lists of $d_i,d_(i+1)$ with the proposed shifts, by Cauchy–Binet in both directions. The limiting cost cannot decrease by the last paragraph of page 28. The same derivative proves the weighted Hall condition.

#band[*Conclusion for every value group.* In some valued extension with all real values there is an exact chain with integral local arrays, integral invertible endpoints and diagonal interval matrices of cost $F(T)$ satisfying the weighted Hall test at every interior site.]
In the discrete and trivial cases use pages 26–27. We will descend the matrix contraction to $K$. Nothing here presupposes that a functional, or the infimum defining it, is preserved by scalar extension.

#pagebreak()
#tag[FILTERED LATTICES   /   30]
= Passing through a diagonal matrix <line-flags>
Work in the extension just obtained, with valuation ring $O'$ and residue field $kappa$. A lattice $B$ in dimension $n$ means the image of $(O')^n$ by an invertible matrix. For real $x$ put
$ B[x]="red" (z^(-x) B ∩ (O')^n). $
This is a residue subspace. The scalar of valuation $-x$ can be chosen arbitrarily. For $A subset.eq B$ write $ell(B/A)$ for the valuation of the determinant of a basis of $A$ minus that for $B$. This nonnegative real number satisfies
$ ell(B/A)=integral_RR (dim B[x]-dim A[x]) dif x. $
Indeed by Smith reduction the dimensions count orders at most $x$. Lattice sums and intersections are lattices by simultaneous reduction of two bases. Their determinant valuations add to those of the two original lattices. In particular intersecting with a sublattice, or summing several inclusions, costs at most the sum of the corresponding differences.

== The projection inequality
Let $D$ be invertible diagonal with entries of orders $d_j$. For real $c$ write $E_c$ for the coordinates with $d_j<=c$, also denoting their span. Then
#band[$ dim "pr"_(E_c) B[x] <= dim ((z^(-c) D B)[x] ∩ E_c). $]
*Proof.* Write $h$ for the left dimension. Choose $h$ lifts in $B$ with all coordinate valuations at least $x$ and independent projected residues at level $x$. Suppose the right space has dimension $k<h$. Pick $k$ coordinates whose restrictions detect all vectors in that space.

Impose vanishing on these $k$ coordinates of a linear combination of the lifts, as exact equations over the field. There is a nonzero vector of coefficients. Rescale it so that all coefficients are integral and one is a unit. The combination still belongs to $B$ and has some coordinate of order exactly $x$ in $E_c$, by independence.

Apply $z^(-c)D$. The new minimum order is at most $x$, but all coordinates outside $E_c$ now have order strictly above $x$. Multiply by an integral scalar to bring the minimum to $x$. This gives a nonzero vector of the right space, vanishing on all its detecting coordinates, a contradiction. #h(1fr) □

The argument uses only linear equations over the field and reduction. It applies to arbitrary submodules once the two sides are defined.

#pagebreak()
#tag[THE LINEAR NETWORK   /   31]
= A determinant with an extra return map <line-det>
For each interval $i$ take two nodes $L_i,R_i$ of dimension $n_i$, before and after $D_i$. Use the following arrows, each with its indicated linear map.

#table(columns:(30%,70%),stroke:none,inset:6pt,
  fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [$L_i arrow.r R_i$], [One arrow $D_i$.],
 [$R_i arrow.r L_(i+1)$], [One arrow for each local matrix $M_i (j)$.],
 [$R_r arrow.r L_1$], [All matrix units times $z^(-lambda)$, for real $lambda$.],
 [Each node to itself], [The identity.])

Assign both nodes on interval $i$ a positive number $u_i$. At every node $v$ choose two lattices $H_v^+ subset.eq H_v^-$ in its coordinate space. For each arrow $A:v arrow.r w$ require $A H_v^+ subset.eq H_w^-$. The identity arrows impose exactly the stated inclusions. Define
#band[$ delta(u,lambda)=inf_H sum_v u_(i(v)) ell(H_v^(-) slash H_v^(+)), $]
where $i(v)$ is the interval of $v$. The infimum is finite since sufficiently small source lattices and standard target lattices suffice. It is homogeneous in $u$ and increasing in each coordinate in the weak sense.

== From lattices to independent matrix variables
Take integer $u_i$ and a common positive integer multiplier $d$. Replace every arrow by $A ⊗ X_A$ with independent variables in a matrix of size $d u_(i(w)) times d u_(i(v))$. Add all resulting blocks in their respective positions in one square matrix $P_d$, with target nodes indexing the block rows. For a polynomial write $nu$ for the minimum valuation of a coefficient.

For every choice of lattices with basis matrices $B_v^±$, the normalized arrows $(B_w^-)^(-1) A B_v^+$ are integral. Thus the determinant of the normalized pencil has integral coefficients. The determinant changes by the scalar with valuation $d sum_v u_(i(v)) ell(H_v^- slash H_v^+)$. Consequently
$ nu(det P_d)>=-d delta(u,lambda). $
We need equality for some $d$. This type of comparison has a precedent in the degree of a Dieudonné determinant over a rational function field. See #link("https://arxiv.org/abs/1805.11245")[Hirai] for lattice optimization and #link("https://arxiv.org/pdf/2008.11388#page=14")[Hirai and Ikeda, §4] for blow-ups. We give the argument for the present real-valued network.

#pagebreak()
#tag[NONCOMMUTATIVE RANK   /   32]
= Why a common multiplier suffices
Choose lattices approaching the infimum on page 31. The normalized arrows are integral. Pass to the field of sequences on page 28 for this sequence and take their residues, obtaining a family over a field $L$. The original field for this step already has all real values.

#band[*Claim.* With multiplicities $u_i$, the span of the resulting blocks $bar(A) ⊗ X_A$ with arbitrary coefficient matrices over $L$ has no shrunk subspace. That is, the span of the images of every subspace has dimension at least its dimension.]

*Proof.* If there is a shrunk subspace, at each input node $v$ take $S_v$ spanned by its components along the auxiliary coordinates. Enlarge the input to the sum of all $S_v ⊗ L^(u_(i(v)))$. The image span is unchanged by independence of the arrow blocks and the availability of every auxiliary matrix unit. It is the direct sum of $Y_w ⊗ L^(u_(i(w)))$, where $Y_w$ is the sum of all $bar(A) S_v$ entering $w$. Thus
$ sum_v u_(i(v)) dim S_v > sum_w u_(i(w)) dim Y_w. $

Lift bases adapted to these subspaces to changes of the normalized source and target bases, integral invertible on a set in the ultrafilter. All blocks from $S_v$ to the complement of $Y_w$ have strictly positive limiting valuation. For small fixed $epsilon>0$ enlarge the source lattices along the chosen $S_v$ by order $epsilon$ and the target lattices along $Y_w$ by the same order, multiplying the corresponding basis vectors by $z^(-epsilon)$. The only new integrality requirements are on those blocks. They hold simultaneously on a set in the ultrafilter. The strict dimension inequality decreases the cost by a fixed amount along the minimizing sequence, a contradiction. #h(1fr) □

== The external theorem used here
Over an infinite field a square matrix space with no shrunk subspace has a tensor blow-up containing an invertible matrix. This is the full rank equivalence recalled in #link("https://arxiv.org/pdf/1512.03531#page=3")[Ivanyos, Qiao and Subrahmanyam, §1, Definition 1.2 and the paragraph after it]. For finite $L$ pass to its algebraic closure. The largest minimizer argument on page 14 rules out a shrunk subspace over any finite extension, hence over the closure.

#pagebreak()
#tag[THE DETERMINANT IDENTITY   /   33]
= Returning from the cycle to the line
By page 32 there is a common $d$ with a nonzero determinant polynomial on the normalized residue blocks. A further tensor blow-up replaces each auxiliary matrix space by the full space in the multiplied dimensions. Some coefficient therefore has valuation tending to zero in the ultralimit, since determinant coefficients are integer polynomials in the normalized arrow entries. The change of valuation on page 31 gives
#band[$ nu(det P_d)=-d delta(u,lambda). $]

Work over the rational function field in all matrix variables, with the valuation $nu$ on polynomials extended to fractions. Multiplicativity follows by reducing two normalized polynomials and using the domain property. Every variable matrix on an identity loop is integral invertible. Divide each block row by its loop, paying zero valuation. This only replaces the auxiliary matrix on each incoming arrow by another integral matrix.

Eliminating successive identity blocks now gives the determinant of
$ I ± z^(-lambda) C Y' . $
Here $C$ is an integral matrix from the last enlarged space to the first and $Y'$ is the product of all forward blocks. Indeed the equations for the intermediate rows recursively express each unknown by its predecessor, leaving precisely the first equation. This is determinant elimination with unit pivots.

== A large minor of a genuine contraction
Along a diagonal arrow the factor is $D_i ⊗ X$. Its auxiliary part commutes past the diagonal and can be absorbed into a neighbouring auxiliary matrix, or an integral endpoint operation. Each internal vertex contributes $sum_j M_i (j) ⊗ X_j$. Restoring the original integral invertible endpoints gives a contraction $Y$ of page 24, of auxiliary sizes $d u_i$, with entries evaluated over this larger valued field. Thus $Y'$ is obtained from $Y$ by integral endpoint maps.

If $delta(u,lambda)>0$, expansion of the determinant and Cauchy–Binet give an $h>=1$ and an $h$-minor of $Y$ of valuation at most
$ h lambda -d delta(u,lambda). $
Thus the corresponding minor polynomial of the original contraction with independent auxiliary variables over $K$ has a coefficient of at most this valuation. Otherwise integral substitution could not produce the bound. This step removes all dependence on the extension used to choose the chain.

#pagebreak()
#tag[DESCENT   /   34]
= A matrix inequality over the ground field
For a matrix $Y$ over $K$ put $G_lambda (Y)=sum_h (lambda-alpha_h (Y))_+$. This is the maximum of $h lambda$ minus the least valuation of an $h$-minor, allowing $h=0$.

The minor polynomial on page 33 can be evaluated at integral matrices over $K$ with its least coefficient valuation when the residue field is infinite. Indeed factor out a coefficient of least valuation, specialize the nonzero reduction at a nonvanishing point and lift. This gives $G_lambda (Y)>=d delta(u,lambda)$.

== Finite residue fields
In the finite case first specialize the normalized reduction in a finite extension of the residue field of degree $f$. Take a monic polynomial over $O$ lifting an irreducible defining polynomial of degree $f$. Work in its quotient algebra, free of rank $f$ over $O$. Lift the specialization there. Replace each auxiliary scalar by its matrix of multiplication in this algebra. This commutes with all additions and products, so gives a contraction over $K$ with sizes $f d u_i$.

On the selected minor the expanded determinant has valuation $f$ times its least coefficient valuation before specialization. Indeed the determinant of the expanded block is the determinant of multiplication by the original determinant. To verify the identity, triangularize the commuting multiplication matrices over an algebraic closure of $K$ and group by diagonal positions. The normalized determinant reduces to a unit, so its multiplication determinant is a unit. The scalar removed contributes its valuation $f$ times. Hence $G_lambda (Y)>= f d delta(u,lambda)$ for the expanded matrix.

== The lower bound in log value
For every $x$,
$ exp(-s x/W)>=exp(1-s lambda/W) (s/W) (lambda-x)_+. $
This is the tangent estimate at $x=lambda-W/s$. Apply it to the Smith orders and subtract the cost of the auxiliary wires. The common multiplier, including any $f$, cancels. For positive $delta$ this proves
#band[$ D(T)>= W log((exp(1) s/W) delta(u,lambda))-s lambda-sum_i w_i log u_i . $]
The inequality also holds for real positive $u_i$. Round $N u_i$ upward, use monotonicity and homogeneity of $delta$, and let $N$ tend to infinity.

#pagebreak()
#tag[COMBINING THE TESTS   /   35]
= One inequality for all choices of orders <line-combine>
For each $i$ let $C_i$ be the distinct orders on its diagonal $D_i$. In increasing order of $c in C_i$ let $p_i (c)$ be the individual probability of any coordinate of that order, as on page 27. These numbers decrease. They sum to one when counted with the coordinate multiplicities.

Choose a positive number $b$. For each tuple $gamma=(c_1,dots,c_r)$ in $product_i C_i$ set
$ u_i (gamma)=p_i (c_i), quad lambda(gamma)= b+sum_i c_i. $
#band[*Lemma.* If every interior map passes the weighted Hall test, then
$ sum_gamma delta(u(gamma),lambda(gamma))>= b. $]
The different terms in the sum can use completely different lattice systems. This freedom is important when the diagonal matrices have several orders.

== Put the starting and ending conditions in common coordinates
For every tuple choose any feasible lattices of page 31 and keep them separate. Within one tuple write $a$ for the minimum coordinate valuation in its final source lattice $H_(R_r)^+$. The return arrows imply that $H_(L_1)^-$ contains the standard lattice multiplied by a scalar of valuation $a-lambda(gamma)$. Indeed a vector attaining $a$ supplies one coordinate, and every matrix unit is available.

Scale both lattices at $L_i$ by an order
$ lambda(gamma)-a-sum_(j<i)c_j $
and both at $R_i$ by this order minus $c_i$. Denote the results by $H_(gamma,v)^±$. The differences $ell$ at each node are unchanged. In these coordinates
$ H_(gamma,L_1)^- &supset.eq (O')^(n_1), quad H_(gamma,R_r)^+ subset.eq z^b (O')^(n_r), \
 z^(-c_i) D_i H_(gamma,L_i)^+ &subset.eq H_(gamma,R_i)^-, quad
 M_i (j)H_(gamma,R_i)^+ subset.eq H_(gamma,L_(i+1))^- . $
Only the valuations of the scalars matter, since unit multiples give the same lattice. The next step combines tuples by taking sums over earlier choices and intersections over later choices.

#pagebreak()
#tag[THE LATTICE CONSTRUCTION   /   36]
= Keep the possible continuations together
Set $A_1=(O')^(n_1)$. At step $i$ write each tuple as $gamma=(sigma,c,tau)$ with $sigma$ the previous choices and $tau$ the remaining ones. Empty prefixes or suffixes have one possibility. For $v=L_i,R_i$ define
$ P_(v,c,tau)^± = sum_sigma H_((sigma,c,tau),v)^±. $
Maintain $A_i subset.eq P_(L_i,c,tau)^-$ for every continuation $(c,tau)$. This holds at the start by page 35.

Form the following lattices for each $c in C_i$ and their indicated sum
$ B_(i c) &= A_i ∩ (⋂_tau P_(L_i,c,tau)^+), \
 U_(i c) &= z^(-c) D_i B_(i c), \
 V_(i c) &= U_(i c) ∩ (⋂_tau P_(R_i,c,tau)^+), \
 Y_i &= sum_(c in C_i) V_(i c). $
The last sum is taken once per step. We have $U_(i c) subset.eq P_(R_i,c,tau)^-$ for each $tau$ by the diagonal inclusions. If $i<r$ set
$ A_(i+1) = sum_j M_i (j) Y_i. $
This is a full lattice because the images span by the cut ranks. For a fixed suffix $tau$, each term from $V_(i c)$ maps into the sum of the next target lattices over $sigma$ with this $c,tau$. Summing also over $c$ proves the maintained inclusion at $i+1$. At the end $Y_r subset.eq z^b (O')^(n_r)$.

== How much can the intersections lose?
Put $e_(i c)=ell(A_i slash B_(i c))+ell(U_(i c) slash V_(i c))$. The sum and intersection inequalities on page 30 imply
#band[$ e_(i c)<=sum_(gamma:c_i=c) sum_(v in {L_i,R_i}) ell(H_(gamma,v)^- slash H_(gamma,v)^+). $]
Indeed for each $tau$, moving from the sum of targets to the sum of sources costs at most the sum of the individual differences. Restricting to a lattice already inside the target and intersecting the resulting conditions over $tau$ gives the stated bound. This estimates the loss separately for each order.

#pagebreak()
#tag[TELESCOPING THE WEIGHTS   /   37]
= Recovering the prescribed probabilities
At a real level $x$ put
$ g_(i c)(x)=dim A_i [x]-dim B_(i c)[x]+dim U_(i c)[x]-dim V_(i c)[x]. $
These functions are nonnegative and have integrals $e_(i c)$. Write $E_c$ for the coordinates on interval $i$ of order at most $c$. The diagonal projection inequality on page 30 gives
#band[$ dim (Y_i [x] ∩ E_c)>=dim "pr"_(E_c) A_i [x]-g_(i c)(x). $]
Indeed projecting $B_(i c)[x]$ loses at most the first dimension difference from the projected $A_i [x]$. The projected dimension is bounded by the intersection dimension for $U_(i c)[x]$. Passing to $V_(i c)[x]$ loses at most the second difference, and $Y_i$ contains this lattice.

Let $Delta p_i (c)$ be $p_i (c)$ minus the next smaller weight, taking zero beyond the last. Multiply the inequality by $Delta p_i (c)$ and sum over $c$. Greedy coordinate selection in decreasing weight order counts projected dimensions on the right. In increasing weight order it counts intersection dimensions on the left, by subtracting the projection onto the complementary suffix from the total dimension. Thus
$ (p_i)_- (Y_i [x]) >= (p_i)_+ (A_i [x])-sum_c p_i (c) g_(i c)(x). $
We used $0<=Delta p_i (c)<=p_i (c)$ for the error.

The reductions of the $M_i (j)$ send $Y_i [x]$ into $A_(i+1)[x]$ by integrality. Hence the weighted Hall condition gives
$ (p_(i+1))_+ (A_(i+1)[x])>=(p_i)_- (Y_i [x]). $
For $0<=x<b$ the starting space is full and the last one is zero. Summing over all intervals therefore gives $1<=sum_(i,c) p_i (c)g_(i c)(x)$. Integrate over this range and use nonnegativity outside it to obtain
$ b<=sum_(i,c) p_i (c)e_(i c). $
Insert page 36 and take separate infima over the finitely many lattice systems. This proves the lemma on page 35. #h(1fr) □

#pagebreak()
#tag[THE MATCHING BOUND   /   38]
= The cost of the entire chain
Let $N=product_i abs(C_i)$ be the number of tuples on page 35. Choose $b=W/s$. For some tuple $gamma$ the quantity $delta(u(gamma),lambda(gamma))$ is at least $b/N$. Substitution on page 34 yields
$ D(T)&>=W(1-log N)-s(b+sum_i c_i)-sum_i w_i log p_i (c_i) \
 &=sum_i Phi_i (d_i)-W log N. $
The second equality uses $-w_i log p_i (c_i)=s c_i+Phi_i (d_i)$ at each coordinate. This explains why the individual probabilities, rather than the total probabilities of the groups, enter the choice of auxiliary sizes.

== Use the same factorization for every power
For the chain on page 29, tensor the diagonal matrices and the local arrays with themselves $k$ times. The new probabilities are products. The weighted Hall property persists by page 12. The number of distinct diagonal orders on interval $i$ is bounded by the number of types of $k$ letters from its $n_i$ coordinates. The cost on that interval multiplies by $k$. Applying the preceding bound proves
#band[$ k F(T)-W log B_k <= D(T^(⊗ k)) <= F(T^(⊗ k)) <= k F(T), $
$ F(T)=lim_(k arrow.r infinity) D(T^(⊗ k))/k . $]
The proof of the lower bound works for any exact chain over a valued extension with all real values, the indicated local tests and minimal dimensions, since page 33 returns to the original tensor. Thus any such chain gives the optimum. In particular the test on page 27 certifies optimality of any trial in the discrete and trivial cases using the extension on page 26.

== Two consequences
Every proposed functional lies between these bounds per copy. This proves uniqueness on each fixed list once existence is shown. Moreover $F$ is monotone under integral restrictions by the limit formula, and additive under products by superadditivity of $D$ and subadditivity of $F$. For an arbitrary valued extension of $K$, $D$ cannot decrease and $F$ cannot increase since every old trial is still available. Apply the limit formula over both fields to obtain exact invariance.

#pagebreak()
#tag[DIRECT SUMS   /   39]
= Exactly the prescribed width
At a fixed list of sites the common diagonal on $h$ labels has $F=W log h$. Contract the interior indices with ones for the lower bound. For the upper bound every cut has rank $h$ and coordinate matching at the interior sites is integral with zero potentials. Single intervals follow from Smith reduction.

For two nonzero tensors $T,T'$ on that list choose trials as on page 23. Translate the potentials at successive sites oppositely as on page 26 so that on each interval $Phi_i (d_i)/w_i$ equals the total cost divided by $W$. This is possible since all changes of the interval costs with zero sum are generated by changes at consecutive pairs. Do so separately for the two tensors. Direct sums of the local matrices then give a trial for the disjoint sum on all sites. Ranks add on every cut, and endpoint reductions can be performed blockwise. The two exponential sums on each interval add. Consequently
$ F(T ⊕ T')<=W log(exp(F(T)/W)+exp(F(T')/W)). $

For the reverse inequality take the $k$th power and retain the blocks using $T$ exactly $j$ times. This is a restriction since the summand label occurs at each site. Permute factors within each retained block. The result is a product of the common diagonal of size $binom(k,j)$ with the individual powers. Additivity and monotonicity give
$ k F(T ⊕ T')>=W log binom(k,j)+j F(T)+(k-j)F(T'). $
Use the maximum term in the binomial expansion, losing at most $W log(k+1)$ before division by $k$. The two bounds agree. Zero summands can be deleted by integral equivalence. This proves the direct sum law on the full list.

== Missing sites
A tensor may have a one-dimensional leg at some sites in the list. To use a direct sum on a smaller list one needs the same value before and after deleting those sites. Likewise products must be computed on a common refinement of two lists. These are genuine consistency conditions. We check them next, using the base change just proved.

#pagebreak()
#tag[CONSISTENCY   /   40]
= Inserting an unused point
By page 38 work over a field with value group $RR$. One may compute $F$ by the infimum of the sum of the interval matrix values in exact chains with invertible interval matrices and integral local arrays. Indeed page 24 gives diagonal chains from all trials, and Smith reduction gives the converse as on page 28. For a single interval this is the ordinary matrix description.

== Subdividing an interval
Replace an interval of length $w$ by two of lengths $u,v'$ summing to $w$. Its two new cut ranks are the old rank. In a diagonal chain split every order $d$ into $u d/w$ and $v'd/w$, factoring the original scalar exactly. Put an identity at the inserted point. The sum of the new costs equals the old one. Conversely, with a one-dimensional physical leg, the inserted map is a single square integral matrix. It is invertible over the field by the cut rank. Multiply the two interval matrices through it. The cost of this single matrix is at most their total by page 8 with weights $u/w,v'/w$ and scale $s/w$. Taking infima proves equality.

== Extending at an endpoint
A new outside interval has rank one. Insert the scalar one and turn the old endpoint change into an integral map at the old point. Conversely consider insertion on the left. In a reduced old endpoint format the new interior array there is a square matrix from the physical coordinates to the first old cut, since that cut has rank equal to the reduced physical dimension. It is integral and invertible over the field. Absorb it and the outside scalar into the first old interval matrix, leaving an identity at the old endpoint. The matrix value increases by at most the value of the scalar by integral monotonicity. Reflection gives the other end.

An array at only one occupied point is integrally equivalent to a scalar of least entry valuation. A scalar on any nonempty list has the prescribed value, by a single contraction and a rank-one chain. At width zero use the maximum directly. The zero tensor is handled by $-infinity$.

#band[All finite lists therefore agree on overlaps. Use their union for a product and the chosen summation set for a direct sum. Pages 38–39 prove the three rules, completing the line theorem. #h(1fr) □]

#pagebreak()
#tag[THE ENTROPY FORMULA   /   41]
= Distributions on paths <line-support>
Fix matrices in the factorization on page 23, and let
$ c_i (k,h)=min_j v(A_i (j)_(h k)). $
Join coordinate $k$ in interval $i$ to $h$ in the next interval when this cost is finite. A path chooses one coordinate $h_i$ per interval, with all successive pairs joined. Write $C(h)=sum_(i<r)c_i (h_i,h_(i+1))$. For $r>=2$ the line theorem has the equivalent form
#band[$ Pi(T)=inf_"factorizations" max_"path laws" (sum_i w_i H(p_i) -s 𝔼 C(h)), $]
where $p_i$ are the marginal laws of the interval coordinates. At trivial valuation this uses only the support of the intermediate maps and the allowed changes of bases.

*Proof.* At fixed matrices, the feasible set of total orders is a closed polyhedron by linear elimination. The gauge and bounds on page 26 give an optimum. Differentiate with respect to the two free lists $rho_i$ and $l_(i+1)$ at each interior site. As on page 9 the negative gradient divided by $s$ is a nonnegative combination of active constraint normals. This gives a coupling of the two Gibbs distributions $p_i,p_(i+1)$ on the tight pairs. They are the same distributions on a shared interval, since the derivatives in the two incident lists use its total order.

Successive couplings give a joint law by starting at $p_1$ and using the conditional transitions. On its paths the sum of the costs equals the sum of the total orders. Thus equality holds in the entropy bound. Conversely for any path law the path cost is at least this sum, and the Gibbs inequality on every interval gives the upper bound by the trial cost. Taking the infimum proves the formula. #h(1fr) □

== A distinction between the two tests
A coupling of the coordinate measures checks optimality for fixed matrices. It sees zero entries only in those coordinates. The subspace test on page 27 permits a further change of bases. It checks all simultaneously vanishing rectangles after such changes, including cancellations in leading coefficients.

#pagebreak()
#tag[MOVING THE SITES   /   42]
= Convexity in the gaps and the scale <line-convex>
Fix the ordered factors of a nonzero tensor $T$. For $w_i>=0$ allow consecutive sites to coincide, grouping their legs. Put $W=sum_i w_i$. When $W>0$ write $Pi_(w,s)$ for the line value. Let $T^(i)$ be the matrix across cut $i$ in the original list.

#band[*Cut inequality.*
$ Pi_(w,s)(T)<=sum_i w_i/W L_W (T^(i)). $
The function of $(w,s)$ is convex and positively homogeneous for $s>0$. With fixed $W,s$ it is continuous on the closed simplex of interval lengths.]

*Proof.* For positive gaps page 38 writes $Pi$ as a supremum over powers and contractions of
$ 1/k (W log sum_h exp(-s alpha_h (Y)/W)-sum_i w_i log u_i). $
Indeed every trial is a lower bound and the limit recovers $Pi$. Here $Y$ is the contracted matrix of a power. Each expression is convex by the perspective of log sum exp, or by maximizing the affine expression $W H(p)-s sum_h p_h alpha_h (Y)$ before subtracting the wire costs. All are positively homogeneous.

If a leg of dimension $m$ moves by distance $d$, the absolute change in value is at most $d log m$. Attach an identity wire of size $m$, contract at the old location and keep the copy at the new one. The reverse move gives the other bound. Thus the expression extends continuously in the gaps, including coalescence. Joint convexity extends by taking limits. Homogeneity also follows directly by rescaling the formula on page 23.

At a vertex of the simplex all but one gap vanish and the tensor is exactly the corresponding matrix at distance $W$. Convexity gives the cut inequality. #h(1fr) □

The bound charges the valuation loss once, as is already necessary for a scalar. With the trivial valuation it says that the exponential of $Pi/W$ is at most the weighted geometric mean of the flattening ranks. The next result characterizes the entire functional using only a small set of inputs.

#pagebreak()
#tag[WIRE PRICES   /   43]
= Equality in the cost of a shared label <wire-rigidity>
Fix $r+1>=2$ ordered parties, $W>0$ and $s>0$. Consider a finite log value $f$ on nonzero tensors, $-infinity$ on zero, additive on products with scalar rule $-s v$, monotone under integral maps, with $exp(f/W)$ additive on disjoint sums at *all parties*. No sum law on a proper subset is required. For a wire $E_i (m)$ of size $m$ on adjacent parties $i-1,i$, put $w_i=f(E_i (2))/log 2$.

#band[*Rigidity theorem.* Always $w_i>=0$ and $sum_i w_i>=W$. In the equality case $f=Pi_(w,s)$ on every tensor, with zero gaps interpreted by grouping. Thus the possible functionals attaining the least total adjacent wire cost are parametrized by the closed simplex $sum_i w_i=W$.]

*Proof.* Wires restrict to a unit scalar, multiply sizes under products and restrict to smaller sizes. Squeezing powers of $m$ between consecutive powers of two gives $f(E_i (m))=w_i log m$. Joining the wires and matching the adjacent labels at each interior site produces a common diagonal of size $m$ with value $W log m$. This proves the first bounds.

Suppose there is equality and all gaps are positive. The wire on the two extreme parties costs at most $W log m$ by contracting the intermediate indices of the path. We show equality by closing the path into a cycle. For $r=1$ this is immediate.

== A coordinate restriction of the cycle
For each $N$ put one independent label in $0,dots,N-1$ on every edge of the cycle. Write $y_1,dots,y_(r+1)$ for these labels in cyclic order. Choose a set $D subset.eq {0,dots,floor(N/(2 r))}$ for which the equation $d_1+dots+d_r=r d$ in $D$ forces equality of all entries. Keep exactly the successive pairs with $y_(i+1)-y_i in D$ at the first $r$ junctions and $y_(r+1)-y_1 in r D$ at the last, where $r D={r d:d in D}$.

Every surviving labelling is an arithmetic progression. Each local pair determines its first label and step. Thus coordinate deletion and permutation give a common diagonal of size at least $floor(N/2) abs(D)$.

#pagebreak()
#tag[RIGIDITY   /   44]
= From the end wire to every tensor
For the construction on page 43 take $N=2r (r m)^h$. Use base $r m$ and $h$ digits in $0,dots,m-1$. Among the digit vectors of equal squared norm take a largest class, of size at least $m^h/(1+h m^2)$. There are no carries in the equation. A vector on a Euclidean sphere cannot be the average of others on that sphere unless all agree. Taking $m=h$ tending to infinity gives $abs(D)=N^(1-o(1))$. This is the cycle case of the distillation phenomenon studied by #link("https://arxiv.org/abs/1603.03964")[Vrana and Christandl], with a coordinate proof valid for every valuation.

If the extreme wire costs $c log N$, the cycle has value $(W+c)log N$. The diagonal restriction gives $W+c>=2W$ in the limit. Hence $c=W$.

== Matrices without interior labels
Every endpoint matrix $A$ therefore has $f(A)=L_W (A)$. To see this without a two-site sum law, reduce to Smith form and take powers. Each diagonal type of $k$ copies has common order $d$ and multiplicity $m$, so has value $W log m-s d$ by integral unit changes. The largest such term bounds $k f(A)$ below by projection. Folding a disjoint sum with labels on *all* parties bounds it above by the log sum at width $W$, which is exactly $k L_W (A)$. The difference is at most $W$ times the log of the polynomial number of types.

The lower contraction bound on page 24 now applies to $f$. The upper argument on page 25 uses only adjacent wires and full sums. Hence page 38 gives equality on every tensor.

== Zero gaps
Transport any leg along a zero-cost wire by attaching a wire and contracting. This works in both directions and permits grouping the parties connected by zero gaps. On representatives, the induced functional still has the full sum rule. The extra copies of each summand label at omitted parties can be moved freely to a representative and inserted or deleted there by integral maps, since the representative itself carries the label. The remaining adjacent costs are unchanged. Their positive sum is $W$, so the result just proved applies to the shorter list. Conversely grouping gives a functional with the requested laws by page 40. #h(1fr) □

#pagebreak()
#tag[IDENTIFICATION WITH EXISTING THEORY   /   45]
= The spectrum below the cut bound <line-quantum>
Fix any $w_i>=0$ with $sum w_i=W>0$. Among functionals as on page 43 consider the pointwise upper bound
$ f(T)<=sum_i w_i/W L_W (T^(i)). $
#band[*Corollary.* Exactly one such functional obeys this bound. It suffices to test the bound on the $r$ adjacent binary wires. Over $CC$ with the trivial valuation, $exp(Pi_(w,s)/W)$ equals the upper quantum functional for the consecutive cuts with probabilities $w_i/W$.]

*Proof.* The line functional obeys the bound by page 42. Each adjacent binary wire crosses exactly one cut. Its bound is $w_i log 2$. The sum of these bounds is the least possible total, so equality holds for every wire. Pages 43–44 prove uniqueness.

For a trivial valuation, exponentiating $f/W$ gives a spectral point. Conversely a spectral point is positive on each nonzero tensor by restriction to a nonzero scalar and fits the hypotheses after taking $W$ times its log. The bound becomes
$ exp(f(T)/W)<= product_i "rank"(T^(i))^(w_i/W). $
The cuts are pairwise noncrossing because their left parts are nested. By #link("https://arxiv.org/pdf/2611.34664#page=12")[Vrana and Zuiddam, Theorem 1.9], the complex upper quantum functional of #link("https://arxiv.org/pdf/1709.07851#page=18")[Christandl, Vrana and Zuiddam, Definition 3.3] is a spectral point below this bound. Uniqueness proves the identification. #h(1fr) □

== What the comparison adds
The cited theorem gives the *largest* spectral point under the geometric mean bound for arbitrary noncrossing cut families over $CC$. For a chain there is just one point under the bound. The construction on pages 23–40 works in every characteristic, admits nontrivial valuations and gives a formula using the intermediate spaces of one tensor. The entropy formulation is on page 41. No identification with a lower quantum functional is required.

The order of parties matters. A general noncrossing family can branch, so it need not be the successive cuts of any ordering. The argument through the diagonal matrices uses this ordering throughout.

#pagebreak()
#part[III   /   The intrinsic lattices of a placed tensor][CANONICAL LATTICES   /   46]
= What does the optimum select? <canonical>
A number alone need not specify the object being measured. The line theorem in fact selects lattices in vector spaces defined by the tensor. At a multiplication map these lattices become fractional ideals.

Fix a nonzero tensor $T$ at $r+1>=2$ sites with positive gaps $w_i$, scale $s>0$ and span $W$. Work over a valued extension providing all real values and an optimal chain as on page 29. Denote its valuation ring by $R$. On each leg use its given coordinate lattice. The notation $z^c$ means any scalar of order $c$.

== The space at a cut
At cut $i$ contract $T$ against all covectors on the sites to its left, obtaining a space $V_i$ of suffix tensors of dimension $n_i$. It has two distinguished lattices.
+ $X_i$ is the image of the integral covectors on the left.
+ $Y_i$ is the intersection with the coordinate lattice of the suffix.

They are full free lattices by Smith reduction of the flattening. For $i<r$, contraction on the next physical leg by its $j$th coordinate gives a map $M_i (j):V_i arrow.r V_(i+1)$. In particular $sum_j M_i (j) X_i=X_(i+1)$ and $M_i (j)Y_i subset.eq Y_(i+1)$.

For lattices $P,Q$ in the same space let $alpha(P,Q)$ be the Smith orders of the identity from $P$ to $Q$, allowing negative orders. Put
$ L_w (P,Q)=w log sum_h exp(-s alpha_h (P,Q)/w). $
In particular $L_W (X_i,Y_i)$ is the matrix value of the $i$th flattening, since passing to the image and its saturation removes only zero directions.

#band[*Canonical lattice theorem.* Minimize $sum_i L_(w_i)(P_i,Q_i)$ under
$ P_1=X_1, quad Q_r=Y_r, quad M_i (j)Q_i subset.eq P_(i+1) quad (i<r). $
The minimum is $Pi(T)$. The minimizing lattices are unique up to simultaneously scaling each pair $Q_i,P_(i+1)$ by one common scalar, independently at each internal site.]

#pagebreak()
#tag[FACTORIZATION WITHOUT CHOSEN BASES   /   47]
= The same problem in the cut spaces
For any feasible family on page 46 choose bases of $P_i,Q_i$. The identity from $P_i$ to $Q_i$ supplies the interval matrix. The next local map is integral in the bases of $Q_i,P_(i+1)$. The first site maps onto $X_1$ and the last embeds $Y_r$ as a direct summand in the coordinate lattice. In reduced endpoint format these two maps are integral invertible. Composing on a fixed sequence of physical indices reproduces $T$ by the definition of suffix contraction. Thus the proposed minimum is at least $Pi(T)$.

Conversely take an exact chain from page 29. At each cut evaluate the remaining part of the chain on vectors immediately before and after the interval matrix. Both maps to suffix tensors have image containing $V_i$, since contracting any prefix supplies such a vector. Their domain dimension is $n_i$, so they identify both copies of the intermediate space with $V_i$. Transport the two coordinate lattices by these identifications. The identity between the transported spaces has the given interval matrix. Integral local maps give all the constraints and the endpoint lattices are exactly $X_1,Y_r$. This proves attainment and the value formula.

== Every incident inclusion is tight as a family
Shrinking the source or enlarging the target decreases the matrix cost strictly for a proper lattice inclusion. Indeed Cauchy–Binet weakly increases all partial sums of the increasing Smith orders, with strict increase for the determinant. The integral comparison on page 8 is then strict on an interval of thresholds. The argument works for real valuations.

At every minimum it follows that
#band[$ P_(i+1)=sum_j M_i (j)Q_i, quad
Q_i= {x in V_i: M_i (j)x in P_(i+1) " for all " j}. $]
The first right side is a lattice since the images span by construction. The second is a lattice by Smith reduction of the stacked injective map. Replacing either variable by its indicated bound preserves feasibility and improves a proper inclusion. This explains the role of the whole family of maps, even when individual maps have very small rank.

#pagebreak()
#tag[INTERPOLATING LATTICES   /   48]
= A strict convexity calculation
Two full lattices $P^0,P^1$ in a space admit a common diagonalizing basis. In that basis interpolate their exponents affinely to obtain $P^t$ for $0<=t<=1$. The result is independent of the chosen common basis. Indeed any map respecting a pair of inclusions at the endpoints respects their interpolations by the entrywise valuation inequalities in the two pairs of bases. Apply this to the identity in both directions. This also proves that admissible families on page 46 stay admissible under interpolation.

These segments are the usual interpolation of diagonalizable nonarchimedean norms. For the background on simultaneous diagonalization see #link("https://arxiv.org/pdf/1805.01016#page=11")[Boucksom and Eriksson, Proposition 1.14]. Here Smith reduction suffices.

#band[*Lemma.* For a fixed $w>0$,
$ L_w (P^t,Q^t)<=(1-t)L_w (P^0,Q^0)+t L_w (P^1,Q^1). $
If $0<t<1$, equality and homothety of $P^0,P^1$ imply homothety of $Q^0,Q^1$.]

*Proof.* In the common bases on the two sides a fixed change matrix receives affine order shifts on rows and columns. The least order of a nonzero minor of size $j$ is a minimum of affine functions, hence concave. Thus the Smith partial sums at $t$ dominate those of the entrywise interpolation of the two sorted lists. Page 8 bounds the exponential sum by the one for this interpolated list. Hölder gives the displayed inequality.

Equality requires equality of all partial sums, since the integrals of the positive parts detect the entire ordered list under this comparison. Equality in Hölder then requires the two endpoint lists to differ by one constant.

Remove any uniform shift of the first lattice linearly in $t$, making $P$ fixed. At the interior point choose a nested family of minimizing minors by pivoting successively at least valuation. The original prefix minors in these row and column orders are the products of the corresponding pivots by elimination. Their affine orders agree at the interior point with the chord of the partial sums, and dominate it everywhere. Thus they agree throughout. Consecutive differences of their slopes are the negatives of the individual row shifts. They are all equal, proving the homothety. #h(1fr) □

#pagebreak()
#tag[UNIQUENESS   /   49]
= A canonical point at every cut
Between two minimizing chains interpolate each lattice. The sum of the costs cannot fall below the minimum. Equality in convexity must therefore hold on each interval. Starting with the fixed lattice $P_1=X_1$, page 48 gives homothety of the two first output lattices $Q_1$. The image formula on page 47 transfers the same scalar to $P_2$. Continue by induction.

Conversely scaling $Q_i,P_(i+1)$ together by order $c$ adds $s c$ to one cost and subtracts $s c$ from the next. The constraints are unchanged. This proves the theorem on page 46. #h(1fr) □

== Three consequences of uniqueness
Choose determinant order zero for $Q_i$ relative to $Y_i$ at each interior site. This fixes the representatives over a field with all real values.

+ An integral equivalence by invertible changes of the physical coordinates carries the optimal lattices to the optimal lattices. It identifies the cut spaces, their two reference lattices and the integral spans of the local maps. Thus all integral symmetries of the input preserve the normalized solution.
+ On a product with corresponding sites grouped the optimal lattices are the tensor products of the two optimal families. The cut spaces and their endpoint lattices are products by Smith reduction. The product family is feasible, its costs add and the line theorem gives equality. Determinant normalization is preserved.
+ In any further valued extension the extended lattices remain optimal by page 38, hence are again the unique normalized solution.

== A probability on each interval
Write $alpha_(i h)$ for the relative Smith orders of the minimizing pair $P_i,Q_i$. The normalized probabilities
#band[$ p_(i h)=frac(exp(-s alpha_(i h)/w_i),sum_j exp(-s alpha_(i j)/w_i)) $]
are defined up to permutation without fixing any scalar representatives. They multiply on products. Below we identify their entropy as the derivative with respect to the corresponding gap. First we verify that the optimal filtrations themselves have a meaning on the original field even if the infimum there is approached by many different bases.

#pagebreak()
#tag[STABILITY   /   50]
= A quantitative midpoint test <line-gap>
For lattices $Q^0,Q^1$ let $d$ be the spread of their relative Smith orders. This is the difference of the largest and smallest orders of the second lattice in a common basis of the first. It vanishes exactly for homothety. Fix $P$ and abbreviate $L=L_w$. At the midpoint $Q^*$ let $m$ be the smallest probability of the orders of $(P,Q^*)$ as on page 49. Then
#band[$ frac(L(P,Q^0)+L(P,Q^1),2)-L(P,Q^*) >=
 frac(w,2) log(1+4m^2 sinh^2 (s d/(4w))). $]

*Proof.* In the row basis diagonalizing the two targets, choose Smith pivots of the matrix at the midpoint. Record the row order. Process these rows consecutively using only integral column operations. Within each row pick a least residual entry and clear that row to its right. This realizes the successive Smith pivot orders. Indeed clearing the pivot column below by row operations would not change the remaining rectangle, since the entries to the right have already been cleared.

Keep these same column operations at both endpoints. The change from the midpoint merely rescales rows. The triangular diagonal orders there are the midpoint orders shifted by $±h_j/2$, where $h_j$ are the row shifts between the endpoints, indexed by the chosen row order. Every subset of the diagonal gives a triangular minor. The matrix cost is therefore at least the log sum calculated with those diagonal orders, by page 8.

Let $r_j$ be the midpoint probabilities. Exponentiating twice the left side divided by $w$ gives at least
$ (sum_j r_j exp(s h_j/(2w))) (sum_j r_j exp(-s h_j/(2w))). $
The product is one plus
$ 4 sum_(j<k) r_j r_k sinh^2 (s(h_j-h_k)/(4w)). $
Keep one pair of extreme shifts if $d>0$. The case $d=0$ follows by convexity. #h(1fr) □

The estimate is uniform when the interval orders have bounded spread, since then the minimum probability is bounded away from zero.

#pagebreak()
#tag[THE ORIGINAL FIELD   /   51]
= Descent as filtrations
Take any minimizing sequence of trials of page 23 over the original field. Realize it in an extension containing a minimizing chain and all real values. Impose the image equalities $P_(i+1)=sum_j M_i (j)Q_i$ by shrinking the incoming lattices where necessary. This can only decrease the cost. Normalize the $Q_i$ as on page 49.

For a lattice $Q$ put $lambda_Q (v)=sup {x:v in z^x Q}$ for $v!=0$. In a lattice basis this is the minimum coordinate valuation. Uniform differences of these functions are bounded by $epsilon$ exactly when each lattice lies between the shifts by orders $±epsilon$ of the other. Changing either argument of an interval cost by this amount changes the cost by at most $s epsilon$ by inclusion.

#band[*Stability.* The normalized lattices of the sequence converge to the canonical ones in this uniform distance. Their restrictions to the original cut spaces give canonical real filtrations over the original field.]

*Proof.* Interpolate each trial with the optimum. The sum of the midpoint deficits tends to zero by feasibility and minimality. Each deficit is nonnegative. The interval order spreads are bounded by page 26, applied to Smith factorizations and allowing scalar translations.

At the first interval the source is fixed. The midpoint cost is bounded above by convexity and the sum of its orders is bounded, by determinant normalization. Thus the midpoint orders are bounded, so page 50 forces the target spread relative to the optimum to tend to zero. The determinant normalization then bounds the uniform distance by that spread.

The image equality transfers the same distance bound to the next source by inclusion. Replacing this source by its limit in the endpoint and midpoint costs changes them by a quantity tending to zero, since interpolation halves the distance along a segment. The same argument now applies at this interval. Induct through the chain.

Finally a trial over the original field uses bases over that field and real shifts. The two adjacent lattices in these bases are given by the respective coordinate orders $l_(i h)$ and $-rho_(i h)$. Their functions on original vectors depend only on the valuations of coordinates and the shifts. Image sums and determinant normalization likewise use valuations of minors of these scaled columns. Hence the limits on original vectors are independent of the realizing extension. #h(1fr) □

#pagebreak()
#tag[FIRST VARIATIONS   /   52]
= The information in a derivative <line-derivative>
Keep $T$ and the ordered factors fixed. Vary the positive gaps and scale. At any point take a minimizing family and its interval probabilities from page 49.

#band[*Derivative theorem.* The log value is continuously differentiable on this open cone. Its derivatives are
$ partial_(w_i) Pi = H(p_i), quad partial_s Pi =-sum_i sum_h p_(i h) alpha_(i h). $]
The second sum is invariant under the allowed translations, which cancel between neighbours. The formulas involve only the orders of one minimizing family.

*Proof.* The line value is convex by page 42. Keeping the current optimal lattices fixed gives a smooth upper bound on the whole cone that is exact at the given point. Every subgradient of the convex value there must equal the gradient of that upper bound, by taking directional derivatives of both signs. Equivalently, the upper expansion in a displacement and the one in its negative bound the value on both sides by midpoint convexity. Differentiate the log sums to obtain the display.

== Uniform control even when the optimizing bases change
For fixed lattices the second differential in a direction $(h_1,dots,h_r,k)$ is
$ sum_i frac("Var"_(p_i)(alpha_i),w_i) (k-s h_i/w_i)^2. $
Here $k$ is the scale displacement. In particular
$ "Var"_(p_i)(alpha_i)=(w_i/s)^2 "Var"_(p_i)(log p_i)
 <=(w_i/s)^2 4 n_i / exp(2), $
since $x log^2 x<=4/exp(2)$ on the probability interval. On every closed box inside the cone the second differentials are therefore bounded above by $C$ times the squared Euclidean norm for a common constant $C$.

At two points $x,y$ in the box we have
$ 0<=Pi(y)-Pi(x)-nabla Pi(x) dot (y-x)<=C norm(y-x)^2/2 . $
Use the fixed minimizing family at $x$ for the upper bound. Each partial derivative is a locally uniform limit of continuous difference quotients. This proves the stated continuity. The same estimate gives a quantitative test for a nearly optimal contraction.

#pagebreak()
#tag[NEARLY OPTIMAL CONTRACTIONS   /   53]
= Reading entropy at the endpoints
Let a trial on $k$ copies use wire sizes $u_i$ and give a nonzero endpoint matrix $Y$ as on page 24. Give its finite Smith orders $beta_h$ probabilities $q_h$ proportional to $exp(-s beta_h/W)$. Define
$ B=1/k (L_W (Y)-sum_i w_i log u_i), quad epsilon=Pi(T)-B. $
Both quantities depend on the placement and scale. Here we fix the contraction itself. By pages 24 and 38, $B$ is a convex lower bound for all positive parameters.

#band[*Convergence.* For any sequence with $epsilon arrow.r 0$ at a fixed point,
$ (H(q)-log u_i)/k &arrow.r H(p_i) quad "for each" i, \
 (sum_h q_h beta_h)/k &arrow.r sum_i sum_h p_(i h) alpha_(i h). $]
For any coordinate the absolute error is at most $epsilon/t+C t/2$ whenever both displacements by $±t$ lie in the box of page 52.

*Proof.* The gradient of the lower bound has the two displayed left sides as its components, with a minus sign in the scale component. Its tangent plane lies below the line value. Compare it at the two displacements with the upper Taylor estimate on page 52 and divide by $t$. Let $t$ decrease to zero after taking the limit, or choose $t=sqrt(2epsilon/C)$ when $C,epsilon>0$ and the displacements fit. #h(1fr) □

== No choice of a preferred decoder
The estimate applies regardless of the auxiliary dimensions or any symmetries of the chosen matrices. Page 38 permits errors of size $O(log(k+1)/k)$, up to arbitrary approximation of the supremum. Thus the normalized entropy differences can be recovered with error $O(sqrt(log(k+1)/k))$ on compact parameter boxes in the interior.

Two immediate checks are $0<=partial_(w_i) Pi<=log n_i$ and
$ Pi=sum_i w_i H(p_i)-s sum_(i,h)p_(i h)alpha_(i h). $
The second identity is homogeneity. A single optimum gives the value and every first variation, even when its coordinates are not specified by the input.

#pagebreak()
#tag[THE EQUALITY PROBLEM   /   54]
= When do the flattenings suffice? <cut-equality>
The upper bound on page 42 uses only the flattenings at successive cuts. There is a test for equality that depends on neither the positive gaps nor the scale.

In bases of $Y_i$ write $X_i$ diagonally, with orders $lambda_(i h)$. These are the finite Smith orders of the $i$th flattening. Let $m_i (c)$ be the multiplicity of order $c$ there. In the matrices $M_i (j)$ of page 46 keep the block from order $c$ to order $c$ and reduce its entries. Write $cal(M)_(i c)$ for their span over the residue field. All the bases for this calculation may be taken over the original field.

#band[*Equality theorem.* For $r>=2$ and all gaps positive,
$ Pi(T)=sum_i (w_i/W) L_W (T^(i)) $
if and only if both conditions hold.
+ The proportions $m_i (c)/n_i$ are independent of $i$ at every order $c$.
+ For each adjacent pair and each occurring order,
$ frac(dim S,m_i (c)) <= frac(dim(cal(M)_(i c) S),m_(i+1)(c)) $
for every subspace $S$ of the corresponding input block.]

Thus equality at one interior placement and scale gives equality at all of them. A failure gives strict inequality throughout the interior.

== A simultaneous trial for the cut bound
Let $t_i=(w_1+dots+w_i)/W$ with $t_0=0$. On each cut interpolate from $X_i$ to $Y_i$ with the same time coordinate, writing $J_i (t)$ for the lattice with orders $(1-t)lambda_(i h)$ in the chosen basis. Then
$ P_i=J_i (t_(i-1)), quad Q_i=J_i (t_i) $
is feasible. Each local map satisfies the inclusions at both times zero and one, hence at every intermediate time by page 48. The relative orders on interval $i$ are $w_i lambda_(i h)/W$. The total cost is precisely the right side of the proposed equality. This gives a direct proof of the cut bound and specifies a candidate optimizer.

#pagebreak()
#tag[THE LEADING MAPS   /   55]
= Why only equal orders interact
For an entry of a local map from order $c$ to order $c'$ let its valuation be $h$. In the bases of $Y_i,Y_(i+1)$ we have $h>=0$ and $h+c-c'>=0$ by the two endpoint inclusions. At the interior time $t_i$ its adjusted order is
$ t_i h + (1-t_i)(h+c-c'). $
This vanishes exactly when $h=0$ and $c=c'$. Choose the same scaling element for equal orders on the two sides at this time. Thus the initial maps for the trial on page 54 are block diagonal with precisely the displayed residue blocks.

== Optimality of an exact chain
Over an extension with all real values a minimizing chain necessarily passes the test on page 27. Indeed all diagonal entries can be represented by scalars of their orders. Apply the echelon changes to the integral arrays as on page 29, using the actual residue field and a small fixed shift on the vanishing rectangle. All integrality assertions are exact. The shifted interval matrices have the shifted Smith lists, because the conjugating changes and their inverses are integral. The same derivative proves necessity. Sufficiency is page 38.

The individual probabilities for this trial are proportional on interval $i$ to $exp(-s c/W)$. A block diagonal system must have equal total probability in each matched pair of blocks. Apply the Hall condition to a whole block, then sum over all blocks. Equality of masses is equivalent to the first test on page 54, since the exponential is common and strictly positive. With matching masses, testing within each block gives exactly the second condition. Their sufficiency on arbitrary subspaces follows by the successive projections of page 11.

== The residue field in the test
The unweighted dimension ratio in a block survives any field extension. For input dimension $m$ and output dimension $n$, tensor with all maps from dimension $n$ to dimension $m$. The resulting square space has no shrunk subspace exactly under that ratio, by the component argument on page 13. Over an infinite field this is equivalent to a nonzero determinant polynomial in some blow-up by page 32. Over a finite field first use the descent there. A nonzero polynomial stays nonzero over every extension, and a shrunk subspace always extends. This also permits performing the test in the original residue field. #h(1fr) □

#pagebreak()
#tag[THE BRIDGE TO ORDERS   /   56]
= The intermediate lattice is an ideal <ideal-theorem>
Let $O$ be a discrete valuation ring with fraction field $K$. Let $E$ be a finite-dimensional commutative unital $K$-algebra of dimension $n$. Take two full $O$-lattices $A,C$ in $E$, and an order $B subset.eq E$, meaning a full lattice that is a unital subalgebra. Form the multiplication tensor of
$ A times B arrow.r C, quad (f,g) mapsto f g . $
The map takes values in $E$ in coordinates of $C$. Integrality holds when $A B subset.eq C$. Use sites $0,a,1$ with $0<a<1$, $b=1-a$. For the computation extend scalars to the real value group as on page 26, retaining the same symbols for the extended lattices.

#band[*Ideal theorem.* The log value is
$ min_(J : B J subset.eq J) (L_a (A,J)+L_b (J,C)), $
over full free lattices. The minimizing lattice is unique up to scalar. It is a fractional ideal of the extended order. The result requires neither a split algebra nor a reduced special fiber.]

*Proof.* The unit gives an invertible map, so both cut ranks equal $n$. Identify both cut spaces with $E$ by evaluating the remaining product. More explicitly, on the first cut $x$ represents the map $g mapsto g x$, which determines $x$ by evaluation at the unit. On the last cut the output is $x$ itself. Thus $P_1=A$, $Q_2=C$ and the constraint is $B Q_1 subset.eq P_2$. At the minimum, $P_2=B Q_1$ is a $B$-module. Since $1 in B$, its inverse image under the whole family is itself. The two equalities on page 47 give $Q_1=P_2=J$. Conversely such a $J$ is feasible. Apply page 49. #h(1fr) □

The same argument works for the action of a unital algebra of endomorphisms on a vector space. Then $J$ is a stable lattice in that representation. In particular it separates the choice of an integral model from the choice of a generic fiber.

#pagebreak()
#tag[THE STABLE LATTICE LOCUS   /   57]
= Which classical geometry is involved?
Take $B=O[gamma]$ in a finite separable algebra. Before any value group extension, an $O$-lattice $J$ is stable exactly when $gamma J subset.eq J$. In a basis matrix $g$ for $J$ this asks that $g^(-1) m_gamma g$ be integral, with $m_gamma$ multiplication by $gamma$. Over a Laurent series field this is the lattice description of the affine Springer fiber for $"GL"_n$ in the affine Grassmannian. For an example with fractional ideals see #link("https://arxiv.org/pdf/1602.01451#page=24")[Yun, §2.4.2]. Several algebra generators impose the intersection of their stability conditions.

== Which points are optimized over?
The ideal theorem uses the same inclusion with real lattice orders allowed. Its optimizer need not be an ordinary lattice over the original discrete valuation ring. One can compute the infimum using only rational orders and a tower of finite ramified extensions. Indeed for an original trial on page 23 approximate every free potential from below by rational orders in uniformizer units. A root of the uniformizer of a common denominator realizes them. The replacement by an ideal on page 56 can only improve the cost and the extension preserves the answer. Thus the relation to the classical lattice locus is a variational one. We make no scheme-theoretic identification after real interpolation.

== Why the split action has column prices
For $B=C=O^E$ the coordinate idempotents force every stable lattice to be a product of principal fractional ideals. Write $J=limits(⊕)_i z^(e_i)R$ in the sheet coordinates. Then $L_b (J,B)$ is the log sum for the last potentials $e_i$, and $L_a (A,J)$ is exactly Smith reduction with adjusted column orders $-e_i$. This is the pricing formula on page 20. Independent prices come from the idempotents of the acting algebra.

For $A subset.eq B=C$ the normalized projective class of $J$ is preserved by every automorphism of the pair. Over a nonsplit algebra the ideal constraint replaces independent sheet choices. Replacing the acting order by a normalization after base change can alter the optimization. The coefficient extension itself preserves the value.

#pagebreak()
#tag[INTERPOLATION THROUGH AN ORDER   /   58]
= When is a middle action free? <ideal-equality>
For two full lattices $A,C$ define $G_t (A,C)$ by interpolation as on page 48. Work with the extension and notation of page 56.

#band[*Exact equality.* The multiplication tensor through $B$ has the value of the single matrix from $A$ to $C$ if and only if $G_a (A,C)$ is stable under $B$. For orders $A subset.eq B=C$, equality holds exactly for $A=B$.]

*Proof.* Drop the stability constraint in the ideal theorem. Composition of the identity maps gives
$ L_a (A,J)+L_b (J,C)>=L_1 (A,C). $
Equality holds at $G_a$, since the two lists of orders split in proportions $a,b$. This unconstrained minimizer is unique up to scalar by page 48 with fixed first source. Thus equality in the constrained problem holds exactly when $G_a$ is feasible.

If $A subset.eq B=C$, then $A subset.eq G_a subset.eq B$. Stability would imply $B=B · 1 subset.eq G_a$, so $G_a=B$. Its orders in a common basis of $B$ are $b$ times those of the inclusion $A subset.eq B$. They vanish only when $A=B$. Equality over an extension detects equality over the original ring by the same Smith lists. #h(1fr) □

== A finite placement test
Write $A$ with diagonal orders $alpha_i$ in a basis of $C$. For each multiplication matrix $M$ of a generator of $B$, the required inequalities are
$ v(M_(i j))>= (1-a)(alpha_i-alpha_j). $
They cut out an interval of placements, possibly empty, independently of scale. The test uses the action and the relative position of the two lattices. Their separate abstract isomorphism types cannot supply the matrix entries.

For a split order, the full reading with an action therefore strictly exceeds the ordinary matrix reading across the same distance whenever the order is proper. This is a statement about one pair of measurements. It is compatible with the equivalence between the two *tables* on all labelled projections proved on page 102.

#pagebreak()
#tag[SEVERAL ORDERS   /   59]
= Multiplication along an ordered list
Let $B_1,dots,B_(r-1)$ be orders in the same generic algebra, with no nesting hypothesis. Retain all the intermediate input legs in
$ (f,g_1,dots,g_(r-1)) mapsto g_(r-1) dots g_1 f, $
where $f in A$, $g_i in B_i$ and outputs are measured in the lattice $C$. Put the inputs at their respective sites and the output at the final site.

#band[*Successive ideal constraints.* With $J_0=A$, $J_r=C$, the log value is
$ min_(B_i J_i subset.eq J_i) sum_(i=1)^r L_(w_i)(J_(i-1),J_i). $
Each intermediate ideal is canonical up to homothety.]

*Proof.* Every cut space identifies with the same vector space by evaluating the remaining inputs at their units. The tightness argument on page 56 applies separately to each interior point. The result follows from page 46. #h(1fr) □

== Which extra sites change the answer?
Insert a new acting order $D$ in an interval between two consecutive optimal lattices. Forgetting the new site is an integral restriction by setting its input to the unit. The value remains unchanged precisely when the interpolation of those two lattices at the relative new position is stable under $D$.

Indeed if stable, insert the interpolated lattice and split the cost in proportion to the two new lengths. Conversely, if the value stays the same, omit the new constraint from a minimizing chain. Collapsing the two adjacent intervals can only decrease the cost. It must give the old minimum and equality for the two-interval problem. The old lattices are canonical and page 58 forces the new one up to scalar. This proves the test.

In particular a whole run of the same acting order between two stable lattices costs no more than the original interval. If the final lattice is stable, repeated occurrences of that order after its first occurrence, with no other intervening constraint, add no cost. The order already acts on both endpoints of each newly subdivided interval, hence on their interpolations by page 48.

#pagebreak()
#tag[THE DISTANCE TO STABILITY   /   60]
= Two metrics from relative orders <order-distance>
For rank $n$ lattices write $alpha=alpha(P,Q)$ and $bar(alpha)$ for its mean. On homothety classes define
$ d_2 (P,Q)^2 = sum_j (alpha_j-bar(alpha))^2, quad
 d_infinity (P,Q)=max alpha-min alpha. $
The second metric uses the full spread. Both are invariant under scalar shifts and invertible changes of the ambient space. Swapping the arguments reverses and negates the ordered list. Either distance is zero precisely for homothetic lattices by Smith reduction. The spread satisfies the triangle inequality by composing the two bounding inclusions.

For the Euclidean metric, fix $w>0$ and expand at $s=0$ to obtain
$ L_w (P,Q)= w log n-s bar(alpha)+frac(s^2,2n w)d_2 (P,Q)^2+O(s^3). $
This follows by differentiating a finite log sum. The remainder is uniform for bounded spreads since the mean is removed exactly. In
$ L_1 (P,Q)<=L_a (P,J)+L_(1-a)(J,Q) $
the constant terms agree and the linear terms cancel by the determinant identity. Compare the quadratic terms and minimize over $0<a<1$. This proves the triangle inequality for $d_2$.

== A squared distance along a segment
For either metric the segment $Q^t$ of page 48 has constant speed, by using its common basis. For the Euclidean metric one has the sharper comparison
#band[$ d_2 (P,Q^t)^2 <= (1-t)d_2 (P,Q^0)^2+t d_2 (P,Q^1)^2
 -t(1-t)d_2 (Q^0,Q^1)^2. $]
*Proof.* Repeat the triangularization of page 50 at $t$. Its diagonal orders at zero and one have the form $x+t h$ and $x-(1-t)h$, where $x$ is the Smith list at $t$ and $h$ is the vector of row shifts. The triangular minor bound and the expansion above bound the squared centered norms of these two vectors by the corresponding squared distances. Take their weighted sum and expand the two squares. The centered norm of $h$ is $d_2 (Q^0,Q^1)$. #h(1fr) □

The lattices stable under a given family of endomorphisms form a convex set along these segments by the entrywise argument on page 48.

#pagebreak()
#tag[THE MEASUREMENT   /   61]
= Returning to the same lattice <stable-probe>
Let $B$ be a unital finite free algebra over the discrete valuation ring $O$, acting on an $n$-dimensional vector space over its fraction field. Fix a full lattice $L$. Use the tensor of the representation
$ L times B arrow.r L, quad (x,g) mapsto g x, $
allowing fractional coordinates. Put $P_s=Pi_(a,s)$ for this tensor at $0,a,1$ and $b=1-a$. Denote by $cal(S)_B$ the homothety classes of stable lattices in the extension of page 56. Write $d(L,cal(S)_B)=inf_(J in cal(S)_B) d(L,J)$ for either metric.

#band[*Distance theorem.* At every positive scale, $P_s>=log n$, with equality exactly when $B L subset.eq L$. Moreover
$ lim_(s arrow.r 0^+) frac(2 n a b,s^2)(P_s-log n)&=d_2 (L,cal(S)_B)^2, \
 lim_(s arrow.r infinity) frac(P_s-log n,s)&=d_infinity (L,cal(S)_B). $]
Here $Pi_(a,s)$ abbreviates the two gaps $(a,b)$ and scale $s$. The distances have no dependence on the chosen placement.

== The exact equality set
The unit gives an identity matrix on contraction. Equality follows precisely under stability by page 58, since the interpolated lattice is $L$ itself. Stability after extension agrees with stability in the original coordinates, by the entrywise valuation test.

In the regular representation of a commutative order $B subset.eq E$ this gives an inverse for the embedded order. Let $cal(L)$ be the original full lattices for which $P_s=log n$. At just one placement and scale,
$ B=⋂_(L in cal(L)) {x in E: x L subset.eq L}. $
Every element of $B$ belongs by the test. Conversely $B$ itself is a tested lattice, whose multiplier ring is $B$ since it contains one. This inverse uses an entire family of questions with specified input and output lattices. It makes no assertion that a single scalar determines the order.

#pagebreak()
#tag[INTERCHANGING LIMIT AND MINIMUM   /   62]
= Why the quadratic coefficient is exact
For $J$ stable let $x$ be the centered list of $alpha(L,J)$. The ideal theorem writes $P_s-log n$ as the minimum of
$ F(s x)=a log (1/n sum_j exp(-s x_j/a))
 +b log (1/n sum_j exp(s x_j/b)). $
Both terms are nonnegative by Jensen. The fixed trial expansion of page 60 gives the upper limit on page 61 by taking an infimum over stable $J$. We must keep the optimizing $x$ from escaping as $s$ varies.

== A uniform bound on the optimal spread
Let $h=max x-min x$. Retain one pair of extremes in
$ (1/n sum_j exp(s x_j))(1/n sum_j exp(-s x_j))
 =1+4/n^2 sum_(i<j) sinh^2 (s(x_j-x_i)/2). $
By convexity of the two log moment functions, each weighted term defining $F$ is at least the corresponding unweighted log moment with parameter $s$. Hence
#band[$ F(s x)>=log(1+s^2 h^2/n^2). $]
The same bound holds for $n=1$ with $h=0$. A single stable trial, for example $B L$, costs $O(s^2)$. At the minimum the displayed estimate forces $h$ to remain bounded as $s$ tends to zero. Thus the expansion is uniform there, giving the lower limit and the first formula.

== Large scale and an actual nearest point
Keeping the largest terms of each log sum and then bounding all terms by those largest ones gives
$ s h-log n<=F(s x)<=s h. $
These uniform bounds prove the second formula by taking infima. More precisely the spread distance is
$ d_infinity (L,cal(S)_B)=min {c>=0:z^c B L subset.eq L}. $
To see this, shift any stable $J$ of spread $h$ until $L subset.eq J subset.eq z^(-h)L$. It then contains $B L$. Conversely $B L$ is itself stable and contains $L$, so it realizes the required bound. In integral uniformizer units this is just the largest denominator order of any entry of an acting generator from a module basis.

#pagebreak()
#tag[METRIC PROJECTION   /   63]
= The nearest stable lattice
For the return experiment on page 61 a stable homothety class minimizing $d_2 (L,J)$ exists and is unique. The canonical classes $J_s$ converge to it as $s$ decreases to zero. The assertion concerns lattices with real orders as specified there.

*Proof.* For each positive scale take an optimal discrete trial on page 6. Since the unit is among the maps spanned by the middle slices, both cut ranks are $n$. The first output lattice $Q_1$ of the resulting optimal chain is the ideal $J_s$ by page 56. Thus $J_s$ is diagonal with real orders $r_i$ in some original integral basis of $L$, by the construction on pages 23–24. Normalize $sum_i r_i=0$. In this basis stability is the system
$ r_i-r_j<=v(M_(i j)) $
for every matrix of a fixed module generating list of $B$.

By page 62 the orders are bounded near zero. The minimum entry orders of all the matrices are invariant under integral changes of basis. Truncate all sufficiently large right sides to infinity. Since the ring is discrete, only finitely many systems remain. Choose a sequence of scales tending to zero with a common system and converging orders. In any one of these bases the limit defines a stable lattice $J_*$ attaining the distance by the uniform expansion on page 62. This argument needs no compactness of the residue field.

The midpoint comparison on page 60 forces two nearest stable classes to coincide. More generally, interpolate from $J_*$ towards any other stable $J$. Compare with the minimum, divide by the interpolation parameter and let it tend to zero. This gives
#band[$ d_2 (L,J)^2 >= d_2 (L,J_*)^2+d_2 (J_*,J)^2. $]
Thus the entire family converges. The uniform remainder gives $d_2 (J_s,J_*)=O(sqrt(s))$. At $a=b$ the odd terms of each fixed trial vanish, improving this estimate to $O(s)$. #h(1fr) □

In particular the leading quadratic coefficient is intrinsic to the stability locus with its Euclidean metric. The choice of $a$ affects the prefactor. The finite-scale minimizer itself can still vary.

#pagebreak()
#tag[AN EXACT CALCULATION   /   64]
= A collision and a separate sheet
Let $B=O^2$, $L=O (1,1)+O (0,t^m)$ with $v(t)=1$ and $m>0$. The action of $B$ on $L$ is measured with both endpoints $L$ as on page 61. This keeps the output lattice before normalization. Swapping the sheets preserves the input data. Since $B$ has both coordinate idempotents, stability forces the optimizing lattice to be diagonal. Uniqueness up to scalar and the swap force it to be homothetic to $B$.

The relative orders of $L$ in $B$ are $0,m$. Consequently
#band[$ P_s=log 2 + a log cosh(s m/(2a)) + b log cosh(s m/(2b)). $]
In particular the squared Euclidean distance to the stable set is $m^2/2$ and the spread distance is $m$. In the original basis of $L$, extracting the first sheet by its idempotent requires a coefficient of order $-m$, as predicted on page 62.

== Does the finite-scale optimizer move?
Now adjoin an isolated sheet, replacing $B,L$ by $B ⊕ O,L ⊕ O$. The optimizing ideal has orders $u,u,0$ up to scalar by the same symmetry. Write
$ A=1+exp(-s m/a), quad C=1+exp(s m/b). $
The objective is
$ a log(1+A exp(s u/a))+b log(1+C exp(-s u/b)). $
The unique critical point is the minimum, since the derivative divided by $s$ is the difference of two fractions $x/(1+x)$ with increasing and decreasing arguments. Hence
$ u=(a b/s) log(C/A). $
As $s$ tends to zero this approaches $m/2$. As $s$ tends to infinity it approaches $a m$. Thus at any site other than the midpoint the optimizer cannot stay fixed. In contrast, the value on this example is obtained immediately by the full direct sum law as $log(1+exp(P_s))$.

The simple direct sum isolates the distinction between the canonical projective ideal and the numerical value of the experiment. The two limit metrics alone do not specify a single optimizing ideal valid at every scale.

#pagebreak()
#tag[GENERAL ENDPOINTS   /   65]
= The quadratic excess of an action
Return to the input $A$ and output $C$ of page 56. Denote the log value by $P_s (A,B,C)$. Write $G=G_a (A,C)$. As before $b=1-a$.

#band[*Quadratic comparison.* The following limit exists.
$ &lim_(s arrow.r 0^+) frac(2n a b,s^2) (P_s (A,B,C)-L_1 (A,C)) \
 &=inf_(J in cal(S)_B) (b d_2 (A,J)^2+a d_2 (J,C)^2-a b d_2 (A,C)^2) \
 &>=d_2 (G,cal(S)_B)^2. $]
The second variation already detects every strict inequality in the free action test of page 58.

*Proof.* Center the two relative Smith lists separately. Their means sum to the mean order from $A$ to $C$. After removing this linear term and $log n$, the objective is a sum of two nonnegative centered log moments. A fixed stable trial bounds their sum at the optimum by $O(s^2)$.

For either list let $x_j$ denote the centered entries and $w$ its width. Put $y_j=-s x_j/w$. Every $y_j$ is bounded above by $log n+O(s^2)$, and hence bounded below by centering. On this bounded range $exp(y)>=1+y+c y^2$ for a common $c>0$. Averaging gives $sum_j y_j^2=O(s^2)$, so the centered lists themselves stay bounded. The expansion of page 60 is uniform. Taking the lower estimate at the optimum and the upper estimate at each fixed trial proves the limit. Apply the squared distance comparison of page 60 with $P=J$ and interpolate between $A,C$ to obtain the inequality.

If the right side vanishes, stable lattices converge to $G$ in projective distance. After scalar shifts they lie between shifts of $G$ by orders $±epsilon$ for arbitrarily small $epsilon$. Each acting matrix then maps $G$ inside $z^(-2epsilon)G$. Passing to the entry valuations gives stability of $G$. Conversely stability gives equality at all scales by page 58. #h(1fr) □

The right side is a lower bound. Equality with that distance for coincident endpoints was proved separately on page 61. No simultaneous diagonalization of three lattices is assumed.

#pagebreak()
#part[IV   /   Normalization and ideal norms][CHANGING THE MODULE   /   66]
= Does normalization lower the value? <norm-criterion>
Fix a discrete valuation ring $O$ with uniformizer $t$ and $v(t)=1$. Let $E$ be a finite-dimensional commutative algebra over the fraction field, $B$ an order in $E$, and $C$ a fractional $B$-ideal. All lattices here have full rank $n$. For any input lattice $A$ write
$ P_C (A)=Pi(A times C arrow.r C), quad Z_C (A)=exp P_C (A) $
for multiplication at $0,a,1$, with $0<a<1$, $b=1-a$ and $s>0$. The codomain specifies coordinates and fractional entries are allowed. Products of lattices denote the spans of products. Write $d_U (V)$ for the signed determinant order of $V$ in $U$. This is the colength for $V subset.eq U$.

#band[*Comparison theorem.* The following are equivalent.
+ $P_C (A)<=P_B (A)$ for every input lattice $A$, every interior placement and every positive scale.
+ For every fractional $B$-ideal $I$,
$ d_C (C I)>=d_B (I), quad "or equivalently" quad
d_B (C I)>=d_B (C)+d_B (I). $
If $C$ is a proper overorder of $B$ satisfying this condition, then the action inequality is strict for every such $A,a,s$.]

This gives a classical criterion for the entire comparison. With finite residue field, exponentiating the determinant order to the residue cardinality gives the ideal norm. The second condition is super-multiplicativity with one factor fixed. See #link("https://arxiv.org/abs/1810.02238")[Marseglia] for the number-ring theory. The proof below allows products of fields and tests a specified module.

== Necessity
Take $A=I$ and let $a$ decrease to zero. The two input legs coalesce by page 42. Their multiplication matrices now have images $I C$ in $C$ and $I$ in $B$, respectively. Thus $L_1 (I C,C)<=L_1 (I,B)$ at every positive scale. The first derivative at zero on page 60 gives the stated determinant inequality.

It suffices for this implication to test integral ideals by common rescaling. Proper intermediate orders can fail the condition. Full finite normalization always satisfies it in the setting of page 70.

#pagebreak()
#tag[ROUNDING REAL ORDERS   /   67]
= How to pass from lengths to every scale
Use the extension of page 26 with valuation ring $R$. Let $J$ be a $B_R$-stable lattice, diagonal with real orders $r_i$ in an original integral basis $f_i$ of $B$. For $0<=u<1$ define
$ I_u={x in E:z^u x in J}=limits(⊕)_i t^(ceil(r_i-u)) O f_i . $
Each is an original fractional $B$-ideal. Put $H=C_R J$ and write $h_j$ for its Smith orders relative to $C_R$.

#band[*Rounding identity.*
$ sum_i r_i = integral_0^1 d_B (I_u) dif u, quad
 sum_j h_j = integral_0^1 d_C (C I_u) dif u. $]

The first assertion is integration of $ceil(r_i-u)$. For the second take the columns $f_i c_j$ in a basis $c_j$ of $C$, giving each column the additional order $r_i$. This is a generating matrix of $H$. Replacing each additional order by $ceil(r_i-u)$ gives generators of $C I_u$.

Choose a least adjusted entry as pivot, clear its column by integral row operations over $O$ and continue on the remaining rectangle. The column shift cancels down that column. Clearing the pivot row over $R$ has no effect on the remaining rectangle. All residual entries before their column shifts are still in the original field. Their adjusted valuations $v(x)+r_i$ become exactly $ceil(v(x)+r_i-u)$ under rounding. Each pivot therefore remains a least entry, allowing ties, and the same row operations work throughout. The rounded Smith list is $ceil(h_j-u)$, proving the formula. This is the weighted pivot argument of page 126 for arbitrary real input shifts.

== All thresholds at once
For real $y$ replace $J$ by $J+z^y B_R$, with $v(z^y)=y$. Then $H$ is replaced by $H+z^y C_R$ because $B C=C$. The respective Smith orders become $min(r_i,y)$ and $min(h_j,y)$. The new lattice is still stable and diagonal in the same basis, so both rounding identities apply at every threshold.

#pagebreak()
#tag[IDEAL NORMS AND SMITH LISTS   /   68]
= A proof of the full comparison
Assume the ideal norm inequality on page 66. Integrate it using the truncated lattices on page 67. At every real $z$ this gives
$ sum_j min(h_j,z)>=sum_i min(r_i,z), quad
sum_j (z-h_j)_+ <= sum_i (z-r_i)_+. $
Thus the partial sums of the increasing $h$ list dominate those of $r$. Indeed the sum of the first $k$ entries of a list $x$ is $max_z (k z-sum_i (z-x_i)_+)$. Integration as on page 8 yields
#band[$ L_b (C_R J,C_R)<=L_b (J,B_R). $]
If the determinant sums differ, the positive part comparison is strict on a half-line and so is this last bound.

Choose $J$ optimal for $P_B (A)$ by the ideal theorem. We can use a trial on page 6 over the original discrete valuation ring. Then $J$ is the last incoming lattice in the two-interval model, so is diagonal with real orders in an original integral basis of $B$. This is the reason the rounding argument applies even though stability alone would not specify such a basis.

For multiplication $A times C arrow.r C$, the two intermediate lattices $J$ and $H=C_R J$ are feasible. Both cut ranks equal $n$, since the middle arguments span the whole algebra over the fraction field and include the unit in that span. Therefore
$ P_C (A)&<=L_a (A_R,J)+L_b (H,C_R) \
 &<=L_a (A_R,J)+L_b (J,B_R)=P_B (A). $

== Strictness for an overorder
Suppose $B subset.neq C$ and equality holds. The trial $J,H$ is then optimal for the action through the order $C$. The two lattices must agree by page 56. But $d_(C_R) (J)=d_(B_R) (J)+d_C (B)$, strictly greater than $d_(B_R) (J)$. The strict determinant comparison just proved contradicts equality of the second terms. This proves the theorem. #h(1fr) □

One conclusion is that a family of ordinary length inequalities controls a nonlinear optimization at every positive scale. Taking the scale derivative only in the necessity argument would not by itself prove this converse.

#pagebreak()
#tag[A FINITE LENGTH TEST   /   69]
= The criterion on an Artinian quotient <norm-test>
Suppose $E$ is a product of finite separable fields with finite normalization $N$ of $O$. Choose $h>=1$ with $t^h N subset.eq B$. We may take $O$ complete, so $N$ is a product of discrete valuation rings. The same argument works for a finite semilocal Dedekind normalization. For these facts see #link("https://stacks.math.columbia.edu/tag/0EXQ")[The Stacks Project, §15.113].

#band[*Finite length criterion.* Put $m=2h$, $B_m=B/t^m B$ and $C_m=C/t^m C$. The condition on page 66 holds if and only if
$ "length"_O (S C_m)<="length"_O (S) $
for every ideal $S$ of $B_m$. With infinite residue field $m=h$ suffices.]

*Proof.* Multiplying $I$ by a unit of the generic algebra changes the two determinant orders by the same amount. Since every full ideal of $N$ is principal, normalize $I N=N$. Then $I subset.eq N$ and $t^h N=t^h N I subset.eq I$. Hence
$ t^(2h) B subset.eq t^h I subset.eq B. $
When the residue field is infinite one can arrange $1 in I$ as well. In the normalized ideal, for each residue field of $N$ some generator has nonzero image. A linear combination avoiding all their kernels gives a unit of $N$. Divide by it. Then $B subset.eq I$ and the smaller precision suffices.

For an ideal $I'$ between $t^m B$ and $B$, put $S=I'/t^m B$. Since $B C=C$, the image of $C I'$ in $C_m$ is $S C_m$ with kernel $t^m C$. The two ambient lengths are $m n$. Subtraction proves both implications. #h(1fr) □

== What the test says
All positive scales, placements and full input lattices have been replaced by the expansion of ideals under one module action in a finite length algebra. Over an infinite residue field the family of ideals itself may be infinite. No enumeration bound is asserted.

#pagebreak()
#tag[FULL NORMALIZATION   /   70]
= A strict comparison under normalization <normal-change>
Let $B$ be as on page 69 and $N$ its full normalization. For any fractional $B$-ideal $I$, choose $x in I$ with $x N=I N$ when the residue field is infinite. This is the same finite avoidance argument after rescaling $I N$. Then $x$ is generically invertible and
$ d_N (I N)=v(det m_x)=d_B (x B)>=d_B (I). $
Here $m_x$ denotes multiplication. In fact the difference equals $"length"_O (I/x B)$.

For any residue field the inequality still holds. One can take the original generators of $I$ and form a linear combination with independent indeterminates. Give the rational function field the valuation of the least coefficient on polynomials and extend to fractions. In a basis of $I N$ the columns obtained by multiplying a basis of $N$ by this combination have integral entries. Their determinant is a unit. Indeed in each residue field factor of the semilocal normalization, after dividing by a generator of $I N$, the generic combination is nonzero modulo the maximal ideal. Equivalently, the determinant polynomial has nonzero reduction after passage to an infinite residue field. The inclusion $x B subset.eq I$ still holds and the original determinant orders do not change.

#band[*Normalization theorem.* For every full input lattice $A$, all positive scales and all interior placements,
$ Z_N (A)<= Z_B (A), $
with equality if and only if $B=N$.]

This follows from pages 66–68. No tameness or monogenic presentation is required. In particular when $A$ is a proper order the action on the normalization has value strictly less than $log n$, obtained on $A$ itself. Page 58 bounds it strictly above the ordinary matrix value of $A$ in $N$.

== What changes in the tensor?
The acting module and output are both changed. The matrix of the inclusion $B subset.eq N$ on one factor and the inverse on the other generally do not give an integral restriction. The proof uses the whole family of determinant inequalities on ideals. The strict comparison for this pair of modules does not extend automatically to intermediate orders.

#pagebreak()
#tag[RAMIFIED BASE CHANGE   /   71]
= A numerical test for failure of normality
Let $A$ be a finite flat order over a complete discrete valuation ring $O$ with separable generic algebra, $N$ its normalization. Extend to a finite discrete valuation ring $O'$ of ramification index $d$. Keep the valuation in original units, so a new uniformizer has order $1/d$. Put
$ A'=A ⊗_O O', quad B=N ⊗_O O', quad C="normalization"(A'). $
The generic algebra after base change is again separable. Both $A'$ and $B$ have normalization $C$.

#band[*Order of operations.* Extending coefficients of the action on $N$ preserves its value. Normalizing after extension gives
$ Z_C (A') <= Z_B (A')=Z_N (A). $
Equality at any one positive scale and interior placement is equivalent to $B=C$. The limiting loss is
$ lim_(s arrow.r 0^+) frac(Z_N (A)-Z_C (A'),s)=frac("length"_(O') (C slash B),d). $]

*Proof.* The equality is scalar extension on page 19. The inequality and its equality case are page 70 in the new units. For any inclusion $A subset.eq B$ of orders the matrix contraction by the unit and the trial $J=B$ give
$ L_1 (A,B)<=P_B (A)<= L_a (A,B)+b log n. $
The two exponentials have value $n$ and derivative $-d_B (A)$ at zero. Apply this in both models and use additivity of determinant orders. #h(1fr) □

== At full splitting
If the new field splits the generic algebra, $C$ is the product ring on the sheets. The trace discriminant of $C$ is a unit, so the determinant change is half the valuation of the discriminant of $N$. For the complex curve of page 113 this is $(n-r)/2$, with $r$ branches. The action before splitting has first loss $Delta$ and the one on the normalized sheet model has first loss $Delta+(n-r)/2$.

The values are nonincreasing in any tower of such extensions with normalization at each stage. A step is strict precisely when the extended normalization of the preceding stage ceases to be normal.

#pagebreak()
#tag[THE FIRST POSSIBLE FAILURE   /   72]
= Why the rank threshold is four <norm-rank>
In rank at most three every pair of fractional $B$-ideals $I,C$ satisfies the comparison criterion of page 66. We give the argument over a discrete valuation ring, including generic algebras with several factors. The proof adapts #link("https://arxiv.org/pdf/1810.02238#page=10")[Marseglia, Lemmas 4.8–4.9 and Proposition 4.10].

== The rank-three argument
In the residue field the multiplication map from $I/t I$ and $C/t C$ spans $I C/t I C$, of dimension $n$. If $n>=2$, some fixed argument has image dimension at least two. Otherwise take two independent products. Both crossed products must vanish, since each lies in both of the two independent lines. Adding the two first arguments now gives an image containing both products. For $n=1$ a nonzero product suffices.

By symmetry suppose the fixed argument is a residue of $x in I$. Choose the lift invertible in the generic algebra. Indeed $I$ contains a scalar multiple of one, and adding arbitrarily high powers of $t$ times that element avoids the finitely many roots of the multiplication determinant. The quotient $I C/x C$ has residue dimension at most one, so it is generated over $O$ by a single product $i c$ if nonzero, by Nakayama. Multiplication by $c$ therefore maps $I/x B$ onto $I C/x C$. The length comparison gives
$ d_C (I C)=v(det m_x)-"length"(I C/x C)
 >=v(det m_x)-"length"(I/x B)=d_B (I). $

== Scope of the argument
This proves the condition for every full input test in the comparison theorem. In particular any proper overorder decreases the value strictly throughout the interior when $n<=3$. The proof used the dimension of the product modulo $t$. More generally the same quotient argument works over a local order if the product ideal is generated there by at most three elements, using the residue field of that order for the dimension count.

The next page studies a rank-independent family. In that family the first failure can be seen on just two coordinate directions of a residue subspace.

#pagebreak()
#tag[ONE COLLISION   /   73]
= Which modules work in every rank?
Take $B=O bold(1)+t O^n$. A full fractional $B$-ideal may be scaled coordinatewise so that its projection to each coordinate is $O$. Such scaling does not change the comparison criterion, since both occurrences of the scaled ideal acquire the same determinant shift. Then the ideal lies between $t O^n$ and $O^n$. Its reduction is a subspace with full support and every such subspace occurs.

Write $S$ for the reduction of the chosen module $C$. For the varying ideal $I$ write $U$ for its reduction. Their coordinatewise product span $S U$ is the reduction of the normalized product. Subtracting the colengths in $O^n$, the condition on page 66 becomes
$ dim(S U)<=dim S+dim U-1 quad "for every full support" U. $

#band[*Classification.* This holds exactly when $S$ has codimension at most one, or, after deleting the coordinates whose unit vectors belong to $S$, the remaining projection of $S$ has dimension at most one.]

*Proof.* Codimension at most one suffices by counting dimensions for $dim U>=2$, and a full support line is invertible coordinatewise. Each deleted coordinate contributes at most one to the product dimension. The remaining line contributes at most $dim U$, proving the other sufficient condition.

Conversely test $U="span"(bold(1),x)$. Multiplication by $x$ from $S$ to the quotient by $S$ must have rank at most one. As $x$ varies these maps are spanned by the tensors $bar(e)_i ⊗ "ev"_i$ where $bar(e)_i$ is the image of the $i$th coordinate vector in the quotient. If two nonzero tensors have independent factors on both sides, their sum has rank two. Thus all nonzero tensors share one factor line on one side. Indeed if two first factors are independent, their second factors are proportional and comparison with each further tensor forces that same second line. The first factors together span the quotient, and the surviving second factors span the dual of the remaining projection. This proves necessity. #h(1fr) □

For an overorder given by constant residues on each block of a partition, the criterion is exactly that at most one block has size greater than one.

#pagebreak()
#tag[A SHARP REVERSAL   /   74]
= Four sheets and one sign change
Take $O=k[[t]]$ with $k$ of characteristic different from two. Use the four characters $1,x,y,x y$ on the four-element group $(ZZ/2)^2$. Their table is integral invertible. Products add character indices. In this basis specify lattices by their four exponents, in that order.
#band[$ A=(0,1,2,2), quad B=(0,1,1,1), quad C=(0,1,0,1). $]
They are orders with $A subset B subset C subset O^4$. Indeed the exponents are subadditive on the character group. The order $C$ keeps two blocks of size two. For $q=exp(-s/a)$ the exact values are
$ Z_B (A)&=1+3^b (1+2q)^a, \
 Z_C (A)&=2^b ((1+q)^a+(1+q^2)^a). $

== Derivation from stable ideals
Translations of the four sheets preserve all three lattices. The unique optimizing ideal is invariant, since a homothety of finite order has scalar order zero. Averaging with the characters shows it is diagonal in this basis. For the acting order $D=B$ or $C$ give the ideal exponents $D_j+u_j$ and take $u_0=0$. Stability is exactly
$ u_(i+j)<=u_i+D_i+D_j-D_(i+j). $
Put $X_j=exp(-s u_j/a)$ and $y_j=q^(A_j-D_j)$. The exponential objective is
$ (sum_j y_j/X_j)^a (sum_j X_j^(a/b))^b. $

For $B$, the constraints imply $X_j>=1$. Under these lower bounds alone the minimum has $X_x=(3/(1+2q))^b$, $X_y=X_(x y)=1$. Indeed the log objective is convex in the log variables. The derivative on $x$ vanishes and those on the two lower bounds are nonnegative since $q<=(1+2q)/3$. As $X_x<=1/q$ the omitted stability inequalities hold as well.

For $C$, multiplication by $y$ is invertible, so $X_y=1$ and $X_x=X_(x y)$. Differentiation gives $X_x=((1+q)/(1+q^2))^b$. It lies in $[1,1/q]$, hence is feasible. Substitution gives the displays.

#pagebreak()
#tag[THE CROSSING   /   75]
= A change of scale reverses the comparison
Fix any $0<a<1$ in the example on page 74. For $0<=q<=1$ write $F=Z_B (A)-Z_C (A)$ as a function of the discount, and put
$ w=(1+2q)/3, quad u=(1+q)/2, quad v=(1+q^2)/2. $
Then
$ F=1+3 w^a-2u^a-2v^a, quad
 frac(F'(q),a w^(-b))=2-(w/u)^b-2q(w/v)^b. $
The last expression decreases strictly. Indeed $w/u$ increases and
$ q(w/v)^b=q^(1-b)(q w/v)^b $
increases because the derivative of $(q+2q^2)/(1+q^2)$ has positive numerator $1+4q-q^2$. The derivative changes from positive to negative. Moreover $F(1)=0$ and $F(0)=1+3^b-2 dot 2^b<0$ by strict concavity of the power $b$.

#band[*Sharp reversal.* In rank four a proper intermediate order can decrease the action value at small positive scale and increase it at large scale. In this example there is exactly one crossing at positive scale for every interior placement. Page 72 rules out any reversal in smaller rank.]

At the midpoint the crossing discount is approximately $0.10945843$. It is the unique root in $(0,1)$ of
$ q^7-15q^6+49q^5+29q^4+79q^3+47q^2+3q-1=0. $
Twice squaring the equality in the midpoint formulas gives this factor times $q-1$. The polynomial is strictly increasing on the interval since $49q^5-15q^6$ is increasing there and all the other nonconstant terms increase. Thus no extraneous interior root was introduced.

== What full normalization still guarantees
The inclusion of modules alone cannot explain the comparison above. Both intermediate models are strictly above the full normalization at every interior placement. The signed determinant test concerns *all* fractional ideals of the smaller order. Its failure is possible even though $A,B,C$ have the same split generic algebra and the two experiments use exactly the same input functions.

#pagebreak()
#tag[THE NORMAL ACTION BEFORE SPLITTING   /   76]
= The ideal constraint in branch coordinates <raw-branch>
Return to a full lattice $A$ in a product of finite separable extensions of a complete discrete valuation field. Write the normalization as $N=limits(⊕)_g N_g$. On each branch let $u_g$ be a uniformizer, $e_g$ the ramification index and $f_g$ the residue degree. A basis of $N_g$ over $O$ consists of
$ u_g^j theta_(g l), quad 0<=j<e_g, quad 1<=l<= f_g, $
where the $theta$ lift a residue field basis. Indeed these elements give bases of the consecutive layers of $N_g/t N_g$, so the assertion follows by Nakayama and the rank formula.

After extending coefficients as on page 26, shift all vectors of the same $(g,j)$ by a common order $w_(g j)$, calling the resulting lattice $J(w)$. Impose for each branch
$ w_(g 0)>=w_(g 1)>=dots>=w_(g,e_g-1)>= w_(g 0)-1. $
#band[*Branch formula.* For the multiplication tensor on the original normalization,
$ P_N (A)=min_w ( L_a (A_R,J(w)) + b log sum_(g,j) f_g exp(-s w_(g j)/b) ). $]
The first cost is ordinary Smith reduction of the matrix of $A$ in the branch basis with output coordinate orders shifted by $-w_(g j)$.

*Proof.* The optimal ideal on page 56 can be written as a sum of shifted original vectors $z^(r_i) v_i R$. Since it is stable under $N_R$, it equals the sum of $z^(r_i) v_i N_R$. Before extension each $v_i N$ is a product of powers of branch ideals, allowing zero components. On a branch the ideal $u^(e m+h)N_g$, $0<=h<e$, has orders $m+1$ for $j<h$ and $m$ otherwise. This follows from the basis and $u^e N_g=t N_g$. Taking coordinatewise minima after shifts preserves the displayed inequalities.

Conversely those inequalities imply stability. An integral branch multiplier sends the $j$th layer into layers of index at least $j$ modulo $t$, and all lower coefficients are divisible by $t$. This proves feasibility and the formula. #h(1fr) □

#pagebreak()
#tag[HILBERT DATA   /   77]
= One function controls both normalizations
Assume $A subset.eq N$ and set
$ H(ell)="length"_O(A/(A ∩ limits(⊕)_g u_g^(ell_g) N_g)), $
allowing arbitrary integer vectors $ell$. Negative entries impose no condition on $A$. For a real threshold $x$ and the prices of page 76 set
$ ell_g (x)=max_(0<=j<e_g) (j+1+e_g (ceil(x+w_(g j))-1)). $
Let $alpha$ be the relative orders in the first cost of the branch formula. Write $e=(e_g)_g$.

#band[*Counting formula.*
$ abs({i: alpha_i>=x})=n-H(ell(x))+H(ell(x)-e). $]
Thus the entire original action value is a function of $H$ and the branch degrees. In the complex case the split action with common branch observations also factors through $H$, as on pages 126–127.

*Proof.* The input vectors of order at least $x$ in $J(w)$ must have their $(g,j)$ coefficients divisible by $t^(ceil(x+w_(g j)))$. For each branch the required exponents are nonincreasing and differ by at most one. Such a pattern is exactly the condition of belonging to $u_g^(ell_g (x)) N_g$, since the last forbidden degree in class $j$ is $j+e_g (ceil(x+w_(g j))-1)$. Denote the resulting submodule of $A$ by $A_x$.

The dimension of its image in $A/t A$ is the count in the display. Indeed choose a basis of $A$ by pivoting at a least adjusted entry and clearing the other input columns in its output row. These operations are integral over $O$ since the row shift cancels. The pivot orders are the relative Smith orders. In a linear combination the order is the minimum of the individual adjusted column orders plus the coefficient valuations. The earliest column attaining the minimum has a pivot row on which all later columns vanish and all earlier terms have strictly larger adjusted order. Reduction modulo $t A$ now gives the claimed count.

Finally $A/(A_x+t A)$ has length $H(ell(x))-H(ell(x)-e)$, since multiplication by $t$ identifies the contribution of $t A$ in the quotient by $A_x$ with the image at the shifted threshold. Subtract from $n$. #h(1fr) □

#pagebreak()
#tag[WHICH SHIFTS SURVIVE SPLITTING?   /   78]
= The centered point of each price region
For a complex curve $N_g=CC[[u_g]]$ with $t=u_g^(e_g)$ compare page 76 to the fully split calculation. The latter has one price $y_g$ per branch by the symmetry of the geometric sheets. The Fourier change in each branch on page 126 is integral invertible. Consequently the two formulas use the same first cost if we take
$ w_(g j)=y_g-j/e_g . $
These are the prices where the $e_g$ successive differences, including the last difference to $w_(g 0)-1$, are all $1/e_g$. The second costs are different. In the split formula that cost is
$ b log sum_g e_g exp(-s y_g/b). $
This identifies explicitly where normalization changes the arithmetic optimization.

== A sharp check with one smooth branch
For $A=N=CC[[u]]$ with $t=u^e$ the original value is $log e$ by the unit. After splitting, in units of the original valuation, the exponential value becomes
#band[$ Z_"split"=e^b (sum_(j=0)^(e-1) exp(-s j/(e a)))^a . $]
Here $e$ denotes the branch degree. This follows by the symmetric formula on page 99 or the single price above. For $e>1$ the loss is strictly positive at every scale and has linear coefficient $(e-1)/2$ in the exponential reading. The generic algebra and the chosen functions have only undergone scalar extension. The changed lattice is on the other two legs.

== A consequence for the source of the invariant
In the real or complex split setting, the original column prices arise from the idempotents. In the unsplit normalization the allowed shifts instead form the ordered region of page 76. The same multibranch filtration supplies the Smith orders by page 77. Thus splitting is a geometric choice of integral model with a measurable effect. The loss at an arbitrary finite extension is governed to first order by the normalization index on page 71, even in residue characteristics where the Fourier calculation is unavailable.

#pagebreak()
#tag[THE CONVERSE FOR BRANCH SHIFTS   /   79]
= Recovering the Hilbert function before splitting
Suppose $t^D N subset.eq A subset.eq N$ with $D>=0$ known. Permit the input to be multiplied separately on each branch by a power of its uniformizer. This comparison requires no individual geometric sheet. In particular it applies in the setting of page 76.

#band[*Equivalence.* All original action values with these input shifts are determined by $H$. Conversely one fixed scale and one fixed interior placement, depending only on $n,D$, suffice to recover $H$ from finitely many such shifts.]

*Proof.* For the shift by $u_g^(-ell_g)$ on branch $g$, use page 77 with the filtration of the original input evaluated at the indicated thresholds plus $ell$. The counting proof also applies to fractional inputs, since it uses the quotient by $t$ of that input itself. This proves the forward direction.

It suffices to recover $H(ell)$ in the box $0<=ell_g<=D e_g$. Negative thresholds can be replaced by zero. Beyond the box add $f_g$ per extra degree on branch $g$ by the inclusion of $t^D N$. Take $m=n+1$, $s=log m$ and $b=1-a>0$ sufficiently small that
$ (n^b -1)n m^D < 1/(3m). $
Let $beta_i$ be the ordinary integral Smith orders of the shifted input in $N$. Put $M=sum_i m^(-beta_i)$ and let $Z$ be the exponential action answer. Unit contraction, the trial $J=N$ and the inequality of sequence norms give
$ M<=Z<=n^b (sum_i m^(-beta_i/a))^a<=n^b M. $
As all orders are at least $-D$, the total excess is less than $1/(3m)$.

The integer part of $M$ has base $m$ digits giving the multiplicities of $beta_i<=0$, since each multiplicity is at most $n$. Its fractional part is at most $n/m$. Thus $floor(Z)=floor(M)$. Even with absolute error below $1/(6m)$, adding $1/(6m)$ to the approximate answer before taking the floor gives that same integer. Finally $H(ell)=sum_i max(0,-beta_i)$ by the image length of the shifted input modulo $N$. This proves recovery. #h(1fr) □

This uses branch shifts of the input. The smaller query counts for the complex split model on page 125 concern a different operation, repetition of all the sheets of a branch.

#pagebreak()
#tag[EXACT OPTIMIZATION   /   80]
= Computing both values at the midpoint
Here is a finite way to find the canonical prices in the complex setting of page 76. Use $l="lcm"_g e_g$, take $q=exp(-2s/l)$ rational, and write $delta(S)$ for the least order in base units of a minor of the power matrix on precisely the columns in $S$, before the Fourier shifts. Use a full input lattice and index the powers $j$ from zero within each branch.

+ Before splitting put $y_(g j)=exp(2s w_(g j))$. Require these variables to decrease weakly along the branch, with the last at least $q^l$ times the first.
+ After splitting add $l j/e_g$ in splitting units to the order of column $(g,j)$. Use equal $y$ within each branch, given by the common sheet price.

In either case let $M(y)$ be the sum of the discounted Smith terms after pricing these columns. Homogeneity frees the common scale as on page 127, giving the value
$ Z=1/2 min_y ( M(y)+sum_i 1/y_i ). $
Here $i$ ranges over the power coordinates. The minimum is attained with the two terms equal.

== Finite algorithm
For each pivot order impose the inequalities saying that the next pivot has greatest adjusted discounted term among the remaining columns. For a prefix $S$ this compares $q^(h_j) y_j$ with $h_j=l(delta(S union {j})-delta(S))$ plus any splitting shift. The calculation on page 128 proves these inequalities suffice. On this closed region $M(y)$ is linear, using the actual increments in the chosen order. All bounds have form $y_i>=q^d y_j$.

On the affine span of any face, equalities group variables in fixed ratios $y_i=q^(k_i) x$ with integer offsets. Each component contributes $(A x+B/x)/2$ with positive rational $A,B$, so its optimum has $x^2=B/A$. The relative interior of the minimizing face must be stationary along it. It suffices to visit feasible candidates of this form.

#band[The solver #raw("branch_lattice.py") starts with no equalities. If the stationary point violates bounds, at least one violated bound is tight at the constrained optimum. Otherwise a short move towards the stationary point improves it. Branch on those equalities, discarding inconsistent ratios. All feasibility tests use squares and values are compared as sums of square roots.]

#pagebreak()
#part[V   /   A finite family of polynomial measurements][POLYNOMIAL DATA   /   81]
= What data suffice at every scale? <polynomial-data>
Fix an ordered format of $r+1>=2$ sites and all physical dimensions. Allow all real nonarchimedean valuations, including the trivial one. The preceding theory computes a number by optimizing lattices. Can one take measurements before the lengths of the intervals, the valuation scale or even the ground field have been specified?

#band[*Polynomial measurement theorem.* There is a finite list of homogeneous polynomials $f_l$ in the tensor entries, with integer coefficients and positive degrees $d_l$. They depend only on the format. Each has a label $p^l=(p^l_i)_i$ consisting of a decreasing rational probability vector for each cut. For $T!=0$ form
$ cal(P)_T="conv"{(p^l,c_l):f_l (T)!=0}, quad c_l=v(f_l (T))/d_l. $
Then, for all positive gaps and scales,
$ Pi_(w,s) (T)=max_((p,c) in cal(P)_T)(sum_i w_i H(p_i)-s c). $
The maximizing $(p,c)$ is unique. Its probability vectors are the sorted interval probabilities of page 49, padded with zeros.]

Only the list of valuations changes with the coefficients of the tensor. All convex combinations must use the same coefficients across the cuts. Taking separate convex hulls would discard compatibility between their probability vectors.

== What the polynomials describe
In fact the same list describes which lower bounds on all minor orders of the interval matrices are simultaneously possible. We prove this stronger statement first. Its proof uses power reductivity and elimination of the internal bases of a tensor network. It applies to a line and, for the factorization problem itself, to any finite tree.

These are invariants under changes of the internal coordinates. Individual polynomials can depend on the coordinates of the physical legs. Only the resulting feasible region and its support values are intrinsic under integral changes of those coordinates. The theorem gives existence of a list, without a small degree bound or an efficient general procedure for generating it.

#pagebreak()
#tag[AN INTEGRAL TEST FOR ORBITS   /   82]
= A uniform null cone test
We need a fact about split products $G$ of general linear groups and a representation on a finite free module $W$ over $ZZ$. Assume $W=limits(⊕)_b W_b$ with each summand preserved. All representations below are built from standard modules, duals, tensor and exterior powers. A multihomogeneous invariant has its own degree in each summand and is invariant under the group scheme.

#band[*Lemma.* Finitely many positive-degree multihomogeneous invariants over $ZZ$ test the null cone over every algebraically closed field $k$. Their common zeros in $W_k$ are exactly the vectors whose orbit closure contains zero.]

*Proof.* Choose a finite subcollection generating the ideal generated in $ZZ[W]$ by all such invariants, using Noetherianity. Every one vanishes when zero lies in the orbit closure.

For the converse we use #link("https://arxiv.org/pdf/0806.0787#page=3")[Franjou and van der Kallen, Proposition 6] and #link("https://arxiv.org/pdf/0806.0787#page=6")[Theorem 12]. A connected split reductive group as here is power reductive over the indicated bases. For a stable ideal in a finitely generated algebra, a positive power of each invariant in the quotient lifts to an invariant in the algebra.

If an orbit closure misses zero, prescribe the value one on that closure and zero at the origin. This is a regular invariant on the disjoint union. Lift a power to $k[W_k]$ and retain a positive-degree multihomogeneous component nonzero at the given vector. Within that multidegree the invariant subspace is the kernel of the linear coaction difference. Scalar extension from the prime field commutes with this kernel. Some invariant over the prime field is therefore nonzero at the vector.

In characteristic zero clear denominators. The identity for invariance holds over $ZZ$ because the coordinate rings involved are torsion free. In characteristic $p$ apply power lifting over $ZZ$ to reduction modulo $p$ and retain the component of the required multiple of the multidegree. Thus an integral invariant is nonzero after evaluation in either case, and one of the selected generators must be nonzero. #h(1fr) □

The use of an ideal, rather than a degree bound for an invariant ring, is enough here. The argument tests simultaneous vanishing, including in characteristics dividing some of the original coefficients.

#pagebreak()
#tag[ONE PARAMETER SUBGROUPS   /   83]
= A direction that raises every order
We recall the null cone direction of the Hilbert–Mumford criterion for the representations on page 82. We give the argument to make explicit which parts work in arbitrary characteristic.

#band[If $z$ over an algebraically closed field lies in the null cone, then after a change of bases in $G$ there are integer weights on the coordinates of the standard modules such that every nonzero coordinate of $z$ has strictly positive total weight. Weights add on products and change sign on duals.]

*Proof.* Embed the coordinate ring of the orbit closure in the function field $k(G)$ using the orbit map. Choose a valuation ring of this field dominating the local ring of the origin in the orbit closure, by #link("https://stacks.math.columbia.edu/tag/00IA")[The Stacks Project, Lemma 10.50.2]. The valuation is trivial on $k$ and every coordinate of the generic translate lies in its maximal ideal.

Factor each generic basis change by Smith operations into an integral invertible factor, a diagonal matrix and another integral invertible factor. This uses only a totally ordered value group, possibly of higher rank. The outside factors preserve the condition of having all coordinates in the maximal ideal. Reduce the inside factors to residue basis changes. For every surviving coordinate, the diagonal weight is strictly positive in the ordered value group.

These finitely many strict homogeneous inequalities in integer linear forms admit an integer solution. Otherwise the alternative for rational linear inequalities gives a nonzero combination of the forms with nonnegative integer coefficients summing to the zero form. Evaluating in the ordered group contradicts strict positivity.

Finally the same support pattern of the inside translate can be attained over $k$. Its equalities and nonvanishings, together with invertibility, are polynomial conditions over $k$ realized in a field extension. Use the weak Nullstellensatz after adjoining inverses for the nonvanishing conditions. This proves the assertion. #h(1fr) □

The converse is immediate by applying the diagonal powers of a parameter and taking its limit at zero. The argument also explains why a finite residue field causes no difficulty after allowing valued scalar extension.

#pagebreak()
#tag[FROM INVARIANTS TO INTEGRAL COORDINATES   /   84]
= Simultaneous bounds after a change of bases
For a vector write $nu$ for its minimum coordinate valuation, with $nu(0)=+infinity$. Let $F_l$ be the list on page 82, with multidegrees $m_(l b)$. Prescribe a real number $u_b$ for each summand.

#band[*Orbit lemma.* For every $epsilon>0$ one can achieve $nu((g x)_b)>=u_b-epsilon$ for all $b$ by one change of bases $g$ after valued extension if and only if
$ sum_b m_(l b) u_b<=v(F_l (x)) quad "for every "l. $]
Necessity follows by evaluation and integrality of the coefficients. For sufficiency, pass to an algebraically closed valued field with all real values. One may use the monomial extension of page 19 and extend the valuation to an algebraic closure by domination as on page 83. In an algebraic extension every new value has a positive multiple in the old group by the minimum term test on a polynomial equation, so the real value group is preserved. Rescale each component by order $-u_b$. We may thus assume all the invariants are integral and seek common lower order zero.

Suppose $m=sup_g nu(g x)<0$. Choose a sequence of translates with minimum orders tending to $m$, and divide each by a scalar of its minimum order. Pass to the valued field of sequences of page 28. The normalized vectors give a residue vector $z$. Every $F_l$ vanishes there since the division has raised its order by an amount tending to $-m deg F_l>0$.

The residue field here is algebraically closed. Lift a monic polynomial to sequences with coefficient valuations of nonnegative ultralimit. A root chosen at each step has nonnegative limiting valuation by the minimum term test, so its residue gives a root. Apply pages 82–83 to $z$. Lift the resulting basis changes to sequences invertible in the limit. On the normalized vectors every surviving coordinate now has strictly positive weight and each vanishing coordinate has strictly positive limiting valuation. Apply the diagonal weights multiplied by a sufficiently small fixed positive order. All resulting coordinate orders have strictly positive ultralimit.

Undoing the common scalar would therefore give a translate with minimum order greater than $m$ on a set in the ultrafilter. This is a contradiction. #h(1fr) □

#pagebreak()
#tag[THE REPRESENTATION   /   85]
= Exterior powers at the cuts <exterior-test>
Consider a finite tree with at least one edge. Put a physical space $H_v$ at each vertex $v$, allowing dimension one. A line gives the path case. Root the tree for the construction. Put $N_e$ equal to the product of physical dimensions on the side of $e$ away from the root. Assign to each incident pair $(v,e)$ a separate coordinate space $U_(v e)$ of dimension $N_e$.

A representation of the tensor uses vertex tensors $A_v$ and bilinear edge pairings $D_e$. Contract the pairing on each edge against its two incident coordinates. Before contraction take the following independent summands over $ZZ$.
$ &H_v ⊗ limits(⨂)_(e " at " v) U_(v e) && "for each vertex " v, \
 &(⋀^h U_(v e))^* ⊗ (⋀^h U_(w e))^* && "for " e=v w, quad 1<=h<=N_e. $
The notation $⋀^h$ denotes the exterior power. Use the product of the general linear groups of all the $U_(v e)$, acting naturally and with dual actions as indicated. Substitute $A_v$ in the vertex summands and the matrices of $h$-minors of $D_e$ in the edge summands. This substitution commutes with the group actions.

== The degree constraints
In a multihomogeneous invariant from page 82 let $d_v$ be its degree at vertex $v$, and $m_(e h)$ its degree at $(e,h)$. Scalar matrices at the two ends of an edge give
#band[$ d_v=sum_(h=1)^(N_e) h m_(e h) =d_w. $]
Thus all vertex degrees equal some $d>0$ by connectedness and positive total degree. Define the decreasing probability vector at edge $e$ by
$ p_(e j)=1/d sum_(h>=j) m_(e h), quad 1<=j<=N_e. $
Each column of height $h$ contributes one to each of the first $h$ numerators. These labels depend only on the multidegree. The next point is that the specialized invariants can be evaluated directly on the entries of the contracted tensor.

#pagebreak()
#tag[ELIMINATING THE INTERNAL SPACES   /   86]
= Polynomials in the original tensor
Choose the following representation of $T$. Take all edge pairings to be identity matrices. At each vertex other than the root, the physical coordinate and the coordinates arriving from the children together index $N_e$ possibilities, where $e$ is the edge towards the parent. Use the coordinate identification with the outgoing space. The root array is now just the list of entries of $T$ in the corresponding order. This represents every tensor of the given format.

Evaluate an invariant $F_l$ of page 85 there to get $f_l (T)$, homogeneous of degree $d_l$ in the original tensor with integer coefficients. Discard identically zero polynomials, retaining the degree labels of the others.

#band[*Elimination identity.* On every representation with these internal dimensions, the value of $F_l$ after exterior substitution equals $f_l (T)$ for its contraction $T$. This includes singular edge matrices and rank-deficient flattenings.]

*Proof.* First work over $QQ$ at a generic point. If all edge matrices are invertible, independent incidence changes set them to identity. On the open set where the outgoing square maps at all nonroot vertices are also invertible, move from the leaves towards the root. An invertible change on an outgoing coordinate sets this map to the specified coordinate identification. Apply the inverse transpose at its parent to preserve the pairing. Already treated lower vertices are untouched. The last array is forced by the contracted tensor.

All these operations are in the group of page 85, so the claimed equality holds on this nonempty open set. It is an identity of polynomials in the original vertex and edge entries over $QQ$. Both sides have integer coefficients. Hence the identity holds over $ZZ$ and after every specialization. #h(1fr) □

== Padding
Any factorization with smaller internal dimensions can be put into this format by adding zero rows, columns and unused coordinates. Only the polynomial identity is used at the padded point. In particular the argument never tries to invert a padded matrix. This distinction is essential when the input varies in a family with jumping cut rank.

#pagebreak()
#tag[THE POLYHEDRAL CONDITION   /   87]
= Simultaneous bounds on all edge minors <minor-region>
For a matrix $D$ let $s_h (D)$ be the minimum valuation of its $h$-minors, infinite if they vanish. An integral representation of $T$ on the tree will mean that the vertex tensors are integral. The edge pairings are allowed to be fractional. We permit valued extension, always preserving the original valuation.

#band[*Minor theorem.* Prescribe arbitrary finite real bounds $b_(e h)$, $1<=h<=N_e$. There is an integral representation with $s_h (D_e)>=b_(e h)$ for every edge and size exactly when
$ sum_(e,h) m_(l e h) b_(e h)<=v(f_l (T)) quad "for every " l . $
The same condition works if internal dimensions are required to equal the corresponding flattening ranks, ignoring sizes beyond a rank.]

*Proof.* Necessity follows from pages 85–86 by evaluating the multihomogeneous invariants with integral coefficients. For sufficiency use the coordinate representation on page 86, with the exterior substitution. Impose lower bound zero on the vertex summands and $b_(e h)$ on the exterior summands. The inequalities are exactly those of the orbit lemma on page 84. A change of bases preserves both the contraction and the exterior substitution.

Take successive errors tending to zero, all in the fixed larger field used in that lemma. In the field of sequences on page 28 each vertex and edge entry now defines an element, since the size-one bounds and the vertex bounds keep the orders bounded below. Contraction and minors are polynomial, so the resulting arrays represent precisely $T$ with all the required bounds. This proves exact existence in an extension, as distinct from approximate existence in the fixed field.

== Removing extra dimensions
Cut a single edge and contract the two sides separately. The flattening is $U D_e V^"T"$. By integral invertible changes of the two incidence coordinates, make the redundant columns of $U,V$ zero using Smith reduction. Delete them and the corresponding rows or columns of $D_e$. The remaining matrix has rank exactly the flattening rank. Reduce it by integral Smith operations, absorb the changes into the two vertex tensors and delete zero directions. No minor minimum decreases by Cauchy–Binet. No other edge matrix changes. Repeating over all edges proves the last assertion. #h(1fr) □

#pagebreak()
#tag[THE ACTIVE COORDINATES   /   88]
= Which labels can occur?
For each edge $e$ write $n_e$ for the rank of its flattening on $T!=0$. The list on page 81 may be enlarged by any multihomogeneous invariants of page 85. Every inequality they add is necessary on page 87.

In particular add the ordinary $h$-minors of the flattening at each edge. To obtain the corresponding invariants before exterior substitution, contract each component after cutting $e$, using the size-one edge coordinates everywhere else. Use the $h$th exterior powers of these two partial matrices, with the selected physical rows and columns, and pair them through the independent size-$h$ summand of $e$. The changes on the internal coordinates cancel by functoriality of exterior powers. Cauchy–Binet gives exactly the desired minor after substitution.

#band[*Support of the labels.* The union of the supports of the surviving $p^l_e$ is exactly the first $n_e$ coordinates, on every edge.]

Indeed a minor of size $n_e$ is nonzero. In the other direction represent $T$ with each edge of rank $n_e$ by the compression on page 87, adding zeros to restore the original format. Any positive degree in a higher exterior summand gives zero on this representation and hence zero on $T$. This proves the assertion, and in particular the convex hull is nonempty.

== A linear description for arbitrary trial spectra
Let $d_(e j)$ be finite real numbers for $1<=j<=n_e$, and impose
$ sum_e p^l_e dot d_e <= c_l quad "for all surviving labels" . $
These are the inequalities of page 87 for $b_(e h)=sum_(j<=h) d_(e j)$ through the active ranks, after division by the degrees $d_l$. The numbers at higher sizes may be arbitrary.

A feasible list gives an integral representation whose ordered Smith partial sums dominate these prescribed prefix sums. The conclusion remains true after sorting the trial list increasingly on each edge, since that only decreases its prefix sums. Conversely the actual finite Smith lists of every minimal representation are feasible. Thus a finite polyhedron controls the order comparisons for all interval costs at once.

#pagebreak()
#tag[THE ENTROPY DUAL   /   89]
= Why the convex hull gives the value
Give each edge a positive length $w_e$ and define $F$ as the infimum of the total edge matrix cost over integral representations after valued extension. For the path this is $Pi(T)$ by pages 40 and 46–47. Conversely every such representation on the path is a restriction of its matrix wires over the extension, so its cost bounds the intrinsic value from above.

By pages 87–88 and the partial sum comparison on page 8,
$ F=inf_d sum_e w_e log sum_(j<=n_e) exp(-s d_(e j)/w_e) $
under the linear inequalities on page 88. This identity also holds for the tree factorization problem. The Gibbs inequality on each edge and the inequalities for $d$ show
$ F>=max_((p,c) in cal(P)_T) (sum_e w_e H(p_e)-s c)=:M. $

== An explicit minimizing trial
At a maximizer all coordinates through rank $n_e$ are positive. Mixing in a point with a missing coordinate increases entropy by order $-epsilon log epsilon$ against linear losses. Strict concavity in the marginal tuple and $s>0$ give uniqueness of the tuple and its cost.

Differentiating towards each generating point of the hull gives
$ -sum_e w_e sum_j p^l_(e j) log p_(e j)-s c_l <= M. $
Choose constants $a_e$ with $sum_e a_e=-M/s$. Then
#band[$ d_(e j)=-frac(w_e,s) log p_(e j)+a_e $]
is feasible, and its total cost is $-s sum_e a_e=M$. This proves the formula on page 81 and also attainment of $F$ on a valued extension.

For any actual minimizing chain all the Gibbs inequalities for this maximizing tuple are equalities. Thus the marginal vectors are exactly the probabilities of its ordered Smith lists. The same applies to a minimizing tree representation of minimal dimensions. The valuation term $c$ equals the sum of the corresponding mean orders, since the linear comparison must be tight.

All constructions used only the format to choose the test polynomials. The same list works for different coefficients, different valuations and every choice of positive lengths and scale. A polynomial newly vanishing at the input simply drops out.

#pagebreak()
#tag[DUALITY FOR THE MINORS   /   90]
= The intrinsic convex function <spectrum-cost>
For each cut prescribe a decreasing probability vector $p_e$ through rank $n_e$. Let $C_T (p)$ be the least $c$ with $(p,c) in cal(P)_T$, using $+infinity$ if none exists. Ignore padded zeros. Although the list of polynomials is not unique, this function is intrinsic.

#band[*Dual formula.* Among all representations of page 87 with minimal dimensions, integral vertices and ordered edge spectra $alpha_e$, one has
$ C_T (p)=sup sum_e p_e dot alpha_e . $]
*Proof.* Maximize $sum_e p_e dot d_e$ over the polyhedron on page 88, with unrestricted real coordinates. Ordinary linear programming duality gives the stated minimum of $c$. Indeed the dual coefficients on the inequalities are nonnegative and must express $p$ as a combination of their probability labels. They sum to one by summing coordinates at any one edge. If the dual is infeasible the primal is unbounded, since it has a feasible point with all coordinates sufficiently negative.

Every actual spectrum is feasible. Conversely the minor theorem produces actual spectra with all prefix sums at least the prescribed prefix sums. Pairing with a decreasing nonnegative vector is a nonnegative combination of those sums. This proves equality. #h(1fr) □

For instance on a single interval this is just $p dot alpha(T)$. On several intervals the common representation in the supremum encodes simultaneous restrictions on the edge orders. The supremum also shows why the lower boundary of the polynomial hull is unchanged under integral changes of physical coordinates. An invertible integral map and its inverse preserve the family of possible representations.

== What the readings can recover
For the path, take the closed convex set of all $(h_1,dots,h_r,c')$ with $h_i<=H(p_i)$ and $c'>=c$ for some $(p,c) in cal(P)_T$. Convexity follows by concavity of entropy, closedness by compactness of the hull. All readings for positive gaps and scales determine exactly this set. Its support in directions $(w,-s)$ is the formula on page 81. Any separating direction with finite support has this sign pattern allowing zeros, by the unbounded directions of the set. Approximate it by strict signs using continuity of the maximum on the compact hull.

#pagebreak()
#tag[COMPATIBLE PATHS   /   91]
= A simultaneous transport test for the line
For at least two intervals use any minimal tensor train as on page 23, permitting valued extension. Use the paths of page 41 and their entry costs. For a probability vector $p_i$, let $K(p_i)$ be the convex hull of all permutations of $p_i$.

#band[*Equivalent formula.* The function $C_T (p)$ of page 90 is the supremum over such trains of the minimum expected path cost subject to the $i$th marginal lying in $K(p_i)$ for every $i$. An empty feasible set has minimum $+infinity$.]

*Proof.* For a fixed train take the free left and right potentials of page 23. The ordered weighted sum for an interval is the minimum of $q_i dot (l_i+rho_i)$ over $q_i in K(p_i)$ by the rearrangement inequality. Sort the orders increasingly and the probabilities decreasingly. Thus maximize a variable bounded by the finitely many sums for all simultaneous permutations, subject also to the entry inequalities
$ rho_(i j)+l_(i+1,k)<=c_i (j,k). $

The dual has a probability law on the choices of permutations, and nonnegative coefficients on the allowed pairs at every interior site. Matching the free potentials gives consecutive couplings with the same marginal $q_i$ on each shared interval. The $q_i$ can be chosen independently in their respective convex hulls by taking a product law on permutations. Consecutive couplings combine into a path law by conditional transitions. The objective is the expected path cost. The primal is feasible, so absence of such a law means unboundedness.

Finally take the supremum over bases and factorizations. These trials give exactly the supremum on page 90. Indeed the two potential lists place the diagonal matrices on the edges by page 24. Conversely Smith reduction of the edges puts a minimal representation into this form. At the two physical ends one can revert to the prescribed endpoint convention without losing any ordered lower bound, as explained below.

More precisely, use the cut spaces of page 46. The first source lattice contains the image of the integral input, and the last target is contained in the ambient intersection. Shrinking the first source to that image and enlarging the last target to the intersection weakly increase every Smith partial sum by Cauchy–Binet. In reduced format the endpoint changes are now integral invertible. #h(1fr) □

#pagebreak()
#tag[PLACEMENT, SCALE AND SPECIALIZATION   /   92]
= Finite data in families
Fix the format of the line. Substituting any polynomial family of tensors into the list of page 81 gives a finite family of ordinary polynomials in the parameters. At the trivial valuation only their vanishing matters. Thus the entire function of the gaps is constant on each common zero and nonzero stratum. On a valued arc their orders suffice, including the effects of cancellation. No rank or genericity assumption about the special fiber is needed.

#band[*All but finitely many primes.* For an integral tensor over a number field, all collinear log values agree with the trivial-valuation values at every finite place outside a single finite set, simultaneously for all positive gaps and scales. The same agreement holds after reduction there, with the trivial valuation on the residue field.]

Indeed remove the primes dividing a nonzero value $f_l (T)$. The surviving list and every valuation in it then agree with the trivial case. The list is uniform over characteristics. To cover all orderings and coincidences of a fixed set of legs, take a finite union over ordered groupings.

== Algebraicity at rational proportions
Suppose $v$ is discrete with unit $g>0$, the proportions $theta_e=w_e/W$ are rational and $q=exp(-s g/W)$ is algebraic. Then $Z=exp(Pi/W)$ and the optimal marginal probabilities are real algebraic. As functions of $0<q<1$ with the proportions fixed they have semialgebraic graphs.

To see this, put $r_l=c_l/g$ and write $p=sum_l x_l p^l$ for probabilities $x_l$ over the surviving list. Require $p$ positive through every active rank. The supporting inequalities on page 89 become
$ q^(r_l) product_(e,j) p_(e j)^(-theta_e p^l_(e j))<=Z, $
with equality whenever $x_l>0$. These conditions are also sufficient. Taking the weighted sum of the log equalities gives the objective at the candidate point and the inequalities give its supporting plane. All exponents are rational. Clear denominators on positive variables and eliminate the $x_l$ by real quantifier elimination. Since $Z,p$ are unique, this proves both assertions. For a single nonzero scalar the conclusions follow directly.

The argument separates a finiteness statement from the problem of producing small explicit polynomials in a given format. The next calculation exhibits all the needed data for two-dimensional endpoints.

#pagebreak()
#tag[TWO-DIMENSIONAL ENDPOINTS   /   93]
= One extra determinant <pencil>
Let $T$ have arbitrary middle dimension and both endpoints of dimension two. Write its middle slices $T_j$ as matrices. Use unit span, gaps $a,b=1-a$ and positive scale $s$. Subtract the least entry valuation $A$ by dividing the tensor by an entry of that order. In the normalized tensor define
+ $L,R$ as the second Smith orders of the two endpoint flattenings, with $+infinity$ if absent,
+ $D$ as the minimum coefficient valuation of $det(sum_j X_j T_j)$ after normalization.

The polynomial uses independent formal variables. Its coefficients are individual determinants and their polarizations. Each polarization is the determinant at the sum of two slices minus the two individual determinants. Thus the same minimum is obtained from determinants on single slices and pairwise sums, even over the binary field.

#band[*Pencil formula.* For full endpoint ranks, $max(L,R)<=D<=L+R$. Set
$ x=min(L,max(D-R,a D)), quad y=D-x. $
Then
$ Pi(T)=-s A+a log(1+exp(-s x/a))+b log(1+exp(-s y/b)). $]
A missing left rank reduces the answer to $-s A+b log(1+exp(-s R/b))$ by the matrix rule, including the case of two missing ranks. Reflect for a missing right rank alone.

== Reduction to one entry
Use integral invertible operations to put the slice containing the chosen unit in diagonal form $(1,c)$. Subtract multiples of that slice to clear the first entry of all other slices. The three orders are unchanged by invertible integral operations, since the determinant polynomial changes by a unit and an invertible substitution. The other matrices are
$ mat(0,v_j;u_j,d_j). $
Write $U=min v(u_j)$, $V=min v(v_j)$ and $H=min(v(c),min v(d_j))$ with empty minima infinite. Then
$ L=min(U,H), quad R=min(V,H), quad D=min(H,U+V). $
For the last equality use multiplicativity of minimum coefficient valuation on the product of the two linear forms in the determinant. There is no cancellation with the terms involving the distinguished variable. The asserted bounds on $D$ follow immediately.

#pagebreak()
#tag[THE TWO FREE POTENTIALS   /   94]
= Where the placement enters the answer
Every split $x+y=D$ with $D-R<=x<=L$ gives feasible potentials $(0,x)$ and $(0,y)$ in the reduction on page 93. This proves the upper bound.

Conversely take any trial on page 6. Order its two lists increasingly. Write $r$ for the sum of the two minima and $X,Y$ for the respective spreads. On the normalized tensor,
$ r<=0, quad 2r+X<=L, quad 2r+Y<=R, quad 2r+X+Y<=D. $
The first inequality tests one entry. A maximal minor of either endpoint flattening uses both of that endpoint’s coordinates. The determinant polynomial uses both coordinates at both ends. This proves the remaining three inequalities in every integral basis.

== A supporting probability pair
Let $x,y$ be the displayed choice on page 93. Put $p=1/(1+exp(s x/a))$, $q=1/(1+exp(s y/b))$. Both are at most one half. We claim
#band[$ r+p X+q Y <= p x+q y. $]
If $p=q$, use the last minor bound and $r<=0$. If $p>q$, then $x<a D$, hence $x=L$. Use
$ r+p X+q Y=(1-2p)r+(p-q)(2r+X)+q(2r+X+Y)
 <=(p-q)L+q D. $
The other case follows by reflection. Evaluation of the two log sums by the Gibbs inequality at probabilities $(1-p,p)$ and $(1-q,q)$ now gives the lower bound. Equality holds at the proposed potentials. #h(1fr) □

== Recovering the data
At any one positive scale, if $A$ is known, the full placement curve gives $L,R$ by taking the two endpoint limits. Its least log value is $-s A+log(1+exp(-s D))$, attained when $a D$ lies in $[D-R,L]$. This follows either from strict convexity in $x$ or from the unconstrained two-interval minimum. For $D=0$ every placement works. Varying scale also recovers $A$ from the limiting slope at infinity.

For the larger question of generators of the polynomial semi-invariant ring see #link("https://arxiv.org/abs/1902.08014")[Domokos]. Here the claim concerns only the measurements needed for the value.

#pagebreak()
#tag[AN ACTION THAT THE THREE FLATTENINGS MISS   /   95]
= The discriminant of a quadratic order <pencil-order>
Take $O=k[[t]]$, $m>=1$ integral and $m<=l<=2m$ integral. In the generic algebra with $x^2=t^(2m-l)$ take
$ B=O[ x ], quad A=O[ t^(l-m) x ], quad C=O+O t^(-m) x. $
Use the displayed generators together with one as bases. For the tensor of multiplication $A times B arrow.r C$, the two middle slices are
$ T_1=mat(1,0;0,t^l), quad T_x=mat(0,t^m;t^m,0). $
Indeed the product of the two nonconstant generators is $t^m$. The output is a lattice and need not be an order.

#band[*Separation.* Every one of the three flattenings has Smith list $(0,m)$ independently of $l$. Nevertheless
$ exp Pi_(1/2,s) (T)=1+exp(-s l). $]
In the display $1/2$ means the midpoint. The endpoint lists follow from the two slices. For the middle flattening their supports are disjoint and their least orders are zero and $m$. The determinant polynomial is
$ t^l X_1^2 - t^(2m) X_x^2. $
Thus $D=l$ and $x=y=l/2$ in the notation of page 93. The formula follows. It also holds in characteristic two, where the separability conclusion below is not used.

== A classical meaning for the missing order
Assume now that the residue characteristic is different from two. The square of the nonconstant input generator is $t^l$, so the trace discriminant of $A$ has order $l$. Taking two even choices for $l$ at $m>=2$ keeps the generic algebra split on both sides. In this family the placed tensor recovers a classical invariant of the input order which every flattening Smith list has forgotten.

The additional polynomial on page 93 explains the distinction. The loss occurs when one passes from a family of maps to their separate flattening orders. For these endpoint dimensions, ordinary degree-two data suffice in every format and characteristic. The next page bounds the degree needed when the endpoint dimensions grow.

#pagebreak()
#tag[MEASUREMENT DEGREE   /   96]
= A degree obstruction in every size
Fix $n>=2$ and consider two $n times n$ slices over $CC((t))$. Even if all three flattening Smith lists are supplied, no predetermined finite list of polynomials in the entries of total degrees less than $n$, observed through their valuations, determines the midpoint value. The coefficients of the probes may lie in the ground field.

*Proof.* Fix $m>=1$. Let $U,V$ be constant invertible matrices and $B$ a constant matrix with bottom right entry zero but with nonzero last row and last column. For integral $m<=l<=2m$ take
$ T_1=U "diag"(1,dots,1,t^l) V, quad T_2=t^m U B V. $
Each endpoint flattening has $n-1$ zero orders and one order $m$. The middle flattening has orders $0,m$ since the reduced rank-$n-1$ diagonal and $B$ are independent. Contraction to the first slice gives a lower bound. For the upper bound give each last coordinate potential $l/2$ with the others zero, after undoing $U,V$. The last entry of $B$ vanishes and $m>=l/2$, so these are feasible on page 6. Consequently
#band[$ exp Pi_(1/2,s) (T)=n-1+exp(-s l). $]

== Why generic constant changes suffice
Write $M=U "diag"(1,dots,1,0)V$ and $N=U B V$. No nonzero polynomial of total degree less than $n$ in two matrix variables vanishes on all these pairs. Indeed vanishing would persist when the nonzero conditions on the last row and column of $B$ are dropped, by density. This includes every pair with a prescribed common zero row and first matrix of rank $n-1$. Choose $U$ so its first $n-1$ columns span that coordinate hyperplane. Density then removes the rank condition. Every monomial of degree less than $n$ misses some row, so vanishing on each common zero row subspace forces every coefficient to vanish.

In each nonzero probe substitute formal matrices $X,t^m Y$ and take its first nonzero coefficient polynomial in $t$. It still has degree less than $n$. A common generic choice of $U,V,B$ keeps all these finitely many polynomials nonzero at $(M,N)$. The positive order perturbation of $M$ does not change any of their leading values. Varying $l$ proves the assertion. #h(1fr) □

#pagebreak()
#part[VI   /   From integral orders to scalar readings][CONSTRUCTION   /   97]
= Why the same label appears twice <action>
Let $O$ be a discrete valuation ring with fraction field $K$, uniformizer $t$ and $v(t)=1$. Let $A$ be a finite flat commutative unital $O$-algebra of rank $n>0$ with $A ⊗_O K ≃ K^E$, where $E$ has size $n$. The primitive factors label the geometric sheets. Each element of $A$ is integral over $O$ and each of its coordinates belongs to $O$. Flatness gives an injection. The integral closure is $B=O^E$, since its elements are integral over $O$ and it is integrally closed in $K^E$.

For polynomial equations, choose the admissible locus and the finite flat model first. When a splitting extension is needed, take the base change of that model before normalizing. The object under study is the resulting order $A subset.eq B$. Pages 70–71 prove exactly when changing the order of operations changes the scalar.

== Restrict the regular representation
Multiplication on the split generic algebra restricts to $A times B arrow.r B$. With a basis $f_1,dots,f_n$ of $A$, let $V_(j i)=f_j (i)$ and let $v_i$ be its $i$th column in the dual basis. Then
#band[$ C(A) in A^* ⊗ B^* ⊗ B, quad C(A)=sum_(i in E) v_i ⊗ e_i^* ⊗ e_i. $]
The evaluation functional selects the eigenvalue. The second leg reads the input on that sheet and the third returns the output there. This construction only uses the algebra map from the order to its normalization.

== Operations before measurement
For $S subset.eq E$ write $A_S$ for the image in $O^S$. Project the two sheet factors onto $S$. The first factor now records generators of $A_S$. A basis and any finite generating list are related by integral maps in both directions. Denote the action of any generating matrix $V$ by $C(V)$.

Disjoint union gives the direct sum of actions. The fiber product of two such families gives their tensor product with corresponding legs grouped, since the product basis evaluates by the Kronecker product on pairs of sheets. These assertions follow entry by entry. Over an extension of ramification index $e$, base change multiplies integer Smith orders by $e$. Dividing the new scale by $e$ preserves the numerical formulas below.

*Example.* For $A=O[x]/(x(x-t^m))$, $m>=1$, evaluation gives the pairs congruent modulo $t^m$. Both abstract fibers stay fixed as $m$ varies. The extension of functions across the collision changes.

#pagebreak()
#tag[INTEGRAL RESTRICTION   /   98]
= An exact test for inclusion
An integral restriction applies one $O$-linear map to each of the three factors. The factors are kept distinct and in this order. We allow singular maps.

#band[*Theorem A.* For split orders $A,A'$ of the same rank $n$, the action $C(A)$ restricts integrally to $C(A')$ if and only if, after a permutation of the sheets, $A' subset.eq A$. In particular integral equivalence of the actions is equivalent to isomorphism of the orders as $O$-algebras.]

*Proof.* Use bases on both sides. Inclusion expresses each target function as an integral combination of source functions. This gives the first map. The same permutation acts on the two sheet legs.

Conversely, let $P,Q,R$ give the restriction. Over $K$ the evaluations form a basis of the first factor. Consequently each flattening of either tensor has rank $n$. All three maps are invertible over $K$. Contracting the first leg with arbitrary dual vectors therefore gives
$ "span"_K { (Q e_i)(R e_i)^("T") : i in E } = "Diag"_n (K), $
where we use coordinate columns also on the dual leg. A nonzero rank-one diagonal matrix is supported at just one diagonal entry. Thus the columns of $Q$ and $R$ are scaled coordinate vectors with the same permutation. Absorb it into the indexing.

Let $u_i$ be the product of the two nonzero entries on sheet $i$. Each $u_i$ is integral. We have $V'=P V "diag"(u)$, hence $A' subset.eq u A$ in coordinatewise notation. Since $bold(1) in A'$, we have $u^(-1) in A subset.eq O^E$. All $u_i$ are therefore units. Moreover $u in A$ since the polynomial $product_i (X-u_i^(-1))$ annihilates $u^(-1)$ and has unit constant term. It expresses the inverse as a polynomial over $O$. Thus $u A=A$.

Restrictions in both directions give inclusions with equal finite colengths, hence equality after a permutation. Every algebra isomorphism extends over $K$ and permutes the primitive factors. This proves both implications. #h(1fr) □

== The equal rank hypothesis
A restriction deleting sheets need not be an inclusion in the same ambient algebra. It gives the image order on those sheets. The theorem addresses maps between equally large actions, without a claim that all maps of unequal sizes come from deleting sheets.

#pagebreak()
#tag[LOCAL RULES   /   99]
= From the action to a number
Place the three factors at $0,a,1$ on a line, $0<a<1$. Fix $s>0$. Use the functional $Pi$ of page 2 for valuation $s v$. Pages 6–18 prove existence and uniqueness here. Page 22 treats the whole line.

+ Products add values and $Pi(c)=-s v(c)$ for scalars.
+ Integral restrictions cannot increase the value.
+ For disjoint direct sums at every site of width $w>0$, $exp(Pi/w)$ adds. Width is the distance between the extreme sites. At zero width the log value is the maximum.

Write $Z(V)=exp Pi(C(V))$ and set $Z(0)=0$. Ordinary addition at width one is subadditive for $Z$ by folding together the disjoint blocks. A matrix at distance $a$ with finite Smith orders $alpha_j$ has log value
$ M(V)=a log sum_j exp(-s alpha_j/a) $
by integral row and column reduction. An identity wire of size $m$ between sites at distance $w$ has log value $w log m$.

== A symmetric block
Consider any integral matrix with $n$ nonzero columns, allowing dependent columns. Suppose a transitive permutation group on the columns preserves its row module. We claim
#band[$ Pi(C(V)) = (1-a) log n + M(V). $]
By integral row operations and deleting redundant rows write $V="diag"(t^(h_i))U$, with the rows of $U$ independent modulo $t$. This follows from Smith reduction by retaining the inverse column operation inside $U$. General column operations on $V$ do not preserve the action.

The product of the diagonal matrix at $0,a$ with an identity wire of size $n$ at $a,1$ restricts to the action. The middle map sends the pair $(i,j)$ to $U_(i j)e_j$. This proves the upper bound.

== Thresholds in a tensor power
Take $k$ copies. There are $N=n^k$ columns and row exponents $H$ given by sums of the $h_i$. For any integer $b>=0$ keep the rows with $H<=b$. After dividing each by its own power of $t$, their reductions span a space of dimension $r_b$, the number kept. This space is invariant under the transitive product group. Indeed it is the reduction of $t^(-b)(L ∩ t^b O^N)$ for the row module $L$ of the power, since the unscaled rows extend to an integral basis.

#pagebreak()
#tag[SYMMETRY AND POWERS   /   100]
= Recovering a common label
For a threshold with $r_b>0$, choose $r_b$ columns independent in the reduced matrix. All their translates under the product group $G$ remain independent. With multiplicities, each column occurs in $m=abs(G)r_b/N$ translates by transitivity. Number its occurrences separately from $1$ to $m$.

Supply a wire indexed by $G$ at $0,a$. At site zero discard rows above the threshold and multiply retained rows by $t^(b-H)$. For each $g$, the unscaled columns in the translate are independent modulo $t$. An invertible minor therefore gives an integral decoder taking each such column to the basis vector indexed by its column $j$ and occurrence $l$. At site $a$ discard pairs $(j,g)$ outside the translate and send the rest to $(j,l)$. Site one retains $j$.

The output is $t^b$ times the common diagonal on $N$ labels and a wire of size $m$ at $0,a$. Hence
$ k Pi(C(V)) + a log abs(G) >= log N + a log m - s b. $
Writing $m_b$ for the number of rows of exponent exactly $b$, we have $r_b>=m_b$ and
$ (sum_i exp(-s h_i/a))^k = sum_b m_b exp(-s b/a). $
Take a largest summand. There are at most $1+k max_i h_i$ summands. Substitute $m$ above, divide by $k$ and pass to the limit. The loss tends to zero and proves the lower bound on page 99.

== Removing the symmetry hypothesis
For an arbitrary $V$, partition the columns of its $k$th power by the multiplicities $beta$ of the letters in a word. Each type matrix $V_beta$ admits a transitive action by position permutations, realized also on its rows. Set $b_beta=M(V_beta)$ and $N_beta=k! / product_i beta_i!$. Projection onto one type and subadditivity on recombination give
#band[$ max_beta N_beta^(1-a) exp(b_beta) <= Z(V)^k <= sum_beta N_beta^(1-a) exp(b_beta). $]
There are at most $(k+1)^n$ types. The maximum and sum therefore have the same limiting logarithm per copy. This reduction only needs the three local rules. We next express the limit using ordinary minors.

#pagebreak()
#tag[VARIATIONAL FORMULA   /   101]
= The calculation by minors
For $A subset.eq E$ write $delta(A)$ for the least valuation of a minor on exactly those columns, with $delta(emptyset)=0$ and $+infinity$ for dependence. In this section $A$ denotes a subset. For real column prices $u_i$, define $M(V;u)$ by replacing the scaled orders $s alpha_j$ in the matrix formula by consecutive differences of
$ D_j (u)=min_(abs(A)=j) (s delta(A)-sum_(i in A) u_i), quad D_0=0 $
up to the rank. At rational multiples of $s$ this amounts to scaling columns over a ramified extension, by the determinantal ideal formula. All finite differences used here are continuous in the prices.

Let $P$ be the closed convex hull of all $(beta/k,b_beta/k)$ from page 100. Heights are bounded above by $M(V)$ and below using a nonzero entry per column. Use the entropy $H(p)=-sum_i p_i log p_i$ with $0 log 0=0$. Then
$ log Z(V) &= max_((p,b) in P) (b+(1-a) H(p)), \
  M(V;u) &= max_((p,b) in P) (b+p · u). $
For the first equality apply $log N_beta=k H(beta/k)+O_n (log(k+1))$ to page 100. Concatenating words embeds the tensor product of two type matrices as a column restriction of the combined type. Thus convex combinations can be approximated in frequency with at least the proposed height, repeating each type proportionally to its weight divided by its length. This justifies the convex hull and the limiting maximum.

For the second equality a priced type gains $beta · u$. Recombining the matrices costs at most $a n log(k+1)$ in log value over the largest type. Indeed, for column concatenation the numbers of Smith orders below each threshold are subadditive. After common integral scaling these are minimal generator counts for images modulo powers of the uniformizer, and the images add. Summing the threshold bounds with positive geometric weights proves the estimate. Smith orders add under tensor products. This proves the assertion at rational prices in units of $s$ and then by continuity.

#band[$ log Z(V)=inf_(p_i>0, sum p_i=1) M(V;-(1-a)log p). $]
At a maximizer of the first display involving $P$, all frequencies are positive. Mixing in a missing pure letter gains entropy of order $-epsilon log epsilon$ at linear cost. The directional derivative then gives the supporting price $u_i=-(1-a)log p_i$. Conversely $H(x)<=-sum_i x_i log p_i$ gives the bound for every trial.

#pagebreak()
#tag[COMPARISON   /   102]
= What the scalar table remembers <comparison>
Return to a full lattice $L subset.eq O^E$ with generating matrix $V$. Write $L_S$ for its projection. Then $delta(S)="length"_O (O^S slash L_S)$ by Smith reduction. Write $Z_s (S)$ for the reading on $S$.

#band[*Theorem B.* At any fixed $a,s$ in the stated ranges and any cutoff $k$, three labelled tables on $abs(S)<=k$ determine each other. They are the readings $Z_s (S)$, the colengths $delta(S)$ and the Smith lists on the projected lattices.]

*Proof.* Let $m=abs(S)>0$, $w(A)=exp(-s delta(A)/a)$ and $d_i=p_i^((1-a)/a)$ for positive probabilities on $S$. Exponentiating the differences on page 101 gives
$ G_j=max_(A subset.eq S, abs(A)=j) w(A) product_(i in S without A)d_i, quad
 F(S)=Z_s (S)^(1/a)=inf_p sum_(j=1)^m G_j/G_(j-1). $
The common product of the $d_i$ cancels in the ratios. For the inverse, assume proper subset weights known. Write $U$ for the sum of the first $m-1$ terms and $B=G_(m-1)$. Then $0<B<=1$ and
$ w(S)=sup_p B(F(S)-U). $
Indeed the last term in the objective is $w(S)/B$. A trial within $epsilon$ of the infimum gives a lower bound missing at most $B epsilon$. This proves inversion by induction from the empty weight one. Finally the sum of the first $j$ Smith orders on $S$ is the minimum of $delta(A)$ over its $j$-subsets. Taking $j=m$ recovers the full colength. Page 239 extends this to arbitrary ranks. #h(1fr) □

== A single subset with variable scale
The full rank assumption also gives a direct differential interpretation. Let $alpha_i$ be the Smith orders on $S$. Then
$ m exp(-s delta(S)/m) <= Z_s (S) <= m^(1-a) (sum_i exp(-s alpha_i/a))^a. $
For the upper bound use uniform probabilities. For the lower bound apply the arithmetic–geometric mean inequality to the $m$ ratios. Their product is $w(S)/product_i d_i$ and $product_i p_i<=m^(-m)$. Both bounds have the same first derivative at zero, so
#band[$ delta(S) = lim_(s arrow.r 0^+) (m-Z_s (S))/s. $]
The limit uses the numerical formula across scales. It requires no common choice of optimizers.

#pagebreak()
#tag[MONOTONICITY   /   103]
= When equality forces membership
The comparison theorem uses many restrictions to invert a scalar table. For two comparable lattices, one scalar gives a strict test.

#band[*Theorem C.* Suppose $t^c O^E subset.eq L subset.eq L' subset.eq O^E$ and $ℓ="length"_O (L' slash L)$. For any one interior site and positive scale,
$ Z_s (L')^(1/a)-Z_s (L)^(1/a) >= (s/a) exp(-s c/a) ℓ. $
Here $Z_s (L)$ denotes the full reading of any generating matrix. The lattices need not be algebras.]

*Proof.* Apply the same nonnegative price vector $u$ to both lattices. Write $x_j$ and $y_j$ for the successive scaled orders of $L$ and $L'$ after pricing. Then
$ y_j <= x_j <= s c, quad sum_j (x_j-y_j) = s ℓ. $
For rational prices in units of $s$, extend the ring and apply the same diagonal column scaling to both lattices. The inclusions persist and the smaller priced lattice still contains $t^c O^E$ over the extended ring because each price is nonnegative. Inclusion decreases every ordered Smith exponent. Indeed, after common integral scaling the image of the smaller lattice modulo any uniformizer power is a submodule of the larger image. Over a discrete valuation ring such a submodule needs at most as many generators, by lifting to a free presentation. The resulting threshold inequalities give the coordinatewise bounds. The sum follows by the top determinant, since the price corrections cancel. Continuity gives the real case.

Now $exp(-y_j/a)-exp(-x_j/a) >= exp(-s c/a)(x_j-y_j)/a$ by the mean value theorem. Sum and take infima on the common probability simplex of page 101. The bound is independent of the probabilities. #h(1fr) □

== Appending a function
For specified values $f in O^E$ append one row $f$ to a generating matrix of $L$. The new row span is $L+O f$. The full reading stays equal exactly when $f in L$. The length gained is the least $h>=0$ with $t^h f in L$, by the annihilator of the class of $f$.

Thus the set of rows that leave the reading unchanged is precisely the lattice. This test requires the ability to supply an external row with identified coordinates. A classical Smith computation also performs it. The next example shows why ordinary subset data cannot replace that input.

#pagebreak()
#tag[SEPARATION   /   104]
= Three sheets already hide a parameter
Take $O=QQ[[t]]$, a list $x$ of $n$ distinct rational numbers and the subalgebra $A_x=O[t x]$ of $O^n$. Equivalently this is the coordinate ring of $product_i (X-t x_i)=0$ over $O$. A basis has rows $t^j x^j$ for $0<=j<n$, with powers coordinatewise. For any $m$ columns the first $m$ rows give a Vandermonde unit times $t^(m(m-1)/2)$. Other row choices contribute at least this order. Therefore
$ delta(S)=binom(abs(S),2), quad (alpha_j)=(0,1,dots,m-1). $

#band[*Theorem D.* All these orders of the same rank have identical readings on labelled subsets with function leg at zero for every positive scale and every interior site, even with repeated sheet labels. Two of the orders have equivalent integral action tensors exactly when their point sets are affinely equivalent over $QQ$.]

*Proof.* For ordinary subsets apply Theorem B. On repeating columns every minor that uses a duplicate vanishes, while the other minima are unchanged. Page 101 applies up to the rank and gives identical readings.

By Theorem A the orders must agree after relabelling for integral equivalence. Modulo $t^2$ every element of $A_x$ has form $c bold(1)+t(d bold(1)+b x)$ with $c,d,b in QQ$. Thus $t y in A_x$ forces $y=d bold(1)+b x$, with $b != 0$ for $n>=2$. Conversely this relation makes the two generators expressible in terms of one another. Rank one is immediate. #h(1fr) □

== The first failure and a distinguishing row
Take $x=(0,1,2)$ and $y=(0,1,3)$. Only the first set contains the midpoint of the other two points. Every rank-two split order consists of pairs congruent modulo a single power of $t$, by subtracting the first coordinate times the unit. Hence rank three is minimal for ambiguity up to isomorphism.

At $a=1/2$, $exp(-2s)=1/2$, both original squared readings are $3(1+1/2+1/4)=21/4$. Appending $t x$ preserves the first. In the second the rows $bold(1),t y,t x$ span $O bold(1)+t O^3$, giving $3(1+1/2+1/2)=6$. For either computation the subset weights depend only on size. Sorting probabilities increasingly gives the objective $sum_j exp(-2s alpha_j)/p_j$, minimized at uniform probabilities by rearrangement and $sum 1/p_j>=n^2$.

#pagebreak()
#tag[FINITE OPTIMIZATION   /   105]
= An exact formula using permutations <scale>
Let $L subset.eq O^E$ be a full lattice, $n=abs(E)$ and $q=exp(-s/a)$. For a permutation $pi$ define the vector $h^pi$ by giving label $i$ the increment $delta(S ∪ {i})-delta(S)$, where $S$ consists of its predecessors. Write $cal(H)$ for the finite set of these vectors. Every vector sums to $D=delta(E)$. For a probability law on $cal(H)$, write $𝔼$ for expectation and $h$ for the random vector.

#band[*Lemma.* The exponential reading on the full set is
$ Z_s = max_"laws" sum_(i in E) (𝔼 q^(h_i))^a . $
The same law must be used on all coordinates. This formula involves no limiting optimization over tensor powers.]

*Proof.* For $y_i>0$ put $P_j=max_(abs(S)=j) q^(delta(S)) product_(i in S)y_i$. Then
$ sum_(j=1)^n P_j/P_(j-1) = max_(h in cal(H)) sum_i y_i q^(h_i). $
To see this, first take $y_i=q^(r_i)$ for rational $r_i$ and scale columns over an extension. In any prescribed order, triangularize by integral row operations using a least-valuation pivot in each residual column. The pivot valuations are $h_i+r_i$ because the prefix minor of the pivot rows gives the determinant ideal for that prefix. Any subset of diagonal entries gives a triangular minor. Thus the sum of the smallest $j$ pivot valuations is at least the sum of the first $j$ Smith orders, with equality for $j=n$. Convexity of the exponential under majorization gives the upper bound. Choosing a least-valuation entry of the whole residual rectangle at every step gives Smith pivots and equality. Continuity removes rationality.

Take $y_i=p_i^(-(1-a)/a)$ for a positive probability vector $p$. Page 102 expresses $Z_s^(1/a)$ as the infimum of the displayed maximum. For any fixed attainable $x_i=𝔼 q^(h_i)$ the minimum of $x · y$ is $(sum_i x_i^a)^(1/a)$ at $p_i=x_i^a/sum_j x_j^a$, by differentiation and convexity.

Now choose $x$ maximizing $sum_i x_i^a$ on the convex hull. Its gradient supports that hull, and the associated $y$ is proportional to the gradient. Thus this same $x$ maximizes the linear objective at its minimizing $p$. This proves the lemma. #h(1fr) □

#pagebreak()
#tag[SCALE VARIATION   /   106]
= Beyond the interpolation colength
Keep $a$ fixed. For a law in the lemma let $mu=𝔼 h$, $v_i=𝔼 h_i^2$ and $w_i=𝔼 h_i^3$. We use right-hand variations at zero. Write $norm(·)^2$ for the Euclidean squared norm.

#band[*Theorem E.* The reading has expansion
$ Z_s = n-D s + (s^2)/2 K_a + O(s^3), $
$ K_a = 1/a max_"laws" (𝔼 norm(h)^2 - (1-a) norm(mu)^2). $
The maximizing mean $mu$ is unique, even when the law is not.]

*Proof.* Expand $𝔼 exp(-s h_i/a)$ and then its $a$th power at one. The constant and linear terms after summation are common to all laws since $sum_i h_i=D$. The quadratic term is the displayed objective divided by two. The remainder is uniform on the compact simplex because the exponents form a finite set. Taking maxima preserves the bound. Mixing two optimal laws with distinct means would give a strict improvement by strict convexity of squared norm. #h(1fr) □

== A test for a proposed optimum
Let $M=𝔼 norm(h)^2$. A law is optimal precisely when every $g in cal(H)$ satisfies
$ norm(g)^2 - M <= 2(1-a) mu · (g-mu). $
These are the directional derivatives towards point masses, and the objective is concave. For example take the Vandermonde order on $(0,t^2,t)$. Its pair orders are $2,1,1$ and its full colength is 4. The increments are $(0,2,2),(0,3,1),(1,3,0)$ and their swaps in the first two coordinates. At the midpoint the equal mixture of $(0,3,1)$ and $(3,0,1)$ satisfies the test, giving $K_(1/2)=29/2$.

== What happens at third order?
Among the maximizing laws in Theorem E, minimize
$ R=sum_i (w_i -3(1-a) mu_i v_i +(1-a)(2-a) mu_i^3). $
The coefficient of $s^3$ is $-min R/(6a^2)$, with remainder $o(s^3)$. Indeed the Taylor expansion for each law has this cubic term and uniform fourth-order error. Any limit point of optimizing laws as $s$ decreases to zero maximizes the quadratic term. Its quadratic deficit is nonnegative, giving the cubic upper bound. A fixed minimizing law among the quadratic maximizers gives the reverse bound.

#pagebreak()
#tag[REGULARITY   /   107]
= Why the expansion is analytic
The variational formula is a maximum, so differentiating an arbitrarily selected optimizing law could miss changes of optimizer. In fact $Z_s$ admits a real analytic extension across zero from the right. This does not imply analyticity at every positive scale.

*Proof.* The feasible polytope on page 105 is the convex hull of finitely many analytic vectors $c_h (s)=(exp(-s h_i/a))_i$. Its unique maximizing vector for $F(x)=sum_i x_i^a$ tends to $bold(1)$ as $s$ tends to zero. At each positive $s$ write the optimizer as a strictly positive convex combination of affinely independent vertices. One can remove affine dependencies by changing the coefficients until at least one becomes zero. The gradient of $F$ annihilates the span of their differences, since sufficiently small perturbations in this span preserve feasibility.

== Keeping the tangent spaces at zero
Fix a subset of vertices that occurs along a sequence tending to zero. Choose one as $c_0 (s)$ and form the matrix $B(s)$ of differences from it. For nontrivial subsets the matrix has full column rank for all sufficiently small positive $s$, since a nonzero analytic minor cannot have accumulating zeros at zero. The orthogonal projection
$ P(s)=B(s)(B(s)^("T") B(s))^(-1) B(s)^("T") $
extends analytically across zero. Its entries are quotients of analytic germs and bounded on the positive side, so any singularity is removable. The limiting matrix is a projection of the same rank by continuity of the trace.

Select independent columns of $P(0)$ and use the corresponding columns of $P(s)$ as a frame $U(s)$. For singleton subsets take the vertex itself as the analytic candidate. Otherwise solve
$ U(s)^("T") nabla F(c_0 (s)+U(s)z)=0. $
At $(s,z)=(0,0)$ this holds by the chosen sequence and stationarity. The derivative in $z$ is $a(a-1)U(0)^("T")U(0)$, invertible. The analytic implicit function theorem gives a unique nearby analytic candidate. Whenever that subset occurs sufficiently close to zero the optimizing vector is this candidate, since it tends to $bold(1)$ and the frame retains full rank.

There are finitely many subsets. Discard those absent near zero. Any two candidate values either coincide as germs or are strictly ordered on a sufficiently small positive interval. The optimum is continuous by compactness of the fixed probability simplex. It must follow a single analytic germ on this interval. #h(1fr) □

#pagebreak()
#tag[GEOMETRIC INTERPRETATION   /   108]
= The minimum norm behind variation
Fix distinct points $p_i$ in an affine space over a field $k$. Evaluate polynomials over $k[[t]]$ on the sections $t p_i$. The resulting order is local since the sections have the same center and the row module contains a power of $t$ times the normalization by interpolation. More explicitly, elements with nonzero common residue are units by the characteristic polynomial of multiplication. All other elements lie in the kernel of reduction to that residue.

For $S subset.eq E$ let $H_j (S)$ be the rank of polynomials of degree at most $j$ on those points. The Smith multiplicity of $j$ is $H_j (S)-H_(j-1) (S)$ with $H_(-1)=0$. Indeed, in coefficient degree $j$ the possible evaluations are exactly the span of monomials of degree at most $j$, independently at each degree. The length modulo $t^b$ of the image is $sum_(j<b) H_j (S)$, with increment the number of Smith orders below $b$. Thus
$ delta(S)=sum_(j>=0) (abs(S)-H_j (S)). $

== The increments have a fixed multiset
On adding a label to a prefix the rank increment is zero until the least degree admitting a polynomial that separates the new point from its predecessors, then one forever. Thus $h_i$ equals that least degree. Summing rank increments along any permutation gives $H_j (E)$ entries at most $j$. Every permutation therefore has the same multiset of increments as the full Smith list $alpha$.

#band[*Corollary.* Put $P=op("conv") cal(H)$ and let $mu_*$ be its point of minimum Euclidean norm. Then
$ K_a = (norm(alpha)^2 - (1-a) norm(mu_*)^2)/a. $
The deficit from the bound $(norm(alpha)^2-(1-a)D^2/n)/a$ is
$ (1-a)/a norm(mu_* - D/n bold(1))^2. $]
This follows from Theorem E and the common coordinate sum. The convex hull is the base polytope for the supermodular colength with constraints $x(S)>=delta(S)$ and $x(E)=D$. Indeed $delta$ is supermodular by the rank formula, so each prefix vector satisfies these inequalities. For any linear objective, putting the largest coefficients first attains its minimum by summation by parts. This proves the reverse inclusion by separation. After sign reversal the minimum-norm problem is classical principal partition theory [4].

#pagebreak()
#tag[SEPARATION AT SMALL SCALE   /   109]
= Identical small restrictions
For integers $k>=3$ and $1<=b<=k-1$, put $m=k+b$ and $n=m+1$. Over the rationals use two configurations in dimension $k$.

+ $U$ consists of $n$ points $(j,j^2,dots,j^k)$ for $1<=j<=n$.
+ $V$ consists of the $m$ points $(j,j^2,dots,j^(k-1),0)$ for $1<=j<=m$, together with the last coordinate vector. Call the labels of the $m$ points in the hyperplane $F$ and the last label $o$.

#band[*Theorem F.* The cone orders have the same full Smith list, the same first variation, and identical labelled readings on all sets of at most $k$ sheets. Nevertheless
$ K_a (U)-K_a (V)= (1-a)/a (b-1)^2/(m n). $
For $b>=2$ the full reading of $U$ exceeds that of $V$ exactly when $0<s<a log b$. The readings agree for every larger scale, including the threshold.]

== Shared data
Every $k$ points are affinely independent by Vandermonde interpolation and the independent last coordinate in $V$. Both affine ranks are $k+1$. Quadratics interpolate all points of $U$ since their restrictions include every power through $2k>=n-1$. On $F$ they include every power through $2(k-1)>=m-1$, and the last coordinate separates $o$. Thus the full Smith list is zero once, one $k$ times and two $b$ times. On each nonempty subset of size at most $k$ it is zero once and one thereafter. Theorem B applies. On a $(k+1)$-subset of $F$ the two rank tables first differ.

== Second variation
For $U$ the mean of a uniform random permutation is constant by rank symmetry. For $V$ the last coordinate is separated by degree one, so $h_o<=1$. Every mean has coordinate sum $D=k+2b$ and $D/n>=1$. The minimum-norm mean therefore has $mu_o=1$, with all other entries equal to $(D-1)/m$. It is attained by uniformly ordering $F$ before $o$, since all ranks on $F$ depend only on size. The difference between these squared norms is
$ 1+(D-1)^2/m - D^2/n = (b-1)^2/(m n). $
Page 108 gives the claimed gap.

#pagebreak()
#tag[THE EXACT THRESHOLD   /   110]
= When the two readings coincide
Set $q=exp(-s/a)$ and define
$ u=(1+k q+b q^2)/n, quad f=(1+(k-1)q+b q^2)/m. $
Every attainable vector $x_i=𝔼 q^(h_i)$ sums to $n u=m f+q$. For $U$ the uniform mean is attainable, hence $Z_s (U)=n u^a$ by strict concavity. For $V$ we have $x_o>=q$. Uniformly ordering $F$ first gives $x_o=q$ and all other entries $f$. Placing $o$ first and ordering $F$ uniformly gives $x_o=1$ and all other entries equal. Mixing these laws achieves every intermediate choice of $x_o$ with equal remaining entries.

#band[$ Z_s (V) = cases(m f^a + q^a & "if " b q > 1, n u^a & "if " b q <= 1.) $]
Indeed $m(f-q)=(1-q)(1-b q)$. If $f>=q$ the uniform mean is feasible. Otherwise $q>u$ and concavity maximizes the objective at the smallest feasible $x_o$, with equality among the other entries. This proves Theorem F. For $k=3,b=2$ and $a=1/2$ the gap in second variations is $1/30$, yet both readings agree at the often used discount $q=1/2$.

== Minimal size under an independence hypothesis
For $k>=3$, $k+3$ is the smallest size allowing a difference in full readings among cones with the same Smith list and every subset of size at most $k$ affinely independent. Theorem F with $b=2$ gives existence.

Indeed, for $n<=k+2$ quadratics interpolate. For any target, split the others into two groups of at most $k-1$ points. For each group an affine linear form can vanish on it and be one on the target. Multiply the forms. The common Smith list now fixes the affine rank $r$. If $n<=k$, or if $r$ equals either $n$ or $k$, all affine ranks depend only on size. The remaining case is $n=k+2$, $r=k+1$. There is just one independent affine relation. Its support has size $k+2$ or $k+1$. In the first case ranks depend only on size. In the second, the support is a circuit and the excluded point is independent of its span. This gives precisely the rank pattern of $V$ for $b=1$. Both have the same full reading as the uniform pattern by the formula above.

#pagebreak()
#tag[STATISTICAL EXAMPLE   /   111]
= The full symmetric collision
The statistics chapter treats a variance hyperplane with two groups of sizes $p$ and $r$. The sample is one on the first group and $T/r$ on the second. At $T_0=2p+p^2/r$, for odd $p>=3$, the completed local score algebra is the ring of the lines through the sign vectors in $p$ coordinates, taken up to reversal. Put $d=p-1$ and $n=2^d$. Each line is unramified over the parameter $T-T_0$.

== The parameter need not be the same on every line
On each component its line coordinate and $T-T_0$ differ by a unit factor. Truncation in the product of the normalization rings is therefore identical for the two choices of coordinate, at every precision and on every subset. This is the only comparison required for the colengths. Homogeneous degree $j$ on the directions becomes degree at most $j$ on the affine cube by setting the last sign to one.

The squarefree sign characters form a basis over the reals by orthogonality. Those indexed by sets of size at most $j$ span the degree-$j$ space. The Smith order $j$ thus has multiplicity $binom(d,j)$. Independent sign flips act transitively on the labels and preserve every restricted rank. Averaging over permutations in the lemma on page 105 therefore attains the constant vector. The binomial theorem gives
#band[$ Z_s = n ((1+exp(-s/a))/2)^(a d), $
$ D=n d/2, quad K_a=n/4 (d^2 + d/a). $]

For $p=5$ the sixteen local sheets give $D=32$ and $K_(1/2)=96$. This is the whole collision at one placement. It is insensitive to the second group size and to the designation of the symmetric sheet. Even knowing the entire curve in $s$ does not identify that sheet.

== From an aggregate to a labelled question
A marked branch changes the statistical problem. As proved in *Critical points of linear covariance models*, the four-point colengths through the mark distinguish rectangles. They give folded Hamming distances and hence labelled indices once the real side is chosen. In contrast, the full reading here is forced by the Smith list because the sign directions are transitive. Theorem F shows why the same simplification cannot be expected from a general collision.

#pagebreak()
#tag[APPLICATIONS   /   112]
= Three ways to use the comparison
== Projecting an algebraic curve
Let $A=O[z] subset.eq B$ be two free orders of the same rank in a generically separable algebra, for example the projected and normalized orders of a curve over a sample line. In this paragraph the letter $B$ refers to the larger order before splitting. For a basis inclusion $P$, their trace matrices satisfy $T_A=P T_B P^("T")$. Therefore
$ v("disc" A)=v("disc" B)+2 "length"_O (B slash A). $
After a common splitting extension the trace matrix is the evaluation matrix times its transpose. With valuation normalized on the original base, each order contributes twice its full colength to its discriminant valuation. Page 102 then expresses the excess discriminant as twice the difference of the infinitesimal losses.

For a simple fold $u^2=t$, the two roots differ by order $1/2$ in residue characteristic zero. At a transverse coincidence of projected values of two unramified branches the projected pair instead has order one, while the normalized pair has order zero. This accounts for a square factor in a projected discriminant. The classical basis calculation is independent of placement.

== Real critical points
On a variance hyperplane the symmetric collision for an odd group size has a local ring consisting of sign lines. The base parameter has order one on each line. Truncating the normalization on any collection of these lines identifies its Smith counts with the homogeneous Hilbert function of the corresponding directions.

On four lines the colength is three or four. The second case detects a rectangle. The statistics chapter uses only four-sets containing the marked symmetric sheet to infer the distances in a folded cube. The Hessian then gives the two Morse indices on each sheet. For odd group size the valuations supply neither the mark nor the real side. For even group size ramification identifies the mark, as shown in the statistics chapter.

== Repeating entire branches
Repeating a column leaves its span unchanged. In the action each copy occupies a new coordinate in both sheet legs. Even one primitive column repeated $m$ times has reading $m^(1-a)$ by the identity wire rule. Thus the choice of allowed measurements matters. The theorem on page 125 uses repeated observations with the same multiplicity on all sheets of one branch to recover a multibranch Hilbert function. It needs the grouping and the branch indices as additional inputs.

#pagebreak()
#part[VII   /   Critical curves and real orientation][CURVE SINGULARITIES   /   113]
= First variation and the discriminant <curves>
Let $A$ be the complete local ring of a reduced complex curve germ, finite flat of rank $N$ over $O=CC[[t]]$. Write its normalization as $B=⨁_i CC[[u_i]]$ with $t=u_i^(e_i)$ on branch $i$. There are $r$ branches and $sum_i e_i=N$. Set $Delta=dim_CC (B slash A)$ and let $mu_C$ denote the Milnor number of the curve germ.

Split by $t=pi^L$ with every $e_i$ dividing $L$. Evaluate an $O$-basis of $A$ on the $N$ geometric sheets and take its span over $CC[[pi]]$. Keep $v(t)=1$, so orders may be fractional. Use $Z_s$ for this evaluation action. All discriminants on this page use the trace pairing over the original base.

#band[*Theorem G.* The full reading has first variation
$ -2 Z'_0 = v("disc" A) = 2 Delta + N-r = mu_C + N-1. $
If $A$ is the relative complete intersection of a critical locus, the same integer is the sum of the orders of the Hessian determinants on its generic sheets, under the hypotheses below.]

*Proof.* The split trace matrix is $V V^("T")$. Page 102 identifies $-Z'_0$ with $v(det V)$. A basis inclusion into $B$ has determinant of order $Delta$. The normalized branch $u_i^(e_i)=t$ contributes $e_i-1$ to the discriminant by differentiating the defining polynomial. Now apply $mu_C=2 Delta-r+1$ [5]. #h(1fr) □

== Critical loci and relative duality
Suppose the family is cut out in smooth relative coordinates by as many equations as variables, a finite flat local complete intersection with generically simple solutions. Write $J$ for its relative Jacobian determinant. We use the classical different identity [6]
$ A^∨ = {f : "Tr"(f A) subset.eq O} = J^(-1) A $
in the generic algebra. One may work with a finite algebraic presentation and complete at the point. For critical equations $(partial f)/(partial x_i)=0$ in local model coordinates, $J=det "Hess"(f)$ along the critical locus. Invertible equation changes or coordinate changes multiply $J$ by a unit. Logarithmic examples use the regular score equations after clearing unit denominators.

The trace dual has determinant order opposite to that of $A$ after splitting. Taking determinants proves the last assertion. Here $mu_C$ belongs to the total curve. The length $N$ of the special critical algebra is a different invariant.

#pagebreak()
#tag[DUALITY   /   114]
= A normalization forced by the different
Let $b_j=v(J_j)$ on sheet $j$, and $w_j=b_j/2$. In the split order the conductor on sheet $j$ has exponent $b_j$ in base units. Indeed $A^∨=J^(-1)A$ still holds after flat base change. Projection of the dual to $j$ is the dual of the lattice supported at $j$ in the order, by extension of a basis of this saturated submodule. The projected dual is $J_j^(-1) O'$ where $O'=CC[[pi]]$. Equivalently, deleting the sheet gives an exact sequence with kernel the quotient by the supported lattice, so
$ b_j=delta(E)-delta(E without {j})=-Z'_0 (E)+ Z'_0 (E without {j}). $

Increase $L$ if necessary. Lower the order of column $j$ by $w_j$, using the scalar $pi^(-L w_j)$. Write $W$ for this matrix and $Y_s$ for its action. Up to column units this divides each evaluation by a square root of $J_j$. Only valuations enter. The matrix may be fractional. Multiplying all entries by $t^c$ to clear denominators multiplies $Y_s$ by $exp(-s c)$, so the earlier formulas extend by translation.

#band[*Theorem H.* Let $beta_1<=dots<=beta_N$ be the Smith orders of $W$. Then $beta_j=-beta_(N+1-j)$ and
$ Y_0=N, quad Y'_0=0, quad Y''_0 = 1/a sum_j beta_j^2 . $
The centered reading has an even analytic germ at zero. Pages 116–117 give the stronger formula that proves evenness.]

*Proof of the derivative formulas.* The row lattice of $W$ is its trace dual up to coordinate units by the choice of the half shift. Its dual matrix is $W^(-"T")$, proving symmetry. Complementary minors of the inverse give $delta_W (S)=delta_W (E without S)$ since $v(det W)=0$. Reversing a permutation therefore negates its vector of increments.

Page 105 shows that the sorted increments are majorized by the Smith list, with equality attained by Smith pivoting. Thus their squared norm is at most $sum_j beta_j^2$. A maximizing vector and its negative, each with probability one half, have mean zero and attain the upper bound in Theorem E. #h(1fr) □

This is a second measurement with prescribed column weights. Unweighted readings on the full set alone have not been assumed to supply the individual weights. The labelled hierarchy supplies them by deletion.

#pagebreak()
#tag[THE HILBERT FUNCTION   /   115]
= A formula in branch coordinates
On the original normalization let $c_i$ be the conductor exponent on branch $i$ in units of $u_i$. Since $A:B=J B^∨$ and $B_i^∨=u_i^(1-e_i) B_i$, the common weight on this branch is
$ w_i=(c_i+e_i-1)/(2e_i). $
Indeed $z B subset.eq A$ is equivalent to $J^(-1) z B subset.eq A^∨$, hence to $J^(-1) z in B^∨$ by the trace condition and $1 in A subset.eq B$.

For an integer vector $l$, let $H(l)$ be the dimension of the image of $A$ in the sum of the branch rings modulo $u_i^(max(0,l_i))$. Define
$ l_i (x)=ceil((c_i+e_i-1)/2 - e_i x), quad H_x=H(l(x)). $
#band[*Geometric form of Theorem H.*
$ a Y''_0 = 4 integral_0^infinity min(x,1) H_x thin d x . $
Thus the centered second variation integrates the multibranch Hilbert function along one specified path. This path depends on the conductor and the ramification indices. It is independent of the defining equations.]

== The counting identity
We include a jet proof of the shifted Smith formula from [7]. For $x>=0$,
$ abs({j:beta_j < -x})=H_x-H_(x+1). $
Work first on the grid $L x in ZZ$. The dimension of the image of the centered lattice modulo $pi^(-L x)(O')^N$ is $sum_j max(0,-L(x+beta_j))$. Here image means projection into the ambient fractional quotient.

As a module over the original base, a function after splitting has a unique expression $sum_(h=0)^(L-1) pi^h f_h$ with $f_h in A$. A branch coefficient of degree $j$ in $f_h$ survives exactly when $j<e_i (w_i-x-h/L)$. Terms at equal powers of $pi$ with different $h$ have distinct $j$ modulo $e_i$ and are independent across the roots of unity on that branch. Thus the same dimension is $sum_(h=0)^(L-1) H_(x+h/L)$. Subtract the dimension at $x+1/L$ to obtain the count. Both sides are constant on each grid interval including the left endpoint.

Finally symmetry gives $sum_j beta_j^2=4 integral_0^infinity x(H_x-H_(x+1)) thin d x$. Translating the second integral proves the stated formula. Only finitely many steps contribute.

#pagebreak()
#tag[RESIDUE FLAGS   /   116]
= Which permutations remain active?
Let $cal(H)_*$ be the set of centered increment vectors with maximum squared norm. By strict convexity under majorization these are precisely the attainable permutations of $beta$. We need the way they assign orders to labels.

== From a lattice to flags of subspaces
After row operations write $W="diag"(pi^(L beta_j)) U$, with $U$ integral and invertible over $O'$. For each distinct order $b$ let $D_b$ be the residue row space of the rows of $U$ with $beta_j<=b$. This filtration is intrinsic. It is obtained by intersecting the lattice with $pi^(L b)(O')^N$, dividing by $pi^(L b)$ and reducing. The $D_b$ are nested, ending with the whole residue space.

For any ordering of labels, in each $D_b$ greedily select the first independent columns of a row basis, skipping columns already in the span. The selected sets are nested since independence of a new column from its predecessors persists when rows are added. Assign each label its first selected level.

#band[*Claim.* The assignments obtained in this way form exactly $cal(H)_*$. A swap of adjacent labels in the scanning order either changes nothing or exchanges the assigned levels on that pair.]

*Proof.* List the selected labels by increasing assigned level. At each prefix ending within a level, the columns selected at earlier levels give an invertible reduced minor on the earlier rows. Extend by enough rows of the current level to obtain a unit minor in $U$, using independence on those rows together with the earlier ones. Its valuation in $W$ is the sum of the corresponding smallest Smith orders. This proves that the assignment occurs.

Conversely, for any maximizing increment vector, take the set of labels assigned orders at most $b$. The triangular minors on page 105 give an upper bound for its minor order by the sum of those increments. This is also the Smith lower bound. At this rank every minimal minor of the displayed row presentation must use exactly the rows through level $b$. Hence the labels form a basis in $D_b$. Scanning by increasing increment recovers all these bases. Finally an adjacent swap changes no other selection decisions since each later span is unchanged. The list of levels is fixed. #h(1fr) □

Join two labels if some adjacent swap exchanges unequal levels on them. Call the connected components $B$. Each vector in $cal(H)_*$ assigns the same multiset $beta_B$ to $B$, because adjacent swaps connect all orders. Differences of the vectors span precisely the subspace with sum zero on each component, by the edge differences.

#pagebreak()
#tag[AN EVEN GERM   /   117]
= The exact small-scale formula
Every multiset $beta_B$ from page 116 is symmetric by reversal. The following expression uses only these multisets. The range of validity may depend on the lattice and on $a$.

#band[*Theorem I.* For all sufficiently small $s>0$,
$ Y_s = sum_B abs(B) (1/abs(B) sum_(b in beta_B) exp(-s b/a))^a . $
Multiplicities are included. In particular every odd derivative vanishes at zero. If the graph is connected, the germ is determined by the centered Smith list alone.]

*Proof.* In the formula on page 105 an optimal mean of the increments tends to zero as $s$ tends to zero. Indeed any subsequential limiting law maximizes Theorem E, and the mean there is uniquely zero by Theorem H. Thus the optimizing vector $x=𝔼 exp(-s h/a)$ is $bold(1)+o(s)$ coordinatewise.

Every vertex used with positive weight maximizes the linear functional with coefficients $x_i^(a-1)$, by the supporting gradient. Compare a vertex indexed by $h$ with one indexed by $g in cal(H)_*$. The difference of the linear scores in favor of $g$ is
$ s^2/(2a^2) (norm(g)^2-norm(h)^2)+o(s^2), $
since both increments sum to zero, the coordinate differences are $O(s)$ and the coefficients are $1+o(s)$. There are finitely many vertices, so for small positive scales only $cal(H)_*$ is used.

All their exponential vectors have the same sum on each block. Concavity bounds the optimum by the displayed formula. To attain it we show that the vector of block averages is feasible. Subtract these averages from each exponential vector and divide by $s$. The resulting vectors belong to the blockwise zero-sum subspace. Their limits are $-h/a$, since the block means of the increments vanish.

These limits span that subspace by page 116 and are closed under negation. Their convex hull contains a relative ball around zero. This persists for small perturbations inside the subspace, by taking the positive minimum of the support function over its unit sphere. The zero-dimensional case is immediate. Hence a convex combination gives the block averages exactly. Symmetry of each block proves evenness. #h(1fr) □

A lower squared norm excludes a vector near zero. The argument gives no uniform exclusion at larger scales.

#pagebreak()
#tag[WHAT THE GERM DETERMINES   /   118]
= Beyond the centered Smith list
At an irrational interior site, the germ determines the block profiles up to merging identical normalized lists. More precisely, attach to each block the probability measure placing weight $1/abs(B)$ at each entry of $beta_B$, with repetitions. Retain the total number of sheets for every distinct measure.

#band[*Corollary.* These data and the germ in Theorem I determine one another when $a$ is irrational. In particular the germ determines the pooled centered Smith list.]

*Proof.* Clear denominators by a common $L$ for two proposed decompositions. With $z=exp(-s/(a L))$, each measure gives a Laurent polynomial $P(z)$ whose coefficient at $z^(L b)$ is the mass at $b$. We have $P(1)=1$. The analytic germs $P(z)^a$ at one are linearly independent over the complex constants for distinct measures.

Indeed continue them on the plane with zero and all zeros of the polynomials removed. A loop about a puncture multiplies a germ by $exp(2 pi i a m)$ for the integral order $m$ there, including poles. Distinct polynomials must have different orders somewhere, since otherwise their quotient would be constant. Irrationality separates the corresponding multipliers. From a shortest nonzero relation, continue around such a loop and subtract a scalar multiple of the original relation to obtain a shorter one. This contradiction proves independence. Now use Theorem I and sum the recovered weighted measures. #h(1fr) □

== An example where fourth order matters
Take the monogenic orders with roots $(0,t^2,2t^2)$ and $(0,t^3,t)$. Both centered Smith lists are $(-2,0,2)$. For the first order all six assignments occur. For the second the pair orders are $3,1,1$ and the half Jacobian orders are $(2,2,1)$. Subtracting these from the prefix increments leaves only $(2,-2,0)$ and its first-coordinate swap at maximum norm. The small-scale formulas with $c=cosh(2s/a)$ are respectively
$ 3 ((1+2c)/3)^a, quad 1+2 c^a. $
Strict concavity separates them for $s>0$ in the common range. Their difference starts at $4(1-a)s^4/(3a^3)$. The uncentered first derivatives already differ here. This example isolates the role of the block partition after centering.

#pagebreak()
#tag[REAL CRITICAL LOCI   /   119]
= What survives over the reals?
Take real analytic critical equations on a smooth relative chart, completed and complexified as on page 113. Assume isolated simple generic critical points. On a sufficiently small real side of the parameter count only points in this germ. Write $M(u)=sum_x u^("ind"(x))$ over its real points, where the index counts negative Hessian eigenvalues. Put $m_0=abs({j: beta_j=0})$.

#band[*Theorem J.* The alternating sum $M(-1)$ is the same on both sides, and
$ abs(M(-1))<=m_0, quad M(-1) ≡ m_0 quad ("mod" 2) . $
The full centered germ at an irrational site supplies this bound. On a real unramified branch through the collision the change in index modulo two equals the order of its Hessian determinant, obtained by deletion on page 114.]

*Proof.* Relative duality gives a nonsingular trace form $"Tr"(f g/J)$ on the order. Its determinant is a unit, so the signature is constant across zero. A simple real sheet contributes the sign of its Hessian determinant, and a conjugate pair contributes a real plane of signature zero. This proves the assertion about the alternating sum. Equivalently it is the local degree of the gradient by conservation of degree.

Fix one side and split with a positive real parameter, allowing conjugate sheets. In sheet coordinates the form is diagonal with coefficients $1/J_j$. After scaling evaluation by the half orders, its coefficients are units. The resulting matrix of units on the ambient space has a nondegenerate residue form over the reals, with conjugation interchanging each complex pair. Its signature is $M(-1)$ by the same sign calculation.

In this residue space take the leading coefficients at order $-1/L$ of vectors in the centered lattice of order at least $-1/L$. Their complex dimension is the number of negative Smith orders by page 116. The space is conjugation stable, hence has a real form of that dimension. It is totally isotropic for the residue pairing since pairings of lattice vectors are integral. Thus each inertia count is at least $(N-m_0)/2$. This proves the bound and parity. On an unramified real section the determinant changes sign exactly for odd vanishing order, proving the last assertion. #h(1fr) □

*Limit.* The objectives $x^3/3-t^2 x plus.minus (y^3/3-t^2 y)$ have the same four labelled critical sections and the same Jacobian orders. On $(t,t)$ the first index goes from two to zero, while the second stays one. Even the entire valuation table misses these signs.

== What the integral tensor contributes
If the real order is local with real residue field and split over $RR((t))$, Theorem A recovers it up to permutation. Choose any generator of its trace dual in the generic algebra. It differs from $1/J$ by a unit of the order. All coordinates of that unit have the same nonzero residue, so its sign is common near zero. The generator therefore determines the index parities up to simultaneous reversal, and the absolute alternating count exactly. Pages~14–15 of the statistics chapter exhibit two paths in one covariance model where scalar readings lose even that absolute count.

#pagebreak()
#tag[DEPENDENCIES   /   120]
= Scope and sources
#band[*What is intrinsic?* The integral tensor class determines the split order. A scalar hierarchy determines projected colengths. Testing external rows recovers membership relative to fixed coordinates. Each assertion specifies the data supplied to the observer.]

== Dependence on arithmetic tensor geometry
Theorem A is linear algebra over a discrete valuation ring. The passage on pages 99–101 from the placed tensor to a variational formula uses the local rules of [1]. Once that formula is obtained, the inverse, strict inequality and examples are statements about lattices and optimization. Existence of functionals for arbitrary fields is not assumed. One may always use the numerical expression on page 101 as a definition.

The three-sheet example concerns passive observations with the function leg at the left endpoint and the two sheet legs at the remaining sites. It makes no assertion about arbitrary preprocessing of the factors or arbitrary placements in the plane. A general nonlinear model can require additional choices of parameter, integral model, labels, and real chamber.

== Sources and prior work
[1] OpenAI, #link("https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L171")[*Simultaneous adelic comparison and arithmetic tensor geometry*], Definitions 1.1–1.2. We use the restriction and direct sum laws on a line. See also #link("https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026")[*Arithmetic tensor geometry*].

[2] Y. El Maazouz, #link("https://arxiv.org/abs/2101.00767")[*The Gaussian entropy map in valued fields*], equation (5). After transposition the colengths here are the lattice entropy coordinates. Compare the module perspective in A. Fink and L. Moci, #link("https://arxiv.org/abs/1209.6571")[*Matroids over a ring*].

[3] Earlier drafts in this repository, *Evaluation tensors at three sites*, pp. 3–6, and *The information in three sites*, pp. 2–6. Pages 99–102 consolidate their transitive estimate and restriction comparison in the full lattice setting. The earlier papers contain additional results on contact orders and computation.

[4] S. Fujishige, #link("https://www.kurims.kyoto-u.ac.jp/~fujishig/Preprint010208.pdf#page=15")[*Theory of principal partitions revisited*], on minimum norm bases. Page 105 uses the weighted elimination argument of *Three sites from one principal partition*, Lemma 1, in this repository.

[5] G.-M. Greuel, #link("https://arxiv.org/pdf/1903.03661#page=52")[*Deformation and smoothing of singularities*], p. 52, for the Buchweitz–Greuel formula on reduced complex curves. We use the Milnor number of the total curve germ.

#pagebreak()
#tag[READING GUIDE   /   121]
= From the different to real indices

[6] The Stacks Project, #link("https://stacks.math.columbia.edu/tag/0BWB")[*A formula for the different*], especially Lemmas 49.12.3–4, and #link("https://stacks.math.columbia.edu/tag/0BW0")[*The Dedekind different*]. For a relative complete intersection, the determinant of the relative Jacobian corresponds to the trace under duality. This is the algebraic input to the Hessian normalization.

[7] The present archive, *How many sheets must be observed?*, pp. 3–5, for conductor exponents and complementary minors, and *Branch filtrations from three sites*, pp. 4–7, for Fourier coordinates and the shifted Smith count. For the multibranch filtration see A. Némethi, #link("https://arxiv.org/abs/2306.13889")[*Filtered lattice homology of curve singularities*].

[8] For context on signatures and variations see L. Giraldo, X. Gómez-Mont and P. Mardešić, #link("https://arxiv.org/abs/math/0612275")[*Flags in zero dimensional complete intersections and indices of real vector fields*], and R. Giambò, P. Piccione and A. Portaluri, #link("https://doi.org/10.1016/j.crma.2004.01.004")[*Computation of the Maslov index and the spectral flow via partial signatures*]. The sign argument on page 119 uses only the trace form and a totally isotropic subspace.

== One critical equation
For $f=x^(m+1)/(m+1)-t^d x$, $m>=2$, $d>=1$, the critical curve is $x^m=t^d$. Its branch count is $gcd(m,d)$ and the Hessian order on every sheet is $d(m-1)/m$. Evaluation of the power basis on the roots is a diagonal times a Fourier matrix, so
$ -2 Z'_0=d(m-1), quad beta_j=d/m (j-(m-1)/2) quad (0<=j<m). $
This gives $mu_C=(m-1)(d-1)$ and $a Y''_0=d^2 (m^2-1)/(12m)$. The centered zero multiplicity is one for odd $m$ and zero for even $m$. The alternating count attains the bound. A single real point has positive Hessian for odd $m$. For even $m$ there are either no real points or two with opposite signs.

== How to read the last results
The unweighted first variation gives the discriminant valuation. The half orders of the relative Jacobian determine a self-dual lattice up to units. This turns the optimization on page 106 into the sum of squares on page 114 and then the integral on page 115.

The germ in Theorem I concerns values near zero. The inverse uses exact analytic continuation of a finite expression. No assertion about stable recovery from floating point measurements is intended. The distributions recovered in the inverse carry multiplicities but no sheet labels.

== Evidence
#text(size: 10.6pt)[
The Lean source #raw("ActionRecovery.lean") treats the midpoint hierarchy under explicit hypotheses. The scale variation, centered germ and Morse applications are written proofs. Exact scripts include #raw("foundation/check_orders.py") and the files #raw("second_variation.py"), #raw("centered_orders.py") and #raw("centered_collision.py") in #raw("invariants/lab"). Finite checks do not establish the general statements or priority.
]

#pagebreak()
#tag[REAL ORIENTATION   /   122]
= A sign relation at the conductor <orientation>
Theorem J gives a bound from unsigned orders. What additional observation recovers the missing signs? We work with a reduced real local curve with real residue field, finite over $RR[[t]]$, with invertible trace dual. Use the real normalization. Its factors are $RR[[u_i]]$ or $CC[[u_i]]$ as real algebras. On each real branch choose $t=alpha_i u_i^(e_i)$ with $alpha_i in {plus.minus 1}$. Such a coordinate is obtained by absorbing a positive unit. The choice fixes a positive half-branch. We assume the branch grouping and these coordinates are available. For the split case take $u_i=t$.

Let $lambda$ generate the trace dual. Write $c_i$ for the conductor exponents on the original normalization. The argument of page 115, now with $J=1/lambda$, gives
$ lambda_i=L_i u_i^(-d_i)+dots, quad d_i=c_i+e_i-1, quad L_i != 0. $
On a real branch set $rho_i=alpha_i e_i L_i$. The same definition on a complex factor uses $alpha_i=1$ after a coordinate choice. The exponents $c_i$ can be obtained by deletion as on page 114 with the base valuation. For a singular local ring every $c_i>=1$. Otherwise a full factor belongs to the ring, forcing a single normal branch. We discuss the smooth case separately.

#band[*The conductor relation.* Form a vector on the normalization supported on real branches with component $a_i u_i^(c_i-1)$. Then
$ f in A quad ⇔ quad sum_(i " real") rho_i a_i=0. $
A different dual generator rescales all coefficients by the same nonzero real scalar.]

*Proof.* Membership is equivalent to integrality of $"Tr"(lambda f g)$ for every $g in A$, by double duality. The only possible negative trace term is at $t^(-1)$. Indeed on each branch the first possible exponent of $u_i$ is $-e_i$ and the trace kills the other negative powers. At $-e_i$ the coefficient after trace is $alpha_i e_i L_i a_i$ times the common residue of $g$. Taking $g=1$ suffices. Generators differ by a unit with common residue. #h(1fr) □

This is the leading residue relation for $lambda d t$. The Gorenstein generator and its orientation on the real half-branches have a classical interpretation in Montaldi and van Straten [9].

#pagebreak()
#tag[POSITIVE TESTS   /   123]
= One extra binary observation
Fix one interior placement and one positive scale. Let $f_i$ denote the single supported vector on page 122 with coefficient one. Evaluate these vectors on the split sheets, keeping all conjugates. For two real branches $i,j$, append the row $f_i+z f_j$ to the evaluation matrix and ask
#band[$ "Does some real " z>0 " leave the full reading unchanged?" $]
The extension of the coefficient ring to split the sheets is faithfully flat, so membership of this row descends to the original order. Theorem C applies over the extension, with valuation measured in base units. The answer is yes precisely for opposite signs of $rho_i,rho_j$. In that case the unique successful value is $-rho_i/rho_j$. All failing choices generate the same larger lattice: the span of the supported rows modulo the order is one dimensional over the real residue field and killed by $t$.

The positive quantifier is essential. This is a test of intersection with an open cone, or equivalently a sign test on a relation found by linear algebra. It does not give a sampling algorithm for locating an unknown isolated real value of $z$. The statistics chapter, page~24, proves a precise obstruction to replacing this input by fixed rational probes.

== Counts on either real side
For a gradient family take $lambda=1/J$ with $J$ the Hessian determinant. On a real half-branch let $epsilon$ be the sign of $u_i$ and $eta$ the sign of $t$. On that side there is one point per choice with $eta=alpha_i epsilon^(e_i)$. At that point
$ (-1)^("index") = "sign"(L_i) epsilon^(d_i)
= eta "sign"(rho_i) epsilon^(c_i-1). $
Indeed the sign of the reciprocal determinant is the sign of the determinant. Pairing one reference branch with all others therefore recovers the index parities up to a common reversal and the absolute alternating count exactly. A known sign at one real point resolves the reversal. With no real branches the count is zero. With a single real branch, including a smooth curve with $c_i=0$, use the same sign rule up to a common factor without pair tests.

The alternating count with a calibrated generator is the same on both sides. Averaging the two expressions gives $sum_(i " real", d_i " even") "sign"(L_i)$. Their difference gives $sum_(i " real", c_i " odd") "sign"(rho_i)=0$, the balance of inbound and outbound half-branches in [9].

#pagebreak()
#tag[INFORMATION COST   /   124]
= An exact cost for recovering the signs
#band[*Theorem K.* On singular real local Gorenstein orders with $r>=3$ real branches, the minimum worst-case number of binary tests on page 123 for the entire relation sign pattern up to common reversal is $r-1$. This holds even if the ordinary and centered scalar hierarchies are supplied at every scale.]

The upper bound is the reference-branch construction. For the lower bound take $O=RR[[t]]$ and a real vector $rho$ with no zero components and $sum_i rho_i=0$. Put $H=rho^⊥$ in $RR^r$. Inside $O^r$ set
$ A=RR bold(1)+t H+t^2 O^r. $
Since $bold(1) in H$ this is an order, closed under multiplication and local with residue field $RR$. Each conductor exponent is two. Its colength is $r$, and $lambda=t^(-2)rho$ carries $A$ into the trace dual by the constant and first-order relations. The determinant valuations agree, giving equality. Thus this is a split Gorenstein order with the prescribed relation.

Projection of $H$ to any proper subset is onto. The full Smith list is one zero, $r-2$ ones and one two. On every nonempty proper restriction it is a zero followed by ones. All centered orders shift by one. These tables are identical for every such $rho$. Every nonconstant sign pattern occurs by choosing positive and negative entries of equal total magnitude. There are $2^(r-1)-1$ patterns up to reversal. Fewer than $r-1$ binary answers cannot distinguish them, even adaptively. #h(1fr) □

== What is measured
The theorem is about binary queries, allowing complete unsigned information and withholding the matrix entries. It concerns Gorenstein orders in general. The examples in the statistics chapter show the four-branch ambiguity already for gradient complete intersections. The query tests relative signs. It does not recover a full integer Morse index for an arbitrary function.

[9] J. Montaldi and D. van Straten, #link("https://download.uni-mainz.de/mathematik/Algebraische%20Geometrie/DvS-Publikationen/One-forms%20on%20singular%20curves%20and%20the%20topology%20of%20real%20curve%20singularities%20-%201990.pdf#page=9")[*One-forms on singular curves and the topology of real curve singularities*], especially §1 and Corollary 2.8. The binary comparison with evaluation measurements uses the earlier membership theorem. The real orientation is additional structure on the normalization.

#pagebreak()
#part[VIII   /   Recovering a branch filtration][WHOLE BRANCHES   /   125]
= A bounded number of readings <branches>
What can the action recover when we cannot select individual sheets? Let $A$ be a complete reduced complex curve ring with labelled branches. Its normalization is $B=limits(⊕)_i CC[[u_i]]$. Fix a parameter $t=u_i^(e_i)$ on branch $i$ after absorbing units. The indices $e=(e_1,dots,e_r)$ and an upper bound $D$ for $Delta=dim_CC (B slash A)$ are supplied. The target is the entire multibranch Hilbert function
$ H(ell)=dim_CC "im"(A arrow.r limits(⊕)_i CC[[u_i]] slash (u_i^(ell_i))). $

Split over $pi^L=t$, where $L="lcm"_i e_i$. A query repeats every sheet of branch $i$ exactly $c_i$ times in the evaluation action, giving each copy a separate input and output. It returns the full scalar at the midpoint with one common discount $q=exp(-2s)$ per $pi$ order. All our queries have positive integer counts.

#band[*Adaptive recovery theorem.* For any fixed tuple $e$ one can recover $H$ with
+ a bounded number of scalar answers independent of $D$,
+ one rational discount chosen in advance from $e,D$,
+ at most $O_e (D+1)$ copies per sheet, and
+ $O_e (log(D+2))$ bits per answer, including the integer part.

The classical computation is polynomial in $D+1$ for fixed indices. The constants need not be small. With a list chosen before any answers the query bound becomes $O_e ((D+1)^(r-1))$.]

When every index is at least two and some index is at least three, this last bound is sharp. For $r>=3$ in that range the linear copy bound is sharp even adaptively. Both lower bounds allow varying discounts and omission of branches. Page 142 gives the classification including small indices.

The calculation develops the whole-branch problem on page 112. The earlier #link("../invariants/branch-filtrations.pdf")[branch filtration study] proved recoverability, and the #link("../invariants/repetition-bounds.pdf")[copy budget study] obtained a bounded adaptive query count for two branches. Here we treat arbitrary fixed branch data and finite precision.

#pagebreak()
#tag[THE CLASSICAL QUANTITY   /   126]
= Power columns and a Hilbert function
Put $O=CC[[t]]$, $n=sum_i e_i$, $P=L(D+1)$. Use the basis of $B$ consisting of $u_i^j$ supported on branch $i$, for $0<=j<e_i$. Let $W$ express an $O$-basis of $A$ in this basis. After splitting the evaluation matrix is
$ W "diag"(pi^(L j slash e_i))  (limits(⊕)_i (zeta_i^(j k))_(j,k)), $
where $zeta_i$ is a primitive root of order $e_i$. The last factor is invertible within each branch. In any Smith calculation with equal prices on that branch we can therefore use just the first two factors, called the power columns.

Let $delta(S)$ denote the least order of a minor using precisely the power columns in $S$. The increment of $delta$ for adjoining $(i,j)$ has the form $h=L d+L j slash e_i$ with $d$ a nonnegative integer. Indeed the unscaled increments for $W$ are nonnegative by expansion, with total $Delta$. Thus $0<=h<=P$. The set $T$ of possible increments for this matrix has size at most $n 2^(n-1)$ by counting prefixes as sets.

#band[For $g_i=L ell_i slash e_i$ lower the orders on branch $i$ by $g_i$. If the resulting Smith orders are $beta_1,dots,beta_n$, then
$ H(ell)=sum_j max(0,ceil(-beta_j slash L)). $]

To see this, take a least entry as pivot at each step. Row clearing uses integral operations over $O$ since the shift of a single column cancels. Each residual entry has integral $t$ order before its column shift. Rounding all shifted orders down to multiples of $L$ preserves each pivot choice, allowing ties, and gives the same row operations. It replaces the shift of column $(i,j)$ by $-L ceil((ell_i-j) slash e_i)$. The negative Smith orders in $t$ units now count precisely the image dimension at the requested coefficient precisions.

The quotient $B slash A$ is killed by $t^D$. Thus we need only $0<=ell_i<=e_i D$ and can add the excess on each coordinate separately. The proof applies to any full $O$-lattice in $B$ of the indicated defect.

#pagebreak()
#tag[FROM TENSOR TO SUPPORT FUNCTION   /   127]
= How counts enter a price calculation
Write $y_i=q^(-w_i)>0$. Let $M(y)$ be the sum of $q^beta$ over the Smith orders of the power matrix with branch shifts $-w_i$ in $pi$ units. Use rational shifts and then continuity. By page 105
$ M(y)=max_a a dot y, quad a_i=sum_(j=0)^(e_i-1) q^(h_(i j)), $
where a common permutation of the power columns gives the increments $h_(i j)$. There are at most $n!$ forms and $q^P e_i<=a_i<=e_i$.

#band[Write $Z(c)$ for the observation on page 125. Then
$ 2 Z(c)=min_(y>0) (M(y)+sum_i e_i c_i slash y_i). $]

Indeed at the midpoint page 101 minimizes the Smith sum with individual prices $1/p_j$ and $sum p_j=1$, giving $Z^2$. Freeing the common scale gives the displayed minimum, initially with individual prices. The Smith sum is convex in these prices. For duplicates one uses the maximum price of the copies before applying page 105, since column subtraction deletes every copy of a column except one with the largest price. The positive slopes in the original matrix and the reciprocal charges give existence and uniqueness.

Cyclic inertia preserves all minor orders and acts transitively on the sheets of each branch. Permutations preserve the copies of each sheet. Hence the unique optimum is constant on each branch, justifying both the power calculation and the factor $e_i c_i$. This is where repetition changes the answer even though it preserves every nonzero Smith factor of the unpriced matrix.

== The supporting slope
At the optimum there is a convex combination $b$ of active slopes with
$ b_i y_i^2=e_i c_i. $
This suffices by convexity. For necessity, if the vector on the right after division by the squares were outside the convex hull, strict separation would give a direction decreasing every active cost. In particular $Z(c)=M(y)$ there. The entries of $b$ are vertex slopes only when no mixing is required. We will read them even in the presence of ties.

#pagebreak()
#tag[THE PRICE REGIONS   /   128]
= The comparisons that can change a slope
For a prefix of columns $S$ chosen by minimum-entry elimination, the least order available on a remaining column is the increment for adjoining it to $S$, minus its own branch shift. Indeed the projected calculation on $S$ and that column can use the same pivots first. Subtract the two determinantal orders.

Consequently the walls separating the linear regions of $M$ lie in
$ y_i q^h=y_j q^k, quad i!=j, quad h,k in T. $
A point outside these hyperplanes has a unique slope, even if several permutations give it. At a point on them, every active slope lies in the convex hull of the slopes of incident open regions. This follows by separation, testing a short displacement in a generic separating direction.

#band[*Comparison.* If $y_j=z_j$ and all other entries of $y$ are at most those of $z$, and $M$ has a unique slope $a$ at $z$, then every active combination $b$ at $y$ satisfies $b_j>=a_j$. The reversed order gives the reversed inequality.]

On increasing a single coordinate other than $j$, cross one wall at a time. A change of gradient is normal to the crossing wall by continuity. Its component in the increasing coordinate is positive by convexity. Thus the component in $j$ is nonpositive, by the two opposite signs in the wall equation. This proves the assertion for generic endpoints and paths increasing one coordinate at a time. Approximate from each incident open region at $y$, increasing the other coordinates at the terminal point slightly as necessary and matching the perturbed $j$ coordinate. The terminal slope is unchanged. Taking the convex hull proves the assertion.

== Comparing to a target
Fix a regular price $lambda$ with slope $a^*$. For any price $y$ compare with $lambda$ multiplied by the largest ratio $y_i slash lambda_i$. At an index $j$ attaining this ratio, $b_j>=a_j^*$. At an index attaining the smallest ratio one gets $b_j<=a_j^*$ by comparing with the smaller multiple. The conclusion controls every active slope, which will permit a finite jump even if the observed combination $b$ varies continuously.

#pagebreak()
#tag[READING A TIE   /   129]
= Blocks with a common price scale
At the minimizing prices on page 127 join branches when one of the wall equalities on page 128 holds. Within each connected component $G$ write
$ y_i=rho_G q^(-m_i), quad min_(i in G) m_i=0. $
Each displacement $m_i-m_j$ in a component is an integer sum of at most $r-1$ differences of elements of $T$. In particular $0<=m_i<= (r-1)P$. Even as the counts vary, for this one matrix the number of possible displacements is bounded in terms of $n$ alone.

Choose a permutation giving an active form. In a Laurent variable $X$ put
$ A_G=sum_(i in G) sum_(j=0)^(e_i-1) X^(h_(i j)-m_i), quad
 C_G=sum_(i in G) e_i c_i X^(m_i), quad S_G=A_G C_G. $
Write $R_i=X^(m_i) A_G$ for $i in G$.

#band[The reading, the minimizing prices and the supporting combination are
$ Z(c)=sum_G sqrt(S_G (q)), quad
 y_i=frac(sqrt(S_G (q)),R_i (q)), quad
 b_i=frac(e_i c_i R_i (q)^2,S_G (q)). $]

All active forms give the same contribution on each component at this point. Indeed two incident regions can be joined locally by crossing one wall at a time. At each crossing the slope change involves only the two branches on that wall, and its product with the original price vector sums to zero on their component. The same holds for convex combinations. Thus the contribution is $rho_G A_G (q)$. By the supporting equation on page 127 it is also $C_G (q) slash rho_G$. Equating proves the formulas.

== What is determined by the blocks?
Each $S_G$ has positive integer coefficients on exponents between $-r P$ and $r P$. Its number of distinct terms is at most $n r$. Each $R_i$ has at most $n$ terms counted with multiplicity. We show how to recover the component labels and the polynomials $R_i$ from the single scalar. It will suffice to list a bounded set of possible vertex coefficients for each branch, without identifying all the permutations on a wall.

#pagebreak()
#tag[THE INTEGER COUNTS   /   130]
= Separating branches in a single answer
We specify one congruence class of counts per branch, modulo a common number $H_0$ depending only on $e$. Take a prime $p_0>n$. For each nonempty subset $G$ of branches take a distinct further prime $p_G>n^2+2n$. Require
$ e_i c_i equiv p_0^(i-1) mod p_0^r. $
For $G$ choose one distinguished member. Modulo $p_G^2$ prescribe $e_i c_i$ as follows.

+ For members other than the distinguished one use one.
+ For the distinguished member use $p_G-(abs(G)-1)$.
+ Outside $G$ use $n+1$.

All multipliers $e_i$ are units in these congruences. Use the product modulus $H_0$ and the Chinese remainder theorem.

#band[Two different collections of pairs $(G,S_G)$ on page 129 give different sums of radicals as analytic functions of $X$ near one, even allowing independent sign choices on all terms.]

Indeed $S_G (1)=(sum_(i in G) e_i)(sum_(i in G)e_i c_i)$ has $p_G$ order one. Every other subset gives order zero, since its prescribed sum is nonzero modulo $p_G$. Thus the positive square roots for distinct subsets are linearly independent over the rationals. For example expand in the multiquadratic basis of products of distinct prime roots. The prime square classes are independent by unique factorization. Evaluation at one forces the same groups and signs on both sides. Each Taylor coefficient of an individual radical is its value at one times a rational number. The same independence at every degree proves equality of all the polynomials.

== Recovering each shifted list
Once $S_G$ is known, use
$ S_G=sum_(i in G) e_i c_i R_i. $
Reduce each coefficient modulo $p_0^r$. Its base-$p_0$ digits are exactly the corresponding coefficients of $R_i$, since each is at most $n$. Thus both $y$ and $b$ are recovered. For a numerical choice of $q$ separating all answers at once see pages 134–135. We next explain why boundedly many such answers suffice.

#pagebreak()
#tag[FINITE CANDIDATES   /   131]
= Choosing a jump on a price wall
Use $K=16(P+2)$ and a rational discount
$ 1-2 slash K<=q<=1-1 slash K. $
In particular $q^P>1/2$. We may and do take the denominator in lowest terms greater than $n$. If a Laurent polynomial with nonnegative integer coefficients summing to at most $n$ is known by its value at $q$, it is unique among these polynomials by the rational root theorem after clearing negative powers.

#band[At one query, for each $i$, take all sublists of $e_i$ terms of $R_i$ counting repetitions. Among the sums of those powers of $q$ no larger than $b_i$ let $v_i$ be the largest. At any index $j$ of largest ratio to a regular target as on page 128 we have
$ a_j^*<= v_j<=b_j. $]

In fact the terms of the vertex coefficient on branch $i$ are present in $R_i$ for every active permutation. This follows from page 129 and uniqueness at $q$ applied to the shifted list. At least one such vertex coefficient is at most the average $b_i$. At a largest ratio every such coefficient is at least the target coefficient. This proves the assertion even if the maximizing sublist is spurious.

== Why the available jumps are finite
Every exponent that can occur in any $R_i$ for this matrix belongs to
$ T+(T-T)+dots+(T-T) $
with $r-1$ difference summands. Here addition is Minkowski addition, and zero is available in each difference set. The cardinality is at most $(n 2^(n-1))^(2r-1)$. Hence the number of distinct values $v_i$ available over the entire run at fixed discount is bounded by a constant depending only on the indices.

The actual $b_i$ on a tie need not belong to a fixed finite list of vertex coefficients. Stepping directly to the observed average would lose this argument. The sublist operation makes the bound independent of the defect.

#pagebreak()
#tag[LOCAL RECOVERY   /   132]
= Steering the prices to a specified point
We want a slope supporting $M$ at any specified rational price $z$ in the box $[1,q^(-P)]^r$. Write $z_i=q^(-w_i)$. Keep the integer parts of $w_i$ and replace their fractional parts in increasing order by $j slash (r+1)$ for $j=1,dots,r$, resolving ties by branch index. Write $lambda$ for the resulting prices. Only comparisons with rational powers of $q$ are needed to form the ranks.

The original point is in the closure of this regular region. We have $1<=lambda_i<2$. Put
$ eta=1 slash (2K(r+1)), quad m=64 H_0 K(r+1). $
Every price with relative factors in $[1,1+eta]$ compared to $lambda$ has the same slope $a^*$. Indeed all wall ratios have integral exponents and $q^(-1 slash (r+1))>=1+2eta$.

#band[Round upward throughout in the prescribed congruence class on page 130, writing $ceil(x)_i$ for this operation. Start at $c_i=ceil(m lambda_i^2)_i$. Read the scalar and recover $y,b$. Put
$ x_i=y_i slash (sqrt(m)lambda_i). $
If $max_i x_i<=1+eta$ return $b$. Otherwise choose a maximizing $j$ and replace just
$ c_j quad "by" quad ceil(m lambda_j^2 v_j slash e_j)_j. $
Repeat with the new counts.]

Always $c_i>=m lambda_i^2 a_i^* slash e_i>=m/2$, first by page 127 and then by page 131. At a smallest ratio $b_i<=a_i^*$ by page 128. Hence $min_i x_i>=1$. This proves the stopping rule.

In a step the new count is at most $c_j slash x_j^2+H_0$, strictly less than $c_j$ since $1-1 slash (1+eta)^2>=eta/2$ and $m eta/4>H_0$. Every new count is drawn from the fixed finite list on page 131 after scaling by the fixed target and rounding. Thus there are boundedly many steps. All counts are at most $4m+H_0$. Powers of degree $2(r+1)$ suffice for exact comparisons of these positive quantities.

#pagebreak()
#tag[GLOBAL RECOVERY   /   133]
= From local answers to the entire function
Start with one slope returned at the price vector of ones. Maintain a list of returned slopes and write $M_0$ for their maximum as linear forms. They are actual forms from page 127, so $M_0<=M$.

#band[For each listed $a$ take the polytope in the price box where $a dot z=M_0 (z)$. At each of its vertices use page 132 to obtain a supporting slope of $M$. If this gives a strict increase at a vertex, add the slope and restart. If no increase occurs, stop.]

Indeed each polytope is cut out by at most $2r+n!$ linear inequalities. It has boundedly many vertices at fixed $e$, also if it has lower dimension. Equality at its vertices implies equality everywhere on it by convexity of $M$ and linearity of $M_0$ there. Each restart adds a new slope and there are at most $n!$. This proves the adaptive query count on page 125.

== Decoding the filtration
At $z_i=q^(-L ell_i slash e_i)$ for clipped precisions, compute $M_0 (z)$. Its Laurent list of powers of $q$, with repetitions, is unique by page 131. This list gives the shifted Smith orders. Apply page 126, including at prices on several walls. A list need only be read from one returned maximizing form.

== A preselected list
Fix $c_1$ to be the first admissible integer above $4m$. Take all admissible remaining counts from one through $64m+H_0$. To see coverage, for any $lambda$ on page 132 put
$ d_i=lambda_i^2 a_i^* slash e_i, quad l=c_1 slash d_1. $
Then $1/2<=d_i<=4$ and $m<=l<=10m$. The list includes $c_i=ceil(l d_i)_i$. For this query use the same smallest and largest ratio comparisons with $l$ in place of $m$. The relative factors lie between one and $sqrt(1+2H_0 slash m)<1+eta$. Thus some returned combination is exactly $a^*$.

Any other returned $b$ is a convex combination of actual slopes, so taking the maximum over the list recovers $M$ on the box. This proves the claimed list length without adaptive choices.

#pagebreak()
#tag[CHOOSING THE DISCOUNT   /   134]
= Logarithmic precision for a scalar answer
The congruences on page 130 distinguish formal sums of radicals. We need a single rational $q$ at which bounded precision separates every possible pair of answers at the same counts. All constants in the next two pages may depend on $e$. Use the count limit $64m+H_0$ of page 133.

Enumerate admissible count vectors, partitions and all possible polynomials of page 129. For each block it suffices to try $n$ or fewer exponents for $A_G$, with repetitions, the specified total multiplicity $sum_(i in G)e_i$, and integer offsets $m_i$ as bounded there. Every exponent to be tried is in $[-r P,r P]$. The number of possibilities is polynomial in $D+1$. Group identical collections of $(G,S_G)$ before comparing them.

#band[For two different collections at the same counts take the product of all signed sums of their combined radical terms, using both signs independently on each term. This is a nonzero Laurent polynomial with integer coefficients.]

Indeed treat the radicals as formal variables first. Changing any sign permutes the factors, so the product uses only even powers. No factor vanishes identically by page 130. After substitution and clearing negative powers by a monomial we have a nonzero polynomial $F$ with
$ deg F <= B_e P, quad "number of terms"<=s_e $
for some constants. The number of signs and the number of terms used in building a factor are bounded independently of the defect. This sparsity is important.

== A common grid
Let $N$ be the number of comparisons. Use more than $s_e N$ equally spaced rational points in the interval on page 131, with spacing at least the reciprocal of a polynomial in $D+2$. Each reduced denominator is greater than $n$ since $q<1$ and $1-q<=2 slash K$.

By page 135, at all but fewer than $s_e$ grid points any one $F$ has magnitude at least the reciprocal of a fixed polynomial in $D+2$. Thus one grid point works for all the comparisons. It can be found using just integer and rational arithmetic before the unknown ring is observed.

#pagebreak()
#tag[SEPARATION ON THE GRID   /   135]
= A sparse polynomial cannot be small often
Let one comparison have $b<=s_e$ distinct powers $0<=h_1<dots<h_b<=B_e P$. Let $x_1<dots<x_b$ be grid points of spacing at least $d$. We use
$ det(x_i^(h_j)) >= d^(binom(b,2)) x_1^(sum_j h_j-binom(b,2)). $

For a proof, in decreasing column order subtract $x_1^(h_j-h_(j-1))$ times the preceding column. Expand along the first row. Remove $x_i-x_1$ from each remaining row. The new column for $j$ is a sum over $h_(j-1)<=k<h_j$ of the powers $x_i^k$ with positive coefficients $x_1^(h_j-1-k)$. By induction all determinant terms are positive. Retaining $k=h_j-1$ throughout proves the bound, starting from a single entry.

#band[Since all entries are at most one, Cramer's rule gives
$ max_i abs(F(x_i))>=d^(binom(b,2)) 2^(-b B_e) slash b!. $
Indeed one integer coefficient has absolute value at least one, and $x_1^P>1/2$.]

This proves the grid claim. At the chosen $q$ the monomial clearing the negative powers has value at most one. Each signed factor in the product on page 134 has size at most $C_e sqrt(D+1)$ by the count and exponent bounds. There are boundedly many factors. Hence the difference between the two proposed answers is at least the reciprocal of a polynomial in $D+2$.

== Precision and computation
Use absolute error below one quarter of this separation, approximating every listed candidate to the same accuracy. The closest candidate is the right one. The magnitudes too are polynomially bounded. Thus $O_e (log(D+2))$ bits suffice in total per answer. All exact polynomial evaluations on the grid, rational price comparisons after taking powers, and vertex computations use polynomial bit length in $D+1$. Radicals can be approximated by bisection. This proves the precision and classical cost assertions on page 125.

This is polynomial in the numerical defect bound. It need not be polynomial in its bit length, or uniform in the branch indices.

#pagebreak()
#tag[AN EXACT ALTERNATIVE   /   136]
= Recovering the blocks from a minimal polynomial
For exact observations there is a direct decoding method avoiding the list of possible answers. Choose a rational discount in the same interval with denominator larger than $n^2 (64m+H_0)$ and congruent to one modulo every $p_G^2$, with denominator prime to these primes. For instance take $q=1-a slash (K a-1)$ for a sufficiently large multiple $a$ of $H_0$. This fraction is reduced.

#band[For this choice the positive scalar $Z$ alone, represented by its minimal polynomial and real root, recovers the partition and the Laurent polynomials on page 129.]

In fact $S_G (q)$ has odd $p_G$ order and zero order at the other subset primes by page 130. Thus the square classes of the summands' radicands are independent. With $b_0$ actual blocks the conjugates of $Z$ are all $2^(b_0)$ signed sums. Their number gives $b_0$. Average the formal series $exp(z X)$ over conjugates $z$. Taking its logarithm gives
$ sum_G log cosh(sqrt(S_G (q)) X). $
The coefficient in degree $2j$ is a nonzero rational multiple of $sum_G S_G (q)^j$. Nonvanishing follows since the derivative of $log cosh$ is $tanh$, whose odd coefficients alternate strictly by the equation $y'=1-y^2$, $y(0)=0$.

Read the first $b_0$ such sums by Newton identities and recover the rational roots $S_G (q)$ by the same identities. Their prime orders name the blocks. To recover a Laurent polynomial multiply by $q^(r P)$ to clear negative powers. For a polynomial $F$ of degree at most $h$ at $q=u slash v$, the integer $v^h F(q)$ modulo $v$ gives its top coefficient times $u^h$. That coefficient lies between zero and $v-1$ by the count bound. Subtract it and repeat. The digit rule on page 130 finishes.

This alternative uses exact input. The much smaller precision on page 135 uses a different choice of discount.

#pagebreak()
#tag[LOWER BOUNDS   /   137]
= A change visible only on the whole curve
Assume $r>=2$, every $e_i>=2$ and $e_r>=3$ after reordering. We construct pairs of curve rings to test the resources on page 125. In the lower-bound argument measure orders in $t$ units, so the discount is $Q=q^L$ and $U=1 slash Q>1$.

Choose pairwise distinct positive integers $n_i$ with $n_r>=3+max_(i<r) n_i$. On each branch mark two coefficients of consecutive powers of $u_i$. The first has exponent $p_i$ and order $a_i=p_i slash e_i$ given by
$ p_i=e_i n_i quad (i<r), quad p_r=e_r n_r+1. $
Thus the second has order $a_i+1 slash e_i$. Use a matrix $C$ of $r$ rows with these $2r$ columns, the first coefficients listed first.

+ For $C_+$ take a rational matrix with every $r$ columns independent.
+ For $C_-$ require just the first $r$ columns dependent and all smaller sets independent. Choose the first $r-1$ freely independent, the next their sum and the others successively outside finitely many proper subspaces.

Embed the rows at the marked coefficients with all other entries zero. Put
$ A_C=O bold(1)+ "rowspan"_CC C+limits(⊕)_i t^(n_i+1) B_i, quad B_i=CC[[u_i]]. $

#band[Both rings have normalization defect
$ sum_i e_i (n_i+1) -(n_r+1)-r. $
At the vector of precisions $ell_i=p_i+1$ their Hilbert values are $n_r+1+r$ and $n_r+r$, respectively.]

Indeed the row products and the rows multiplied by $t$ are in the tail. The rings are finite over $O$, complete and reduced, with common constant residue and the indicated normalization by the conductor inclusion. Modulo the tail the diagonal contributes $n_r+1$ dimensions independently of the rows, by its power-zero column on branch $r$. The same holds at the stated precisions, where only the first marked coefficients survive. This proves the assertions.

#pagebreak()
#tag[THE CHANGED MINORS   /   138]
= A special role for the last branch
The power-zero column of branch $r$ is unmarked. Its tail generator is redundant, by using $t^(n_r+1) bold(1)$ and the other tails. Remove it. First omit the diagonal row as well. On a column set $F$ avoiding this zero column, let $J$ be the marked part. The order of the least minor is
$ sum_(a in J) h_a + abs(J)-"rank" C_J
 + sum_((i,j) in F without J) (n_i+1+j slash e_i), $
where $h_a$ is the marked order on page 137. Indeed the marked columns after factoring are the matrix $C$ stacked over $t I$. The other columns have only their tails.

#band[Restore the diagonal row. The only changed column sets contain the power-zero column of branch $r$, all first marked columns and no second marked columns. On these sets the order for $C_-$ exceeds the other by one.]

When the zero column of branch $r$ occurs, expand at this column, which uses the diagonal. The claim follows from the rank formula. Without that column, if there is a power-zero column from another branch, using the diagonal is strictly cheaper. It permits deleting such a column of positive marked order. The remaining marked rank is then the same for both rings because a first marked column was deleted. The cheapest deletion is unique, removing the largest $n_i$ present among the zero columns. Hence its leading term cannot cancel in expansion along the diagonal. If no zero column occurs, a first marked column is already missing. This proves the claim.

== A necessary condition on the prices
At prices $y_i=U^(w_i)$ the Smith sum $M_+$ is at least $M_-$ by the partial sums of ordered Smith orders and convexity, with the same conclusion on any union of branches. For a strict difference, a minimizing set for some priced determinantal order must be a changed set and cannot tie an unchanged one. Replace any first marked column by any second. The displayed formula with the forced diagonal gives
$ a_i-w_i < a_j+1 slash e_j-w_j quad "for all" i,j. $
In particular all unpriced Smith lists on whole branch unions coincide, since these inequalities fail there.

#pagebreak()
#tag[ONE READING   /   139]
= Where can the two answers differ?
To distinguish the pair on page 137 one must retain every branch. At the minimizing prices for $C_-$ the Smith sums must differ, by testing those prices on $C_+$. The inequalities on page 138 therefore imply
$ abs(w_i-w_1-(n_i-n_1))<2, quad y_r>max_(i<r)y_i. $
The power-zero column on branch $r$ pivots first. After using that unit the other power columns have exactly the form at the top of page 138.

For $i<r$ every power on branch $i$ then costs between $n_i$ and $n_i+2$ before pricing. This follows also for each prefix from the rank formula. On branch $r$ the same holds for the nonconstant powers, with the constant power contributing one to the slope. These bounds hold for all incident slopes and their supporting combination $b$ on page 127. Put
$ f(z)=log_U ((1+(e_r-1)U^(-z)) slash e_r). $
Then $-1<=f'(z)<=0$, $f(0)=0$, and
$ -n_i-2<=log_U (b_i slash e_i)<=-n_i quad (i<r), $
$ f(n_r)-2<=log_U (b_r slash e_r)<=f(n_r). $

#band[Since $c_i=(b_i slash e_i)y_i^2$, a distinguishing query must satisfy
$ abs(log_U (c_i slash c_1)-(n_i-n_1))<6 quad (1<i<r), $
$ abs(log_U (c_r slash c_1)-(2 n_r-n_1+f(n_r)))<6. $]

These inequalities are uniform in the discount. The last center is increasing in $n_r$ with derivative at least one. In particular, when $n_r-n_1>=6$ the unrepeated reading cannot tell the curves apart, even as a function of the discount. Every positive repetition also preserves the two-site Smith list. On the action, the counts enter the reciprocal charges, allowing the observer to change the optimal prices and recover the missing Hilbert value.

#pagebreak()
#tag[SHARPNESS   /   140]
= Copies, adaptivity and bits
Use a large integer $N$ proportional to $D$ with $n(3N+1)<=D$. Take $n_1=N$ throughout. In the list construction choose different multiples of thirteen for $n_2,dots,n_(r-1)$ in $[N+1,2N-4]$ and another multiple of thirteen for $n_r$ in $[2N,3N]$. There are at least a fixed positive constant times $N^(r-1)$ such choices.

#band[One preselected query distinguishes at most one of these pairs. Therefore the minimum list length is of order $D^(r-1)$ for the branch indices on page 137.]

Indeed the discount in that query fixes $U$. Each window on page 139 then allows at most one of the chosen multiples. This applies independently to each query even for different discounts, unlimited repetitions and exact answers. The two rings in a pair have the same defect. Across pairs the common input is the upper bound $D$.

== A linear copy requirement
For $r>=3$ instead put $n_2=N+8$, $n_r=2N$ and use any remaining distinct intermediate integers with the required gaps. A distinguishing query satisfies
$ 1<c_2 slash c_1<U^14, quad c_r slash c_1>U^(N-6). $
Thus $U^14>1+1 slash c_1$ by integrality. Raise this inequality to $floor((N-6) slash 14)$ and use Bernoulli's inequality. We get $c_r>floor((N-6) slash 14)$, independent of the discount. Any successful adaptive procedure must eventually ask a question distinguishing these two inputs. Together with page 132 this proves the sharp copy bound. #h(1fr) □

== A bound for finite transcripts
Whenever $n>=2$, the rings $O bold(1)+t^j B$ for $1<=j<=floor(D slash (n-1))$ have different Hilbert functions since their defects are $(n-1)j$. A deterministic procedure using binary replies therefore needs at least the base-two logarithm of this number of bits in the worst case. In particular the total number of answer bits on pages 125–135 is optimal in order for fixed indices. This counts bits communicated by the scalar oracle, independently of the classical cost of the decoder.

#pagebreak()
#tag[A COMPUTED EXAMPLE   /   141]
= Identical Smith lists on every union
Use indices $(2,2,3)$ and $(n_1,n_2,n_3)=(1,2,5)$ on page 137. The first marked powers are $2,4,16$ in their respective branch variables. Use the six columns $(1,j,j^2)^T$ for $1<=j<=6$ in $C_+$. Replace the third by the sum of the first two for $C_-$. This makes just the first triple dependent. Indeed no secant through two of the last three points passes through the midpoint of the first two, by substituting their coordinates.

#band[Both rings have defect nineteen. Every union of branches has the same unpriced Smith list in the two examples. But
$ H_+ (3,5,17)=9, quad H_- (3,5,17)=8. $]

The two-site data stay equal even after arbitrary positive repetitions. In the three-site experiment we used only positive counts. The reconstruction on page 133 found fifteen active forms in each case. The tests checked the recovered function directly by truncating the generating rows at the displayed vector and at 288 other vectors per ring.

== What is passed to the decoder
The implementation #raw("invariants/lab/adaptive_filtration.py") uses the exact alternative on page 136. The input for each answer is the minimal polynomial of the scalar. The positive scalar is its largest real root. Neither the decomposition into radicals nor the minimizing prices are supplied. The verifier #raw("check_adaptive_filtration.py") constructs the polynomials by solving the forward problem independently. It checks the active forms and the supporting combination by exact rational arithmetic and signs of sums of at most three square roots. In four branches it also checks a family with just one maximum term beyond a linear form.

For a separate two-branch test take the two indices equal to two. Interchange the branches in the lattice with rows
$ (1,1), quad (u_1^3,u_2^2), quad (0,u_2^3), quad (u_1^4,0). $
Rounding the answers to 32 fractional bits gives $H(3,4)=4$ before the exchange and three afterwards. The implementation rejects ambiguous replies among 1,077 candidate descriptions for these indices and defect bound. This experiment uses a particular discount. The general precision guarantee uses the existence argument and grid on pages 134–135.

#pagebreak()
#part[IX   /   The dependence on the branch indices][INDICES ONE AND TWO   /   142]
= Optimal growth for every tuple <quotas>
The number of branches in the bound on page 125 can overestimate the number of independent price choices. We now give the exact order of growth for every fixed index tuple. Keep the observation rule on page 125. For the sharp copy bounds allow omission of whole branches. All upper bounds on the number of queries alone also hold with strictly positive counts.

Put $m=abs({i:e_i>=2})$ and
$ p=max(0,m-1-bold(1)_("all indices equal two")). $
The pair cases are $(a,b)$ and $(1,a,b)$ up to order, with $a,b>=2$. Use the first row below whenever $p=0$.

#band[*Resource theorem.* The optimal number of adaptive answers is bounded. The optimal number on a preselected list is of order $D^p$. The optimal maximum number of copies of one sheet has the following orders.
#table(columns:(40%,32%,28%),inset:4pt,stroke:none,
 [Indices], [One discount], [Varying],
 [$p=0$], [constant], [constant],
 [Pair cases with $p>0$], [$D slash log D$], [constant],
 [All other cases], [$D$], [$D$])

These orders hold as $D$ grows with $e$ fixed. The trivial rank-one filtration needs no observations. Every lower bound allows exact answers, adaptive choice of the counts for the copy bounds, and omission of branches.]

The preselected and adaptive query bounds can each be attained with the corresponding copy budgets. The single discount may depend on the supplied bound. The claims about lists and copies concern the least worst-case cost of recovery, with no restriction on classical computation.

== Three branches
For $(1,1,e)$ the cost stays bounded. With one index one and two larger indices a changing discount permits bounded counts. With all three indices at least two, even $(2,2,2)$ requires linearly many copies at some step. But $(2,2,2)$ needs just a linear list, whereas $(2,2,3)$ requires a quadratic list. The distinction comes from the first pivot and the last power available on a branch. For the effect of compulsory branches on copy budgets see page 159.

#pagebreak()
#tag[THE QUOTA TABLE   /   143]
= Specifying a number of powers per branch
Use $pi$ orders on the power columns of page 126. A quota $l$ specifies $0<=l_i<=e_i$ columns on each branch, of total size $k=sum_i l_i$. Let $d(l)$ be the least determinantal order among these choices. At log prices $w$ with $y_i=q^(-w_i)$ the sum of the first $k$ shifted Smith orders is
$ D_k (w)=min_(sum_i j_i=k) (d(j)-j dot w). $
Thus the table gives $H$ by page 126.

#band[*Exposure.* Every quota realizes this minimum at some prices, allowing ties. At given prices the minimizing $k$-sets are the bases of an ordinary vector configuration. Each such basis can occur as the first $k$ pivots of a minimizing elimination.]

Maximize $D_k (w)+l dot w$. This rational linear program with an auxiliary variable is bounded above by $d(l)$ and attains its maximum at rational prices in log units. At an optimum $l$ belongs to the convex hull of the minimizing quotas, by separation.

At rational shifts use a common ramification. Take $k$ generic row combinations preserving the minimum minor order on each $k$-set. Finitely many leading cancellations can be avoided over the infinite residue field. Invert a minimizing square submatrix on the left. All entries are now integral by Cramer's rule. Reducing gives the asserted vector configuration. The same minimizing sets for real shifts can be obtained by rational shifts, since the defining comparisons are rational linear.

== Reaching the integer quota
Every union of branches has rank in this configuration at least its sum of quotas by the convex hull statement. Thus we can select an independent representative for each of $l_i$ slots assigned to branch $i$. Here is the elementary argument. For each subset of slots the union of its allowed columns has rank at least its cardinality. If equality holds for a proper nonempty subset, solve there first and pass to the quotient by its span. The conditions persist by applying the original condition to unions with that subset. Otherwise take any nonzero choice for one slot and pass to its quotient, using the strict inequalities. Induction proves exposure.

#pagebreak()
#tag[OBTAINING A QUOTA ENTRY   /   144]
= A small error in price is harmless
To finish page 143, at rational shifts a minimizing $k$-set has the first $k$ Smith orders of the whole matrix. Projection can only increase these entries, by counting generators modulo powers after a common shift. Their sum is the minimum, so equality holds throughout. In particular an initial least entry can be chosen inside the set. After pivoting, the remaining set again has minimum determinantal order for its size. Thus the set can be used first, beginning with any of its columns attaining the least entry. The pivot comparisons are rational linear in log prices, so this statement extends to real shifts as before.

#band[An answer decoded on page 130 gives both the prices and the shifted Smith orders at the optimum. For each component $G$ take any $i in G$. Each power $X^h$ of $R_i$ gives one discounted shifted pivot $q^h y_i$, with its multiplicity.]

Indeed the full list is the shifted list of a supporting permutation, which can be taken from greedy elimination. Combine and sort the lists. In particular the query gives the lower bound $D_k (w)+l dot w$ for every $d(l)$. If $w$ differs from an exposing price by less than $1 slash (3n)$ in every coordinate, up to a common translation, rounding that lower bound up gives $d(l)$. The error is at most $2k$ times the stated distance. Comparing products to powers of $q$ and squaring positive quantities avoids evaluating logarithms.

== Rounding charges
If counts increase coordinatewise, the minimizing prices increase weakly. Indeed page 128 implies submodularity of $M$ by integrating a single price increment at a time, first on generic segments and then by continuity. For two optima use their componentwise minimum at the smaller counts and maximum at the larger. Their combined reciprocal charge cannot increase by rearrangement, so uniqueness proves the claim.

Consequently increasing the real counts by factors at most $1+epsilon$ increases prices by factors at most $sqrt(1+epsilon)$ by homogeneity. Take $K=64 n(P+2)$ in place of the earlier $K$ and still $1-2 slash K<=q<=1-1 slash K$. Count factors at most $1+1 slash (4n K)$ now suffice for the rounding argument.

#pagebreak()
#tag[PARTIAL QUOTAS   /   145]
= Fixing the full and empty branches
For a requested quota divide the branches into full, partial and empty, meaning $l_i=e_i$, $0<l_i<e_i$ and $l_i=0$, respectively. Force all powers of the full group first, then the partial group, then the empty group. This is possible by a factor greater than $q^(-P)$ between successive groups, since every pivot exponent before pricing lies in $[0,P]$.

Under this separation the support function is a sum of functions in the three groups separately. Indeed the increment after earlier groups uses the determinantal order of the union with all their columns minus their fixed total order. Within the partial group we have the same problem for these contracted orders. One can realize them by picking the earlier columns first and clearing below their pivots. The quota to expose in the partial group gives the desired $d(l)$ after adding the order of the full columns.

#band[With $v$ partial branches we need only $O_e ((D+1)^(max(0,v-1)))$ preselected queries for the whole pattern of full, partial and empty branches.]

At any exposing prices within the partial group there is no adjacent gap greater than $P$ in the sorted log prices. Otherwise the higher branches would be exhausted before the lower ones contributed, contrary to partiality. Take the least log price to be zero. Thus the prices lie in $[1,q^(-n P)] subset [1,2]$.

For that point let $c_i=y_i^2 b_i slash e_i$ with any supporting slope, as on page 127. The counts lie in $[1/2,4]$. Scale one designated count to $B_0=64 n K H_0$ and round all counts up in the prescribed classes. List just this first rounded count and all admissible possibilities up to $8B_0+H_0$ for each remaining partial branch. The rounding factor is at most $1+8H_0 slash B_0$. This meets page 144.

Use fixed counts near $1024 B_0$ and $B_0 slash 1024$ for the full and empty groups. By $c_i<=y_i^2<=2 c_i$ at the optimum these give strict separation for the desired entries. With no partial branches use just these two fixed levels. There are boundedly many patterns. This proves the assertion.

#pagebreak()
#tag[ONLY DOUBLE BRANCHES   /   146]
= Two counts can be made equal
Suppose every index is two, $r>=2$. Page 145 gives the desired exponent $r-2$ except when every branch is partial. Then the quota is $l=(1,dots,1)$.

#band[There are exposing prices for this quota and a supporting combination for which two of the unrounded counts coincide.]

Start with exposing prices by page 143. If just one price is largest, decrease it to the second largest. The quota remains minimizing. Indeed some minimizing $r$-set there uses the changed branch, since its power-zero column can pivot first by the unit row. A cheaper set using that branch would already have been cheaper before the decrease, since it uses at least one power there.

At the resulting maximum tie choose two top branches $i,j$ and any supporting slope. Order them so that $c_i<=c_j$ in $c_a=y_a^2 b_a/2$. Now increase just $y_i$ until a minimizing $r$-set first contains both columns there. Such a price exists by separation of the pivots, and the quota remains minimizing up to that point.

== A supporting slope on the other side
At the endpoint take a minimizing basis of quota $l$. By the vector configuration on page 143 we may exchange in the missing column of $i$ while keeping its other column. Indeed the two columns are independent in that configuration, so the expansion of the missing one has a nonzero entry outside $i$. We now have two columns at $i$ and at most one at $j$.

Use this basis first in the elimination, pivoting the constant power of $i$ first. The largest discounted term comes from $i$. Its other term is at least the smaller of the two terms of $j$, since the latter is outside the first $r$. Thus $y_i b_i>=y_j b_j$ for this slope and $c_i>=c_j$. Between the endpoints the active slopes are constant on finitely many open segments, with both adjacent slopes active at every change. Allowing convex combinations at the changes gives equality somewhere by continuity, including if no increase was needed.

Scale the equal counts to $B_0$ on page 145 and round them independently. List all choices of the pair but vary only the other $r-2$ coordinates. Page 144 recovers the entry. This proves the remaining preselected upper bound.

#pagebreak()
#tag[LOWER BOUNDS WITH SMALL INDICES   /   147]
= A high branch with one marked power
It remains to prove the lower bounds outside pages 137–140. We first treat two cases at once.

+ All indices are two and $r>=3$. Designate one branch as high. The other $b=r-1$ are called the lower branches.
+ There are at least two singleton branches and $m>=2$. Designate a singleton as high and take the $b=m$ nonsingletons as lower branches. Leave every other singleton unmarked.

On a lower branch $i$ mark powers $e_i n_i,e_i n_i+1$. On the high branch mark just one power, at depth $n_*=3N$. Take exponent $2 n_*+1$ in the first case and $n_*$ in the second. On unmarked singletons use the same depth $3N$. The distinct lower depths lie in $[N,2N]$ with $n_1=N$. Use the construction on page 137 with a matrix of $b+1$ rows on $2b+1$ marked coefficients. Change just the independence of the $b+1$ first marks. Include the diagonal and all tails starting at $t^(n_i+1)$, with the specified depths also on the high and unmarked branches.

#band[The normalization defects agree and are at most $n(3N+1)$. The Hilbert functions differ already at the precisions retaining just the first marks and the diagonal through degree $3N$ in $t$.]

Indeed there is an unmarked power-zero column at depth $3N$, on the high branch itself in the first case. Retain its coefficients through that degree. As on page 137 it keeps the diagonal independent of the marked rows. Use the first marked exponent plus one as precision on every marked branch.

== The possible change
On a column set containing an unmarked zero column use the diagonal pivot there, eliminating its redundant tail as on page 138. Other unmarked powers are independent tails. If there is no such column, using the diagonal on a marked zero column deletes a first mark and removes the rank difference. The cheapest deletion is unique by the distinct marked depths. A set without any zero column cannot contain all first marks. Thus the only change requires all the first marks, no seconds and an unmarked zero column.

#pagebreak()
#tag[THE EFFECT OF THE HIGH BRANCH   /   148]
= A missing price window
Continue with $Q=q^L$, $U=1 slash Q$ and log prices in $t$ units as on page 137. At a distinguishing query the prices for the deficient matrix must again satisfy all comparisons between a first mark and a second on the changed set. Thus
$ abs(w_i-w_1-(n_i-n_1))<1 quad (1<i<=b), $
$ w_*-w_1>3N-N-1. $
There is no upper comparison for the high branch because its second marked power is absent. This permits one fewer independent position for a narrow window.

The highest price is on the high branch or on an unmarked singleton. Its zero column pivots first. Each lower power still has unpriced cost between $n_i$ and $n_i+2$ along such a pivot order. For an unmarked zero pivot this follows as on page 139. When the high zero itself is marked, subtracting it introduces only entries of order at least $3N$ on lower zero columns. The separate tail row on every lower power gives the same upper bound as before. Thus these estimates hold on the incident slopes and on their active combination.

#band[At a distinguishing query
$ abs(log_U (c_i slash c_1)-(n_i-n_1))<4 quad (1<i<=b), $
and some count is at least $c_1 U^(4N-2) slash n$.]

For the last claim sum $e_j c_j=y_j^2 b_j$ over the branches with highest price. Their combined slope includes the unit term, hence is at least one. Use $c_1<=y_1^2$ and the displayed high price inequality.

== Two consequences
Use distinct multiples of thirteen in the indicated range for $n_2,dots,n_b$. One preselected query distinguishes at most one pair, giving the lower bound of order $D^(b-1)$ by taking $N$ proportional to $D$. This is exactly the exponent on page 142 in both cases.

For the copy lower bound instead use $n_2=N+8$. The first window gives $1<c_2 slash c_1<U^12$. The high count bound and the Bernoulli argument on page 140 give a linear lower bound, even when the discount can change between queries. Both conclusions include the case of three branches of index two.

#pagebreak()
#tag[ONE SINGLETON   /   149]
= When the unit can change branches
Let there be just one singleton, labelled zero, and $m>=2$ nonsingletons. Put first and second marks at $e_i n_i$ and $e_i n_i+1$ on the latter. Change just the rank of the first $m$ columns as on page 137, using $m$ rows. Use distinct depths $n_i$ with $n_m$ exceeding every other one by at least four, and give the singleton depth $n_m$. Keep the diagonal and the same tails. The singleton zero column preserves independence of the diagonal. Retaining it through $t^(n_m)$ and just the first marks on the other branches distinguishes the Hilbert functions.

Again the only changed sets include the singleton, all first marks and no second marks. At distinguishing prices we have
$ abs(w_i-w_1-(n_i-n_1))<1 quad (1<i<=m), quad w_0>w_m-1. $
For the last inequality replace the singleton by the second mark at $m$. The diagonal now deletes the first mark there by page 138. The order for the independent matrix increases by just $1 slash e_m$. This unchanged set cannot tie the changed one at the relevant minimum.

#band[For $1<i<m$ the first window on page 148 holds. For the largest depth there are two possible tests. Take $G={m}$ if $w_0>w_m$ and $G={0,m}$ otherwise. Put $a=sum_(i in G)e_i$ and $f_a (x)=log_U ((1+(a-1)U^(-x)) slash a)$. Then
For $G={m}$ one has
$ abs(log_U (c_m slash c_1)-(n_m-n_1))<4, $
and for $G={0,m}$ one has
$ abs(log_U ((c_0+e_m c_m) slash (a c_1))-(2n_m-n_1+f_a (n_m)))<6. $]

Indeed the first pivot is the unit on zero or on $m$. After either choice all remaining powers on every branch $i$ have costs between $n_i$ and $n_i+2$, using $n_0=n_m$, by the same tail argument as on page 148. In the second case the group has one unit and $a-1$ such terms, and both prices are within a factor $U$ of $y_m$. Summing their charges gives the displayed bounds, also at a maximum tie.

#pagebreak()
#tag[THE LOWER CLASSIFICATION   /   150]
= Counting the windows with one singleton
Take $n_1=N$, choose distinct multiples of thirteen for the intermediate depths in $[N+1,2N-4]$ and for the largest in $[2N,3N]$. The same defect bound $n(3N+1)$ works. Now a query can distinguish at most two pairs by page 149. The intermediate depths are determined within windows of width eight. Each of the last two tests gives at most one largest depth since $2x+f_a (x)$ increases at rate at least one.

Thus the list length is at least of order $D^(m-1)$. If $m>=3$ choose $n_2=N+8$ and $n_m=2N$ as in the copy argument on page 140. Then $1<c_2 slash c_1<U^12$ and some count is at least $c_1 U^(N-6)$ by either last test. This proves the linear copy lower bound.

== A single discount in the pair cases
Suppose $m=2$ and $p>0$ in a pair case on page 142. Use page 149 for one singleton or page 139 without it. Fix a large defect bound and choose the common discount. In the short example take depths $1,17$. The required ratio in at least one of the windows lies strictly between one and $U^40$. It is the ratio of two integers of size at most $n C$ where $C$ is the copy budget. Thus
$ U^40>1+1 slash (n C). $
For a second example at the same input bound take depths $1,2N$ with $N$ proportional to $D$. This forces $C>=U^(2N-7)$. Both pairs are needed even with adaptive counts, since the single discount is fixed before seeing any answers.

#band[Together these inequalities give $C>=c_e D slash log D$ for large $D$. Indeed $log U$ is bounded below by a constant times $1 slash C$, so $C log C$ is at least of order $D$.]

The remaining cases with $p=0$ have constant upper bounds already by pages 145–146, after a minor adjustment. With no varying count in those constructions use fixed, sufficiently separated integer levels and a discount sufficiently close to one. The precise argument follows on page 151.

#pagebreak()
#tag[CONSTANT LISTS   /   151]
= The cases with exponent zero
When at most one branch has index greater than one, each quota has at most one partial branch. The full group, partial branch and empty group need only strict price separation as on page 145. Select counts satisfying page 130 in three fixed levels, with a ratio greater than sixteen between successive levels. At $q$ close to one as on page 144 this guarantees price ratios greater than $q^(-P)$, by $c_i<=y_i^2<=2 c_i$. The ordered Smith costs therefore give every requested entry exactly. The counts need not grow.

== Two indices equal to two
For the tuple $(2,2)$ this recovers all entries except $d(1,1)$. Take the additional query $(1,1)$ in counts, without congruence requirements. By page 146 there are exposing prices for the missing quota at equal counts. Rescale those prices to give the required counts. This is the unique optimum.

#band[Two different values of the missing entry with identical boundary data give different answers at these counts.]

Indeed reducing the entry can only decrease the second partial sum of the ordered Smith costs, leaving every other partial sum fixed. Thus $M$ increases weakly. At the optimizer before the change the decrease in that partial sum is at least one by exposure. The increase in $M$ there is strict. Equality of the minima would force the new optimizer to be the old one, impossible.

Only finitely many integer tables need be tried. If a trial is not realizable, use it only when it gives ordered Smith costs throughout, a Smith sum of the form on page 127, and a unique optimum at equal counts exposing the central entry. These tests are finite by the formulas on pages 127 and 143, or by real algebraic inequalities at a rational discount after writing the discounted minima as maxima of monomials.

For a quantitative gap take $q$ as on page 144. On $[1,2]^2$ the old objective has a uniform positive lower bound on curvature from the charges, and both Smith sums are uniformly Lipschitz by page 127 for realizable tables. At the old optimum the increase is at least $q^P (1-q)^2$. Indeed the second discounted pivot $v$ increases to at least $v slash q$, the third was at most $v$ and their product is fixed. Within a small constant times $(1-q)^2$ of the old optimum at least half this gain persists. Farther away the old cost alone gains order $(1-q)^4$. Both optima lie in this box.

#pagebreak()
#tag[THE PAIR CASES   /   152]
= Keeping a singleton at the top price
For the pair cases with $p>0$ write $e_1,e_2$ for the two larger indices. If there is a singleton, first omit it to recover the quotas omitting it. For the quotas containing it we need to contract its power-zero column. This is accomplished whenever its price is maximal, by taking the unit pivot there and continuing with the other columns.

On the two remaining branches consider the Smith sum after that pivot, or the ordinary sum when there is no singleton. Use $pi$ units and orient the branches so $y_1 slash y_2=q^(-w)$ with $w>0$. On each sector
$ j<w<j+1, quad j=0,1,dots,P, $
the sum has the form $a_1 y_1+a_2 y_2$ with the exponents of page 127. The same exponents work throughout a sector for every discount. The last sector gives the whole extreme ray beyond $P$. Interchange the two branches for negative $w$.

#band[In the singleton experiment use $c_0=kappa c_1$ with $e_1<=kappa<=2e_1$. Define
$ beta=cases(e_1 slash a_1 &"without a singleton", min(e_1 slash a_1,(e_1+kappa) slash (1+a_1)) &"with a singleton"). $
The query is inside the sector, with the singleton maximal if present, whenever
$ q R_j<c_1 slash c_2<R_j slash q, quad R_j=q^(-2j-1)e_2 slash (beta a_2). $]

Indeed set $y_1^2=beta c_1$, $y_2^2=e_2 c_2 slash a_2$. These prices have the required ratio. Without a singleton the supporting equations hold. With it, if $beta=e_1 slash a_1$, then $y_0=sqrt(c_0)>=y_1$ works. In the remaining case set $y_0=y_1$. The next page proves that the unit contribution can be split as required.

All count choices below satisfy the congruences on page 130 for the retained branches. Thus we can recognize a successful query from the prices. With a singleton the slopes are recovered by $a_1=b_0+b_1-1$, $a_2=b_2$, since no wall joins the second branch to a tied maximum in an open sector.

#pagebreak()
#tag[SHARING THE UNIT   /   153]
= Why the two count bounds agree at a tie
At $y_0=y_1>y_2$ and nonintegral $w$, the first pivot can be taken on branch zero. Its slope is then one, and the other slopes are $a_1,a_2$. Taking the first pivot instead on branch one gives slope at least one there, hence a slope at most $a_1$ on branch zero since the sum of these two slopes is fixed. The second branch slope has not changed.

When the second expression for $beta$ on page 152 is smaller we have $a_1<=e_1 slash kappa<=1$. The required singleton slope is
$ b_0=kappa (1+a_1) slash (e_1+kappa) in [a_1,1]. $
Take a convex combination. The resulting $b_1=1+a_1-b_0$ supplies the other supporting equation.

#band[*At a wall.* At any $w>0$, including integer $w$, the same construction works for every convex combination of incident slopes of the two-branch problem.]

Indeed first take the preceding comparisons to the wall separately from the two sides. This supplies both allocations for each incident slope. Then mix the allocations with the given coefficients and distribute the resulting unit contribution as above.

== Covering the range
For fixed $q$ and $kappa$, the count ratios produced at $w$ are the interval of values
$ q^(-2w) e_2 slash (beta a_2) $
as the supporting slope varies. On moving to the right, $a_1$ increases weakly and $a_2$ decreases weakly by convexity in $y_1 slash y_2$. Hence $beta$ decreases weakly. These intervals increase strictly between different $w$ and have no gaps, including at slope changes. This proves the asserted coverage for positive $w$, above the first endpoint. For both designs
$ 1<=beta<=3 e_1, quad q^P<= a_2 slash e_2<=1. $
For the ordinary sum the upper bound follows from the unit pivot on branch one. For the contracted sum use the second expression in the minimum.

The two-sided collection of sector formulas supplies every quota by page 143. At a successful query the individual exponents of each $a_i$ can be read at the chosen rational discount by page 131, even if a different discount is used in the next sector.

#pagebreak()
#tag[ONE DISCOUNT   /   154]
= A linear list with fewer copies
A pair calculation will be run in each orientation and, if a singleton occurs, both with it and with it omitted. Within a calculation keep $kappa$ constant. For this take admissible integers $h_0,h_1$ in the required proportion and multiply both by the same integer congruent to one modulo $H_0$. Such a starting pair exists since the congruence classes have fixed spacing. With no singleton take $c_1$ in its original class. Thus the admissible $c_1,c_2$ can each be rounded upward with gaps bounded in terms of $e$ alone.

#band[Use a single rational $q$ with
$ frac(log(P+2),16(P+1)) <= t_0=-log q <= frac(log(P+2),8(P+1)). $
Then $1 slash (3 e_1)<= R_j <= (P+2)^(3/8)$ by page 153. A geometric grid over this range with log spacing at most $t_0 slash 4$ needs $O_e (P+1)$ entries.]

For each grid value $v$ round $c_2$ upward from $B slash (t_0 v)$ and $c_1$ upward from $v c_2$. Here $B$ is a sufficiently large constant depending only on $e$. The second rounding changes the log ratio by at most $t_0 slash 4$ since $v c_2>=B slash t_0$. All counts are $O_e (1 slash t_0)$ because $(P+2)^(3/8)=O(1 slash t_0)$. This supplies a hit on page 152 for every sector, although the slopes were unknown when the list was made. The grid can equivalently be chosen by rational comparisons with fixed fractional powers of $q$.

== Decoding
Use a rational $q$ in the prescribed open interval for the exact alternative of page 136. The denominator can be an arbitrarily large prime and the difference between numerator and denominator a multiple of $H_0$, so the required choices are dense. For finitely many calculations impose all the denominator and congruence requirements on $q$ simultaneously.

One can also use the separation grid on pages 134–135 inside this interval. The inverse interval length is still polynomial in $P+2$ and $q^P$ is bounded below by an inverse polynomial, which suffices in the determinant estimate. Thus the logarithmic precision bound is retained for a suitable single discount.

#pagebreak()
#tag[CHANGING THE DISCOUNT   /   155]
= A linear list with bounded counts
Now fix one admissible count tuple for each calculation so that $gamma=c_1 slash c_2>1$ and $kappa$ is as on page 152 when needed. Everything here is constant in the defect. For any proposed sector and its actual exponents write
$ F(t)=log R_j (exp(-t)). $
This function is continuous for $t>=0$. At zero its value is zero. As $t$ tends to infinity it tends to infinity since $F(t)>=(2j+1)t-log(3e_1)$. A crossing $F(t_*)=log gamma$ therefore exists.

#band[A grid of $O_e (P+1)$ discounts suffices for all crossings. It is enough to use bounded spacing, sufficiently small in terms of $e$, in the reciprocal $1 slash t$.]

Indeed $F(t)<=(3P+1)t$ by page 153. Consequently
$ frac(log gamma,3P+1)<=t_*<=frac(log(3e_1 gamma),2j+1). $
On $[t_* slash 2,2t_*]$ we claim a Lipschitz bound $C_e slash t_*$. The linear term has this bound. Each slope is a sum of $e_i$ exponentials with nonnegative exponents in the expression $exp(-h t)$. Its derivative is bounded in magnitude by $2e_i slash t_*$ since $x exp(-x)<=1$ for $x>=0$.

At the crossing $a_2>=e_2 slash (3e_1 gamma)$. At twice the time it is at least the square of this lower bound divided by $e_2$, by Cauchy–Schwarz. Thus its logarithm satisfies the bound on the interval. In the ordinary problem $a_1>=1$. With the singleton the first expression for $beta$ is used only when $a_1>=e_1 slash kappa>=1/2$, and the other denominator is always at least one. This proves the claim for the logarithm of the minimum too.

Hence every $abs(t-t_*)<c_e t_*^2$ gives $abs(F(t)-log gamma)<t$ for a small fixed $c_e>0$. This is exactly the hit condition of page 152. Use a sufficiently fine constant spacing in $1 slash t$, then perturb to the dense set of exact discounts on page 154. This use of varying discounts concerns exact observations.

#pagebreak()
#tag[ADAPTING THE SMALL BUDGETS   /   156]
= Finding just the missing lines
We finish the pair cases by achieving bounded adaptive query count at either copy budget. The lines are the distinct pairs of slope polynomials observed on open sectors. Their number is bounded by $n!$. The lines and their order are independent of discount, for the rational discounts of denominator greater than $n$, by the pivot comparisons and page 131. A boundary between lines has integral log price ratio $w$.

== Learn the two extremes
For a single discount use a count ratio greater than $q^(-2P-1) q^(-P)$, possible with $O_e (1 slash t_0)$ copies by page 154. The slope bounds on page 153 force $w>P$. For changing discounts take $q$ sufficiently close to one that $q^(-3P-1)<gamma$, with the same effect. Apply both orientations. With no changes the same line is returned twice. In all open extreme regions we know the exponent lists by the last paragraph of page 153.

#band[For neighboring lines on the discovered list, compute their crossing at a reference discount of denominator greater than $n$. Orient the branches so that this crossing is at $w>=0$. Put $j=floor(w)$. Predict the right known line on sector $j$, and ask for a hit on this prediction using page 154 or 219.]

If there is a missing line, the crossing lies strictly between the first wall leaving the left line and the last wall entering the right line. Indeed at the first wall the left line strictly exceeds the right, and the opposite holds at the last. Consequently sector $j$ is inside this gap, and the same wall positions apply at the chosen discount.

On that sector the right line predicts count ratios no smaller than the actual ones, by the monotonicity on page 153. The chosen ratio thus forces an actual optimum with $w>j$, at or before the final wall, since at that wall the right line already gives a larger required ratio. This uses the coverage of the intervals on page 153, so it also forces the singleton to be maximal if present. An open answer gives a missing line. A wall answer gives a missing neighbor as explained on page 157.

#pagebreak()
#tag[WALL NEIGHBORS   /   157]
= A bounded number of assignments
Suppose the preceding query gives an integral ratio exponent $k>0$, with the singleton price maximal when it is included. Read the discounted pivots by page 144. With a singleton discard one term of value $y_0$. The unit can always be used first there. Divide the remaining list by $y_2$. This gives the powers of $q$ with exponents
$ h_(1 j)-k quad "and" quad h_(2 j) $
from either incident sector, without identifying their branches. Indeed the ordered Smith costs are continuous in the price shifts. Recover the integers by comparisons with powers of $q$.

#band[Try all assignments of $e_1$ entries to the first branch and the rest to the second. Add $k$ back to the first entries. There are at most $binom(e_1+e_2,e_1)$ assignments. For the correct assignment for either neighbor the predicted hit on its sector recovers that line.]

Discard impossible assignments, including negative or excessive exponents and a missing unit on the top branch in the ordinary problem. Use pages 154–155 on the remaining predictions for sectors $k-1$ and $k$. Keep an answer only if the observed price lies in the intended open sector with the singleton maximal when present. In that case the supporting combination always gives the true line, regardless of the prediction. An integer price on which no line changes is handled by this same rule.

== Termination
In a gap with a missing line the first query must either exhibit one or give a wall with at least one missing neighbor, by page 156. Answers outside the indicated range can simply be discarded. Thus if the test supplies no new line the original neighbors are consecutive. Repeating after each insertion takes a bounded number of tests since the number of possible lines is bounded in terms of $e$ alone.

This completes the proof of page 142. The role of omission is explicit. With a single singleton in the pair calculation it lets us run the ordinary two-branch experiment and then the contracted one. All lower bounds allowed such omission. Pages 125–135 and 143–146 give the asserted query bounds with positive counts throughout. #h(1fr) □

#pagebreak()
#tag[CHECKING THE CLASSIFICATION   /   158]
= Examples with the same list length
The next three tuples all have $p=1$, so each needs a preselected list of linear size in the worst case. They have different copy requirements. The depth vectors and precision vectors are in the branch order displayed. In each pair change just the independence of the first marked columns.

#table(columns:(25%,22%,29%,24%),stroke:none,inset:5pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Indices],[Depths],[Precisions],[Two values],
 [$(2,2,2)$],[$(1,4,12)$],[$(3,9,26)$],[16, 15],
 [$(2,2,1,1)$],[$(1,4,12,12)$],[$(3,9,13,13)$],[16, 15],
 [$(1,2,2)$],[$(9,2,9)$],[$(10,5,19)$],[12, 11])

In the first example on page 147 use the third branch as high, marking the coefficient of $u_3^25$. In the second use the third branch again, marking the coefficient of $u_3^12$ and leaving the fourth branch unmarked. In the third use page 149 with the singleton listed first.

#band[*What changes on adding a singleton?* With two double branches alone even a preselected list has bounded size. Adding one singleton makes the list linear but permits bounded repetitions with a varying discount. Adding a second singleton forces linear repetitions too. These are worst-case statements over all curves with the specified indices.]

== Finite checks
#raw("invariants/lab/check_branch_counts.py") uses the matrix of powers of consecutive positive integers as on page 141 and replaces the last first mark by the sum of the preceding first marks. It computes every power-column determinantal order and compares the changes to the marked-column test. Truncation of the generating rows gives the Hilbert values directly.

The checks also expose every quota in each example by integer price differences, verify the two endpoint inequalities of page 146 at three discounts, and compare both allocations of the unit on page 153. Two more singleton examples use indices $(1,2,3)$ and $(1,3,3)$. The bounds for arbitrary inputs and the adaptive budget argument are written proofs.

#pagebreak()
#tag[WHEN NO BRANCH MAY BE OMITTED   /   159]
= A divisibility condition for positive counts <retained>
The preceding copy classification allowed us to set a branch count to zero. Suppose now that $c_i>=1$ for every branch in every query. The list and adaptive query counts on page 142 already hold under this requirement. Outside the tuple $(1,e,f)$ with $e,f>=2$, the constructions for the sharp copy bounds have positive counts throughout.

#band[*Positive counts theorem.* For $(1,e,f)$ with $2<=e<=f$, one discount still requires order $D slash log D$ copies. With varying discounts the sharp orders are
#table(columns:(62%,38%),stroke:none,inset:4pt,
 [$e=2$ or $gcd(e,f)=1$],[constant],
 [$e>=3$ and $gcd(e,f)>1$],[$D slash log D$])

The same copy orders suffice with a linear preselected list or with a bounded number of adaptive queries, with exact scalar answers. Constants in the bounds may depend on the indices.]

For instance $(1,3,3)$ and $(1,3,4)$ both have a linear preselected list. The former requires growing counts even if the discount can vary. The latter permits bounded counts. With omission both would permit bounded counts.

== Where the distinction occurs
On the two larger branches we need both contraction of the singleton and deletion of the singleton. Contraction is already available with positive counts by pages 152–157. To measure deletion we will place the singleton last in the pivot order. The obstacle is the need for two large, almost equal counts while a third one must stay positive. We first show how repeated relative multiplicities in the two larger branches force this obstruction.

Use $L="lcm"(e,f)$. In the next two pages use prices $U^(w_i)$ with $U=q^(-L)$ as in the lower bounds on page 137. From page 162 on use $pi$ orders and prices $q^(-w_i)$ as in the upper bounds. Number the branches $0,1,2$, with $e_0=1,e_1=e,e_2=f$.

#pagebreak()
#tag[THE COMMON DIVISOR   /   160]
= Two marks above a common fraction of powers
Take $g=gcd(e,f)>1$ and $e>=3$. In the power basis on branch $i=1,2$ call a residue $j$ low if $g$ divides $j$. The low fraction is $1 slash g$ on both branches, including the zero residue. At least two high residues remain on each. Mark the first two high residues on each branch. Use depths $n_1=N,n_2=N+8$ with $N>=4$.

Here are $O$-generators for two rings. Write $E_i$ for the unit supported on one branch and put $t=u_i^(e_i)$ there. Include
+ the common unit, $t E_1$ and every $t^2 E_i$,
+ $t u_i^j E_i$ at each positive low residue and $t^(n_i+1) u_i^j E_i$ at each high residue.

For a length-four row $v$ let $[v]$ place its entries on $t^(n_i) u_i^j E_i$ at the marked residues, listing the first marks before the second marks, in branch order. Add two more generators
$ [(1,1,1,1)], quad t E_0+[(0,b,2,3)] $
with $b=1$ in the first ring and $b=0$ in the second.

#band[The defects are equal and $O_(e,f) (N)$ for fixed indices. The two Hilbert functions differ by one with singleton precision zero and with precisions $e_i n_i+2$ on the other branches.]

The low residues form a subgroup on each branch, so products of low powers stay low. A product of a positive-order low generator with a marked row lands in the tails, as does every product of two marked rows. The zero residue tails start at order two. These facts give closure. As on page 137 the rings are complete and reduced, with common constant residue and full normalization. The tails bound the defect. The precision test keeps exactly the two first marks in the last two generators and suppresses their singleton component. Their rank changes from two to one. The equality of defects follows from the determinant calculation on page 161.

#pagebreak()
#tag[WHY THE SMALL COUNT MATTERS   /   161]
= Suppressing the singleton has a cost
A least minor order changes only for sets containing exactly the first two marks among the marked powers, and missing at least one of the power-zero columns of branches zero and two. This increases the order by one in $t$ units.

Indeed factor out the indicated powers on the high columns. If the two specified zero columns are not both present, the common unit and $t E_1$ give the minimum order on the selected zero columns, one less than their number when nonempty. The singleton term of the last row can be cleared by these rows there. The rank calculation on page 138 applies. If both specified columns are present, their difference uses the last row at order one. Freeing this row costs one extra order by the tails. It saves at most one on the marked columns. Thus only the all-ones marked row is needed independently and the orders agree.

At distinguishing prices some changed set must win strictly against all unchanged competitors. Both zero powers of the two larger branches must be present. Replacing a first mark by a missing zero on its own branch would cost at most two for the added power and save at least $N$. Thus the singleton must be absent. Replacing a first mark by a second, or the first mark of branch one by the singleton, gives
$ 7<w_2-w_1<9, quad w_1-w_0>N-1. $

#band[The necessary count ratios are
$ U^4<c_2 slash c_1<U^20, quad c_1 slash c_0> U^(2N-4) slash g. $]

Every pivot on a low power costs between zero and two before pricing, and on a high power between $n_i$ and $n_i+2$. Use the entries and the separate tails. The common low fractions therefore bound $(b_2 slash f) slash (b_1 slash e)$ between $U^(-10)$ and $U^2$ for each active slope and hence their mixture. Also $b_1 slash e>=U^(-2) slash g$. Apply page 127.

For budget $C$ we need $U^20>1+1 slash C$ and $g C>U^(2N-4)$ since $c_0>=1$. Thus $C log(g C)$ is at least of order $N$ uniformly in the chosen discount. This gives the claimed lower bound after taking $N$ proportional to $D$.

#pagebreak()
#tag[PLACING THE SINGLETON LAST   /   162]
= A bound from the projected ring
Return to $pi$ units. Let $A'$ be the order on the two larger branches obtained by projection, with normalization defect $d$. Let $T$ be its full determinantal order in the power calculation on page 126, so
$ T=L(d+(e+f-2) slash 2)>=L. $
The kernel of the projection from $A$ is $t^h O E_0$ for some $h$.

#band[The full determinantal order is $T+L h<=(f+2)T$.]

Projection gives an $O$-algebra map $A' arrow.r O slash (t^h)$ by taking the singleton coordinate of a lift. In $A'$ put $b_i=t^d E_i$ and $a_i=t^d u_i E_i$ for $i=1,2$, using the conductor inclusion. The two $b_i$ sum to $t^d$. If $h>f d+1$, some $b_i$ has image of order at most $d$. But $a_i^(e_i)=t b_i^(e_i)$ gives a nonzero right side of order one modulo $e_i$, impossible. Hence $h<=f d+1$. The determinant assertion follows by expansion at the kernel generator.

== At a single chosen discount
Use the grid on page 154 for the pair with the singleton deleted, choosing the counts in the full congruence classes. Give the singleton a fixed admissible count. Both large-branch counts are at least a constant times $(P+2)^(5 slash 8) slash log(P+2)$ by the grid construction, also at the extremes by using a ratio just above the bound on page 156. The price of the singleton is at most $sqrt(c_0 q^(-P))$ and the other prices are at least the square roots of their counts. Since $q^P>=(P+2)^(-1 slash 8)$, the singleton pivots strictly last for large $P$.

Thus its slope is the fixed last increment and can be discarded. All deletion arguments on pages 154–157 go through. This proves the positive single-discount bound. It also supplies the matching varying-discount upper bound for the obstruction on page 161.

#pagebreak()
#tag[MEASURING THE DELETION   /   163]
= The scale at which two slopes separate
Write $t_0=-log q$ for the price scale. When $0<t_0<=2 slash T$, every unpriced pivot term in the full problem is at least $b_*=exp(-2(f+2))$ by page 162. We can therefore force the singleton last by giving each other branch count greater than $b_*^(-3)c_0$. Indeed $y_i>=sqrt(c_i)$ and $y_0<=sqrt(c_0 slash b_*)$, so even the largest possible singleton term is below all terms on the pair.

The value of $T$ itself can be obtained by one preliminary query. Use $q$ sufficiently close to one in terms of $P$, and fixed admissible counts giving this strict separation. Restore the shifts in the sum of the first $e+f$ Smith costs by page 144. The same procedure with the two branch orders forced in turn gives all quota entries on the boundary of the two-branch rectangle. In these preliminary queries a sufficiently large fixed count ratio suffices at every step.

#band[Let $w$ be a desired log price ratio on the pair, so $y_1 slash y_2=q^(-w)$. For an incident open sector with slope exponents $h_(i j)$ define
$ F(s)=2s w slash T+log(frac(1,e) sum_j exp(-s h_(1j) slash T))
 -log(frac(1,f) sum_j exp(-s h_(2j) slash T)). $]

The exponents are the increments of a greedy order on the deletion, nonnegative with sum $T$. At discount $exp(-s slash T)$, $F(s)$ is the logarithm of the count ratio $c_1 slash c_2$ predicted by this slope at $w$, by page 127. At fixed positive scale the interval of possible log count ratios increases by at least $2t_0$ per unit increase of $w$, in the sense of page 153. This also holds at negative $w$ by symmetry.

We will require a fixed $epsilon>0$ such that $abs(F(s))>=epsilon$ at some $0<s<=1$. This permits a count ratio of bounded complexity between one and the predicted ratio. The number of different possible exponents is immaterial here.

#pagebreak()
#tag[THE COMPACTNESS TEST   /   164]
= When the normalized spectra can coincide
Keep $abs(w)<=2T$. Normalize all exponents by $T$, so they lie in $[0,1]$ and have total one. Let $w'$ be any open-sector price giving the recorded greedy increments.

#band[For coprime $e,f$ there exist constants $delta,epsilon>0$ depending only on the indices such that
$ abs(w'-w)<=delta T quad ==> quad max_(0<=s<=1) abs(F(s))>=epsilon. $]

Otherwise take a limiting sequence with both normalized price error and maximum tending to zero. By compactness the normalized lists and $w slash T$ have limits $h'_(i j),z$. Exponentiating the limiting equality and using independence of distinct real exponentials gives equality of the two probability measures
$ frac(1,e) sum_j [2z-h'_(1 j)]=frac(1,f) sum_j [-h'_(2 j)], $
where brackets denote unit point masses. A positive $z$ would put a positive atom on the left, since the unit then pivots on the first branch. Likewise a negative $z$ is impossible. At zero both measures have a zero atom since some pivot is the unit. Coprimality forces each common mass to be integral. This contradicts total exponent sum one.

== The case $e=2$ and even $f$
For a quota of total size $k$ with both branches partial we need just the entry with one column on branch one. Put $l=(2+f) slash 2$. The same separation conclusion holds subject to one extra restriction on the recorded sector.
+ If $k>=l$, require zero first-branch columns among the first $k$ pivots.
+ If $k<l$, require two there.

Indeed if the two measures agreed in the limit, each would have half its mass at zero and half at a common positive *cost*, with the atom at the negative of that cost. Thus exactly one first-branch column belongs to the $l$ smallest shifted costs for all sufficiently late members of the sequence. The two requirements in their respective ranges are both impossible.

The constants can in principle be obtained by a finite rational search. It suffices to test $s=j slash (e+f)$ for $0<=j<e+f$, by the Vandermonde determinant for the exponentials. Subdivision on the compact normalized lists with the closed ordering constraints then certifies positive separation.

#pagebreak()
#tag[TURNING SEPARATION INTO A LIST   /   165]
= A bounded set of count ratios
Fix a small tolerance $tau>0$, less than $1 slash (10n)$. Use a constant collection of admissible count triples as on page 163. Include log count ratios in $(epsilon slash 4,epsilon slash 2)$ and the negative interval. All required ratios can be approximated by taking the two counts sufficiently large in their fixed congruence classes.

#band[Given a slope with the separation on page 164, one can choose a discount from a common list of $O_e (D+1)$ exact choices so that this slope predicts a price within $tau$ of $w$. The singleton stays last.]

Since $F(0)=0$, one of the two chosen log ratios is reached at some $0<s_*<=1$. We have $abs(F')<=6$ by the normalized bounds. Thus $s_*>=epsilon slash 24$. At $t_*=s_* slash T$ the predicted price is exactly $w$. For an altered scale $t_0$ the error in predicted log price is bounded by
$ 3T abs(t_0-t_*) slash t_0 <=3 abs(1 slash t_0-1 slash t_*). $
Use spacing smaller than $tau slash 6$ on the reciprocal scale over the required range. It extends only to $24n P slash epsilon$ since $T<=n P$. Perturb to the dense exact discounts on page 154. One can stay within $t_0<=2 slash T$ by the choice of spacing. For a preselected list include the full range, then discard scales beyond this bound once $T$ is known.

== Using an incident slope
If the chosen slope is incident at $w$, the actual optimal price on the deletion also lies within $tau$, by the price comparison on page 163. Thus a quota exposed at $w$ is read by rounding up on page 144. All computations in choosing a hit from the list can use powers of rational numbers since we can take $w,tau$ rational. The approximate price requirement concerns an exact decoded answer.

For coprime indices use all open sectors as targets, taking their midpoints up to the last wall at either end, as on page 152. No wall lies outside $[-T,T]$. This gives the entire table with bounded counts. The list is independent of the input ring.

#pagebreak()
#tag[THE INTERVAL FOR ONE COLUMN   /   166]
= The only missing quota at a given size
Let $e=2$ and $f$ be even. The boundary entries have already been obtained on page 163. For a total $k$ with a remaining unknown entry put
$ d_0=d(0,k), quad d_1=d(1,k-1), quad d_2=d(2,k-2). $
By exposure on page 143 the interval of prices giving the middle entry is nonempty, namely
$ d_1-d_0<=w<=d_2-d_1. $
It has known midpoint $w_c=(d_2-d_0) slash 2$. Both ends lie in $[-T,T]$ since all unshifted costs are between zero and $T$.

For $k>=l$ on page 164 use the left endpoint and the incident slope from its left. The first $k$ columns then contain no first-branch column. For $k<l$ use the right endpoint and the slope from its right, where both occur. In either case the required separation holds and the preselected list on page 165 gives the entry. The endpoint need not be known. Just maximize the rounded lower bounds over valid queries.

#band[*Why a bounded number of adaptive answers suffices.* We can approach the known midpoint from the same side, learning a new price region at each step until the entry is determined.]

Start with a discount at $1 slash (2T)<t_0<1 slash T$. Include a fixed, sufficiently fine set of log count ratios covering $[-6,6]$, with admissible positive counts as on page 163. The interval of predicted ratios in log units at $w_c$ is contained in $[-3,3]$. Use spacing smaller than $delta slash 2$ on that scale. By page 163 this produces actual prices on both sides of $w_c$ within $delta T$ or at $w_c$ itself. They are recognized from the answers. All subsequent steps stay within this distance until reaching the required tolerance.

If the quota has not yet been exposed, the incident sector toward the target on the chosen side still satisfies the extra restriction of page 164. Indeed all prices strictly before the interval use zero first-branch columns and all strictly after it use two. If a query already exposed the quota, maximizing the lower bounds will recover it whether or not we detect this immediately.

#pagebreak()
#tag[THE ADAPTIVE SEARCH   /   167]
= Advancing through the price regions
Use as target $w$ the midpoint on page 166. For coprime indices we can take instead the midpoint of any open unit sector needed in the search on page 156. The same initial grid at $1 slash (2T)<t_0<1 slash T$ puts us within $delta T$ on a prescribed side. For these targets $abs(w)<=T+1/2$ so the log bounds still fit strictly inside the grid.

At a price within $tau$ of the target the desired quota is recovered, or the desired open sector is hit. Otherwise take the observed price between the starting side and the target that is closest to the target. We need the incident slope facing the target. In an open sector the observations give this slope. At an integral price use all the assignments on page 157, here deleting the last, singleton pivot first. For each proposed slope use the bounded counts and list of page 165 to predict a price within $tau$ of the target if possible. Discard scales larger than $2 slash T$.

#band[Unless the desired entry is already obtained, the actual incident slope is among the successful predictions. Its query either reaches the tolerance interval or crosses a region where the current slope is active, possibly stopping on its next wall.]

Indeed page 164 supplies separation for this slope, taking $w'$ just inside its sector. Use initial spacing strictly smaller than required there. Suppose we approach from below. The query predicted by the right incident slope forces a strict increase in the actual price by monotonicity of the count ratios, since the predicted position lies strictly beyond the current price. The actual price is at most the predicted one. As long as the same slope applies it reaches the prediction itself. Thus any shortfall before the tolerance interval must reach at least the next change of slope. The opposite approach is identical after reversal.

Keep the best progress on the chosen side and repeat at most $(e+f)!+1$ times. The number of assignments per step is bounded in terms of the indices. At $e=2$ this procedure supplies every required middle entry in the even case. For coprime indices the ability to hit any specified sector replaces the adjacency test on page 156. Each gap containing a missing line supplies another one. This proves the bounded adaptive count and finishes page 159. #h(1fr) □

#pagebreak()
#tag[CHECKING THE DIVISIBILITY CONDITION   /   168]
= Which quota changes?
Use $N=4$ on page 160. The table gives the common normalization defect, the only changed entry of the power-column quota table, and a Hilbert value distinguishing the pair. The precision is $(0,4e+2,12f+2)$, with the singleton first.

#table(columns:(26%,17%,30%,27%),stroke:none,inset:5pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Indices],[Defect],[Changed quota],[Hilbert values],
 [$(1,3,3)$],[37],[$(0,2,2)$],[19, 18],
 [$(1,3,6)$],[64],[$(0,2,3)$],[30, 29],
 [$(1,4,4)$],[55],[$(0,2,2)$],[19, 18],
 [$(1,4,6)$],[53],[$(0,3,4)$],[44, 43])

These examples lose the distinction upon contraction of the singleton. The copy lower bound uses the price needed to keep that branch out of the relevant prefix, even when we may adjust the scale. In contrast, if the branch can be omitted, the remaining pair calculation needs no such price adjustment.

== Independent finite tests
#raw("invariants/lab/check_retained_branch.py") factors powers from the columns and rows of the proposed generators. It computes all minor orders from ranks of constant matrices at successive row weights. It also checks multiplication modulo the tail, the defect and the two reported values by direct truncation. Each quota in these examples is exposed using integer log prices.

For the index-two alternative take pair indices $(2,f)$ with $f=2,4,6,8$. Use the common unit, even powers starting at depth one, and odd powers starting at depth $N$. The low fraction is one half for both branches. At $q=2T slash (2T+1)$ the normalized slope means at log price ratio $1/2$ approach each other as $N$ increases. Nevertheless the appropriate endpoint of each middle interval on page 166 still supplies a separation. The script checks the incident slopes there at $N=4,40,400$. These tests concern the slopes before count rounding. Compactness on page 164 is the uniform argument.

#pagebreak()
#part[X   /   Which observations distinguish an action from a matrix?][BLOCKS OF SHEETS   /   169]
= A stronger comparison <block-test>
Return to the question on page 97. What do the two copies of a sheet label contribute when individual sheets cannot be observed? Partition the labels $E$ into blocks $B_g$ of sizes $m_g$. Treat an arbitrary full row lattice $L subset.eq O^E$ over a discrete valuation ring. Split orders are the main case. Fix an interior placement $0<a<1$ and a discount $q=exp(-s slash a)$ in $(0,1)$.

+ *Matrix observations.* Allow a different shift $t^(-w_g)$ of each block of columns before taking the entire Smith list. Use rational shifts after extending the valuation, in original units. This includes the lists on all block unions by taking large gaps.
+ *Action observations.* Give each sheet in block $g$ exactly $c_g$ separate inputs and outputs, sharing the function leg. Read one scalar $Z(c)$ for each choice of positive integer counts. The counts are constant within a block. The prices in the variational formula are free.

#band[*Comparison theorem for a partition.* The shifted Smith lists give an upper bound $U(c)$ on every action reading. For an infinite residue field it is achieved simultaneously by a generic change of column basis within each block, considered as a row lattice. For the actual lattice,
$ Z(c)=U(c) quad "for every count vector" $
if and only if a finite family of flags of leading coefficients satisfies the rank inequalities on page 170. At fixed $q$ the criterion is independent of $a$.]

The generic change of basis can destroy coordinatewise multiplication. The two lattices on page 176 are themselves local orders. All shifted Smith lists agree and the action readings differ. Three sheets suffice.

== Why the stronger comparison matters
The branch result on page 125 distinguished repetitions from unshifted Smith lists on unions. With shifts allowed, cyclic inertia forces equality here. For arbitrary partitions a failure of equality is exactly a failure of semistability for one of the weighted flags, in the sense made precise on page 174. The matrix and action data need not be related by symmetry. The test is on the actual integral lattice.

#pagebreak()
#tag[THE CRITERION   /   170]
= The flags to test
Let $C>=0$ satisfy $t^C O^E subset.eq L$ and write $k$ for the residue field. Fix one block $B_g$ and integers $ell_h$ with $ell_g=0$. At each integer $j>=0$ take the following subspace of $k^(B_g)$.
$ W_j= { (t^(-j) f_i " mod " t)_(i in B_g) :
 f in L, quad v(f_i)>=j+ell_h " on every " B_h }. $
The other blocks impose relative orders of vanishing. Multiplication by $t$ gives $W_j subset.eq W_(j+1)$, and $W_j=k^(B_g)$ for $j>=C$. Write $r_j (J)$ for the rank of projection of $W_j$ onto $J subset.eq B_g$. Define
$ R(J)=(1-q)sum_(j>=0) q^j r_j (J). $
The tail from $C$ contributes $q^C abs(J)$.

#band[*Rank criterion.* Test every block and every such offset vector. For every nonempty proper $J subset B_g$ require
$ frac(R(J),abs(J))>=frac(R(B_g),m_g). $
Equivalently the polynomial
$ sum_(j=0)^(C-1) (m_g r_j (J)-abs(J) r_j (B_g)) q^j $
must be nonnegative. Offsets between $-C$ and $C$ suffice.]

Indeed for $j<C$ an offset below $-C$ has no effect and an offset above $C$ can be replaced by $C$. Any coordinates already zero modulo $t^C$ may be set identically to zero by subtracting supported rows. At $C=0$ the tests are empty.

== Computing the ranks
For an integral vector $p$ on the sheets write $H(p)$ for the length of the image of $L$ in the sum of the coordinate quotients modulo $t^(max(0,p_i))$. At $p_i=j+ell_h$ on each $B_h$,
$ r_j (J)=H(p+bold(1)_J)-H(p). $
This follows by projecting the more precise image onto the former one. The kernel consists of the new leading coefficients at the specified zeros. Therefore every quantity in the test can be computed by ordinary linear algebra. A failure at a rational discount supplies an explicit separating count vector at the midpoint by page 175.

#pagebreak()
#tag[THE TWO OPTIMIZATIONS   /   171]
= What is allowed to vary?
Let $y_i=q^(-w_i)>0$ be individual prices. Denote the Smith orders after shifting each column by $-w_i$ by $beta_j (w)$ and set
$ M(y)=sum_j q^(beta_j (w))=max_pi sum_i q^(h_i^pi) y_i. $
Here $h_i^pi$ are the ordinary permutation increments of page 105. That formula proves the equality, including at real shifts by continuity. All slopes are positive. Let $T y$ replace the prices in each block by their arithmetic mean.

#band[With $b=a slash (1-a)$ and $c_i$ on a sheet denoting its block count, put
$ F_c (y)=a M(y)+(1-a)sum_i c_i y_i^(-b). $
Then $Z(c)=min_(y>0) F_c (y)$ and $U(c)=min_(y=T y>0) F_c (y)$.]

Indeed the homogeneous price formula on page 101 is the minimum of $M(y)^a (sum_i y_i^(-b))^(1-a)$ for unrepeated labels. Optimizing the common scale gives the additive form. For copies at different prices only the largest price of a sheet enters $M$, by column subtraction. Raising the other prices to it reduces the second term. This yields the formula with counts. Positivity of the slopes gives coercivity at infinity and the charges diverge at zero. Strict convexity gives unique minimizing prices. Both minima are continuous in positive real counts and homogeneous of degree $1-a$. Thus equality for integer counts also implies equality for real counts.

== The block bound is attainable for lattices
For block quotas $d_g$ let $D(d)$ be the least $delta(S)$ over subsets with $abs(S ∩ B_g)=d_g$. Block shifts use just $D$, by taking the minimum of $D(d)-d dot w$ at each size. Every invertible integral change within blocks preserves $D$ by Cauchy–Binet in both directions.

Over an infinite residue field a generic such change gives $delta(S)=D(d)$ for every $S$. Indeed for a fixed $S$ a block permutation already brings a minimizing subset to it. Nonvanishing of some leading minor after division by $t^(D(d))$ is consequently a nonempty open condition on the residue matrices. Impose the finitely many conditions together. Now all within-block permutations preserve $M$. Uniqueness forces the minimizing prices to be block constant, giving the upper bound exactly.

#pagebreak()
#tag[THE ROLE OF SYMMETRY   /   172]
= When averaging prices is valid
We shall use the following equivalence for the actual lattice.
#band[$ Z(c)=U(c) " for all " c
  quad arrow.l.r.double quad
  M(T y)<=M(y) " for all " y>0. $]

If the right side holds, Jensen’s inequality reduces the charge under averaging, so restricting the prices preserves the minimum. Conversely fix any positive $z=T z$. Take an active permutation vector $x=(q^(h_i^pi))_i$ at $z$ and choose counts constant in each block by
$ c_i=(T x)_i z_i^(b+1). $
The linear lower bound $M(y)>=x dot y$ is tight at $z$. On the block subspace this lower bound plus the charge, with the factors on page 171, is minimized at $z$ by differentiation. Equality of the two readings therefore makes $z$ a global minimum for $F_c$.

For any direction $u$ with $T u=0$ the charge has zero derivative at $z$. The right derivative of $M$ in that direction is consequently nonnegative. Convexity gives $M(z+u)>=M(z)$ whenever $z+u>0$. Take $z=T y$ and $u=y-z$ to prove the equivalence.

== A symmetry hypothesis suffices
If a group preserving $delta$ has the given blocks as its orbits, averaging the prices over the group is precisely $T$. Convexity and invariance of $M$ give the right side. Independent permutations on different blocks are unnecessary. In particular the simultaneous inertia rotation on the split complex curve of page 125 suffices. Thus the information gain demonstrated on page 141 is relative to *unshifted* Smith lists on unions. The shifted lists already give the branch Hilbert function by page 126.

== What replaces symmetry?
It suffices to test the directional inequalities at block prices $z_i=q^(-w_g)$ where distinct blocks have distinct $w_g$ modulo $ZZ$. Indeed these prices are dense. For any zero-mean direction use the inequality $M(z+u)>=M(z)$ and continuity, holding $u$ fixed. At a price of this kind the first variation splits into the flags of page 170. The next two pages prove the precise formula.

#pagebreak()
#tag[RECOVERING THE FACE   /   173]
= A jump formula at each price
First use arbitrary real shifts $w_i$ on the individual sheets. For a real threshold $u$, take $p_i=ceil(w_i+u)$. Then
$ #text[cardinality of ]{l:beta_l (w)<u}= H(p)-H(p-bold(1)). $
To verify this, initially take rational shifts and threshold. Rounding the column shifts $w_i+u$ up to $p_i$ rounds each shifted Smith order down to its floor. Indeed in minimum-entry elimination each unshifted entry has integral order, so the chosen pivot remains minimal after rounding. Clearing other rows in its column is independent of the shift in that column. The operations are integral. Clearing its row by column operations preserves the remaining rectangle. Induct on the pivots. At integer shifts the image of the shifted lattice modulo $O^E$ has length equal to the sum of the negative parts of its orders, which is $H(p)$. Lowering all shifts by one proves the formula. The same elimination comparisons work with real orders, or approximate while preserving all ties and strict comparisons.

== Separate the blocks by fractional parts
At a block price as on page 172 fix $g$ and take
$ ell_h=ceil(w_h-w_g). $
At $u=j-w_g$ the vector $p$ equals $j+ell_h$ on $B_h$. Just after this threshold precisely $B_g$ increases by one. Thus the number of Smith orders at $j-w_g$ is $r_j (B_g)-r_(j-1)(B_g)$, with zero ranks for negative levels. Their contribution to $M$ is $q^j z_g$ apiece.

#band[Raise the common price of a subset $J subset.eq B_g$ slightly, keeping the other prices fixed. At its new, slightly earlier threshold the jump is $r_j (J)-r_(j-1)(J)$. Hence
$ partial_(bold(1)_J)^+ M(z)=sum_(j>=0) q^j (r_j (J)-r_(j-1)(J))=R(J). $]

Indeed the first jump uses $H(p+bold(1)_J)-H(p)$ and the same difference one level lower. The remaining jump at the old threshold is reduced by that amount. No other block changes its jumps. More generally, perturbing all coordinates slightly in a fixed order, each prefix in decreasing price within a block has exactly these cumulative jumps. Sum over the prefix before the following prices enter. This argument holds simultaneously at all levels since the fractional gaps repeat.

#pagebreak()
#tag[THE GEOMETRIC CRITERION   /   174]
= Weighted flags and semistability
For a direction $u$, list its entries within a block in decreasing order $u_1>=dots>=u_m$ with prefixes $J_l$. Using page 173 and summation by parts, this block contributes to the right derivative of $M$ exactly
$ u_m R(B_g)+sum_(l<m)(u_l-u_(l+1)) R(J_l). $
Sum these contributions over the blocks. For a block of mean zero this expression is nonnegative for all such directions precisely when the inequalities of page 170 hold. Sufficiency follows by substituting the lower bounds on the prefixes. For necessity take $u=bold(1)_J-(abs(J) slash m)bold(1)_(B_g)$ supported on this block.

Every offset vector of page 170 is realized for its distinguished block. Set $w_g=0$ and choose $w_h$ in $(ell_h-1,ell_h)$ with distinct fractional parts for the other blocks. Thus the criterion is necessary and sufficient by page 172. This proves the comparison theorem on page 169. #h(1fr) □

== A classical interpretation
For a subspace $W_j$ use the convex hull $P_j$ of indicator vectors of bases of its coordinate matroid. Its support in direction $u$ is the formula above with $r_j$ in place of $R$. The upper bound on every prefix holds by dimension, and greedy selection of independent coordinate functionals attains all prefix bounds together. Hence the face of the permutation polytope of page 105 exposed by $z$ is the product over blocks of
$ q^C bold(1)_(B_g) + (1-q) sum_(j<C) q^j P_j. $
This follows by equality of support functions. The rank test says that this sum contains the constant vector with its prescribed total.

For rational $q$ over $CC$, clear the denominators of the positive weights. Use the corresponding tensor powers of the Plücker vectors of the spaces $W_j$, omitting the constant translation. The weights with nonzero coordinates sum by Minkowski addition. On the diagonal torus of determinant one in the block, a constant vector restricts to zero. The test is therefore precisely torus semistability of this weighted flag. Compare #link("https://arxiv.org/pdf/0810.3947#page=12")[Ardila, Benedetti and Doker, Theorem 5.1] for flag polytopes and #link("https://arxiv.org/pdf/1601.00340#page=8")[Bérczi, Doran, Hawes and Kirwan, Proposition 1.4(ii)] for the weight criterion. For real weights the convex formulation above suffices.

#pagebreak()
#tag[FROM A FAILURE TO A QUERY   /   175]
= An explicit separating experiment
Suppose a subset $J$ fails the rank test at block $g$, with offsets $ell$ and rational $0<q<1$. Use the midpoint. In the price notation of page 172 choose $z_g=1$, $z_h=q^(-ell_h) v_h$ for the remaining blocks, with distinct rational $q<v_h<1$. These realize the prescribed offsets. Let $A_h$ be the sum of the slopes in block $h$ of any active permutation at $z$. The jump formula with that block distinguished shows that this sum is independent of the active choice.

#band[Take counts $c_h=A_h z_h^2 slash m_h$ and clear denominators by a common multiplier. Then the action reading is strictly below the answer for block prices. All calculations giving a strict certificate can be made rational.]

Before clearing denominators $z$ minimizes the restricted objective by page 172. Now move in direction $m_g bold(1)_J-abs(J) bold(1)_(B_g)$. The derivative of the charge vanishes and the derivative of $M$ is strictly negative. Thus small enough rational steps lower the full objective. Halve the step until a positive competitor proves the strict inequality. Clearing denominators rescales both readings by the same square root. Before rescaling, both the restricted optimum and the upper bound for the action are rational. One can compute $M$ at both price vectors by the least minor order at each size. No numerical solution of the unrestricted optimization is needed.

== Exact calculations
The program #raw("block_actions.py") takes all $delta(S)$ as input. Use
$ H(p)=max_(S subset.eq E) (sum_(i in S)p_i-delta(S)), $
by the negative parts formula on page 173, minimizing shifted minors at every size. The least conductor exponent $C$ is the maximum of $delta(E)-delta(E without {i})$, by the supported coordinate kernels. Enumerate the finite offsets and subset inequalities. The program also constructs the strict certificate above.

The separate check #raw("check_block_actions.py") computes ranks from truncated polynomial rows over $QQ$. It verifies the simultaneous greedy equalities against all permutations in 90 instances with three to five sheets, including 48 strict certificates. The test is finite and exponential in general. The formula itself applies to arbitrary rank-$n$ lattices in $O^n$.

#pagebreak()
#tag[THREE SHEETS   /   176]
= What no common shift can see
Take $O=QQ[[t]]$, with blocks ${1,2}$ and ${3}$. Consider the rows
$ L_(+)=O bold(1)+O t(0,1,2)+t^2 O^3, quad
 L_(-)=O bold(1)+O t(0,1,0)+t^2 O^3. $
Both are local orders. Constants agree on all sheets, and products of positive-order terms lie in $t^2 O^3$. On any pair the colength is one except on ${1,3}$ for $L_(-)$, where it is two. Both full colengths are three.

#band[Every quota minimum $D$ agrees. Consequently *all* shifted block Smith lists agree. At $a=q=1 slash 2$ with counts $(1,4)$,
$ Z_(+)=2+sqrt(3 slash 2), quad Z_(-)=2+1 slash 2+1 slash sqrt(2). $
Thus one action reading separates these orders even with the strengthened matrix observations of page 169.]

== Where the difference occurs
On the first block impose one more order of vanishing on the third sheet. At level zero both leading spaces vanish. At level one the vectors on the first block are spanned by $(-2,-1)$ and $(0,1)$ respectively. Indeed subtract the third coordinate from the linear row. At level two both flags are full. For $J={1}$ the polynomial on page 170 for the second order is $-q$. The first order is symmetric in its minor data. It attains the common block bound at all counts.

== Verifying the two values
By page 105, with repetitions the maximum for these counts is $sqrt(x_1)+sqrt(x_2)+2 sqrt(x_3)$ on the convex hull of the vectors $q^(h^pi)$. This follows also by minimizing the linear supports in the formula on page 171 and using the gradient at a maximizing $x$ as on page 105.

For $L_(+)$ take $x=(3 slash 8,3 slash 8,1)$ by putting label three first and averaging the two remaining orders. For $L_(-)$ take $x=(1 slash 4,1 slash 2,1)$ with label three first. In each case the vector $(1 slash sqrt(x_1),1 slash sqrt(x_2),2 slash sqrt(x_3))$ supports the hull at that point, by substitution of the six permutations. Concavity proves the displayed optima.

#pagebreak()
#tag[THE CONVERSE QUESTION   /   177]
= Which way does information flow?
For a fixed $q$, let $P$ be the convex hull of the vectors $(q^(h_i^pi))_i$ as on page 105. All coordinates are in $[q^C,1]$. For every block price $z>0$ and placement $a$ form the normalized experiment
$ V_a (z)=Z(c), quad c_g=z_g^(1 slash (1-a)). $
Positive real counts mean continuous extension from normalized integer counts by page 171. The support calculation of page 105 gives
$ V_a (z)=max_(x in P) sum_g z_g sum_(i in B_g)x_i^a. $
In fact the gradient at the maximizing $x$ is a positive multiple of a minimizing price in the sense that one may take $y_i=z_g x_i^(a-1)$ in $F_c$. This price supports $P$ there and minimizes the cost with $M(y)$ replaced by the supporting linear form.

#band[*Endpoint.* Holding $q$ fixed,
$ M(z) <= V_a (z)<= q^(-C(1-a)) M(z). $
In particular the action readings over the interior placements determine every block value of $M$, without any symmetry assumption.]

This follows termwise from $q^C<=x_i<=1$. The counts change with $a$. Keeping the counts fixed as $a$ tends to one would give only $M(bold(1))$.

== Inverting the matrix sum
Choose $q=1 slash B$ with $B$ an integer greater than every block size. The function $M$ on block prices determines all the shifted Smith lists. At a regular price, meaning distinct fractional parts of the shifts across blocks, its gradient in block $g$ is
$ R(B_g)=sum_(j=0)^C q^j (r_j (B_g)-r_(j-1)(B_g)). $
Indeed page 173 gives this in a neighborhood with constant offsets. The base-$B$ digits give all these nonnegative multiplicities without carries. Each copy has order $j-w_g$, giving the entire list. Pass to ties by continuity.

Even one placement sufficiently close to one, chosen using a conductor bound, will suffice. A stronger inverse also gives a geometric meaning to the first term that can distinguish the two observations.

#pagebreak()
#tag[THE FIRST LOSS OF INFORMATION   /   178]
= The entropy of a conditional flag
At a regular block price $z$ write $P(z)$ for the exposed face of $P$. By page 174 it is a product of translated weighted sums of matroid base polytopes. In each factor take the unique point of minimum Euclidean norm, giving $x^*$ in $P(z)$. Write $d(z)$ for the smallest circular gap between the fractional parts of the distinct block shifts, or one for a single block.

#band[For $C(1-a)<d(z)$ the exact answer is
$ V_a (z)=sum_g z_g sum_(i in B_g) (x_i^*)^a. $
At a fixed discount the same vector works throughout this range.]

*Proof.* In a factor the minimum-norm vector minimizes the linear form with itself as coefficient vector, by first variation. Thus it maximizes the form with coefficients $-x_i^*$. The prefix formula of page 174 shows that the maximizing face depends only on the weak ordering of coefficients. In particular this point maximizes also with coefficients $(x_i^*)^(a-1)$. This is the minimum-norm property of the principal partition. Compare #link("https://www.kurims.kyoto-u.ac.jp/~fujishig/Preprint010208.pdf#page=16")[Fujishige, Theorems 18–19].

Now use prices $y_i=z_g (x_i^*)^(a-1)$. Each shift increases by a number in $[0,C(1-a)]$. No inequality between different fractional classes crosses an integer difference. Ties inside a block can only refine. Thus the maximizing face for $y$ is contained in $P(z)$. Indeed the only walls of $M$ are $y_i q^h=y_l q^k$ with integral $h,k$, by minimum-entry elimination as on page 128. Along the segment from $z$ to $y$ all such comparisons are fixed after departure, so an active form at $y$ stays active back to $z$. Hence $x^*$ supports $y$ also in the full polytope. The gradient test on page 177 proves the formula. #h(1fr) □

== The size of the discrepancy
For $mu=T x^*$ the block bound has the same formula with $mu$ throughout. Indeed $z_g mu_i^(a-1)$ remains on the same block chamber. Thus for these normalized counts
$ lim_(a arrow.r 1^-) frac(U(c)-Z(c),1-a)=sum_g z_g sum_(i in B_g) x_i^* log frac(x_i^*,mu_i). $
This weighted relative entropy vanishes exactly when every flag at these prices passes the test of page 170.

#pagebreak()
#tag[ONE FIXED PLACEMENT   /   179]
= Recovering the conditional distributions
Supply a bound $C$ as on page 170 and choose any integer $B>max_g m_g$, $B>=2$. For each distinguished block $g$ and offset tuple in the box on page 170 choose a rational regular price as on page 175. Also choose one nearby rational price varying only $z_g$ and leaving all offsets unchanged. Take $d>0$ to be the least circular gap for this finite list.

#band[*Fixed-placement inverse.* Put $m=max_g m_g$. Choose a prime $p$ with
$ p>C slash d, quad 2^p> m^2 B^C. $
At $a=1-1 slash p$ and $q=1 slash B$, a finite list of exact integer repetition readings recovers
+ the multiset of entries of the minimum-norm vector in every conditional flag factor on page 170,
+ every block-shifted Smith list, and
+ whether the rank criterion holds at this discount, for all placements.]

Use $c_h=z_h^p$ and clear denominators, undoing a known scaling in the answer. Subtract the two normalized readings at each pair of prices and divide by the change in $z_g$. Since the face has stayed fixed, page 178 gives exactly
$ sum_(i in B_g) (x_i^*)^(1-1 slash p). $
Every distinct entry $x_i^*$ is an average of at most $m$ powers $B^(-j)$ with $0<=j<=C$. Indeed the subsets where $x_i^*$ is below any strict gap between its levels are tight for $R$ by the greedy formula with coefficients $-x_i^*$. Subtract successive tight totals. On any greedy vertex of this factor the entries are individual powers, by page 173. The average on each level gives its common value.

== What is being recovered
The multiset determines its sum $R(B_g)$ and hence the digits on page 177. It tests equality by constancy, since a constant vector in a factor necessarily minimizes its Euclidean norm. Arbitrary offsets outside the box give the same flags as their clamped versions. No labels inside a block are recovered by this argument. The step separating the finitely many possible multisets is proved next. The measurement assertion concerns exact answers and allows large repetition counts.

#pagebreak()
#tag[SEPARATING THE AVERAGES   /   180]
= Why a single power sum suffices
Every possible distinct entry $u$ on page 179 is a positive rational of the form $A slash (r B^C)$ for $1<=r<=m$ and $1<=A<=r B^C$. For distinct entries $u,v$, both numerator and denominator of $u slash v$ in lowest terms are less than $2^p$. Consequently the ratio cannot be a rational $p$th power, since at least one of those two integers exceeds one.

#band[For the finite set of possible entries the numbers $u^(1-1 slash p)$ are linearly independent over $QQ$.]

*Proof.* Let $K=QQ(zeta_p)$ for a primitive $p$th root of unity. A rational ratio above cannot become a $p$th power in $K$. Otherwise taking the field norm would make its $(p-1)$st power a rational $p$th power. Coprimality gives a contradiction.

Adjoin to $K$ the positive $p$th roots of all the entries. This is a finite Galois extension since all roots of unity needed are present. Each $u^(1-1 slash p)$ spans a character line for the Galois group over $K$, the action multiplying it by a $p$th root of unity. Two characters cannot agree, for then the quotient of the two roots would be fixed and their ratio would be a $p$th power in $K$. Distinct characters give independent eigenvectors. Indeed from a shortest relation apply a group element distinguishing two terms, then subtract a multiple of the relation to cancel just one of those two. This proves the assertion. #h(1fr) □

Now equality of the observed power sums forces equality of the multiplicities by linear independence. One possible decoder enumerates the finite candidate multisets, evaluating the sums in real algebraic arithmetic. This completes the proof on page 179. The finite list can use $2 r(2C+1)^(r-1)$ readings for $r$ blocks. It is selected before the answers.

== Scope
For a class of lattices satisfying the criterion at this discount, the action data at the chosen placement and the shifted Smith lists are equivalent. For general lattices the same observations recover at least those lists and detect every failure of the criterion. This proves a direction of recovery in addition to the upper bound of page 169. The finite-precision bounds on page 125 apply to a more structured class. No comparable precision or efficiency is assumed in this argument.

#pagebreak()
#tag[UNIVERSAL SUFFICIENCY   /   181]
= Exactly which partitions can lose data?
Fix $a,q$ as on page 169 and orders in $O^E$, with $O=CC[[t]]$. Call a partition sufficient for a class of orders if any two in the class with equal block-shifted Smith lists give identical readings at all positive integer block counts. This asks for determination within the class. The equality $Z=U$ on each member is sufficient but can be stronger. Call an order local if the residues of all its sheets agree for every function in it.

#band[*Classification.* For the class of all orders, the sufficient partitions are
+ all singleton blocks, and
+ a single block with $n=abs(E)<=3$.

For local orders there is just one additional case. A single block with $n>=4$ is sufficient exactly at discounts $q<=1 slash (n-1)$. Every other partition admits a strict separation already among local orders. The answer holds for every interior placement.]

Singleton blocks are immediate. Suppose a block $G$ contains at least two labels and has nonempty complement $H$. Fix $o in H$. On $G$ select either one label or two, denoting the selected set by $J$. Put $F=J union {o}$. Take a row space $W$ over $CC$ defined by one linear equation with support exactly $F$, the coefficients summing to zero. Use coefficients $(1,-1)$ or $(1,1,-2)$. Set
$ A_F=O bold(1)+t W+t^2 O^E. $
This is a local order because $bold(1) in W$ and products of rows of positive order lie in $t^2 O^E$. For nonempty $S$ we have
$ delta(S)=abs(S)-1+bold(1)_(F subset.eq S). $
Indeed the constant term has dimension one, and the image of $W$ loses one dimension only when all of $F$ is retained. Hence the quota minimum pays the extra one exactly when both blocks meeting $F$ are full. The two choices have identical quota minima and thus identical shifted Smith lists.

The next page separates them at the *same counts* for every placement at the prescribed discount. In particular the least size allowing any strict separation of orders under block shifts is three.

#pagebreak()
#tag[ASYMMETRY INSIDE A BLOCK   /   182]
= An experiment independent of the placement
For $A_F$ on page 181 every permutation vector is $q$ on all labels except for one entry $1$ at the first label and one entry $q^2$ at the last member of $F$. The exceptional entries must be distinct. Every such assignment is attainable.

Give each sheet in $G$ one copy and every sheet of $H$ the same integer number $N>=q^(-2)$ of copies. Write $m=abs(G)$, $h=abs(H)$ and $l=abs(J)$. In the convex hull on page 177 consider
$ x_i=cases(
 q+(1-q) slash h & "on " H,
 q-q(1-q) slash l & "on " J,
 q & "elsewhere".) $
To realize it choose the first label uniformly on $H$ and the last member of $F$ uniformly on $J$.

#band[The action value is exactly
$ N^(1-a) h (q+(1-q) slash h)^a+(m-l) q^a + l (q-q(1-q) slash l)^a. $
It is strictly larger at $l=2$ than at $l=1$.]

Indeed the gradient divided by $a$ on $H$ is at least $N^(1-a)$, and the entries on $G$ are at most $q^(-2(1-a))$. Thus the largest gradient occurs on $H$. Among the members of $F$ the smallest occurs on $J$. The two choices can be made together. This supports the proposed vector, proving optimality by concavity. For the inequality, changing $l=1$ to $l=2$ replaces $q,q^2$ by two copies of their mean. Strict concavity proves the claim. The experiment of page 176 is the smallest instance.

== Why shifts cannot simulate this observation
With a common price on $G$ a matrix can only minimize over which sheets in this block are used. At any nonfull quota the unique relation may be avoided, so these minima lose the size of its support in $G$. The action records a strict concavity difference between concentrating the loss on a single sheet and sharing it between two. This persists even if arbitrarily large shifts are allowed. No individual sheet is named by the experiment.

#pagebreak()
#tag[ONE BLOCK   /   183]
= A sharp discount threshold
With only one block all counts amount to an overall factor. For one or two sheets the unshifted Smith list determines all subset colengths of an order. Page 184 treats three. Assume here $n>=4$.

For a local order, the flag on page 170 begins with the constants. For every nonempty proper $J$ of size $l$,
$ n r_0 (J)-l r_0 (E)=n-l. $
At every later level $r_j (J)>=1$ and $r_j (E)<=r_j (J)+n-l$, so the difference is at least $(n-l)(1-l)$. After weighting by $(1-q)q^j$, the total is at least $(n-l)(1-l q)$. Thus the rank inequalities hold when $q<=1 slash (n-1)$. The common block bound is then the answer for all local orders.

== Two clusters
Take $b=1$ for local orders and $b=0$ when locality is not required. Choose an integer $d>b$. Partition the sheets into clusters of sizes $l$ and $n-l$, where $l=1,2$. With $J$ the smaller cluster, take
$ A_l=O bold(1)+O t^b bold(1)_J +t^d O^E. $
Since the indicator is idempotent this is an order. In any permutation the first sheet has increment zero, the first of the other cluster has increment $b$, and all remaining sheets have increment $d$. The Smith list is that same multiset for both orders.

Put $u=q^d$, $v=q^b-u$ and $w=1-u$. A maximizing vector is constant on each cluster by symmetry. It starts at $u$ everywhere. The total excess of the smaller cluster can be any number in $[v,w]$, with the rest of $v+w$ going to the other. Thus if $l(v+w) slash n>=v$ the uniform vector is feasible and optimal. Otherwise the two entries, with multiplicities $l,n-l$, are
$ u+v slash l, quad u+w slash (n-l). $

#band[If $(n-1)v>w$, changing $l=1$ to $l=2$ gives a strict gain. The first vector is nonuniform. The second is uniform or has both entries strictly between the former extremes. Strict concavity gives the gain by comparison with the chord between the extremes.]

For $b=0$ the inequality always holds. For $b=1$ and $q>1 slash (n-1)$ take $d$ large. This proves both claims at $n>=4$.

#pagebreak()
#tag[THREE SHEETS TOGETHER   /   184]
= A consequence of multiplication
Let the three pair colengths be $c>=b=b$, relabelling the sheets so that $c$ occurs on $1,2$. Indeed the colength of a pair is the minimum order of its difference, by subtracting constants. The two smaller orders agree by the valuation inequality. The Smith list is $0,b,d$, where $b+d$ is the full colength.

#band[Multiplication in the order gives
$ c<=d<=b+c. $
The one-block answer depends only on $b,d$, even when the rank criterion on page 170 fails.]

The supported kernel on the third sheet has order $b+d-c>=b$, giving the first inequality. Take a general integral function $f$ attaining all three difference orders. This requires avoiding finitely many proper linear subspaces over the infinite residue field. The rows $1,f,f^2$ then have determinant of order $2b+c$ by Vandermonde, proving the other inequality.

== The optimizing vector
Put $u=q^b$ and $v=(1+q^d) slash 2$. A permutation using a pair of order $b$ across the split first gives increments $0,b,d$. Taking the two labels of that pair in either order and using the symmetry between labels one and two, we can attain a vector constant on those two labels with third entry anywhere from $u$ to one.

If $v>=u$ this includes the constant vector with entry $(2v+u) slash 3$. All permutation vectors have the same sum or a smaller one by the Smith bound on page 105. Hence the constant vector maximizes the sum of the $a$th powers.

If $v<u$, take $x=(v,v,u)$. Write $Y=v^(a-1)$ and $T=u^(a-1)$. The linear coefficient vector $(Y,Y,T)$ supports $x$ against the permutations using a cross pair first. Against either remaining permutation its advantage is
$ (1-q^(d-c))(T q^b-Y q^c). $
This too is nonnegative. Indeed $v>=q^(d slash 2)$, so $v<u$ implies $d>2b$. Thus
$ Y slash T=(u slash v)^(1-a)<= q^(-(d slash 2-b)(1-a))<= q^(-(c-b)) $
by $d<=b+c$. This proves optimality. In both cases the formula depends only on the Smith list, completing page 181. For $b=0<d$ we have $c=d$, $v<u$ and a strict loss from the constant-vector bound. This illustrates the distinction between the two sufficiency statements.

#pagebreak()
#tag[THE INVERSE IN FINITE ARITHMETIC   /   185]
= From the scalar back to the minors
The inverse on page 179 recovers all the ranks $r_j (B_g)$ by digits. Hence it recovers $H$ on block-constant precision vectors in the integer cube $[0,C]^r$, by unit steps using page 170. For a step in coordinate $g$ starting at $v$, take $j=v_g$ and $ell_h=v_h-v_g$. Write $H_B (v)$ for this block restriction.

#band[For each admissible quota $d$ on page 171,
$ D(d)=max_(v in {0,dots,C}^r)(d dot v-H_B (v)). $]

Here are details of the finite range. For real $v$ extend $H_B$ by taking the maximum of $e dot v-D(e)$ over all quotas $e$. This is the sum of negative parts of shifted orders by page 175. Clamp prices to the cube when maximizing $d dot v-H_B (v)$. Negative coordinates have zero maximizing count and above $C$ each count is full, by the bounds on permutation increments. Within the cube the function is affine on each simplex fixing integer parts and the weak order of fractional parts. Indeed elimination compares shifted integral orders and then compares each pivot with zero. These simplices have integer vertices.

At an optimizing integer $v$ the quota $d$ lies in the convex hull of active quotas by convexity. Adjoin the identity to a shifted generating matrix in row basis. The least maximal minors correspond to those active choices, completing each minor by identity columns. Normalize on one least basis and reduce. Cramer’s rule makes the entries integral and the residue bases are exactly the least bases. Add the identity group with requested count $n-sum_g d_g$. Every group union has enough rank by the convex combination. #link("https://doi.org/10.1093/qmath/os-13.1.83")[Rado’s independent transversal theorem] applied to one slot per requested column supplies a basis with the exact counts. This proves the formula. Compare #link("../invariants/branch-filtrations.pdf")[Branch filtrations, pp. 5–6] for the selection argument.

== An independent verification
The decoder #raw("block_inverse.py") receives only scalar intervals and the design parameters. It rejects ambiguity. The check #raw("check_block_inverse.py") generates 290 outward-rounded intervals using the earlier #link("../invariants/central-level.pdf")[principal partition algorithm], then recovers 145 conditional distributions and all quota minima in eight examples. Its 44 fractional bits concern these examples alone.

#pagebreak()
#part[XI   /   Why degree three matters][FROM THE HERMITE FORM TO MULTIPLICATION   /   186]
= Can quadratic data replace the third leg? <trace-degree>
Take $O=RR[[t]]$ or $CC[[t]]$ and a split order $A subset.eq B=O^E$ with labelled blocks $B_g$. We ask what survives even if the matrix observer keeps the *whole inclusion of modules*. Allow a simultaneous integral change of basis on the rows and one in each target block fixing its constant vector. The observer knows the block decomposition, but has no distinguished basis within a block. In particular every shifted Smith list is available.

At degree $d$ retain in addition all scalar polynomial probes of total degree at most $d$ in arbitrarily many input functions, invariant under permutations within the blocks. Compare all probes under the same changes of basis. The first three basic probes on a block are
$ p_(g,j)(f)=sum_(i in B_g) f_i^j, quad j=1,2,3. $
These are block traces. Their sum in degree two polarizes to the Hermite trace form. At degree zero only the inclusion with its unit is given.

#band[*Trace degree theorem.* Fix any interior placement and discount. The least degree determining every repeated action reading on all split orders is as follows.
#table(columns:(75%,25%),stroke:none,inset:4pt,
 [*Partition*],[*Degree*],
 [All singleton blocks],[0],
 [At least two blocks, maximum size two],[2],
 [At least two blocks, maximum size at least three],[3],
 [One block, at most three sheets],[0],
 [One block, at least four sheets],[3])
For local orders change just the last entry to zero when $q<=1 slash (n-1)$.]

At every positive entry of the table this degree even determines the order up to permutations within blocks. At degree zero the statement concerns the scalar observations. The one-block three-sheet example on page 104 illustrates the distinction between the order and those readings.

The same minimum degrees hold for an observer given all the shifted Smith lists, the abstract unital module of functions and the polynomial probes on that module, without a specified inclusion up to block basis change. The bounds below use this weaker input for recovery and give identical data even for the stronger input in the counterexamples.

#pagebreak()
#tag[THE UPPER BOUNDS   /   187]
= What the first three traces determine
At degree one, invariance forces equal coefficients within each block on each input. At degree two a cross-block monomial sums over its orbit to a product of linear traces. Within a block the two possibilities are a product on one coordinate or on two distinct coordinates. Their sums are a polarized quadratic trace and its difference from the product of linear traces, up to scalar factors. Thus the first two traces on each block account for *all* the permitted probes through degree two.

== Why pairs are special
On a block consisting of two sheets the unordered coordinate functionals are determined by their sum and sum of squares. Indeed their product is $(p_1^2-p_2) slash 2$, so they are the linear factors in the identity
$ T^2-p_1 (f) T+(p_1 (f)^2-p_2 (f)) slash 2
  =(T-f_i)(T-f_j). $
Perform the factorization in the polynomial ring on a basis of input functions over the fraction field. Uniqueness matches the whole functionals up to one swap. Thus the labels can be matched simultaneously for all inputs. Singletons are even simpler.

== Why cubes always suffice
Let $Q$ and $P$ be the polarizations of the sums over all blocks of the second and third traces, normalized to coincide with the polynomials on the diagonal. Then
$ Q(f,h)=sum_i f_i h_i, quad P(f,g,h)=sum_i f_i g_i h_i. $
Although the determinant of $Q$ on the order can have high valuation, $Q$ is nondegenerate over the fraction field.

#band[Multiplication is the unique solution of
$ Q(f g,h)=P(f,g,h) quad "for every " h. $
It exists integrally since the data come from an order.]

Thus any common integral identification of the probes is an algebra isomorphism. The primitive factors over the fraction field give the individual labels. The linear block traces identify their blocks, by evaluating on the primitive idempotents. Page 98 gives the corresponding action equivalence. This is the classical trace argument. It needs no tensor functional. The degree zero upper bounds follow from pages 181–184, since both observation conventions include the shifted lists.

#pagebreak()
#tag[THE LOWER BOUNDS   /   188]
= A separation even under isometries
Suppose there are at least two blocks. On a block $G$ choose a vector $u$ with coordinate sum one and take a label $o$ outside. In the construction on page 181 use the equation
$ u dot x_G = x_o. $
The initial choice $u=e_1$ gives one supported coordinate inside $G$. The action experiment on page 182 distinguishes this from any choice with support of size $l>1$. Indeed the value there has a contribution of $l$ copies of the average of $q^2$ and $l-1$ copies of $q$, each raised to the power $a$.

If $G$ has size two take $v=(2,-1)$. The linear map on $G$ fixing the constant vector and multiplying the zero-sum line by $1 slash 3$ sends $v$ to $u$. It is symmetric, preserves the trace and fixes the unit. Applying it to functions sends the first equation to the one with $v$ in place of $u$. This proves failure at degree one.

#band[If $G$ has at least three sheets take
$ v=(2 slash 3,2 slash 3,-1 slash 3,0,dots,0). $
It has sum and squared norm one. Reflection with normal $u-v$ fixes the unit and exchanges $u$ and $v$. Extend it by the identity on all other blocks. This is an integral isometry of the normalizations carrying one order to the other as a module. Every invariant probe of degree at most two agrees, while the action readings differ.]

In particular even preserving all block Hermite forms in a simultaneous integral basis does not remove the obstruction. All these constructions work over the reals, including the reflection with rational coefficients. In the smallest quadratic example $G$ has size three and the other block has size one.

== One block
Use the two clusters of page 183 with sizes $1,n-1$ and $2,n-2$. Project the two indicator vectors off the constants. Their squared norms are the positive units $l(n-l) slash n$, $l=1,2$. A real constant orthogonal map fixing the constants takes one normalized projection to the other. It therefore takes the two displayed lattices into each other, preserving every quadratic probe. The same map works over the complex numbers. Page 183 gives strict separation in precisely the ranges needed. This proves page 186. #h(1fr) □

#pagebreak()
#tag[THE ROLE OF THE NORMALIZATION   /   189]
= A choice of coordinate lines
For one block over $RR[[t]]$, remembering the entire quadratic form together with the inclusion and its unit adds no information to the Smith list. Here is the direct integral explanation.

#band[Two full unital row lattices in $O^n$ with the same Smith list are carried one to the other by an integral orthogonal transformation fixing $bold(1)$, over $O=RR[[t]]$.]

First project off $bold(1)$ by subtracting the mean. This splits off a unit line in the lattice, so the remaining Smith list drops one zero. In the orthogonal complement choose an element of the residual lattice with minimum coordinate valuation $h$. Dividing by $t^h$ gives a primitive vector of unit norm squared, by positivity in the residue field. Normalize it to a unit vector by taking the square root with positive constant coefficient. The residual lattice contains $t^h$ times this vector and is contained in $t^h$ times the ambient complement. Orthogonal projection onto the new line thus preserves the residual lattice. Iterate. Matching these two orthonormal bases in Smith order proves the assertion.

The argument uses positivity. Over $CC[[t]]$ primitive vectors may be isotropic. The isometries on page 188 are real and already suffice for the lower bounds over both fields.

== What the tensor contributes
The trace pairing identifies the normalization with its dual. Multiplication by a function gives a symmetric bilinear form on this module. For the true split algebra these bilinear forms are simultaneously diagonal on the primitive lines. Forgetting the multiplication allows orthogonal changes which may move those lines. Preserving the multiplication allows just permutations. The repeated action can distinguish some of these choices even when the names of the individual lines are hidden.

The separation is an assertion about the information given to an observer. With the multiplication table in hand one can recover every order and compute all the numerical formulas by classical methods. The cubic trace, for example, provides exactly such a method. Degree three is forced in the observation problem on page 186 even though a single action reading may detect the particular difference.

== A geometric restriction
The examples above use arbitrary orders. On the much smaller class generated by one function, every subset colength is a sum of pair contacts. The next question is whether this constraint makes the shifts alone sufficient. The answer will depend on the block sizes.

#pagebreak()
#tag[ONE GENERATOR   /   190]
= When the sheets are roots of one polynomial <pairs-test>
Suppose $A=O[x] subset.eq O^E$, with $x=(x_i)_i$ pairwise distinct over the fraction field. The elements $1,x,dots,x^(n-1)$ form a basis by the monic root polynomial. Let $d_(i j)=v(x_i-x_j)$ for distinct indices. Then
$ delta(S)=sum_({i,j} subset.eq S) d_(i j). $
Indeed the lowest powers through degree $abs(S)-1$ give the Vandermonde determinant, and any alternating polynomial in those variables is divisible by it. The contact matrix is intrinsic to the order since its entries are the pair colengths. The valuation inequality makes $d_(i j)>b$ an equivalence relation at each level, with the diagonal included.

#band[*Classification for monogenic orders.* Keep the field and observation conventions of pages 181 and 186. For at least two blocks the following are equivalent at every fixed $a,q$.
+ Every block has at most two sheets.
+ All shifted block Smith lists determine the entire contact matrix up to permutations within blocks.
+ All shifted block Smith lists determine the repeated action readings.

This holds for both local orders and unrestricted orders. With a single block the sufficiency threshold for the readings is exactly the one on page 181, including the discount dependence for local orders.]

For at least two blocks, sizes one and two even allow a reconstruction using only quota minima on at most *four blocks at a time*. Four is sharp. For a supplied partition into $r$ blocks the procedure asks only $O(r^2)$ quota questions. Page 185 converts shifted lists into quota minima. This count concerns the minima themselves.

The blocks here can be any prescribed grouping of roots. If the original problem specifies that each block is a full orbit under a group preserving the contacts, the symmetry argument of page 172 applies for any block size. In particular assigning a separate block to each branch of a reduced plane curve gives more structure than is assumed here.

== Why the difference from general orders?
The triangle on page 176 already separates general orders for blocks of sizes two and one. Its second order has full colength three but sum of pair orders four. It cannot be generated by one function. In this sense the contact formula imposes a genuine extra restriction on the comparison.

#pagebreak()
#tag[THE TWO ENDPOINTS OF A PAIR   /   191]
= Orienting the contacts
Assume all blocks are singletons or pairs. Call the two endpoints of a pair $G$ temporarily 0 and 1. For each other block $H$ write
$ s_i (G,H)=sum_(j in H)d_(i j) quad (i in G). $
Quotas on two blocks give the sum of these numbers by using both blocks in full and subtracting their internal colengths. They give the smaller number by taking one from $G$ and all of $H$, then subtracting the internal colength of $H$. For a singleton $G$ the sole number is already known.

== Consistent choices of the two names
Call a pair oriented if some $H$ distinguishes its endpoints by the two sums. Choose one such block as reference and label the endpoint with smaller sum zero. For any other distinguishing block $K$, using one from $G$ and all of $H,K$ gives, after removing their joint colength,
$ min_(i in G) (s_i (G,H)+s_i (G,K)). $
This equals the sum of the two separate minima precisely when the smaller endpoint is the same for both. Thus every row of sums has been oriented consistently, with one extra quota per comparison and the joint colength already known.

== Reconstruct each two by two matrix
The only remaining contacts are between two pairs. Subtract the minimum $b$ of the four contacts, known by quota $(1,1)$. Row and column sums of the remaining nonnegative matrix are now known. A zero row or column determines the matrix from its sums. Otherwise the positive entries form a perfect matching. Indeed three positives force the fourth by transitivity of contact greater than $b$, whereas at least one entry is zero.

#band[For such a matching the internal contact in each pair is exactly $b$. Both pairs meet the same two classes of contact greater than $b$, once each. If the two positive entries are unequal, matching equal row and column sums determines the entries.]

It remains to determine a perfect matching with two equal positive entries $h$. The two possible matrices differ by exchanging the two classes. A block with no orientation can still be labelled either way. The next page shows that this freedom accounts for all the remaining ambiguity.

#pagebreak()
#tag[CONSISTENCY OF THE MATCHINGS   /   192]
= Why four blocks suffice
Take two oriented pairs $G,H$ with the undetermined matching on page 191. They cannot be each other’s distinguishing block, since both their sums agree. Select their two references, keeping just one if it distinguishes both pairs. This gives a union $T$ of at most two whole external blocks such that on each of $G,H$ the sums of contacts with $T$ have a strict minimum. Indeed if neither reference works by itself, each has equal sums on the other pair.

Take the quota of one from $G$, one from $H$, and all of $T$. From its minimum subtract $delta(T)$, the two separate minimum sums with $T$ and the common contact $b$.

#band[The result is positive precisely if the two minimizing endpoints are matched. In that case it is the minimum of $h$ and the two strict gaps. Otherwise it is zero.]

The assertion follows by minimizing over the four endpoint choices. Thus all matchings between oriented pairs are known.

== Unoriented pairs cause no further ambiguity
The relation of having a perfect matching is an equivalence relation on pairs after adjoining the diagonal. Indeed two pairs match exactly when they have the same internal contact $b$ and meet the same two classes at the strict threshold $b$. Matching identifies endpoints in the same class and is automatically consistent along every path. Within each group choose an oriented reference pair if available. Label each unoriented pair to agree with the reference. Outside its matching group an unoriented pair has identical rows in every contact matrix. This follows from the zero-row or zero-column case on page 191 and equality of the row sums. Thus the labels can be chosen independently across groups. This proves the recovery on page 190.

== Four really are needed
Use four pairs $A,B,C,D$. Each pair has one leaf in each of two children. Cross-child contacts are one and contacts within each child are two, except for the following two increases. Increase $A C$ in child zero to three and $B D$ in one child to three. Compare putting the two increases in the same child and in different children. These are contact trees, realized by assigning distinct coefficients at each split. Deleting any pair leaves the same tree up to exchanges of the children. But the quota $(1,1,2,2)$ costs 22 and 21 respectively by the comparison above. Thus even all three-block tables can fail. The orientation procedure uses a bounded number of queries per ordered pair of blocks.

#pagebreak()
#tag[THE SMALLEST MONOGENIC OBSTRUCTION   /   193]
= A block of three and an outside root
Take three roots in one block and put a fourth outside it. Use the following two contact trees. The common depth is $b>=1$, and $h>=1$.
#table(columns:(25%,42%,33%),stroke:none,inset:5pt,fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Tree],[Contacts above $b$],[Their values],
 [$A$],[12, 34],[$b+h,b+2h$],
 [$B$],[12, 14, 24],[$b+h$ on all three])
The quota minima coincide. Subtracting $b$ per pair and dividing by $h$, the costs of choosing zero, one, two or three of the first roots are $0,0,0,1$ without the fourth and $0,0,1,3$ with it.

#band[At $b=h=1$ take $q=1 slash 2$. Even one copy per sheet separates the actions for *every* interior placement. Both Smith lists are $0,1,3,5$.]

Indeed at price one the exposed face in tree $A$ includes the uniform vector of mean $53 slash 128$. First take one root from each of 12 and 34, then the remaining members of 12 and 34 in that order. Average within pairs. Reversing which pair starts lets the total on 12 vary from $1 slash 2+1 slash 8$ to $1+1 slash 8$, bracketing the required $53 slash 64$. Thus strict concavity gives the constant-vector upper bound. In tree $B$ any maximizing permutation for the sum must have label 3 first or second. Indeed the increment multiset must agree with the Smith list by strict convexity in the majorization argument on page 105. To have the second increment one requires a cross pair. Hence the coordinate on 3 is at least $1 slash 2$ throughout this face and the constant vector is excluded.

== Embedding in a larger partition
Keep labels 1, 2, 3 in a block $G$ and label 4 outside. Give every additional pair involving a new root contact one, with $b>1$. These are again contact trees. Given any quotas, fix the selection of the new labels and whether label 4 is taken. All their interactions with the three distinguished roots except those of label 4 depend only on counts. Minimize first on the three roots. Thus all quota minima agree even after adding the extra roots.

#pagebreak()
#tag[AN ARBITRARY DISCOUNT   /   194]
= Forcing the outside roots to enter first
Fix $0<a,q<1$. Use the padded examples on page 193 with $b=h$ tending to infinity. Put $H=E without G$, $m=abs(H)$, and let $l=abs(G)-3$ count the additional roots in $G$. Give each sheet in $H$ a common count $N$ and each sheet in $G$ count one.

Use probability laws on permutations as on page 105. Write $x_i$ for the average $q$ to the power of the increment at $i$. In a monogenic order that increment is the sum of contacts with the preceding labels. We use twice the elementary compactness rule
$ max (T f+g_T)-T max f arrow.r max_("argmax " f) g $
for continuous functions on a fixed compact set, $T arrow.r infinity$, $g_T arrow.r g$ uniformly. Evaluate at a maximizing point on the right for the lower bound. For the upper bound any limit point of optimizers must maximize $f$, and dropping the nonpositive term $T(f-max f)$ suffices.

== First the outside block union
For fixed $b$ send $T=N^(1-a)$ to infinity, with $f=sum_(i in H)x_i^a$. Any law maximizing $f$ puts all of $H$ first in every permutation of positive mass. Moving them stably to the front increases at least one term if this fails, since all contacts are positive. Their mutual contacts are identical in both trees. The residual maximum is over arbitrary orders of $G$ after that prefix. Every such law can be combined independently with a maximizing law on $H$.

== Then the extra members of the chosen block
The contributions of the $l$ new roots within $G$ are independent of $b$. Their sum is maximized only by putting them before the three distinguished roots, by the same argument. Each of the three remaining increments is at least $m-1+b$. Divide their total contribution by $q^(a(m-1+b+l))$. As $b$ tends to infinity this normalized continuous function has a uniform limit on laws, since each of the finitely many scaled pivot entries has a finite limit.

#band[On the maximizing laws for the extra roots, just the first of the three roots can contribute in the limit. In tree $A$ either 1 or 2 contributes one before averaging. In tree $B$ only 3 can do so. The maxima after averaging and taking powers are $2^(1-a)$ and one.]

Apply the compactness rule with $T=q^(-a(m-1+b+l))$. Thus first choose $b$ sufficiently large, then an integer $N$ sufficiently large. This gives strict separation at the prescribed parameters, including when $l=0$.

#pagebreak()
#tag[THE INCLUSION WITH TRACE   /   195]
= A simultaneous integral equivalence
Even the whole inclusion with its unit and linear block traces fails on pages 193–194. Write $e=t^h$, $s=t^b$ and place root 4 at zero. Take $l$ further roots at distinct nonzero constant multiples of $t$, with $b>l$ and $h>=l$. For the chosen triples use
$ X=s (1,1+e,e^2), quad Y=s (e,e slash 2,2-e slash 2+e^2). $
They have equal sums and give trees $A,B$. Write $P_X,P_Y$ for the monic cubics and $P_0$ for the monic polynomial on the remaining nodes including zero. For a vector $v$ denote its coordinate sum by $S(v)$ and take powers componentwise.

#band[Fix every outside coordinate. Inside the triple send
$ bold(1) mapsto bold(1), quad X mapsto Y, quad X^2 mapsto Y^2+lambda P_0 (Y), quad
lambda=frac(S(X^2)-S(Y^2),S(P_0 (Y))). $
This preserves the linear trace on every input.]

The denominator has order $b+l$ since $Y_3$ has order $b$ and the others have higher order. Thus $v(lambda)>=b-l>0$. The rows $bold(1),X slash s,(X-X_1)(X-X_3) slash (s^2 e)$ form an integral basis of the whole three-coordinate space. Their images are integral. For the third row, the first two numerator entries have order at least $2b+h$ because $Y_1,Y_2$ have order $b+h$. The third then has that order or higher by trace preservation. The determinant is a unit by equality of Vandermonde orders. Indeed reducing $P_0$ modulo $P_Y$ changes the leading coefficient of the corrected quadratic from one by a multiple of $lambda$.

== The remaining evaluations
At zero $P_X slash P_Y=1+O(t^h)$. At the $l$ other outside nodes the ratio is $1+O(t^(b-1))$. Interpolate it by an integral polynomial $U$ there and at zero. This is possible since the Lagrange denominators have order $l$ and we interpolate the differences from one.

For an integral polynomial $f=R+P_X Q$ with $deg R<=2$, the mapped row on the new configuration is the evaluation of
$ R+U P_Y Q+([X^2]R) lambda P_0. $
This proves inclusion. The unit determinant and equal full colengths give equality. Padding on page 194 permits the imposed bounds on $b,h$, since these can be arbitrarily large.

#pagebreak()
#tag[ONE POLYNOMIAL AND ONE BLOCK   /   196]
= The threshold persists for roots
Consider one block of $n>=4$ roots. The upper bounds on pages 183–184 already apply. To prove the matching lower bounds within monogenic orders, use contact $b=1$ between two clusters in the local case and $b=0$ without the locality restriction. For an integer $K>=1$ take the following trees.
+ One singleton and $n-1$ roots with common internal contact $b+K$.
+ Two roots at contact $b+(n-2)K$ and $n-2$ roots at common contact $b+K$.

#band[The two ordinary Smith lists agree for every $K$. Their action readings are different for all sufficiently large $K$ if $(n-1)q^b>1$.]

Subtract $b$ per pair from the subset colength. In a cluster of size $m$ with extra contact $h$, taking its first through last members costs in succession $0,h,dots,(m-1)h$. For a prescribed total size select the smallest increments across the two lists, since this can be done by prefixes. The combined multiset in both trees is
$ 0,0,K,2K,dots,(n-2)K. $
Restoring $b$ per pair proves the Smith assertion.

For each permutation only the first root of each cluster contributes a nonvanishing pivot power in the limit $K arrow.r infinity$. The first contribution is one and the other is at most $q^b$. Choosing the two prescribed roots first attains both bounds. Thus the limiting maximum on laws is exactly the two-cluster calculation of page 183 at $u=0$. The finite list gives uniform convergence of the objective. Since $(n-1)q^b>1$, the chord argument there gives a strict difference. This completes page 190. #h(1fr) □

== Computational checks
The algorithm #raw("block_contacts.py") uses only quota minima. The program #raw("check_block_contacts.py") tests all contact trees with levels in $1,2,3$ through six roots, using each possible number of pairs in a fixed partition. Permuting the input labels covers other partitions of the same sizes. It checks 11,169 instances against the full contact matrices up to swaps. It also checks the four-block obstruction and a further hundred trees through ten roots. These are checks of the finite reconstruction, separate from the limiting proofs.

For one block the real isometry of page 189 applies to the two trees just constructed. Thus even quadratic trace data can fail on the monogenic class.

#pagebreak()
#part[XII   /   A single flag of a polynomial order][HIDDEN TRIPLES   /   197]
= How much of the Hermite form survives? <flag-tree>
For a monogenic order $A$ as on page 190 consider just the increasing sequence of subspaces over the residue field
$ F_j (A)= t^(-j)(A ∩ t^j O^E) " mod " t, quad j>=0. $
Give the levels and subspaces, the constant vector, the decomposition into labelled blocks and the ordinary dot product on each block. Inside each block allow a common unknown orthogonal change of basis fixing the constant vector. In the complex case use the bilinear form. No multiplication table or generator is given.

#band[*Reconstruction from one flag.* If every block has at most three roots, these data determine the entire contact tree up to permutations within blocks. In particular they determine all the repeated action readings at all placements and discounts.]

Recall that an integral orthogonal change on the normalization reduces to one such transformation on the flag. Thus for at least two blocks with maximum size three, the least trace degree of page 186 for *monogenic* orders with the inclusion supplied is two. This is sharp even locally by page 195. Up through pairs the answer was already zero by page 190.

Over $RR[[t]]$ the abstract integral module with unit and the block quadratic traces gives the same upper bound without the inclusion. Indeed an isometry extends over the fraction field. The radicals of the individual block forms identify their complementary blocks, so the extension is block orthogonal. Every column of a real orthogonal matrix over $RR((t))$ is integral by the sum of squares. This last argument is specific to the real field.

== What the proof has to distinguish
For known labels the flag at one price will suffice by the splitting formula on page 198. With hidden labels, simultaneous eigenspaces identify sets of children with equal proportions of the blocks. The issue is that the corresponding subspaces can be rotated into one another. With at most three occurrences of each block there are only two possibilities for a repeated proportion. Both can be resolved without choosing the individual sheets.

The method recovers contacts. It need not recover the order itself. Even the one-block example on page 104 has the same Smith list and hence an isometry by page 189, over the real disk. Its two orders differ.

#pagebreak()
#tag[THE SPLITTING FORMULA   /   198]
= How to read a contact tree from one flag
Let $alpha_1<=dots<=alpha_n$ be the Smith orders. The dimension of $F_j$ counts them through $j$. Assume $n>=2$. Put $b=alpha_2$, the smallest pair contact, and take the children $C$ to be the classes of contact strictly above $b$, including singletons. Subtract one common root and divide the roots by $t^b$. On each child let $A_C$ be the monogenic evaluation order of these new roots.

#band[The numbers $rho_i=alpha_i-(i-1)b$ form the sorted union of the Smith lists of the $A_C$. For $u>=0$ set $s(u)=#text[cardinality of ]{i:rho_i<=u}$. Then
$ F_(alpha_(s(u)))(A)= limits(⊕)_C F_u (A_C). $
In particular at $u=0$ the space is exactly the span of the child indicators. With named sheets this determines all children. Project the other displayed spaces to each child and recurse, adding $b$ back to contacts there.]

*Proof.* Order the roots successively, at each step minimizing the sum of contacts with the preceding ones. If $i$ is the step number and $h_i$ the cost, take the polynomial $f_i$ which is the product of $X-x_l$ over its predecessors. The evaluations divided by $t^(h_i)$ are integral, zero on earlier labels and a unit at the newly chosen one. Hence the divided rows are an integral basis of the full ambient space. The original monic polynomials give a basis of the order. The costs are nondecreasing, so $h_i=alpha_i$ and the reductions of the divided rows at costs through $j$ span $F_j$. This is the #link("https://doi.org/10.1515/crll.1997.490.101")[ordering of Bhargava]. Compare also #link("https://arxiv.org/abs/1909.01965")[Grinberg and Petrov] on greedy selection in ultrametric spaces.

Exactly $(i-1)b$ of the cost is common to all remaining choices. The residual choice merges the child orderings, as all contacts across children are now zero. This proves the multiset assertion.

On any child with roots remaining, the divided row reduces to zero if the child's next residual cost is larger than $rho_i$. At equality it reduces to a unit scalar times the corresponding divided child row, because all outside factors have constant nonzero residue on that child. On an exhausted child it vanishes. This proves containment in the displayed sum. The dimensions agree by the multiset assertion and *ending at the last member of a tie*. #h(1fr) □

#pagebreak()
#tag[THE FIRST SPLIT   /   199]
= Proportions visible to the quadratic form
Let $D$ be the space for $u=0$ on page 198, $P$ the orthogonal projection onto $D$, and $P_g$ the coordinate projection to block $g$. The space $D$ has an orthogonal basis of child indicators, with squared lengths $abs(C)$. These lengths are nonzero even over the complex numbers. Thus $P$ exists. On $D$ the operators $P P_g P$ are simultaneously diagonal, with joint eigenvalues
$ p(C)=(abs(C ∩ B_g) slash abs(C))_g. $
We call this vector the proportions of the child. A block isometry carrying the flags to each other must match all the simultaneous eigenspaces and the projection of the constant vector to each of them.

#band[In one such eigenspace we know the number of children by dimension, and their total size by the squared length of the projected constant. Thus we know the multiplicities of every block among them. If there is more than one child, their individual count vectors must occur in one of two patterns.
+ Each child contains one sheet of each block present.
+ There are two children. One contains one of each block present and the other contains two of each.]

Indeed the count vectors are positive integer multiples of one primitive vector. Each nonzero coordinate of that vector times the sum of the multipliers is at most three. With two or more multipliers this forces every positive entry to be one and the stated lists of multipliers.

== The remaining directions inside each block
Project $D$ to $B_g$. Its image is spanned by the indicators of the nonempty intersections of that block with children. Their orthogonal complement in the block consists of the zero-sum directions on those intersections. At most one child contains more than one sheet of a given block. Its identity among the child sizes is known from the preceding count. Therefore this whole complement, if present, must go to the corresponding complement on the other side.

For a proportion occurring just once the child indicator is the projection of the constant vector onto its eigenspace. Its block projections and the assigned zero-sum complements give its entire coordinate space. The isometry on that child thus preserves the block decomposition, the constant vector and the flags on page 198. We can apply induction there. It remains to prove that the two repeated patterns also allow induction.

#pagebreak()
#tag[REPEATED PROPORTIONS   /   200]
= Resolving the hidden rotations
Let $T$ be a block isometry matching the two flags. At every residual level $u$ it matches the direct sums in the splitting formula. Thus each component $T_(D C)$ from a child $C$ to a child $D$ on the other side maps the level on $C$ into the level on $D$. Its transpose maps the levels in the reverse direction. This uses just the direct sums and $T^(-1)=T^t$. No orthogonal projection onto a possibly isotropic level is needed.

== One occurrence of each block
On the repeated indicator space the change is an invertible matrix $R$. Project the indicators to each block. Since there is only one sheet per block per child, the component from one child to another is the corresponding entry of $R$ times the identity in block coordinates. Select a permutation of nonzero entries using the determinant. For every matched pair the scalar and its transpose carry the levels into each other, so the child flags agree exactly in those coordinates.

== One small and one large child
In indicator coordinates the form is proportional to $"diag"(1,2)$, and the sum of indicators is fixed. There are just two possibilities, the identity and reflection in the constant line. The reflection has matrix
$ mat(-1 slash 3,4 slash 3; 2 slash 3,1 slash 3). $
In particular the small-to-small component is a nonzero scalar on the block coordinates. On the large child the component $S$ to the other large child is multiplication by $c=1$ or $1 slash 3$ on the means inside the pairs. On each of their zero-sum lines it acts by a sign, by page 199. It is invertible, and carries each level onto its partner by the two inclusions above.

#band[If $c=1 slash 3$, then $S^t S$ preserves each level and acts by $1 slash 9$ on the means and one on the zero-sum lines. Thus the projection onto the means preserves every level. Replacing $c$ by one still matches the levels.]

This gives an actual block isometry fixing the constant vector on that child, just independent swaps within the pairs. We can now apply induction on the number of leaves to every matched child. Single leaves give the initial case. Restoring the common contact at each step completes the proof of page 197. #h(1fr) □

#pagebreak()
#tag[RECOVERY OVER THE REALS   /   201]
= Constructing the tree without the roots
Over $RR$ all subspaces have orthogonal projections. The following procedure uses only the given flag, the blocks and the constant vector. At each node compute the coarser list of spaces on page 198, ending at the last occurrence of each residual level. Split the first space into the joint eigenspaces of page 199. A unique proportion already gives its whole child subspace by the rule there.

== Identical multiplicities
Consider a repeated space $W$ with one occurrence per child of every block present. Let $P_W$ be its projector. For each coarser level with projector $Q$ and for any two present blocks $g,h$, restrict to $W$ the operator
$ P_W P_g Q P_h P_W. $
In the orthonormal basis of normalized child indicators this is diagonal. Indeed $Q$ is a direct sum by children, and its entry in positions $g,h$ in a child is divided by the common child size. Thus all these compressions are self-adjoint and commute. Their joint eigenspaces group precisely the children with identical sequences of flag projectors in block coordinates.

For one of those eigenspaces project the constant vector to it. The projections of that vector onto the separate blocks span a diagonal copy of a representative child. The inner product there is multiplied by the multiplicity. Read the restricted flag, recurse once, and return as many copies as the dimension of the eigenspace.

== Unequal multiplicities
In the other pattern there are two possible decompositions of the projected constant vector into orthogonal indicators with the required squared lengths. Try both. Adjoin the zero-sum lines to the large child. Keep a choice for which the resulting child projectors commute with all the coarser level projectors. At least the true splitting works. If both work, the component proof on page 200 shows that the two restricted flags on the large child are isometric after correcting the scalar on the means. The small child flags agree as well. This justifies either choice before recursion.

The implementation #raw("flag_contacts.py") uses rational input and assumes a rational orthogonal change. The independent #raw("check_flag_contacts.py") computes leading spaces by row reduction of the actual power evaluations. It changes their block coordinates by undisclosed rational orthogonal maps. The recovered trees are checked against direct comparison of the coefficients of the roots, including repeated equal and unequal child sizes.

#pagebreak()
#tag[THE FOURTH OCCURRENCE   /   202]
= A hidden group of four
For monogenic orders, four is the first block size at which even quadratic traces with the full inclusion can miss an action reading. Here and below we use the stronger convention of page 186.

#band[*Sharpness.* With at least two blocks and maximum block size at least four, degree three is necessary on the full monogenic class at each fixed $a,q$. Even among local monogenic orders it is necessary if all measurement parameters are to be covered. In the local assertion one may fix $a$ and take $q$ sufficiently close to one.]

The nonlocal assertion follows by putting the two four-root orders of page 196 with contact $b=0$ inside one block. Use distinct new residues for all other labels. This gives direct sums as orders by the Chinese remainder theorem. On the four coordinates use the orthogonal equivalence of page 189, extending by the identity. Additivity of readings proves the assertion already with one copy. It remains to keep every sheet at the same center.

== Four roots and the remaining sheets
Let $l$ denote the number of remaining sheets. Choose $b>=l+4$ and $K>=b$. Write $s=t^b$, $e=t^K$. Use the roots
$ X=s(0,1,1+e,1-e), quad
 Y=s(0,beta e^2,gamma,gamma+eta e), $
$ gamma=sqrt(3) slash 2, quad eta=4 slash sqrt(3), quad beta=8 sqrt(3) slash 9. $
These have exactly the two contact trees of page 196 at size four. On both sides take the other $l$ roots to be the same distinct nonzero real multiples of $t$. The special four may lie in a larger block. We shall fix every additional coordinate separately.

#band[There is an integral orthogonal matrix on the four coordinates fixing the constant vector which, extended by the identity, carries one full evaluation lattice to the other.]

An arbitrary orthogonal match of the four unital lattices need not respect the attached roots. The choice of constants above makes the first terms of the Gram determinants agree. This will give an orthogonal change compatible with all the outside evaluations simultaneously. The construction uses real constants and so applies also over the complex numbers.

#pagebreak()
#tag[AN ORTHOGONAL CHANGE WITH ATTACHMENTS   /   203]
= Matching the Gram determinants
For a tuple $X$ of four roots write $G_j (X)$ for the Gram determinant of the first $j$ powers beginning with one. Let $Delta(S)$ denote the Vandermonde on a subset. Thus $G_0=1$ and $G_j=sum_(abs(S)=j) Delta(S)^2$. The monic orthogonal polynomial $P_j^X$ of degree $j$ for the counting measure on the roots, $0<=j<=3$, is
$ P_j^X (Z)= frac(1,G_j (X)) sum_(abs(S)=j) Delta(S)^2 product_(i in S)(Z-X_i). $
Indeed the bordered moment determinant with final row $1,Z,dots,Z^j$ has leading coefficient $G_j$ and vanishes on pairing with every lower power by row repetition. Expand its first $j$ rows by Cauchy–Binet to get the numerator. The squared norm is $G_(j+1) slash G_j$ by triangular change of basis. The coefficients below the leading one are divisible by $s$. Each term in the weighted average is, and no leading squares cancel.

#band[After removing $s^(j(j-1))$ and then the lowest power of $e$, the Gram determinants have the following leading coefficients.
#table(columns:(15%,24%,22%,39%),stroke:none,inset:4pt,
 [$j$],[Power of $e$],[$X$],[$Y$],
 [1],[0],[4],[4],
 [2],[0],[3],[$4gamma^2=3$],
 [3],[2],[6],[$2 gamma^4 eta^2=6$],
 [4],[6],[4],[$gamma^8 eta^2 beta^2=4$])]

This follows by retaining the subsets with least contact sum. Hence the ratio $r_j$ of the norm on $X$ to the norm on $Y$ is $1+O(t^K)$ by taking the unit square root. Send $P_j^X (X)$ to $r_j P_j^Y (Y)$. These vectors are orthogonal bases over the fraction field and $r_0=1$. The matrix is integral by the real sum of squares as on page 197.

Extend by the identity on the other roots. For a row $P_j^X$ the target polynomial $r_j P_j^Y$ needs corrections at those roots of order at least $b$. Divide each correction by the monic root polynomial of $Y$ evaluated there, of order four. Interpolation on the $l$ outside roots costs at most $l-1$ further orders. Multiply the interpolant back by that root polynomial. This gives an integral correction vanishing on $Y$. The four rows extend. For the other rows, multiples of the monic root polynomial of $X$, use the ratio of the two monic polynomials at the outside roots as on page 204.

#pagebreak()
#tag[THE LOCAL LOWER BOUND   /   204]
= Checking that the observations differ
At every remaining root the ratio of the monic root polynomial of $X$ to that of $Y$ is $1+O(t^(b-1))$. Interpolating its difference from one gives an integral polynomial as on page 195. Hence a multiple of the first polynomial extends as a multiple of the second. Such rows and the four rows of page 203 generate the whole lattice by monic division. The construction is reversible, so the extended orthogonal map gives the asserted equivalence.

== A single reading
Use one copy per sheet throughout. Fix $a$ in $(0,1)$. Take the limit as $K$ tends to infinity first, keeping $b$ and $q$ fixed. In the permutation formula only the first root from each of the two special clusters can contribute a nonzero pivot power in the limit. A later root from the same cluster has incremental contact at least $K$. All other increments are bounded independently of $K$, including those of the additional roots. Now let $q$ increase to one. The surviving powers all tend to one. Both limits pass through the maximum over probability laws by uniform convergence on the simplex of a finite list.

Each additional root therefore contributes one. Within a cluster of size $h$, the coordinates in the limiting mean are the probabilities of coming first in that cluster. Any two prescribed probability vectors on the two clusters can be realized together. By strict concavity the maximum sum of $a$th powers on a cluster is $h^(1-a)$.

#band[The two successive limits of the readings are
$ l+1+3^(1-a) quad "and" quad l+2 dot 2^(1-a). $
They are different. Thus first choose $q$ close enough to one, then choose a sufficiently large finite $K$. This proves the local assertion of page 202.]

The order of limits matters. With fixed roots the limit as $q$ tends to one counts only the sheets. This proof concerns the same discount on both examples. It makes no claim for every fixed discount on local monogenic orders with several blocks of which one contains at least four sheets.

== What the two thresholds mean
For arbitrary partitions of roots, hidden pairs allow recovery from shifted Smith lists. Hidden triples can require a quadratic trace, but their Hermite data still recover the whole contact tree from the single unshifted flag. At a hidden group of four, an orthogonal change can preserve even the integral inclusion while altering the tree and an action reading.

#pagebreak()
#part[XIII   /   Comparing sheets across Cartesian powers][THE DIAGONAL   /   205]
= What if copies can recognize each other? <coincidence>
In the preceding comparison the two observers could treat the same sheet differently. The matrix observer could shift an entire block, while the action retained a separate input and output on each sheet. We now give both observers the same elementary geometric operation on a product of fibers.

Take any full lattice $L subset.eq O^E$. In its $k$th tensor power the new labels are words in $E^k$. Partition $E$ into blocks as on page 169 and let $G$ be the product of their permutation groups. Allow a subset $Omega subset.eq E^k$ precisely when it is invariant under the *same* permutation in $G$ on all positions.

#band[In each position we know the block. We can also ask whether any two positions contain the same sheet. The allowed sets are exactly the unions of patterns of answers. No actual sheet name is supplied.]

Indeed any two words with the same pattern are related by partial bijections inside the blocks. Complete those bijections to permutations. For an order, equality is the diagonal in the split generic fiber product. Projection to the chosen words always uses the original integral functions, as on page 97. The positions in the product are distinguished. We can use arbitrary Boolean combinations of the equalities.

== Why this is a change of operations
Without equality, one could require invariance under *independent* relabellings of the positions. Then the sets would be unions of products of whole blocks. Every integral equivalence within blocks as on page 186 respects those product subspaces in all powers. The separating pair on page 188 would still have identical matrix lists even with arbitrary shifts by block words, since the product basis changes are integral on each word of blocks. This also holds for the two polynomial orders on page 195.

The result changes with the diagonal. Even when a matrix gives only one number on each permitted subset, all powers together recover the labelled information on every power up to a single relabelling. The same assertion holds for the action. We shall apply this to the affine parameter lost on page 104. Neither coefficient tests nor external rows are needed.

#pagebreak()
#tag[THE COMMON OBSERVATION MODEL   /   206]
= One matrix scalar suffices <frame-test>
Fix $s>0$ and $0<a<=1$. For $a<1$ use the action reading of page 99. For $a=1$ use the ordinary two-site scalar
$ R(V)=sum_j exp(-s alpha_j) $
of a matrix with Smith orders $alpha_j$. Denote either choice by $R$. Write $R_k (S)$ for its value on generators of the projection of $L^(⊗ k)$ to a nonempty subset $S$ of words. The corresponding colength is $delta_k (S)$.

#band[*Reconstruction theorem with equality tests.* For a fixed choice of $a,s$, the numbers
$ R_k (Omega) quad (k>=1, quad G Omega=Omega, quad Omega!=emptyset) $
determine all the labelled tables $delta_k (S)$ up to a common permutation in $G$. Conversely those tables modulo a common permutation give the observations. In particular the matrix and the action have the same distinguishing power in this model.]

The theorem holds for any specified subgroup $G$ of permutations if its entire family of invariant subsets is allowed. For the block groups, equality and block membership suffice. The proof uses arbitrarily many copies. Page 208 bounds how many copies can witness a difference at a specified depth with a conductor bound.

== Reduction to a finite group orbit
First keep all nonempty subsets of words through a fixed arity $d$. Once the vector of their readings is recovered up to $G$, Theorem B gives all their colengths with the same labelling. At $a=1$ use the same induction. On any subset the proper colengths give all Smith orders except the last by determinantal ideals. Subtract their contributions and take one logarithm. In the reverse direction the formulas of pages 101–102 apply directly.

If two inputs agree at every finite arity up to some matching permutation, the sets of permissible matchings through arity $d$ are decreasing nonempty subsets of the finite group. Their intersection gives a single permutation working for all powers. It remains to recover each finite orbit. We will use only multiplicativity, additivity on disjoint sums, monotonicity under inclusion, and the value of a scalar power of $t$. These are common to both observers.

#pagebreak()
#tag[NO SHEET NAMES   /   207]
= A frame of temporary labels
Choose a tuple $u$ of $f$ labels with trivial stabilizer in $G$. For block permutations it suffices to list all but one label in each block. If $G$ is trivial, use the empty tuple. Fix any finite $G$-stable collection of word subsets $S$, possibly of different arities, and nonnegative integer weights $w_S$, not all zero. Write $R(S)$ for the corresponding labelled reading. Form the following invariant subset for a positive integer $k$.
$ Omega_k=limits(union.big)_(sigma in G) {sigma u} times product_S (sigma S)^(k w_S). $
Here the powers are Cartesian and $sigma$ acts on every letter. Distinct permutations give disjoint parts. The tuple $u$ sets the convention in which the subsets are written. The union removes the need to supply that convention to an observer.

#band[Take $t^C O^E subset.eq L$ and let $R(Omega_k)$ be the single permitted reading. Then
$ e^(-s f C) sum_sigma product_S R(sigma S)^(k w_S)
<= R(Omega_k) <= sum_sigma product_S R(sigma S)^(k w_S). $]

Indeed after projecting to one frame, the functions on its positions contribute only integral scalars. The image lies in the direct sum of the products of the projected lattices on the remaining positions. Conversely $t^(f C)$ times every coordinate vector supported on an individual frame is available by the conductor bound. This gives $t^(f C)$ times the direct sum inside the image. The common scalar is paid once, independently of $k$. Apply the four properties on page 206.

== Inverting the bound
Take the logarithm and divide by $k$. The limit is
$ max_(sigma in G) sum_S w_S log R(sigma S). $
These are the support values of the convex hull of the orbit of the log vector. Homogeneity and continuity give nonnegative real directions. Adding a common constant to any direction reduces to this case since the sum of the coordinates is known from the all-ones direction and is constant on the orbit.

Every orbit point is exposed by its own vector since all have equal Euclidean norm. Thus the vertices give exactly the orbit, including the case of a single point. This completes the proof of page 206. #h(1fr) □

#pagebreak()
#tag[FINITE DETECTION   /   208]
= How many positions can witness a difference?
Here is one explicit, large bound. Suppose $n=abs(E)$, $t^C O^E$ is contained in both input lattices, and no permutation matches the labelled colengths through arity $d$. Put
$ N=n^d, quad q=exp(-s slash a), quad
 epsilon=frac(a(1-q)q^(d C),N^(1 slash a)), quad
 B=1+log N+s d C. $
For each permutation choose a disagreement on a smallest subset at some arity at most $d$. Include its translates. This gives a stable collection of size $m<=abs(G)^2$.

#band[One invariant subset as on page 207 with at most
$ f+d m ceil(T B) quad "positions, where" quad
 T=frac(2(m B+s f C+log abs(G)+1),epsilon^2), $
gives a difference at least one between the two log readings.]

To see the separation in one coordinate, on the chosen subset the two lists have equal proper colengths. Thus their first Smith orders agree and the last orders differ by at least one, each at most $d C$. At $a=1$ the mass difference is at least $(1-q)q^(d C)$. At $a<1$ apply page 102. If $B_0$ is the common denominator $G_(m'-1)$ of the last term for a subset of size $m'$, it is at most $q$ raised to the common sum of the first $m'-1$ orders. The last terms therefore differ in a fixed direction by at least the same amount for every trial. Take infima. Since $R^(1 slash a)<=N^(1 slash a)$ the log readings differ by at least $epsilon$.

Add $s d C$ to the log coordinates of both vectors on the stable collection. All entries now lie in $[0,B]$ by the conductor bound. Take a longer vector $x$ and write $y$ for the other, using Euclidean length. For every translate $y'$,
$ x dot (x-y')=(norm(x)^2-norm(y')^2+norm(x-y')^2) slash 2>=epsilon^2 slash 2. $
Use integer weights $floor(T x_i)$. The support gap is at least $T epsilon^2 slash 2-m B$, even after removing the common translation. The estimate of page 207 with $k=1$ loses at most $s f C+log abs(G)$. This proves the bound. It is an existence result for a distinguishing experiment. An exhaustive procedure may use all subsets up to this arity.

#pagebreak()
#tag[AN ARITHMETIC INVARIANT   /   209]
= All polynomial relations of a configuration <cone-id>
Consider a finite configuration $X=(x_i)_(i in E)$ of distinct points over a field $k$ of characteristic zero. Use its affine span of dimension $d>=1$. Fix $b>=1$ and let $A_X$ be the evaluations of polynomials over $k[[t]]$ at the sections $t^b x_i$. Choose an ordered affine basis from the points and send it to $0,e_1,dots,e_d$. Write $Z_X$ for the remaining normalized coordinates. A rational polynomial relation means $P(Z_X)=0$ with coefficients in $QQ$.

#band[*Configuration theorem.* For fixed blocks, the equality tests of page 206 on all Cartesian powers determine exactly the ideal of rational polynomial relations of $Z_X$, up to a common block permutation. This holds for either scalar at every fixed allowed placement and scale.

For rational points the answer is precisely the affine configuration up to relabelling. For algebraic points over $CC$ it is the configuration up to affine equivalence, relabelling and *simultaneous* algebraic conjugation.]

To compare configurations use corresponding affine bases. The dimension, affine independence of every candidate basis and the scale $b$ are available once the labelled tables have been recovered by page 206. Indeed a pair has colength $b$. On any subset, the number of Smith orders at most $b$ is the rank of affine evaluations there.

== From relations to the entire measurement family
On a power the evaluations are those of the Cartesian configuration with each position scaled by $t^b$. As on page 108 the number of Smith orders at most $b j$ on any subset equals the rank of polynomial evaluations of degree at most $j$ there. For each coefficient of $t$ we may choose the polynomial coefficients independently subject to the degree bound from the scale. This also proves that all Smith orders are multiples of $b$.

The ranks are determined by which rational polynomial minors vanish in the normalized coordinates. A common affine change gives an integral substitution on the scaled positions, including the translated constant multiplied by $t^b$. Hence the asserted relation data determine all readings. The converse uses only *affine* ranks on large powers. It will allow the polynomial to be chosen after the family has been specified.

#pagebreak()
#tag[ENCODING EQUATIONS BY WORDS   /   210]
= One affine dependency tests a polynomial
Label the affine basis $0,1,dots,d$. A list of $m$ words can be specified by its columns, which are maps $f$ from the $m$ positions to the sheet labels. A dependency among these points in a Cartesian power is a vector $lambda$ with
$ sum_i lambda_i=0, quad sum_i lambda_i x_(f(i))=0 quad "for each column " f. $
In every column below assign all unused positions to the origin labelled zero.

== A linear system using just the available points
Represent each scalar unknown $u$ by two positions. In one new column send these two positions to label one. This forces opposite weights there. Write $u$ for the weight at the first position, so the second has weight $-u$. The sum constraint is now automatic.

+ To impose $u+v=w$, send the positive positions of $u,v$ and the negative position of $w$ to label one. Reverse signs for subtraction. Equalities allow additional copies if an input occurs twice.
+ For multiplication by a coordinate of a nonbasis point $x_i$, send the positive position of $u$ to label $i$ and the negative positions of $d$ fresh variables $w_j$ to the basis labels $j$. This imposes $w_j=(x_i)_j u$ simultaneously. Keep the desired output.
+ To impose zero, send just the positive position of that variable to label one.

#band[Clear denominators of $P$ and start with a free scalar $v$. Form the monomials times $v$ by the second operation. Add and subtract with integer multiplicities and impose zero on the result. Every variable is forced by $v$. Thus the dependency space has dimension one if $P(Z_X)=0$, zero otherwise.]

Only selections of words were made. The integer coefficients are implemented by extra positions and columns. If some words coincide the rank on the set of distinct words is the same as on the list, and we subtract this rank from the original $m$. This proves the converse on page 209. Equality of relation ideals on algebraic tuples identifies the fields they generate with the indicated matching of generators, giving simultaneous conjugation.

For background on encoding arithmetic by incidence see #link("https://arxiv.org/abs/2012.07361")[Kühne, Pendavingh and Yashfe]. Here the ambient configuration is fixed. All points in every test are words formed from its own labels.

#pagebreak()
#tag[FINITE AND INFINITE PRECISION   /   211]
= What is visible for moving directions?
Take now $x_i=x_i (t)$ over $O=k[[t]]$ with distinct reductions, and a chosen affine basis independent on reduction. Normalize over $O$ and keep the scale $t^b$. This time let the target be the order of $P(Z_X (t))$ truncated at $b$.

#band[Use the same list of $m$ words on page 210. Let $H$ be the length of the image of their evaluation lattice modulo $t^(2b)$. Then
$ min(b,v(P(Z_X (t))))=(m+1)b-H. $]

Indeed the constant coefficients below $b$ contribute $b$. The other $b$ levels are the image of affine evaluations over $R=O slash (t^b)$, since every nonlinear term vanishes to order at least $2b$. The length missing from $m b$ is the length of the dependency module over $R$ by Smith reduction. The image length is unchanged by removing repetitions but we keep the original list size $m$ for the deficiency. Every auxiliary variable on page 210 is still determined by the free variable. Its allowed values form the annihilator in $R$ of the polynomial value. This has the claimed length. The number $H$ follows from the projected Smith orders. Thus after the common labelling of page 206 there is no need to specify coefficient probes.

== A limitation already on constant directions
On $0,1,c$ any transcendental $c$ has the same rational relation ideal. In particular there are uncountably many affinely distinct real configurations indistinguishable by the entire collection. For rational $c$ by contrast every different affine class can be separated at some finite arity. A single fixed bound on arity cannot work for all the rational classes. At bounded arity only finitely many ranks of the indicated evaluation matrices occur, hence there are only finitely many outcomes for the whole bounded experiment at fixed $b$.

More precisely, through arity $k$ every entry in the tests of ranks is polynomial in $c$ with integer coefficients. There are only finitely many relevant minors and only finitely many exceptional parameters at which a generically nonzero minor can vanish. Thus even the labelled rank tables through this arity take their generic values away from a finite set.

== The first example revisited
The midpoint property of the example on page 104 is invariant under all permutations of the three labels. The next calculation separates it by a single equality pattern union on four positions. This avoids the large frame construction in that case.

#pagebreak()
#tag[THE MIDPOINT REVISITED   /   212]
= Three positions versus four
Consider the two real orders on $0,t,2t$ and $0,t,3t$ with all labels in one block. On each Cartesian power group words by their equality pattern. Allow the matrix observer all shifted Smith lists on these blocks. Allow the action observer any union of the blocks, with any positive number of copies per retained block as on page 169.

#band[*Sharp arity for this pair.* The least arity distinguishing the two orders is three for the action and four for the matrix. The action experiment works at every fixed interior placement and scale. It uses no root names, external rows or numerical coefficient tests.]

The bound counts positions in the Cartesian product. It does not count repetitions of a word. With all powers available, even the matrix scalar without shifts suffices by page 206. At arity one the orders in this example agreed on *all* labelled scalar readings.

== The three-position experiment
Keep the three constant words $D$ and the six words $P$ having all letters distinct. Let $q=exp(-s slash a)$. Give each word of $P$ the same integer number $N>=q^(-2)$ of copies and each word of $D$ one copy. Put
$ m=(1+2q+2q^2+q^3) slash 6, quad B=6 N^(1-a) m^a. $
In order of increasing third root the answers are
$ Z_2 &=B+2 ((q+q^2) slash 2)^a + (q^2)^a, \
 Z_3 &=B+3 ((q+2q^2) slash 3)^a. $
Strict concavity gives $Z_2<Z_3$. For example at $a=q=1 slash 2$ we can take $N=4$. The two observers have access to the very same equality patterns.

== What is being detected?
Center the three unscaled roots by subtracting their mean. On the six permutations their coordinate sum vanishes. On a constant word it is three times the corresponding centered root. Exactly in the midpoint case this linear function misses one constant word. The conditional flag on the three constant words measures how evenly this mode can be shared. The next page gives the complete optimization.

#pagebreak()
#tag[THE EXACT THREE-POSITION FORMULA   /   213]
= A single missing coefficient changes the answer
Write $X,Y,U$ for the three coordinates. Use the centered roots of $f(U)=U^3+p U+r$ with pairwise distinct real constants. Thus $p!=0$. The affine change at scale $t$ preserves the order. On $P$ the equations are
$ X+Y+U=0, quad g(Y,U)=Y^2+Y U+U^2+p=0, quad f(U)=0. $
The standard powers $Y^i U^j$ for $i<2,j<3$ are a basis by the two choices for $Y$ over each $U$. The displayed equations reduce without raising degree. Hence the Smith list on $P$ is $0,1,1,2,2,3$.

After $P$ has been taken, the linear evaluations left on $D$ form the line of the centered root vector by the first equation. In degree two all three values are available. Indeed $3U$, $3U^2$ and $g(U,U)=3U^2+p$ occur by evaluations of the equations and their multiples. The line has support two or three according as there is or is not a midpoint.

== Maximizing over permutations
For these constant configurations the slopes on page 105 are precisely $q^(h_i)$ with $h_i$ the first separating degree along a permutation. The total slope is fixed and any linear objective with positive weights is maximized by visiting the labels in decreasing weight. Indeed this greedily maximizes each separate degree rank, whose increments enter with weights $(1-q)q^j$ by page 108.

Visit $P$ first. On $D$ give the first degree to a uniformly chosen member of the support of the line. The rest receive degree two. Average also over the permutations of the three word positions. They fix $D$ and equalize all entries on $P$ at $m$. This gives the following attainable coordinates on $D$ in the convex hull of page 105.
$ ((q+q^2) slash 2,(q+q^2) slash 2,q^2)
 quad "or" quad
 (q+2q^2) slash 3 dot bold(1). $

#band[The gradient divided by $a$ on $P$ is $(N slash m)^(1-a)$. On $D$ it is at most $q^(-2(1-a))$, so $P$ can indeed go first. In the midpoint case the zero of the line can go next. It still receives degree two and leaves the first degree to the same support.]

Thus the displayed vectors maximize the objective on page 177 with the given counts. Substitution proves both formulas.

#pagebreak()
#tag[THE MATRIX LOWER BOUND   /   214]
= Every shift through arity three
For a configuration $t X$, including any Cartesian power, let $r_j (S)$ be the rank of degree at most $j$ on the unscaled subset. For any integer precision $v_i$ constant on equality patterns, the length in the coordinate quotients is
$ H(v)=sum_(j>=0) r_j ({i:v_i>j}). $
Indeed each coefficient of $t$ is free within its own degree space. Thus agreement of all ordinary Smith lists on unions of patterns implies agreement under all pattern shifts by page 173. This implication uses the constant directions.

#band[On the configurations of page 212 all these ranks agree through arity three. Here are the cumulative ranks at arity three. Stop at saturation.]
#table(columns:(24%,26%,50%),stroke:none,inset:3pt,fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [$(d,m,p)$],[Number of words],[Ranks from degree zero],
 [$(0,0,1),(0,1,0)$],[6],[1, 3, 5, 6],
 [$(0,1,1),(0,2,0)$],[12],[1, 4, 8, 11, 12],
 [$(0,2,1)$],[18],[1, 4, 9, 14, 17, 18],
 [$(0,3,0)$],[18],[1, 4, 10, 16, 18],
 [$(0,3,1)$],[24],[1, 4, 10, 17, 22, 24],
 [$(1,0,0)$],[3],[1, 2, 3],
 [$(1,0,1)$],[9],[1, 4, 8, 9],
 [$(1,1,0)$],[9],[1, 3, 6, 8, 9],
 [$(1,1,1),(1,2,0)$],[15],[1, 4, 9, 13, 15],
 [$(1,2,1),(1,3,0)$],[21],[1, 4, 10, 16, 20, 21],
 [$(1,3,1)$],[27],[1, 4, 10, 17, 23, 26, 27])

Here $d,p$ indicate the constant and all-distinct words, and $m$ counts the included patterns having exactly two distinct letters. Position permutations act transitively on those choices. For the finite calculation list $u in {0,1,c}^3$ in each union, $c=2,3$. Use columns indexed by $alpha in {0,1,2}^3$ of total degree at most $j$ and take the integer matrix rank of $u^alpha$. Higher powers reduce by the cubic. The check on page 216 includes every union, also for arities one and two.

== The action through pairs
At arity two the diagonal is a triple. The six other points lie on the smooth conic $g=0$ of page 213. No three are collinear. Quadratics separate any five by products of two lines and the sixth requires degree three. Thus projected degree ranks on each block depend only on size. The conditional spaces needed for simultaneous repetition are treated on page 216.

#pagebreak()
#tag[THE FOUR-POSITION TEST   /   215]
= A polynomial behind the rank change
Allow three directions over $O=k[[t]]$ with distinct reductions in characteristic zero. Center them and write $f(U)=U^3+p U+r$ for their monic cubic. Use sections at scale $t^b$, $b>=1$. Denote its unit discriminant by $Delta$. On four positions $X,Y,U,V$ retain precisely the following words.
+ For $U!=V$ require $X=Y$.
+ For $U=V$ require that $X,Y,U$ are all equal or all different.

#band[The resulting 27 words have colength
$ 68 b+min(b,v(p r)). $
For the two triples on page 212 the numbers are 69 and 68. The ordinary matrix scalar distinguishes them for every positive scale.]

*Proof.* Use unscaled variables with cost $b$ per degree. Whenever we first project to one part of the words, use a basis there with monic degree-preserving reduction. Lift its evaluations to the full set. The unscaled lifts split the ambient module, since their projected determinant is a unit. From each remaining row of degree $j$ we may subtract these basis rows with the original factor $t^(b j)$, since they have degree at most $j$. Thus the remaining weighted rows are evaluations of the vanishing ideal on the first part, filtered by degree. This separates their Smith lists.

On the 18 words $X=Y$, $U!=V$, use the equations $X-Y,f(X),f(U),g(U,V)$ of page 213. Eliminate $Y$ and reduce in $V,X,U$. Standard monomials have degrees counted by $(1+z+z^2)^2 (1+z)$, with evaluation determinant a unit by the distinct reductions. On the remaining nine words the only generators needed from this ideal are
$ D=X-Y, quad F=3U^2+p=f'(U) $
in degrees one and two, since $V=U$. Monic division above gives the corresponding degree bounds on their multipliers.

Next project to the three equal words. The lifts $F,U F,U^2 F$ give degrees two, three and four since $F$ is a unit on the roots. It remains to evaluate on the six permutations. Up through degree three the multiples of $F$ that vanish on the equal words are spanned by $F(X-U),F(Y-U)$ in degree three. The other generator $D$ vanishes on the equal words already.

#pagebreak()
#tag[THE LAST PIVOT   /   216]
= When an incidence moves one Smith order
On the permutations use $U,D$ with $X+Y=-U$, $D^2=-3U^2-4p$ and $f(U)=0$. The six monomials $U^i D^j$, $i<3,j<2$ are an integral basis by the distinct reductions. Multiplication by $D$ is invertible here. Thus the multiples of $D$ alone have degrees $1,2,2,3,3,4$.

The additional terms of page 215 reduce to $F D$ and $F U$. The first is already available. For the other divide by $D$. Since $F^2 D^2=Delta$ on the permutations,
$ frac(F U,D)=frac(D U F^3,Delta), quad
 U F^3 equiv 27 p r U^2+(27 r^2-8 p^3)U-9p^2 r mod f. $
Hence the coefficient of the missing basis term $D U^2$ is $27 p r slash Delta$. The last order becomes $3 b+min(b,v(p r))$. Higher rows cannot change it. Adding the three lists proves page 215. Only one Smith order changes between the two triples. #h(1fr) □

== Completion of the action lower bound
At arity two, forcing the diagonal to vanish leaves on the conic just $Y-U$ times polynomials of one lower degree. Indeed subtract the value at $Y=U$, which is divisible by $f(U)$. Conversely forcing the conic to vanish leaves on the diagonal just $f'(U)$ times forms of two lower degrees by monic division by $g,f(U)$. The two multipliers are units on their target sets. Thus the conditional ranks depend only on subset size in each block, as on page 214. For constant directions the flag of page 170 at level $j$ is obtained by requiring precisely the blocks with positive offset to vanish in degree $j$, since different coefficient levels are independent. Consequently every rank test passes by averaging bases, and page 169 proves equality of the action answers through pairs. This completes page 212.

== A separate test for the quadratic coefficient
The nine words on page 212 alone have colength $14 b+min(b,v(p))$. First take the permutations. On equal words the remaining generators are $3 U$ and $3 U^2+p$. Through degree two these give $U,U^2,p$. Degree three adds $U^3=-p U-r$, and either $p$ or $r$ is a unit. This proves the formula. The checks in #raw("check_coincidence.py") compare both colengths with direct truncated evaluations in characteristic 37 and compute all 35 smaller nonempty pattern unions over $QQ$.

#pagebreak()
#part[XIV   /   The cost of replacing an action by matrices][UNBOUNDED ARITY   /   217]
= One reading against all short products <arity-gap>
Consider the strongest matrix experiment on page 212. All sheets belong to one observed block. In each Cartesian power one may retain any union of equality patterns, shift each pattern by any valuation and read the entire Smith list. Call the number of positions in the power its arity. On the action side take just the full scalar on the original fiber, with one copy of every sheet.

#band[*Unbounded arity theorem.* Fix any $0<q_0<1$. For every $k>=2$ there are two local split orders of the same rank $n$, with the following properties.
+ They have the same generic algebra, isomorphic special algebras and conductor $t^2 O^n$.
+ Every matrix experiment of arity at most $k$ gives identical answers.
+ One action reading separates them at every interior placement $a$ and every discount $q_0<=q<1$, with $s=-a log q$.

One can take $n=O_(q_0)(k^4 log^2 (k+1))$. In a simpler explicit family the first distinguishing matrix experiment has arity exactly $k+1$.]

Thus the equivalence with arbitrarily many positions on page 206 has no absolute cutoff, even at fixed conductor exponent. The comparison charges arity only. It allows the matrix observer arbitrarily many experiments of each permitted arity and exact values. It does not compare the cost of evaluating the tensor functional from a presentation.

== A family with a hidden partition
Work over $O=QQ[[t]]$. Partition $E$ into $r$ nonempty clusters of sizes $m=(m_1,dots,m_r)$ summing to $n$. Use the lattice
$ A(m)=O bold(1)+ t W +t^2 O^E, $
where $W$ consists of the rows constant on each cluster. The observer is *not* given these clusters. This is a local order and the square of its special maximal ideal vanishes since $W$ is closed under multiplication. For cluster sizes at least two the conductor is as claimed. All witnesses have sizes at least two.

The exact matrix information through a prescribed arity is a short list of power sums of the cluster sizes. The action can evaluate a function of the sizes outside the span of these moments. This gives the comparison its quantitative form.

#pagebreak()
#tag[THE MATRIX INFORMATION   /   218]
= Exactly which moments are visible? <cluster-moments>
For $j>=0$ put $p_j=sum_i m_i^j$, so $p_0=r$ and $p_1=n$.
#band[*Moment theorem.* Let $k>=2$ and every $m_i>=2k-1$. The complete matrix data of page 217 through arity $k$ are equivalent to
$ p_0,p_1,dots,p_(k-1). $
For each $d=2,dots,k-1$ one further multiplicity suffices to read $p_d$ after the preceding moments are known. At arity $d+1$ retain all words with exactly $d$ distinct letters. Read the multiplicity of Smith order $2(d+1)$.]

== From shifts to ranks
On $h$ positions, $h<=k$, a row function may ignore a position at cost zero, use the cluster there at cost one, or use the full letter at cost two. More precisely take all choices of these three operations, and for each take the indicator rows of all possible outputs. Write $r_j (Omega)$ for their rank on the permitted words $Omega$ using total cost at most $j$.

These ranks count the Smith orders through $j$. Indeed at each coefficient of $t$ we can choose all the functions of cost at most its degree independently, by expanding the products of the generators of $A(m)$. As on page 214 the same ranks on all unions give every shifted list. Conversely unshifted lists give the ranks. In particular arity one gives $r,n$.

== Why polynomiality matters
For $j<2h$ we claim that $r_j (Omega)$ is a symmetric polynomial in the $r$ sizes of total degree at most $h-1$ throughout the stated range. For $j>=2h$ it is just the number of words in $Omega$, determined by $n$. The claim implies the upper bound by the symmetric polynomial theorem and Newton identities.

The point is a stable range *uniform over all unions*. This is an application of the ideas of representation stability. Compare #link("https://arxiv.org/pdf/1204.4533#page=24")[Church, Ellenberg and Farb, Theorem 3.3.4] and #link("https://arxiv.org/abs/1608.02664")[Gadish on products of categories of injections]. The following proof gives the range and total degree directly. It uses only permutations, ranks and traces.

#pagebreak()
#tag[THE STABLE RANGE   /   219]
= Characters of the image
Use a rational vector space with basis the permitted words. Map each basis word to the list of its outputs in the direct sum of the free spaces on the outputs of each choice of cost at most $j$. In each summand send the word to the basis element of its output. Image dimension is precisely the rank on page 218.

The product of the symmetric groups within the hidden clusters acts on this map. More generally injections within clusters preserve the map, since they preserve equality and the hidden cluster of each letter. The source uses at most $h$ letter positions per basis element. The target uses at most $l=h-1$ full letters if $j<2h$. Cluster names cost no letter positions in this last count.

#band[For fixed sizes let $X_(i,d)$ be the number of $d$-cycles in the permutation of cluster $i$. The character of the image is a polynomial of weighted degree at most $l$ in these variables, with weight $d$ on $X_(i,d)$. Its coefficients might initially depend on the sizes.]

Indeed take the orthogonal projector onto the image in the output basis. It commutes with every group element. The character at a permutation $sigma$ is the trace of its product with that projector. In any one output summand this sums projector entries on pairs $u,sigma u$ of tuples of length at most $l$, with cluster labels recorded. Each entry is constant on the simultaneous orbit of the pair, determined by clusters and equalities.

To count occurrences of a given orbit, use inclusion and exclusion to replace all inequalities between letters by equalities. One is left with systems
$ u_i=u_j quad "or" quad sigma u_i=u_j $
inside each cluster. Incompatible clusters contribute zero. In a connected component all variables are powers of the permutation applied to one starting letter, by a spanning tree. If all circuit exponents vanish there are $m_i$ choices in cluster $i$. Otherwise take the positive gcd $b$ of those exponents. It is at most the number of variables in the component since a fundamental circuit uses at most that many edges, including a possible loop. The count is
$ sum_(d divides b) d X_(i,d). $
Multiplication over components gives the degree bound. In this argument the constant $m_i$ could still enter the coefficients. We next eliminate that dependence.

#pagebreak()
#tag[REMOVING THE SIZE PARAMETERS   /   220]
= Mark a few letters and average over the rest
For each cluster mark $s_i$ letters with $sum s_i<=l$. Take coinvariants by the permutations of the unmarked letters, identifying all basis vectors in the same orbit. Since $m_i-s_i>=h$ there is room for every possible pattern of unmarked letters. Thus the source and target orbit bases and the matrix between them are independent of the sizes. The permutations of the marked letters still act. Taking coinvariants preserves images over $QQ$, by averaging. Therefore the image character averaged over all permutations of the unmarked letters has values independent of $m$ at every marked permutation.

== A triangular change of coordinates
Write the character polynomial on page 219 in the basis of products
$ B_lambda (X)=product_(i,d) binom(X_(i,d),lambda_(i,d)), quad
 sum_(i,d) d lambda_(i,d)<=l. $
The cycle variables split into the sum of marked and unmarked counts, denoted by $Y$ and $Z$. When the unmarked permutation is uniform,
$ 𝔼 B_lambda (Z)=product_(i,d) 1 slash (d^(lambda_(i,d)) lambda_(i,d)!). $
Indeed count ways of selecting disjoint cycles of those types and the fraction of permutations containing any such selection. The unused letters cancel. The available sizes exceed the weight under consideration.

#band[By the binomial addition formula the average of $B_lambda (Y+Z)$ is $B_lambda (Y)$ plus a fixed combination of lower weights. The change of basis is invertible and independent of all the cluster sizes.]

The averaged values determine the averaged polynomial. Every nonnegative integral array $Y$ of weight at most $l$ occurs by marking exactly the letters of those cycles. Evaluation on those arrays is triangular with unit diagonal in the displayed binomial basis, by coordinatewise comparison. This proves that the coefficients of the original character polynomial are independent of the sizes too.

Finally evaluate at the identity. Only the one-cycle counts survive, so the dimension is polynomial of total degree at most $l$. It is symmetric since renaming the hidden clusters preserves the calculation. This proves the upper bound on page 218. The proof also gives a finite calculation at fixed $r,h$ by compressing the matrix to the orbit bases. If both source and target use at most $l$ full letters, the same proof only needs $m_i>=2l$.

#pagebreak()
#tag[THE NEW MOMENT   /   221]
= One duplicated letter
Take $h=d+1$ positions, $d>=2$, and retain exactly the words using $d$ distinct letters. We now compute the coefficient of $p_d$ in the last Smith multiplicity $K_d$. It suffices here to have $m_i>=2d$ since both the retained words and the lower-cost outputs use at most $d$ distinct letters.

The missing rank at cost $2h-1$ is the dimension of the space of arrays on those words subject to the following equations. Hold all but one position fixed, prescribe the cluster in that position, and sum over all its possible letters. Require each such sum to be zero. These rows occur at cost $2h-1$, and span the entire lower-cost space by summing over outputs. We call these the line sums.

== First use the equations with all remaining letters distinct
Fix their set $S$ of size $d$. Fix the cluster $i$ in which the duplicate occurs and let $p$ of the $d$ letters belong to that cluster. We need only $p>=1$. For each placement of the other $d-p$ distinct letters the free positions number $p+1$.

#band[There are $(p+1)!$ line sums for these free positions, indexed by permutations of the $p$ letters and one blank. Each retained word is an edge. Its two incident permutations are obtained by leaving either occurrence of the duplicate blank.]

Thus the graph is generated by swapping the blank with any one letter. It is connected because these transpositions generate the symmetric group and bipartite by parity. Its unsigned incidence matrix has rank $(p+1)!-1$ over $QQ$, since a row dependency must alternate on every edge. The nullity is
$ (p+1)! (p slash 2-1)+1. $
This formula also gives zero at $p=0$, where no word is available.

There are $h! slash (p+1)!$ ways to place the outside letters. All these systems are independent as they involve disjoint words. The equations left over, with fewer than $d$ distinct remaining letters, number at most $O_(h,r)(n^(d-1))$. They cannot affect the highest homogeneous part of the missing rank polynomial, as we verify next.

#pagebreak()
#tag[THE TRIANGULAR INVERSE   /   222]
= No moment is skipped
Sum the calculation on page 221 over sets, clusters and placements. Before imposing the remaining equations the missing rank equals
$ L_d=h! sum_(i=1)^r sum_(p=0)^d binom(m_i,p) binom(n-m_i,d-p)
  (p slash 2-1+1 slash (p+1)!). $
Both $L_d$ and $K_d$ are symmetric polynomials in the cluster sizes of total degree at most $d$ on the stable range. For $K_d$ subtract the rank on page 220 from the number of words, which is also polynomial there. Since $0<=L_d-K_d=O_(d,r)(n^(d-1))$, the difference has degree at most $d-1$. Indeed scale any positive integer size vector by a common growing integer. The top part of the difference vanishes on all such vectors and therefore identically.

#band[For a polynomial $F$ depending also on $r$,
$ K_d=frac(gamma_d,d!) p_d + F(p_1,dots,p_(d-1)), $
$ gamma_d=sum_(p=0)^d (-1)^(d-p) binom(d,p) frac((d+1)!,(p+1)!) equiv 1 mod (d+1). $]

To isolate the new term in $L_d$, retain $m_i^p (n-m_i)^(d-p)$ in the top part with the corresponding factorials, and substitute $n=p_1$. Any term with a positive power of $n$ involves only lower moments. The coefficient of $m_i^d$ from the linear expression $p slash 2-1$ vanishes by the $d$th difference. The factorial term gives $gamma_d slash d!$. Its last summand before division by $d!$ is one and all the others are divisible by $d+1$. This proves the formula even if the moments themselves satisfy relations for small $r$.

Consequently the first differing moment $p_d$ forces a difference in the indicated multiplicity. Conversely the formula recovers successive moments. For an explicit finite procedure, enumerate all size lists of the given total and number of parts satisfying the lower size bound, keeping the ones with the observed multiplicities. All survivors have the same required moments. This proves page 218. #h(1fr) □

For $h=3$ this is already the familiar dimension of alternating matrices with zero row sums within each cluster, giving $K_2=sum_i binom(m_i-1,2)$. The next case appears on page 224.

#pagebreak()
#tag[THE SINGLE ACTION READING   /   223]
= A nonlinear function of the cluster sizes
For $A(m)$ on page 217, a permutation has increment zero on its first sheet, one at the first occurrence of each other cluster and two at every subsequent occurrence. This follows by projecting the two coefficient spaces of the order, the constants and the cluster indicators. In the variational formula on page 105 average within each cluster, which can only increase the objective. If $u_i$ is the probability of starting in cluster $i$, the common entry there is
$ x_i=q^2+frac(q-q^2+(1-q)u_i,m_i). $
All probability vectors occur by choosing the first cluster and then symmetrizing. The reading is the maximum of $sum_i m_i x_i^a$ on that simplex.

#band[Suppose the last cluster has size $M$ satisfying
$ M >= frac(1+q,q) max_(i<r)m_i. $
Then putting all the first choices in this cluster is optimal. The reading equals
$ M(q^2+(1-q^2) slash M)^a+q^(2a) sum_(i<r) f(m_i), $
$ f(x)=x^(1-a)(x+c)^a, quad c=(1-q) slash q. $]

Indeed at these probabilities the last entry is at most all the others. The derivative with respect to $u_i$ is $a(1-q)x_i^(a-1)$ and is therefore largest at the last cluster. Concavity yields the result.

== A useful sign rule
Let integral coefficients $w_j$ at positive arguments $j$ satisfy $sum_j w_j=sum_j j w_j=0$. Suppose
$ sum_j frac(w_j,j+y)>0 quad "for all " 0<y<c. $
Then $sum_j w_j f(j)<0$ for every $0<a<1$. To see this, write $u^a$ as a positive constant times
$ integral_0^infinity frac(u,u+t) t^(a-1) thin d t $
by substitution. For $u=1+c slash j$ multiply the rational factor by $j$ and decompose it as
$ frac(j,1+t)+frac(c t,(1+t)^2)(1-frac(y,j+y)), quad y=c slash (1+t). $
The first two sums cancel, leaving a strictly negative integrand. In particular the hypothesis holds if $sum w_j z^j$ is nonnegative and nonzero on $(0,1)$, by integrating against $z^(y-1)$.

#pagebreak()
#tag[EXPLICIT EXAMPLES   /   224]
= Fifty-four sheets and two answers
For a compact example take the following lists of hidden cluster sizes.
$ A:(6,9,9,30), quad B:(7,7,10,30). $
The two lists have the same number of parts, sum and sum of squares. All sizes are at least six. Thus the matrix data through arity three agree. At arity four use exactly three distinct letters. The third power sums differ by $-12$ in the given order, and $gamma_3=1$. Hence the last Smith multiplicities differ by $-2$.

#band[One action reading gives $Z(A)<Z(B)$ for every $q>=1 slash 2$ with $q<1$ and every interior placement. At $a=q=1 slash 2$ the values are approximately $28.459336$ and $28.459492$.]

Indeed the largest cluster meets the bound on page 223. For the smaller parts the signed polynomial is $z^6 (1-z)^3 (1+z)$, proving strict separation. The numerical values are sums of square roots divided by two, with radicands $m_i (m_i+1)$ on the small parts and $30 dot 33$ on the last.

== Independent checks of the first mismatch
The program #raw("check_cluster_moments.py") evaluates all ranks on the 35 nonempty unions through arity three by the character calculation of page 220. It checks 44 compressed ranks directly on smaller word sets.

For the last multiplicity at arity four, let $J_d (m)$ denote the line-sum nullity on $d$ letters used in $d+1$ positions within one cluster of size $m$. Direct rational elimination at $m=6,7,8,9$ gives $J_3=104,228,417,684$. Interpolate by page 220. A word can also have the duplicate in a cluster occupying three positions and a singleton elsewhere. Its nullity contribution factors into $J_2 (m_i)$ and the dimension $m_j-1$ of a zero-sum vector in the other cluster. A cluster occupying only the duplicate pair cannot contribute because its line sum fixes that entry alone. Summing over placements gives
$ sum_i (J_3 (m_i)+4 J_2 (m_i) sum_(j!=i) (m_j-1)). $
The values are $94 116$ and $94 118$ respectively. These are counts of the final order eight. They verify the sign and size of the discrepancy by a separate calculation.

#pagebreak()
#tag[ARBITRARILY MANY POSITIONS   /   225]
= Two constructions of indistinguishable lists
Fix $k>=2$, $0<q_0<1$ and put $c_0=(1-q_0) slash q_0$.

== Explicit separation first visible at the next position
Use the positive and negative coefficients of $z^(2k)(1-z)^k$ as multiplicities of the exponents in two lists. Append to both one further common part at least $3k (1+q_0) slash q_0$. The counts and first $k-1$ power sums agree because the first $k$ operators $(z partial_z)^i$, $0<=i<k$, give zero at one. The $k$th sums differ. The minimum part is $2k$, so pages 218 and 222 give agreement through arity $k$ and a difference at $k+1$ on the single-duplicate set. By page 223 the action readings differ for every stated $q,a$. For $q_0=1 slash 2$ the script #raw("cluster_moments.py") uses $9k$ for the common part.

== Polynomial size
Choose $R=ceil(C k^2 log(k+1))$ with a sufficiently large absolute $C$. Two distinct subsets of $1,dots,R$ have matching power sums of orders $0$ through $k-1$. Indeed there are $2^R$ subsets and at most $product_(j=0)^(k-1)(1+R^(j+1))$ possible moment vectors. Taking logarithms proves the assertion, increasing $C$ for small $k$. This is the elementary pigeonhole construction for equal sums of like powers. For context see #link("https://www.cecm.sfu.ca/~pborwein/PAPERS/P127.pdf")[Borwein and Erdélyi on polynomials with restricted coefficients].

Let $w_j$ be the difference of the two indicator vectors. Translating the indices preserves moment agreement. The nonzero rational function
$ g(x)=sum_(j=1)^R frac(w_j,j+x) $
has fewer than $R$ positive zeros by clearing denominators. It is nonzero by its residues. Take $R$ disjoint closed intervals $[h,h+c_0]$ with integer starts $h>=2k$ and spacing $floor(c_0)+1$. Choose one with no zero, reversing the two lists if needed to make $g$ positive there.

#band[Use the shifted sizes $j+h$ and one common part at least $(R+h)(1+q_0) slash q_0$, rounded up. Their total is $O_(q_0)(R^2)$. The matrix agreement persists and the single action readings are strictly ordered by page 223.]

This proves page 217. The polynomial-size family need not first separate at exactly $k+1$.

#pagebreak()
#tag[PRECISION AND INTERPRETATION   /   226]
= How small can the observed gap be?
On any compact subintervals of $0<a<1$ and $q_0<=q<1$, the polynomial-size examples on page 225 have an absolute gap of at least
$ exp(-O(R)), quad R=ceil(C k^2 log(k+1)). $
The constants may depend on these intervals. Thus the lower bound for matrix arity can be witnessed with $O(R)$ bits per action answer including the integer part.

Choose a fixed positive rational $y_0$ strictly below the least $(1-q) slash q$ in the chosen range. The positive value $g(h+y_0)$ on page 225 has denominator dividing the least common multiple of integers up to $O(R)$, after writing out the fixed denominator of $y_0$. Its magnitude is at least $exp(-O(R))$. For the elementary bound let $L(m)$ be the least common multiple through $m$. The quotient $L(2m) slash L(m)$ divides $binom(2m,m)$. Indeed it takes one prime factor for each prime power in $(m,2m]$, and the factorial valuations supply that factor. Iteration at powers of two gives $log L(m)=O(m)$.

For positive arguments $abs(g')<=sum_(j>=1)1 slash j^2$. Hence $g(h+y)$ is at least half the stated lower bound on an interval of length $exp(-O(R))$ around $y_0$. In the integral on page 223 the corresponding $t$ stays in a fixed compact interval inside the positive line. The change of variable has derivative bounded away from zero in magnitude there. All prefactors are bounded below by positive constants, including the normalization of the integral. There is no cancellation. This proves the claim.

== How to read the comparison
The special algebra in every example is a square-zero extension by a vector space of dimension $n-1$. All unshifted Smith orders are zero once, one $r-1$ times and two $n-r$ times. At every prescribed arity the matrix can use an entire list, any pattern shifts and any number of queries. The claim concerns the geometry of allowed subsets. Arbitrary changes exposing the hidden cluster labels are beyond this observation model.

Taken with page 206, the result specifies two distinct senses in which an action and a matrix can be compared. They determine the same information on allowing every Cartesian power with equality tests. Already at conductor exponent two a single action can require arbitrarily high powers to distinguish by these matrix tests.

#pagebreak()
#tag[ROBUST SEPARATION   /   227]
= A gap at fixed absolute precision
We can instead make the difference larger than one while retaining polynomial rank. Fix compact subintervals of $0<a<1$ and $0<q<1$. Choose $q_0$ no larger than the least allowed $q$.

#band[*Robust form of page 217.* At rank $O(k^5 log^2 (k+1))$ one can obtain a gap at least $c_1 slash k$ on the whole rectangle, for some $c_1>0$. At rank $O(k^6 log^2 (k+1))$ one can obtain a gap larger than one. All matrix answers through arity $k$ still agree exactly.]

Take the moment collision on page 225. Remove common parts, translate the smallest remaining index to zero and if necessary exchange the lists. Thus
$ P(z)=sum_(j=0)^(R-1) w_j z^j, quad w_0=1, quad w_j in {-1,0,1}. $
Write $g(v)=sum w_j slash (j+v)$. One of $v=2,3,4,5$ satisfies $abs(g(v))>=1 slash 480$. Indeed
$ sum_(i=0)^3 (-1)^i binom(3,i)g(2+i)
=integral_0^1 z(1-z)^3 P(z) thin d z
>= integral_0^1 z(1-z)^3 (1-z slash (1-z)) thin d z=1 slash 60. $
Here $P(z)>=1-z slash (1-z)$ by the coefficient bound. The absolute coefficients on the left sum to eight.

Choose such a $v$, reversing the signs if needed. Let $L$ be the larger of $k$ and a fixed integer exceeding $960 c_0$, with $c_0=(1-q_0) slash q_0$. Since $abs(g'(x))<=sum_(j>=0) (j+2)^(-2)<1$ for $x>=2$, the new sizes $L(j+v)$ satisfy
$ sum_j frac(w_j,L(j+v)+y) = frac(1,L) g(v+y slash L) >= frac(1,960 L)
quad (0<y<=c_0). $
They preserve moment equality through order $k-1$. Adjoin a common large part as on page 223. Their total is $O(L R^2)$. In the integral of page 223 keep just $1<=t<=2$. All positive factors apart from the displayed sum are bounded below on this range by constants on the fixed rectangle. The action gap is therefore at least a constant times $1 slash L$.

Finally repeat the *list of small cluster sizes* a common $O(k)$ number of times, keeping a single large part. This changes the orders themselves, and the experiment is still one scalar with no sheet repetitions. The gap multiplies by the same number and can be made larger than one. #h(1fr) □

#pagebreak()
#part[XV   /   The classical operations that change the answer][LINEAR OPERATIONS   /   228]
= Counting distinct sheets <local-linear>
The separation on page 217 allows a matrix observer to read every shifted list. Is it fragile under linear combinations of the columns? We enlarge that observer in two steps. The first permits arbitrary linear combinations using a bounded number of sheets at a time. The second also makes the trace dual available. The two steps have very different consequences.

Use the one-block order $A=A(m)$ of page 217, with normalization $B=O^E$. Take any finite list of independent input rows $f_i$, each ranging over an arbitrary tensor product of copies of $A$ and $B$. A tensor with $d_i$ factors is a function on $E^(d_i)$. The empty tensor product is allowed.

== Specify a linear map
Choose finitely many output lists, each indexed by all tuples $u$ of one prescribed equality pattern with at most $k$ distinct letters. At $u$ take any finite sum of terms
$ c f_i (u_(j_1),dots,u_(j_(d_i))), quad c in O. $
The same formula applies to every tuple of the given pattern. Indices may repeat, and the same input row may occur in many equations and output lists. Coefficients may include valuation shifts after clearing a common denominator. Read the Smith list of the joint image. The formula uses only the letters displayed at $u$. Summation over a new hidden letter, or dualizing an input, is an additional operation.

#band[*Linear measurements with at most $k$ distinct letters.* For $k>=1$ and cluster sizes $m_i>=2k$, this whole observation family is equivalent to
$ p_0,p_1,dots,p_k. $
The number of tensor factors and number of linear combinations may be arbitrarily large. Thus even in this larger family, the cost of reproducing the single action reading is unbounded in the number of distinct letters.]

For comparison the earlier arity-$k$ model allows every pattern with at most $k$ *positions*, including an all-distinct tuple. It stops at order $k-1$ of the moments when $k>=2$. Both measures of cost have a sharp interpretation in this family.

#pagebreak()
#tag[THE LINEAR BOUND   /   229]
= Why many terms cannot bypass the bound
The lower bound on information follows by taking all the experiments with one duplicate on page 221, through $d=k$. These require at most $k$ distinct letters. At the last step the source consists of $k+1$ positions but uses only $k$ letters. The range $m_i>=2k$ suffices by page 222. The empty and first moments come from a single unshifted list.

== The upper bound at any precision
Fix a precision $N$ and compute the length of the joint image modulo $t^N$ as a rational rank. For each input row take all tensor products of the following generating lists.
+ For $A$ use one, $t$ times all cluster indicators, and $t^2$ times the individual sheet indicators.
+ For $B$ use all individual sheet indicators.

Include their multiples by $1,t,dots,t^(N-1)$ and take the outputs coefficient by coefficient. This suffices over $QQ$, independently of any relations in the generating lists.

#band[In the transposed map from output positions to the generating indices, each basis vector goes to a combination involving only the letters in its own tuple. Thus both the source and the necessary target use at most $k$ distinct letters.]

Indeed a nonzero contribution from a sheet indicator requires that sheet to appear in the tuple. Discard all remaining target indices with more than $k$ distinct sheet names as they never occur. Cluster indices, powers of $t$, repeated references to the same letter and the finite list tags do not increase the number of letters. This map commutes with injections within clusters. Neither the substitution rule nor the coefficient of any specified output uses the sizes. When comparing two inputs use the very same experiment.

Apply pages 219–220 with bound $k$ on both sides. In the projector count use one variable per distinct letter of an output type. The length is a symmetric polynomial of total degree at most $k$ on the stated range. This holds at every precision and for every prescribed experiment, proving the theorem on page 228 by successive differences of lengths. In particular adaptively selecting later formulas cannot distinguish inputs agreeing on these moments.

== Robustness
Use the construction on page 227 with $k+1$ in place of $k$. All these larger matrix data agree and the action gap can still exceed one. The argument includes arbitrary integral coefficients fixed for each pattern. It uses no bound on their precision.

#pagebreak()
#tag[ADDING THE TRACE DUAL   /   230]
= A two-letter classical reconstruction <dual-bound>
Now also permit an independent input from $t^2 A^(sharp)$, where
$ A^(sharp)= {x in K^E: sum_i x_i f_i in O " for every " f in A}. $
This is the ordinary trace dual of the split order. Use $V=QQ^E$ and let $W subset.eq V$ be the cluster-constant space from page 217. With perpendiculars for the dot product, direct comparison of coefficients gives
$ t^2 A^(sharp)= W^perp + t bold(1)^perp+t^2 B. $
The first term imposes zero sums separately within each cluster. These formulas use the displayed generating lattice on page 229.

#band[*Two letters suffice.* With the trace dual the observations on page 228 recover the multiset of all cluster sizes, at every size and with $k=2$. Hence they determine every action reading in the family. The only orders of the new matrix that are needed are zero and one.]

Use the independent rows $x in B$, $U in A ⊗ B$ and $V' in t^2 A^(sharp) ⊗ B$, writing two-coordinate rows as matrices with their second index the column. For a rational parameter $lambda$ read the image of
$ (t "diag"(x)-U-t V', quad (U_(i i)-lambda t x_i)_i). $
This is permitted. The first output has separate formulas on equal and unequal pairs, the second uses one letter.

At order zero only the constant coefficient of $U$ occurs. The image has dimension $n$. At order one, with the order-zero terms killed, the unknown coefficients range independently over $x in V$, $U in W ⊗ V$, $V' in W^perp ⊗ V$. The first output is onto the space of all matrices. On its kernel $U$ is uniquely obtained by projecting each column of $"diag"(x)$ orthogonally onto $W$.

Projection to $W$ takes the average within each cluster. Thus $U_(i i)=x_i slash m_g$ for $i$ in cluster $g$. It follows that
#band[$ n^2+n - #text[multiplicity of order one]
= sum_(g:1 slash m_g=lambda) m_g. $]
Test $lambda=1 slash j$ for $1<=j<=n$ and divide the answers by $j$. The result counts the clusters of each size, without a supplied partition into clusters.

#pagebreak()
#tag[THE BOUNDARY OF THE COMPARISON   /   231]
= Why the extra operation works
In the previous experiment the dual supplies the missing complement. It converts a question about a dimension into a question about individual diagonal entries of a projector. For a general rational subspace $W$ of $V$ the same construction with $W$ and $W^perp$ recovers the distribution of the diagonal of the orthogonal projector. These are the leverage scores of a matrix with row space $W$. In the cluster family their reciprocals are exactly the cluster sizes.

== One letter still cannot suffice in general
Suppose all $m_i>=3$ and at least two clusters occur. For one distinct letter every nonempty tuple is constant. A tensor input can be observed only by restricting to that diagonal, so it gives the span of coordinatewise products of its factors, shared among all uses. This span at each coefficient is determined by the following five spaces,
$ 0, quad QQ bold(1), quad W, quad W^perp, quad V, $
together with $bold(1)^perp$.

#band[For fixed $r,n$ the resulting arrangements of coefficient spaces are linearly isomorphic, even with the trace dual present. Thus the one-letter matrix observations depend only on $r,n$.]

Indeed constants act as a unit, $W W=W$, $W W^perp=W^perp$ and $W^perp W^perp=V$, where products denote spans. For the last assertion take three distinct letters $i,j,l$ in one cluster. The product of $e_i-e_j$ with $e_i-e_l$ is $e_i$. Also $W bold(1)^perp=V$ since this span contains $bold(1)^perp$ and a vector of nonzero sum. To get the latter multiply a nonconstant cluster indicator by its centered version. All other products follow by inclusion or the unit. Coefficients in the input lattices are independent across degrees, so the coefficient spaces of diagonal products are sums of these spaces, obtained by adding degrees.

Choose a single linear isomorphism fixing the constant and matching
$ V=QQ bold(1) ⊕ (W ∩ bold(1)^perp) ⊕ W^perp $
as an orthogonal direct sum. The dimensions are $1,r-1,n-r$. Apply it coefficientwise to every diagonal output. It respects the allowed linear combinations including repeated uses of the same input. Scalar inputs with no letters give constants and are fixed. Hence all lists agree. Page 224 now witnesses strict insufficiency with one letter. This proves sharpness for recovery in this family.

#pagebreak()
#tag[GEOMETRIC ORIGIN   /   232]
= The same orders on a marked critical level
Are the orders on page 217 compatible with a geometric observation that selects a whole group of sheets? There is a direct realization by one tied critical value of a polynomial. This also describes a boundary of the assertion. The full critical algebra generally has many other sheets.

Use a map $g:E arrow.r {1,dots,r}$ with the desired fiber sizes and distinct rational numbers $1<c_j<2$. Write $P_d (x)=x^3 slash 3-t^(2d)x$. Consider the real polynomial in $r+n$ state variables
$ F=sum_(j=1)^r (1-c_j t^3) P_1 (X_j)
       +sum_(i in E) c_(g(i)) P_2 (Y_i). $
The critical points independently choose $X_j=plus.minus t$ and $Y_i=plus.minus t^2$. They all collide at the origin and are real and simple for small positive $t$. Denote the value on the all-positive section by $h_0$.

#band[Keep the entire critical level of height $h_0+4t^3 slash 3$. It contains exactly $n$ sheets, all of Morse index two. Its evaluation order is $A(m)$.]

Indeed if $J$ and $I$ are the sets of negative choices in the two groups of variables, the change in height divided by $4t^3 slash 3$ is
$ abs(J)+t^3 (sum_(i in I) c_(g(i))- sum_(j in J)c_j). $
For equality to one, $J$ must be a singleton, say $j$. The sum over $I$ must equal $c_j$. This requires exactly one label $i$ with $g(i)=j$, because all summands lie strictly between one and two. This reasoning applies as germs and on a sufficiently small side since the set of choices is finite. The Hessian is diagonal and exactly the two chosen signs give negative entries.

On these $n$ sheets the rows $(t-X_j) slash 2$ are $t$ times the hidden cluster indicators. The rows $(t^2-Y_i) slash 2$ are $t^2$ times the individual indicators. Together with one these generate exactly the stated order since it is closed under products. Thus the projection is selected by a single value of the function itself. No projection choosing particular branches inside that level is needed.

== What is compared
The examples can have the same $n,r$ and the same critical height polynomial on the retained level after subtracting $h_0$. The comparison concerns the integral image on that level. It gives no lower bound when marked coordinates, the defining polynomial or observations on the other critical levels are supplied as additional data.

#pagebreak()
#tag[THE SMALLEST REFINEMENT   /   233]
= A canonical partition of an arbitrary fiber <stable-refinement>
Return to an arbitrary full lattice $L subset.eq O^E$ and a supplied partition $cal(P)$. Call a partition sufficient for the *price minimization* if at the given discount restricting prices to be constant on its blocks always gives the true action, for every count vector constant on its blocks. This is the equality in the comparison theorem on page 169. The condition is independent of the interior placement.

#band[*Canonical refinement.* Among the refinements of $cal(P)$ sufficient for price minimization there is a unique coarsest one. This holds for a given discount and also if sufficiency is required simultaneously at every discount. It can be obtained by successive forced splits.]

At any stage take a regular price $z$ on the current blocks as on page 177. In the face of the permutation polytope exposed by $z$ compute the minimum-norm point $x^*$ of page 178. If it varies within a block, split that block by the distinct coordinates. For a uniform-in-discount result any discount revealing such a split may be used. Stop when no split is possible.

== Every split is forced
Suppose $cal(R)$ refines the current partition and is sufficient at the tested discount. Write $T$ for averaging in its blocks. Then $M(T y)<=M(y)$ for all positive $y$ by page 172. For a point $x$ in the exposed face,
$ (T x) dot y=x dot T y<=M(T y)<=M(y). $
At $y=z$ both inequalities are equalities since $T z=z$. Thus $T x$ lies in the same exposed face. Indeed it is a subgradient of the finite maximum of linear forms at the interior point $z$. Orthogonal averaging strictly reduces norm unless it fixes the point. Consequently $T x^*=x^*$. This proves that every sufficient refinement respects the proposed split.

If a rank inequality fails, the corresponding regular face has a nonconstant minimum-norm point by page 174. Thus termination implies sufficiency. Each step strictly increases the number of blocks. Starting from any choices, the final partition is sufficient and coarser than every sufficient refinement, as asserted. The all-discount test is finite too. Check each polynomial on page 170 for negativity on $(0,1)$ by real root isolation, choosing a rational witness on any negative interval. This procedure assumes the original labelled lattice data.

#pagebreak()
#tag[AN ALTERNATIVE TO MINIMUM-NORM BASES   /   234]
= Refinement by leverage scores
Now take a real residue field, with its ordinary positive definite dot product. For a subspace $W$ in a block $G$ let $P_W$ be orthogonal projection. Write $d_i=(P_W)_(i i)$ for the leverage scores. For a subset $S$ the principal submatrix on $S$ is a positive contraction of rank equal to the dimension of the restriction of $W$ to $S$. Thus
$ sum_(i in S)d_i<=dim W|_S, quad sum_(i in G)d_i=dim W. $
Here $dim W|_S$ means the dimension of the projected space.

#band[Starting with any partition, for each block refine by the joint list of leverage scores of its conditional spaces on page 170. Recompute the spaces after each refinement. At the first stage with no change, block pricing gives the true action for all counts on the final blocks, at all discounts and all interior placements.]

At termination every indicated projector has constant diagonal inside its block. The inequalities above, summed with the positive weights on page 170, give the rank criterion. This also computes readings for the original blocks by giving all their pieces the same counts. This refinement may be finer than the canonical one. For example a subspace can have nonconstant leverage scores even if its matroid is uniform. The flag test depends only on ranks.

== Finding a conditional space and its complement
Let $O=QQ[[t]]$ for exact computation. For any integral precision vector $p$ set
$ D_p="diag"(t^(-p_i)), quad
 R_p="red"(D_p L ∩ B), quad B=O^E. $
Here reduction is modulo $t$ in $B$. The trace dual gives
$ R_p^perp="red"(t D_p^(-1) L^sharp ∩ B). $
To see this, pair the two lattices to get orthogonality. Their dimensions are complementary since the Smith orders before intersection change by $h mapsto 1-h$. The orders at most zero are precisely the ones counted on reduction.

At $p_i=j+ell_h$ on $B_h$, projecting $R_p$ to $B_g$ gives $W_j$ on page 170. Its perpendicular inside that block is obtained by taking the rows of $R_p^perp$ supported there. Thus the two subspaces needed for the projector experiment are both accessible to linear systems if the current blocks can be selected.

#pagebreak()
#tag[SIMULATING THE ACTION   /   235]
= A classical algorithm without sheet names <leverage-simulation>
We make the access hypothesis on page 234 explicit. Supply a full rational lattice $L subset.eq B=QQ[[t]]^E$ with $t^C B subset.eq L$, the integer $C$, and $r$ initial blocks. Use linear measurements as on page 228. The formulas may depend on the initial block of each letter. Allow inputs from $B,L,t^C L^sharp$, including tensoring any one of them with free $B$ factors. Allow simultaneous use of substitutions $t mapsto t^d$ at chosen positive integers $d$ on the separate inputs. A substitution takes the span over $O$ of the substituted rows, keeping the sheet labels matched. The sign of a coefficient and any valuation shift may be chosen by the observer.

#band[*Simulation theorem.* These Smith observations determine every action value with counts constant on the given blocks. If the leverage procedure makes $h$ passes including its last test, it suffices to use at most $h+1$ positions in any input or output tuple, where $h<=n-r$. Stop immediately if all blocks are singletons. For lattices given by independent coefficient spaces no substitutions of the parameter are needed.]

Here $n=abs(E)$. The observer never asks for a coordinate belonging to a named new block. The intermediate diagonal projectors in the proof are linear relations implemented in further queries. Only dimensions are read. The number of equations or size of the substitutions is not bounded by the number of positions.

== How to query a linear relation
Take any system of the permitted linear expressions in independent lattice rows, with equations requiring vanishing modulo specified powers of $t$. The length of the possible values of further expressions at given precisions on solutions is the joint image length minus the image length of the constraint list. Indeed project the joint image to the constraints and take the kernel. Each length is a Smith calculation. Shift the outputs so all requested precisions coincide, then sum the positive parts of the common precision minus the Smith orders. This works also for unequal numbers of positions in different expressions.

We can therefore use a system whose projection onto input and output variables gives the graph of a linear map modulo a chosen precision. Graphs compose by identifying variables. Their sums use the same input with separate auxiliary variables. All intermediate values can be kept as variables in one system. In these constructions a free variable on $d$ positions ranges over $B^(⊗ d)$.

#pagebreak()
#tag[FROM A TEST TO A DIAGONAL OPERATOR   /   236]
= How a new block becomes selectable
A diagonal selector acts on a vector on the sheets by retaining entries in a set and setting the rest to zero. Initially the given blocks have selectors using one position. Suppose the current selectors have graphs modulo $t$ using at most $w$ positions.

== Lifting a graph
To operate modulo $t^D$, replace $t$ by $t^D$ in the entire system for the graph, including its lattice inputs, and multiply all precisions by $D$. This uses no more positions. The decomposition
$ QQ[[t]]=limits(⊕)_(j=0)^(D-1) t^j QQ[[t^D]] $
splits the substituted system into $D$ independent copies of the old one, one for each residue of the exponent. Thus the lifted output applies the rational selector coefficient by coefficient, exactly to the stated precision. Substitution in the lattice generators is essential in this argument.

== Computing one projection
For a precision vector $p$ constant on the current blocks, membership of a residue $v$ in $R_p$ of page 234 is expressed on each block of precision $p_i>=0$ by
$ f_i equiv t^(p_i) v_i mod t^(p_i+1), quad f in L, $
using the lifted selectors and arbitrary representatives of $v$. For $p_i<0$ impose just $v_i=0$ modulo $t$ there. One common row $f$ is used across all blocks. The same construction with $t^C L^sharp$ and precisions $C-1-p_i$ gives $R_p^perp$. Thus membership in $W_j$ and its perpendicular is expressible, with the latter extended by all coordinates outside the chosen block. Split a free residue vector as a sum from these two spaces. The component in $W_j$ is unique by positivity. This gives the graph of its projector.

#band[Add one independent column label to every variable and every equation of this graph, tensoring each input by $B$. Apply the graph to the columns of $"diag"(x)$ and retain the diagonal of the output. This realizes $x_i mapsto (P_(W_j))_(i i) x_i$ using at most $w+1$ positions.]

All input columns in this simultaneous application are independent before the constraints because $B$ is free with its sheet basis. The diagonal insertion requires only equality. The diagonal extraction repeats the same letter in the two positions. Neither operation sums over any new unobserved letter.

#pagebreak()
#tag[TERMINATION   /   237]
= Converting diagonal values into selectors
Each diagonal map constructed on page 236 has rational entries. Test the rank of its difference from $lambda I$ for rational $lambda$ by the graph rule on page 235. The nullity is the multiplicity. Enumerate the rationals without repetitions until these multiplicities sum to $n$. The finitely many entries are now known as a set.

#band[For each distinct value $lambda$ of a diagonal map $D$, the polynomial
$ product_(mu!=lambda) frac(D-mu I,lambda-mu) $
over the other distinct values gives the selector of that level set. Composition and addition of graphs implement it at the same number of positions.]

Intersect the selectors by multiplication, taking all the conditional flags of the pass and all previous block selectors. A rank test gives the size of each resulting block. Thus even the joint refinement can be computed without identifying one of its members by name. A strict pass increases the number of blocks. If it reaches $n$, no final test is needed. Otherwise one final unsuccessful pass gives the bound $h<=n-r$.

== Returning to the scalar
With the final selectors, read the lengths $H_B$ of page 185 for all precision choices in the conductor box by lifting the selectors once more and applying them to an input from $L$. These lengths give all block-shifted Smith lists. By page 234 the price calculation on these blocks is exact for every requested discount. This proves the general simulation. Computing the scalar from the resulting data uses the same finite-dimensional optimization on page 171.

== When no substitution is needed
Suppose that each coefficient of degree $j$ can be chosen independently from a subspace $F_j$, increasing in $j$. A conditional space in block $g$ at level $j$ is obtained by imposing zeros on $F_j$ in precisely the blocks of positive offset and projecting to $g$. For the perpendicular use $F_j^perp$, impose zeros off the union of block $g$ with the positive-offset blocks and project to $g$. This follows by taking the annihilator of the intersection. The two spaces $F_j,F_j^perp$ themselves come from page 234 at common precision $j$, without selectors. Thus all graph operations after these tests use only residues. To get $H_B$ sum the projected ranks at successive levels as on page 214. This completes page 235. #h(1fr) □

The substitution option by itself does not weaken the lower bound on page 228. In its proof only the degrees of the generating rows change. It is the availability of the complementary rows that distinguishes the simulation.

#pagebreak()
#part[XVI   /   Signed tropicalization of a lattice][THE SIGNED COMPARISON   /   238]
= What positive tests measure <signed>
Return to the linear problem on page 97. Let $O=RR[[t]]$, let $v(t)=1$, and let $L subset.eq O^E$ be any row lattice, allowing rank deficiency. For each $x in L$ record the valuation and the sign of the leading coefficient at each coordinate. Record zero as $(infinity,0)$. Write $"sv"(L)$ for this set of signed valuation vectors and $"val"(L)$ for the result of forgetting the signs. We use actual integer orders, with the side $t>0$ understood.

#band[*Signed comparison theorem.* At one fixed interior placement and positive scale the following data determine each other.
+ The scalar readings of every labelled restriction together with the finite family of binary positive tests on page 239.
+ The signed valuation set $"sv"(L)$.

The scalar readings alone are equivalent to $"val"(L)$. The signed set has a unique minimal generating family up to signs for the operation on page 240. Its supports are already determined by the unsigned data.]

For a split real order the scalar readings therefore have a tropical interpretation. The positive tests recover the missing orientations. Keeping even the actual leading coefficients can leave continuous parameters in the integral action, as shown on pages 245–248.

== Context and conventions
For the unsigned construction see Y. Elmaazouz, #link("https://arxiv.org/pdf/2512.12127#page=4")[*How to Tropicalize a non-Archimedean Lattice*], Theorems 1.10 and 1.12. We use his entropy differences and identify exactly which supports are indispensable. For the sign interpretation of initial spaces compare J. A. Olarte, F. Rincón and B. Smith, #link("https://arxiv.org/pdf/2612.01369#page=19")[*The Topology of Real Tropical Linear Spaces*], Theorem 3.14. Here we keep the lattice over the valuation ring. Passing to the fraction field span can erase all the information for a full lattice.

The proofs below use the ordinary exchange of bases and linear algebra over the residue field. The tensor input is the equivalence of scalar readings with the entropy table and the strict membership test of page 103.

#pagebreak()
#tag[CONDITIONAL MINIMA   /   239]
= The finite list of probes
Use the least valuations $delta(S)$ of maximal minors on $S$, with $infinity$ for dependent columns. The argument of Theorem B still recovers this table. If a proper subset is dependent so is $S$. Otherwise $S$ has rank at least $abs(S)-1$, and the inverse on page 102 works unchanged, with zero last term in the dependent case. A zero singleton has reading zero. The forward formula is on page 101.

For independent $J$ let $M_J$ consist of rows of $L$ vanishing on $J$. For $i$ outside $J$ put
$ m_i (J)=delta(J i)-delta(J), $
using juxtaposition for adjoining labels. This is the minimum order of coordinate $i$ in $M_J$, by projecting onto $J i$ and deleting the last coordinate. It is infinite exactly for a forced zero. Include $J$ itself among the forced zeros. Call the resulting set $F$ and put $D=E without F$. Thus $F$ is a flat of the column matroid. Only $F$ matters for $M_J$ and the minima. One can choose any basis $J$ of $F$.

#band[*Selection rule.* Keep a flat with $D != emptyset$ exactly when for every distinct $i,j in D$,
$ delta(J i j)>delta(J)+m_i (J)+m_j (J). $
The rule is vacuous on a singleton complement.]

Normalize the coordinates on $D$ by dividing by $t^(m_i (J))$. The reductions of $M_J$ give a real subspace with no zero coordinate functional. Its rank on a pair is one exactly under the displayed inequality. Indeed the normalized pair has determinant order equal to the difference of the two sides, allowing infinity. Thus the rule selects precisely the one-dimensional reductions.

== One bit relative to a reference label
Choose $i in D$. For each other $j in D$, on $J i j$ adjoin $t^(m_i+1)e_i$ and $t^(m_j+1)e_j$. This gives a full lattice. Ask whether for some real $z>0$ a further row
$ t^(m_i)e_i+z t^(m_j)e_j $
leaves its reading unchanged. By Theorem C the answer is yes exactly when the two coordinates have the same sign on the normalized line. This quantifier is a feasibility test as on page 123.

#pagebreak()
#tag[SIGNED GENERATORS   /   240]
= The operations and the inverse
For each selected flat choose $g_F in M_J$ attaining all finite minima. Such a row exists since the normalized line has no zero coordinate. Its signed valuation is determined up to simultaneous reversal by page 239. It has zero set $F$.

We allow three operations on these vectors.
+ Reverse all finite signs at once.
+ Increase every finite valuation by the same nonnegative integer.
+ Take a coordinatewise minimum of finitely many such vectors, requiring agreement of all signs attaining the finite minimum at each coordinate. Use that common sign in the result. An empty minimum is the zero vector in signed notation.

Each operation preserves realizability. For the last, add the corresponding rows. At a finite minimum the leading terms cannot cancel.

#band[*Generation.* Every signed valuation in $L$ is such a minimum of at most $abs(E)$ shifted, possibly reversed generators. Conversely, every generating set with these operations must include each displayed vector up to reversal.]

Here is the necessity. To produce the signed valuation of $g_F$, every term must vanish on $F$. A term attaining a finite minimum has shift zero, since that coordinate is already minimal under the zero constraints. Its normalized reduction is nonzero on the line of page 239. Hence it attains *all* minima and has the required signs up to reversal. The same argument applies without signs.

== Recovering the observations
The signed set itself gives the minima under every list of zero constraints. For each coordinate ordering of a subset, add these successive minima while imposing zero on all preceding labels. This recovers $delta$ by telescoping, stopping at infinity for dependence. Signs on the selected lines are read directly. This proves both inverse assertions of page 238 once generation is established. For the unsigned forward assertion one can forget signs in the generation proof. Conversely arbitrary unsigned minima are realizable since generic real multipliers avoid cancellation simultaneously in all coordinates.

#pagebreak()
#tag[INITIAL SPACES   /   241]
= An entropy minimizer gives a basis
Prescribe the exact zero set $Z$ of a row to be represented, and let $I$ be a column basis of $Z$. Then $Z$ is a flat. On $D=E without Z$ specify finite nonnegative integer orders $a_i$. Form the initial space
$ W(a)= { (t^(-a_i) x_i mod t)_(i in D) : x in M_I, v(x_i)>=a_i " on " D }. $
For $B subset.eq D$ minimize
$ delta(I union B)-sum_(i in B) a_i, $
and among minimizers maximize $abs(B)$. Such $I union B$ is independent since the empty choice has finite cost.

#band[The resulting sets $B$ are exactly the coordinate bases of $W(a)$, meaning projection to $B$ is an isomorphism. For each $i in B$, the fundamental vector with coordinate $i$ equal to one and all other basis coordinates zero is supplied up to scaling by one selected generator.]

Fix a maximizing minimizer and let $J=I union (B without {i})$. Comparing to deletion and exchange gives
$ m_i (J)<=a_i, quad
 m_j (J)-m_i (J)>=a_j-a_i quad (j in D without B). $
Choose a maximal independent superset $K$ of $J$ keeping $m_i (K)=m_i (J)$. Coordinate minima can only increase. For every other coordinate outside the flat of $K$, the inequality on page 239 for its pair with $i$ is strict by maximality. Thus on the normalized reduction every such coordinate is proportional to $i$, and this flat is selected.

Multiply its chosen row by $t^(a_i-m_i (J))$. It satisfies all the bounds and gives the desired nonzero coordinate at $i$, vanishing on the other basis coordinates even before reduction. These rows give surjectivity. To see injectivity, if all leading entries on $B$ vanish, subtract multiples of the rows by coefficients divisible by $t$ to make those entries exactly zero. At each outside $j$ the remaining coordinate then has order at least $m_j (I union B)>a_j$ by the maximal cardinality condition.

#pagebreak()
#tag[ORIENTATIONS   /   242]
= Recovering every sign vector
If the fundamental vector for $i$ has a nonzero entry at $j$ outside $B$, equality must hold in the exchange inequality on page 241. Thus every exchange leading to a new basis gives another minimizer of the same size. All coordinate bases are connected by exchanges, by successively replacing coordinates using a nonsingular minor. This proves the assertion about bases.

For any vector in $W(a)$ with minimal nonempty support the subspace on that support is a line. Indeed two independent vectors there would allow cancellation of a coordinate. The coordinate functionals outside its support therefore have rank $dim W(a)-1$. Complete an independent set of those by a coordinate in the support. This makes the line fundamental for the resulting basis. Hence each such sign vector is available from a selected generator.

#band[Every vector of a real subspace is a sum of minimal support vectors conforming to its signs, with no more summands than its support size.]

For a nonzero vector $w$ choose a nonzero vector conforming to $w$ with smallest support. Here conforming means zero off the support and the same sign wherever nonzero. If a vector in the subspace had strictly smaller nonempty support contained in this chosen one, move along it in a direction that reaches a first vanishing coordinate. This gives a nonzero conforming vector of smaller support. Thus the chosen vector has minimal support without sign constraints. Subtract its largest nonnegative multiple preserving conformity of the remainder. The support drops. Iterate.

Apply this to the reduction of an actual row with orders $a_i$ and zeros $Z$. Shift the generators as on page 241 and choose their overall signs. The minima agree in sign wherever they tie, and every required coordinate is attained. This proves generation and the signed comparison theorem. #h(1fr) □

== Keeping the positive witness
Allow both signs in the probe and record the unique successful signed coefficient. Then each selected line is known numerically. Pages 241–242 recover the full linear spaces $W(a)$ by using the same lifted basis rows. Conversely these spaces with arbitrary zero constraints contain the normalized lines on page 239. The sign version recovers exactly the covectors of all these real initial spaces, in oriented matroid terminology.

#pagebreak()
#tag[SIZE OF THE TESTS   /   243]
= How many labels and how many lines?
Let $r$ denote the column rank and $n=abs(E)$. Given the unsigned table, a probe on page 239 uses at most $min(n,r+1)$ labels. Indeed a proper flat has a basis of size at most $r-1$. The number of binary answers requested by that construction is $sum_F (abs(E without F)-1)$ over selected flats.

#band[The label bound is sharp in general. For full lattices it is sharp even among orders with a common residue field when $n>=3$.]

First let $1<=r<n$. Take a constant real matrix all of whose maximal minors are nonzero, for example a Vandermonde matrix on distinct positive nodes. Every projection to at most $r$ labels is full over $O$. On $r+1$ labels there is a unique relation on the constant rows, with every coefficient nonzero. Reversing one column changes the sign patterns since vanishing of all but two coordinates detects the relative sign of the relation coefficients. Every unsigned reading stays the same.

For full rank choose a hyperplane $W$ of $RR^n$ with normal $rho$ of full support, $sum rho_i=0$, and use
$ A=O bold(1)+t (O ⊗ W)+t^2 O^n. $
This is an order under coordinate multiplication. Every proper projection consists of rows congruent to a constant modulo $t$. On the full set the Smith list is $0,1,...,1,2$. The coefficient space at order one is $W$. Its signs determine those of $rho$ up to reversal. One can change this sign pattern while keeping the sum condition, proving sharpness.

== The number of generators
At the opposite extreme, evaluate the powers of a single coordinate on the positions $t u_i$ with distinct constants $u_i$. Then $delta(S)=binom(abs(S),2)$, and the difference in the test on page 239 is one on every pair. All $2^n-1$ proper subsets are selected. Even the unsigned generation rule needs that many vectors. This statement concerns generation by nonnegative shifts and minima. It gives no lower bound on the size of a formula describing these vectors.

#pagebreak()
#tag[LOCAL SIGN TESTS   /   244]
= Two useful forms of the positive test <coefftest>
In full rank there is a shorter description of the bit on page 239. Put $S=J i j$, $d_i=delta(S)-delta(S without {i})$, and similarly for $j$. Suppose
$ gamma=delta(S)-delta(J)-m_i (J)-m_j (J)>0. $
The normalized pair in the proof on page 239 projects onto each copy of $O$ and has colength $gamma$. Hence it has the form
$ {(u,v) : v equiv xi u mod t^gamma}, quad xi in O^times. $
Indeed lift one in the first coordinate and use the supported second-coordinate kernel. Thus $d_i=m_i+gamma$ and $d_j=m_j+gamma$.

#band[The row $t^(d_i-1)e_i+z t^(d_j-1)e_j$ belongs to $L_S$ for exactly one real number $z$, the residue of $xi$. In particular the same bit can be obtained without the two preliminary rows.]

This also describes the conductor relation on a pair of labels when the entire projected order need not be Gorenstein. If $gamma=0$ the normalized pair is full and the earlier selection rule does not need this bit.

== Leading differences at a common label
Suppose now $L$ is an order containing constants on real sheets that meet at the center. Put $c_(i k)=delta({i,k})$. The functional
$ ell_(i k)(f)=[t^(c_(i k))](f_i-f_k) $
is nonzero and factors through the cotangent space of the special algebra, by the product rule. For a pair $i,j$ with common reference $k$ use page 239 with $J={k}$. Then $m_i=c_(i k)$ and $m_j=c_(j k)$. Indeed one subtracts $f_k$ from all three coordinates.

The inequality of page 239 says exactly that $ell_(i k), ell_(j k)$ are proportional. In that case the bit compares their signs. Thus the table with positive tests records both parallelism and the relative orientation of leading differences. In coordinates these functionals are the first nonzero vectors of the differences of the two positions, evaluated by linear forms. Higher Taylor terms cannot affect them since the positions tend to zero.

#pagebreak()
#tag[SPARSE ROWS   /   245]
= A stronger observation and its limit
Suppose that for every projection we can append one specified integral row with at most $k$ nonzero coordinates. Read the entire scalar table after this addition. Allow every such row, with arbitrary power series entries. Different queries start again from the original lattice. At support two this includes all the signs in the comparison theorem.

#band[*Sharp support bound.* On $n>=3$ labels, rows supported on at most $n-1$ entries determine any full order containing constants. For every $1<=k<=n-2$ there are distinct labelled critical orders indistinguishable by all these queries of size $k$, even on every stationary order $P_s$ separately.]

The upper bound follows by subtracting the first entry times the unit row in any membership test. There is no assertion of finitely many queries for arbitrary power series.

== What an oracle of support $k$ knows
For disjoint $J,S$ put
$ L_(J,S)={x_S:x in L, x_J=0}. $
The exact observations for a full lattice amount to the colength table and all these projected contractions for $abs(S)<=k$. Indeed append the trial row on $J union S$, with zeros on $J$, and apply Theorem C. Conversely for a given trial row and any projection, membership of all its multiples by powers of $t$ gives the colength drop by page 103. Thus all augmented scalar readings follow by Theorem B.

For $k=2$ this records complete conditional congruences like the one on page 244. Even knowing them to every available order can miss the effect of a simultaneous cancellation on three or more entries.

== A family from critical points
Let $x_i=t u_i (t)$ with the $u_i (0)$ distinct and real. Use the primitive of $product_i (x-x_i)$ as a potential. The local gradient quotient is precisely $O[x] slash product_i (x-x_i)$ and the ordinary order is $A=O[(x_i)_i]$. All sheets are real and simple off zero. Its stationary orders will provide the lower bound and a more precise description of what the queries recover.

#pagebreak()
#tag[INTERPOLATION FLAGS   /   246]
= What a sparse observation sees on a flag
Consider a basis matrix of a full lattice, with rows
$ t^(d_j) V_j (t), quad 1<=j<=n, quad d_1<=dots<=d_n. $
For each $j$ suppose the first $j$ rows of $V(0)$ have every maximal minor nonzero. Then $delta(S)=sum_(j<=abs(S)) d_j$.

For $a=abs(J)$ and $b=abs(S)$ in the contraction of page 245, pivot on $J$ using the first $a$ rows. On the unscaled matrix subtract their combinations to clear $J$ from all lower rows. These are permissible operations on the scaled rows, since the exponents are nondecreasing. The next $b$ cleared rows, restricted to $S$ and multiplied by their original powers of $t$, form a basis of $L_(J,S)$. Indeed their unscaled square matrix is invertible by the minor on $J union S$. Later rows have no smaller exponent and are redundant.

#band[Suppose $d_2,...,d_n$ are consecutive integers and the first basis row is the unit. For $k>=2$, keeping the unscaled matrix modulo $t^(k-1)$ fixes every query of support at most $k$.]

When $a>=1$ the cleared unscaled rows agree modulo that power because the pivot uses a unit minor. The changes after scaling are divisible by $t^(d_(a+b))$ for $b<=k$, so the projected lattice is unchanged. For $a=0$ the first row is fixed and use the same estimate starting with row two. Empty projections require no test. For $k=1$ the single-coordinate contractions always depend just on the exponents.

== The stationary basis
Set $H(X)=product_i (X-u_i (t))$. For $P_s$ on page 245 take the unit and, for $1<=j<=n-1$, the rows
$ t^(n s+j) (integral_0^(u_i (t)) X^(j-1) H(X)^s thin d X)_i. $
The derivative of a qualifying primitive must be divisible by $product_i (x-x_i)^s$ by monic division, since it is so over the fraction field. Integrating the successive monomials times this product gives the stated rows, up to the irrelevant constant. The next page verifies that higher powers are unnecessary.

#pagebreak()
#tag[AN EXACT TRUNCATION   /   247]
= The missing coefficients for one variable
The unscaled matrix on page 246 is invertible at zero. Indeed a linear combination of the corresponding polynomials vanishing at every $u_i (0)$ has zeros of order at least $s+1$ there. Its degree is at most $n s+n-1$, forcing zero. Hence the displayed lattice contains $t^(n s+n-1) O^n$, covering the remaining integral terms.

For each prefix there is at least one nonzero maximal minor. Permuting the distinct positions shows that each prescribed minor is nonzero generically. Work outside the countable union of the zero sets for all $s$ and all prefixes. This fixes the leading positions alone. One may normalize two of them to zero and one, since affine changes preserve all the prefix spaces by substitution in the integral.

#band[*Exact result on these configurations.* For $2<=k<=n-1$ the total data of page 245, including all the stationary orders separately, are equivalent to the image of $A$ modulo $t^k O^n$.]

Indeed equality of the data gives equality of the orders on every $k+1$ labels by the upper bound on page 245. Given another generator $y=(y_i)$, interpolate it on a fixed set of $k$ labels by an integral polynomial $Q$ in $x$ of degree less than $k$, using monic division. On each extra label the simultaneous integral interpolant differs by a multiple of the product of the $k$ linear factors, hence by zero modulo $t^k$ on evaluation. Thus $y in A+t^k O^n$ and the reverse inclusion holds in the same way.

Conversely if the images agree, choose $Q$ with $y=Q(x) mod t^k$. The derivative $Q'(0)$ is a unit since every difference has order one. The inverse function theorem makes $Q(x)$ another generator of $A$. The stationary orders are intrinsic by page 293. After this change the unscaled rows on page 246 agree modulo $t^(k-1)$, which proves equality of the data. The generic prefix condition persists since the first directions have only undergone an affine change. #h(1fr) □

== Four sheets
For instance start with $x=t u$ on four labels and change it to $t u+t^2 u^3$, using coordinatewise powers. The two orders agree modulo $t^2$ but differ at the next level since $u^3$ is independent of $bold(1),u,u^2$. All two-entry queries agree. A row supported on three labels separates them. Take the new generator and subtract its first entry on all four coordinates. It belongs to the new order and fails the old membership test by Theorem C.

#pagebreak()
#tag[THE LOST PARAMETERS   /   248]
= Continuous ambiguity at every lower support
Use $2<=k<=n-2$ and fix generic leading positions $u_i$. For each $j=k,...,n-2$ take a complement $C_j$ to the span of $bold(1),u,...,u^j$ in $RR^n$. Use the generator
$ x=t u+sum_(j=k)^(n-2)t^j v_j, quad v_j in C_j. $

#band[All the observations of support $k$ agree on this family of dimension $binom(n-k,2)$. Distinct parameters give distinct labelled orders.]

At the first differing coefficient, of degree $j$, the leading difference cannot lie in the order of either generator. Indeed the initial space at uniform order $j$ is the span of the powers through $j$ by the basis on page 246 with $s=0$. Membership would contradict the chosen complement. The dimension is $sum_(j=k)^(n-2)(n-j-1)$. For $k=1$ even the leading configuration can vary modulo affine equivalence, since all single-coordinate contractions are fixed by page 246. This completes the sharp support bound.

== Why the truncation statement needs a hypothesis
For $n>=4$ let $u$ have distinct entries, $W="span"(bold(1),u,...,u^(n-2))$ and $v=u^(n-1)$, with powers taken coordinatewise. Consider
$ A_c=O bold(1)+O(t u+c t^2 v)+t^2 (O ⊗ W)+t^3 O^n. $
These are orders since $u^2 in W$. They differ already modulo $t^3$. The full exponents are zero, one, $n-3$ copies of two and a three by the Vandermonde basis. Every proper projection is independent of $c$ since $W$ projects surjectively there. In the full lattice, a row with two specified zeros must have zero constant and linear terms. Membership then requires only its quadratic coefficient to be in $W$. Thus even support $n-2$ cannot generally recover the reduction modulo $t^3$.

== Reproducibility
#raw("foundation/signed_lattice.py") decodes signs from the table and the binary answers. #raw("check_signed.py") compares 2099 initial spaces with direct coefficient elimination. #raw("check_sparse_probes.py") checks 7224 projected contractions in ranks three through six at orders zero to two, and verifies the separate family $A_c$.

#pagebreak()
#tag[REVERSING THE DISK   /   249]
= A sign change detected by unsigned data
Let $L^-$ be obtained by $t mapsto -t$. Every scalar restriction reading is unchanged. On signed valuations the operation multiplies the sign of a finite coordinate of value $a$ by $(-1)^a$. The unsigned table can tell us whether this changes the signed *set*.

#band[*Reversal test.* The signed sets differ exactly when some independent $J$ and two labels $i,j$ outside its closure satisfy
$ delta(J i j)+delta(J)>delta(J i)+delta(J j), $
$ delta(J i) equiv.not delta(J j) mod 2. $
The least number of labels in a projection witnessing the difference is the minimum of $abs(J)+2$ over the successful tests.]

Indeed on that pair the leading coefficient ratio on page 239 changes sign. Conversely, if the two sets differ on a projection, apply the signed comparison theorem to that projection. Some bit on a selected line must change. Its two finite orders have different parity. The colengths involved are precisely those of the original lattice on the named subsets. This proves both assertions.

Equivalently every selected generator on the full set must have constant parity on its support for invariance. Each sign vector of a minimal generator must return to itself up to reversal, by uniqueness on page 240.

== Other roots of unity
For the initial *linear spaces* with zero constraints the same test works over $CC$ with congruence modulo $d$ for rotation by a primitive $d$th root of unity. A successful pair gives a changed line. If every test fails, the selected normalized lines agree. The lifted bases on page 241 recover the same initial spaces. The proof of that basis statement only uses linear algebra over the residue field.

The criterion need not recognize equality of the full integral orders. In the four-point example on page 247 take $t u+t^2 u^3$ and its reversal. All conditional orders on each support are constant. Yet after negating the second generator to align the first directions, the quadratic coefficients differ by $2u^3$, outside the span of $bold(1),u,u^2$. In the statistics chapter a prescribed even height mark removes this ambiguity for the real $D_n$ inverse.

#pagebreak()
#tag[DUALITY OF THE PROBES   /   250]
= Comparing two complementary tests
Return to a full real order $A$ with invertible trace dual, with every sheet through the same real point. Identify its dual by the ordinary dot product on the split algebra. Write $A^"∨"=lambda A$, $lambda_i=t^(-c_i) L_i$ with $L_i$ a unit, as on page 122. In particular $c_i$ is the deletion cost on the full set.

Fix $i,j$ and split the other labels as $J$ and $K$. For $T=J,K$ put
$ gamma_T=delta(T i j)+delta(T)-delta(T i)-delta(T j). $
When positive, write $xi_T$ for the unit modulo $t^(gamma_T)$ in the normalized pair on page 244, taking $i$ first and $j$ second.

#band[*Complementary test identity.*
$ gamma_J=gamma_K=gamma, quad
 L_i/L_j equiv -xi_J xi_K mod t^gamma quad (gamma>0). $]

Indeed for a subset $S$ and its complement $S'$ one has
$ delta(S)=delta(S')-delta(E)+sum_(a in S)c_a. $
The projection of the dual is the dual of the lattice of rows supported on $S$, considered inside its coordinate space. A functional there extends to $A$ since the quotient is the free module $A_(S')$. The supported lattice has colength $delta(E)-delta(S')$. Taking the determinant order of the projected dual gives the identity. It implies equality of the two differences and
$ m_i (J)+m_i (K)=c_i-gamma, $
with the analogous formula for $j$.

In $M_J$ lift a normalized pair with first entry one, and do the same in $M_K$. The product is supported on the pair. Taking its dot product with $lambda$ gives an integral result, since $A$ is an order. Multiplication by $t^gamma$ now gives the congruence. #h(1fr) □

On a gradient scheme the ratio on the left is the ratio of inverse Hessian determinants after removal of their orders. Thus two smaller projected tests can give a sign relation at the full conductor, and even several leading coefficients if the actual pair congruences are known.

#pagebreak()
#tag[REDUCING THE NUMBER OF LABELS   /   251]
= A graph on the sheets
Give the full scalar table and allow the binary tests on at most $k$ labels. Join $i$ and $j$ if the other labels can be split into $J,K$ with $gamma_J>0$, $abs(J)+2<=k$ and $abs(K)+2<=k$. The graph is read from the scalar table alone.

#band[If the graph is connected, the tests recover all relative signs of the trace dual. For $k>=ceil((n+2)/2)$, $n=abs(E)$, they then recover the whole signed valuation set.]

Use a spanning tree and page 250 for the first assertion. For any pair of complementary tests, at least one now uses at most $k$ labels. The identity supplies the other sign whenever the difference is positive. This includes every bit on page 239.

== A uniform flag
Suppose the hypotheses of page 246 hold with strictly increasing exponents. For $abs(J)=j$ each difference $gamma_J=d_(j+2)-d_(j+1)$ is positive. The graph is complete at the displayed bound. More generally for uniform projected lists, any strict step admitting both sizes gives the complete graph.

One can also see the complementary minor rule directly in a uniform flag of a self-dual order. Let $U_j$ be the real span of the first $j$ unscaled leading rows. The full conductors are all $c=d_n$, and the complement identity gives $d_i+d_(n+1-i)=c$. Pairing any of the first $j$ rows with any of the first $n-j$ gives total weight below $c$, using strict increase. The negative-order coefficient in the trace must vanish. Thus
$ U_j^perp=op("diag")(L_i (0)) U_(n-j). $
In this last argument it already suffices that the ordered leading rows are independent and the exponents strictly increasing with the stated symmetry. Uniformity of all the projected lists follows if the initial maximal minors through rank $floor(n/2)$ are nonzero. Indeed the complementary minors of a subspace and its orthogonal complement agree up to a common factor and the permutation signs. This cuts down the checks in the exceptional height inverse in the statistics chapter.

#pagebreak()
#tag[SMALL PROJECTIONS   /   252]
= How much of the scalar table suffices?
Keep the assumptions of page 250, with $n>=3$. Put $r=floor((n-1)/2)$ and $k=n-r$. Thus $k$ is just over half the number of labels. The arguments about colengths and ideals also hold over the complex disk.

#band[The projected colengths through size $k$ determine *all* the projected colengths. In particular the graph on page 251 can be used without any initial scalar readings on larger sets.]

Write $D=delta(E)$. For every $r$-set $T$ we know
$ b_T=delta(E without T)-delta(T)=D-sum_(i in T)c_i. $
The average of $b_T$ is $(1-2r/n)D$ since $sum c_i=2D$. This gives $D$. A single exchange in $T$ gives any desired difference $c_i-c_j$, so their sum determines all $c_i$. For each larger set now apply page 250 to its complement. For odd $n$, $k$ is one less than the graph bound for the signed problem.

== Seeing the graph in the special algebra
Write $R=A slash t A$, $I_T=ker(R arrow.r A_T slash t A_T)$. These are ideals of codimension $abs(T)$. The sequences of projections stay exact after reduction since the projected orders are free. In particular $M_T slash t M_T=I_T$.

#band[For $i,j$ outside $J$, one has $gamma_J>0$ exactly when $I_(J i)=I_(J j)$.]

Indeed the two leading coordinate maps on page 239 are nonzero linear forms on $I_J$. Their kernels are $I_(J i)$ and $I_(J j)$, respectively. For instance, a row in $M_J$ with $i$-coordinate divisible by $t^(m_i (J)+1)$ can be made zero there by subtracting an element of $t M_J$. Proportionality is exactly the asserted equality.

Also $I_(E without T)$ is the annihilator of $I_T$. Their product vanishes by lifting to disjoint supports. The dimensions then suffice, since pairing by $lambda$ on products in $A$ reduces to a perfect pairing on $R$. The statistics chapter uses the equality test at six critical points.

== Sharpness for orders with invertible dual
On distinct constants $u_i$ take the rows $t^(d_j) u^(j-1)$, $1<=j<=n$. With $h=floor(n/2)$ use first the list $0,2,...,2,4$, then the list
$ 0, quad 2 " repeated " h-1, quad (3 " if odd"), quad
 4 " repeated " h-1, quad 6. $
Both give orders. In the second, products of two weight-two rows have degree at most $2h-2$, and those of weights two and three at most $2h-1$ when $n$ is odd. Both have dual $lambda A$ with $lambda_i=t^(-d_n) slash product_(j!=i)(u_i-u_j)$. Indeed products below total weight $d_n$ have degree at most $n-2$ by symmetry of the lists. Interpolation kills their weighted sum, and determinants give equality. The first $h$ entries agree, so Vandermonde minors give equal tables through $h$. The next entries differ.

#pagebreak()
#part[XVII   /   Recognizing gradient orders][THE INVERSE PROBLEM   /   253]
= Can this order come from a gradient? <recognition>
An integral action gives an order. For a flat family of critical points there must also be a single potential generating all the equations. Theorem Q tests this by a determinant on the space of marks. Here we give a scalar criterion with no mark supplied, on a specified class of orders. The critical points in Part XII motivate the class. The converse starts without any equations.

On the real or complex analytic disk let $A subset.eq O^n$ be a full order. Put
$ n=r+2>=5, quad a in ZZ_(>0), quad b=r a/2 in ZZ, quad p=floor(r/2). $
Assume every projected Smith list is the prefix of the corresponding length of the following sorted multiset
$ 0,a,2a,dots,r a quad "with one additional" b. $
These are hypotheses on the ordinary table by Theorem B. For orders with invertible trace dual they can be checked through $floor(n/2)+1$ labels by page 252. Set
$ P=ker(d\:A arrow.r Omega^1_(A slash O)), quad d_* = 2b+a. $
Write $e$ for the second Smith exponent of $P$ in $O^n$, the least order of a pair difference among its rows. Indeed the unit row reduces two-column determinants to differences.

#band[*Recognition theorem.* One has $e>=d_*$. Equality holds exactly when $A$ is the critical order of an analytic potential over the disk. In that case the central type after splitting is $D_n$. Among $h in P$, precisely the marks with
$ min_(i!=j) v(h_i-h_j)=d_* $
generate the critical ideal by stationary lifting in minimal coordinates.]

One full scalar reading of $P$ at a suitable positive scale suffices for the test, with an explicit gap on page 258. Its classical counterpart is a first difference in the kernel of relative differentiation. Pages 259–260 give a formula and a potential in integral coordinates. In contrast, the entire signed valuation set of $A$ can agree between positive and negative instances, even with all initial linear spaces retained.

== Relation to the classical recognition problem
For complex homogeneous maps compare #link("https://arxiv.org/pdf/1203.5549#page=6")[Isaev and Kruzhilin, Remark 2.1 and §3]. They extract the equations by linear algebra and solve for an invertible matrix making a form closed in their reconstruction procedure. The input here is an entire order over a disk. Even when the algebra at zero is already a Milnor algebra, compatibility in the parameter imposes further conditions.

#pagebreak()
#tag[THE FLAG OF LEADING SPACES   /   254]
= Two possibilities for the first extra row
Let $U_j$ be the residue space of $t^(-j)(A inter t^j O^n)$ in the split coordinates. The dimension is the number of exponents through $j$ and $U_i U_j subset.eq U_(i+j)$. Write $V_l (u)$ for the values of polynomials of degree at most $l$ on a vector $u$ of residue constants. We use coordinatewise powers.

Take $x in A$ with leading row $t^a u$ independent of the unit. All $u_i$ are distinct. Indeed $U_a$ has dimension two and projects onto each pair by the pair hypothesis. The same argument shows that $U_b$ projects onto any $p+2$ labels. For detail, choose a row basis with the given exponents and independent normalized reductions by Smith reduction. At a strict step the minors of least order through that step use exactly the prefix of this basis. The assumed colengths make their leading minors nonzero.

Take $y$ with leading row $t^b v$ completing $V_p (u)$ to $U_b$. Both $V_(p+1)(u)$ and $u v$ lie in $U_(a+b)$, of dimension $p+3$.

#band[After translations and rescaling, the leading pair can be taken as
$ (u,u^(p+1)) quad "or" quad (u,1/u), $
with no zero position in the second case.]

Indeed if $v in V_(p+1)(u)$ subtract the lower powers and rescale. Subtraction of $u^j$ here uses $t^(b-a j) x^j$. Otherwise
$ (u-c)v=Q(u), quad deg Q<=p+1. $
If $c$ were a position, $Q(c)=0$ and $v$ would agree with a polynomial of degree at most $p$ on the other $n-1>=p+2$ labels. This contradicts the projection property. Divide by $u-c$, remove the polynomial part and normalize the nonzero remainder. Translate $x$ by $-t^a c$.

In the reciprocal case the rows $1,x,dots,x^r,y$ form an integral basis. Their leading vectors are independent by multiplying by $u$ and using Vandermonde. Their weights sum to the colength, which proves the basis assertion. Both this argument and the next one apply to actual analytic rows with arbitrary higher coefficients.

#pagebreak()
#tag[INTEGRAL COORDINATES   /   255]
= Presentations on the disk
For reciprocal leading directions expand $x y$ in the preceding basis as $L(x)+c y$, with $deg L<=r$. Every term in that expansion has order at least $a+b$, by independence of normalized leading rows. At exactly that order the product is the unit vector after scaling, so $v(c)>a$, and $L(c)$ has order $a+b$. Replace $x$ by $x-c$ and $y$ by
$ y-(L(x)-L(c)) slash (x-c) $
using the old $x$. The correction to $y$ has order greater than $b$. Rescale by a unit to obtain
$ x_i=t^a u_i (t), quad y_i=t^b slash u_i (t), quad u_i (0)=u_i. $
Define $H(Z)=product_i (1-Z slash u_i (t))$ with coefficients $H_j$. Put
$ C=t^(a+b), quad B=t^b H_1, quad
 D(x)=sum_(j=2)^n t^(2b-(j-2)a) H_j x^(j-2). $

#band[The ideal of the reciprocal order is generated by
$ G=x y-C, quad L=y^2+B y+D(x). $]

They vanish on every sheet. At zero their quotient has $x y=0$ and $y^2=-H_n (0)x^r$, of length $r+2$. Analytic finiteness and Nakayama give at most $n$ module generators over the disk, so the surjection onto the free order of rank $n$ is an isomorphism.

== Polynomial leading directions
For even $r=2p$ the rows $x^j,x^j y$ for $0<=j<=p$ are a basis by the same leading determinant argument. For odd $r=2p+1$ the space $U_((p+1)a)$ has dimension $p+3$. It equals $U_(b+a)$ and contains $u v=u^(p+2)$. Take a row $z$ with leading term $t^((p+1)a) u^(p+2)$. Then $x^j,x^j z$ for $0<=j<=p$, together with $y$, are a basis. In both cases the first expression
$ t^((p+1)a-b)y-x^(p+1) $
has order strictly above $(p+1)a$. Subtract its basis expansion to get an exact relation with this lowest weighted part, using weights $1,a,b,(p+1)a$ on $t,x,y,z$ and omitting $z$ in even rank.

#pagebreak()
#tag[THE LEADING HEIGHT   /   256]
= Which low weights can be stationary?
Every class in $P$ lifts to a stationary function in the generators just constructed. Indeed, for any ideal of relations, vanishing of the relative differential says that the gradient of a lift is a combination of gradients of relations on the scheme. Subtract that combination of relations as on page 292. This existence argument needs no complete intersection assumption. Also $P$ has full rank since the relative differentials are torsion over the disk.

Remove terms in $t$ alone. Let $f$ be the lowest weighted part of a nonzero stationary lift, with $t=1$ in that part, and denote its weight by $l$. Assume $l<=d_*$. Taking the lowest equations on the sheets gives
$ nabla f(u_i,v_i)=0 $
with $u_i^(p+2)$ included in the odd polynomial case. In that case $f_z$ has weight at most $p a$, hence is a polynomial in the first variable of degree at most $p$. It vanishes identically. So in all cases, using $3b>d_*$, we have
$ f=(lambda X+mu) Y^2+R(X)Y+Q(X), $
$ deg R<=p+1, quad deg Q<=r+1. $

== Polynomial case
Substitution into $f_Y$ gives $2(lambda X+mu)X^(p+1)+R(X)$. Its degree is at most $p+2<n$, so it vanishes identically. Thus $lambda=0$ and $R=-2mu X^(p+1)$. Now $f_X$ gives
$ Q'(X)-2mu (p+1) X^(2p+1)=0 $
again identically by the degree. For $r=2p$ this is impossible since $deg Q'<=r$, forcing $f$ to be constant. For $r=2p+1$ the only possibility has $l=d_*$ and
$ f=mu (Y-X^(p+1))^2 $
up to a constant. Its values coincide.

#band[Every stationary mark in the polynomial case has all its differences of order strictly greater than $d_*$.]

Moreover, no stationary lift generates the ideal. All its derivatives have weight above $(p+1)a$. For even $r$ use $l>d_*$ and for odd $r$ observe that even the term at $d_*$ is independent of $z$. This contradicts the exact relation on page 255 if the derivatives generate.

#pagebreak()
#tag[THE RECIPROCAL CASE   /   257]
= A sharp threshold for generation
Continue the test on page 256 with $v_i=1/u_i$. Multiplication by $X$ in the equation for $f_Y$ gives
$ 2(lambda X+mu)+X R(X)=0 $
identically by degree. Hence $mu=0$, $R=-2lambda$. In $f_X$ multiply by $X^2$. A polynomial of degree at most $r+2=n$ vanishes on the $n$ distinct nodes. Thus
$ lambda+X^2 Q'(X)=lambda H(X)|_(t=0). $
Here $lambda!=0$ since $f$ is nonconstant. The term $X Y^2$ forces $l=d_*$. In particular $H_1 (0)=0$.

The values of $f$ cannot all coincide. Otherwise $X(Q(X)-c)-lambda$ would have a double root at each $u_i$ for the common value $c$, by differentiation along $Y=1/X$. The polynomial has degree at most $n$ and nonzero constant. This proves that the least order of the differences is $d_*$ whenever this term occurs.

#band[For the actual lift $F$, this leading term occurs precisely when its two derivatives generate $(G,L)$ on page 255.]

Indeed at the origin the two equations have independent quadratic parts in the central variables, $x y$ and $y^2$. In the central function the coefficient of $x y^2$ is $lambda$, and smaller weights have vanished. Thus the quadratic parts of its derivatives are $lambda y^2$ and $2lambda x y$ plus a possible multiple of $y^2$ in the second. This proves generation by Nakayama and proves the converse since without that coefficient the first derivative has zero quadratic part. The central leading form is
$ lambda (x y^2+H_n (0) x^(r+1) slash (r+1)). $
It has type $D_n$. The basis $1,x,dots,x^r,y$ has weights below $d_*$. For $F_u=f_0+u H$ with this principal form and higher remainder $H$, write $I_q$ for terms of weight at least $q$. For $q>d_*$,
$ I_q subset.eq sum_i I_(q-d_*+w_i) partial_i F_u+I_(q+1) $
by homogeneous reduction, with state weights $w_i$. Iterate until the last ideal lies in $(x,y)I_(d_*+1)$. Nakayama expresses $H$ by the derivatives with coefficients vanishing at zero. Their negative flow removes $H$, working locally in $u$ along $[0,1]$.

== Independence of the presentation
A minimal set of generators of the special maximal ideal lifts to analytic coordinates in any minimal presentation by the inverse function theorem. A redundant generator can be replaced by its difference from an expression in those coordinates. Its equation is then obtained by adding a square. Thus a gradient realization would give one in the presentations used here, by splitting and adding squares. The reciprocal presentation is minimal. This completes the proof on page 253. #h(1fr) □

#pagebreak()
#tag[ONE FULL READING   /   258]
= Measuring the first nonconstant exponent
Let $M subset.eq O^n$ be any full order whose sheets meet, $n>=2$, with second Smith exponent $e>=1$. At the midpoint choose $q=exp(-2s)<1/(n-1)$. Denote the reading on the whole set by $Z$.

#band[*A scalar estimate without symmetry.*
$ q^e <= Z^2/n-1 <= (n-1)q^e. $
The intervals for the possible integers $e$ are disjoint.]

The upper bound uses uniform probabilities on page 102, with every exponent except the first at least $e$. For the lower bound take any trial and put $m=min p_i$. The first summand in that formula is $1/m$. Take a pair $i,j$ of colength $e$. The second summand is at least $q^e m slash (p_i p_j)$, so the first two together are at least
$ 1/m + 4 q^e m slash (1-(n-2)m)^2. $
This function is convex on $0<m<=1/n$, for instance by the power series of the second term. At the right endpoint its derivative is $n^2 ((n-1)q^e-1)<0$. Its minimum is therefore $n(1+q^e)$. Take the infimum over trials. #h(1fr) □

== Recognizing a gradient order
For $M=P$ from page 253, use $q=1/(2(n-1))$. The normalized excess $Z^2/n-1$ is at least $q^(d_*)$ in the gradient case and at most $q^(d_*)/2$ otherwise. This permits absolute error strictly below $q^(d_*)/4$ on that excess. The error tolerance can be exponentially small in the order of contact.

The ordinary table is an input to the recognition theorem. The additional reading is on a different order constructed from the action, without choosing a potential. In classical terms one may compute $P$ by relative differentiation, subtract the first coordinate of each basis row from all its entries and take the minimum valuation. This gives the same decision. A direct query about an arbitrary mark in $A$ would also have to test membership in $P$.

== Checking the two tests
#raw("foundation/recognition.py") takes a proposed monomial basis and verifies the leading minors and closure under multiplication. It eliminates derivative columns of the first jets to read $e$. To span the jets it uses all products of two basis monomials, with or without one further coordinate factor. Indeed the multiplication relations present the algebra and their products by basis elements suffice modulo the square of the ideal.

#raw("check_recognition.py") compares 98 such calculations with the formulas on pages 260 and 263. It checks the gradient identity symbolically and tests the signed search on 672 examples through rank 25.

#pagebreak()
#tag[AN EXPLICIT POTENTIAL   /   259]
= A coefficient test for the reciprocal case
Use page 255 and let $D_j$ denote the coefficients of $D(x)$.

#band[*Integral criterion.* The reciprocal order admits a potential exactly when
$ B in (C,D_1), quad "equivalently" quad
 H_1 in (t^a,t^(b-a)H_3). $
For $n>=6$ this just means $sum_i 1/u_i (t) equiv 0 mod t^a$.]

To prove necessity write the two derivatives of a stationary lift as
$ F_x=A L+M G, quad F_y=N L+T G. $
Evaluate the mixed derivative identity at $x=y=0$ over the whole disk, writing $alpha=A(0,0)$ and $gamma=N(0,0)$ with the parameter suppressed. Since $D_0$ is divisible by $C$, we have
$ alpha B equiv gamma D_1 mod C. $
Generation requires $alpha$ a unit by the quadratic parts on page 257. This proves necessity including the term at rank five.

== A construction also allowing a nonunit
Choose $alpha,gamma,phi in O$ with $alpha B+phi C=gamma D_1$. Write
$ W=gamma (D-D_0-D_1 x)-phi B x^2/2. $
With zero integration constants put
$ F=&(alpha x+phi x^2/2)(y^2+B y)-2alpha C y \
 &+integral (alpha+phi x)D(x) thin d x \
 &+gamma (y^3/3+B y^2/2+D_0 y)+W y-C integral (W'(x) slash x) thin d x. $
The integrals are polynomials since $x^2$ divides $W$. Direct differentiation gives
$ F_x=(alpha+phi x)L+(W'(x) slash x)G, $
$ F_y=gamma L+(2alpha+phi x)G. $
At the origin the coefficient of $G$ in the first equation vanishes since $D_2$ and $B$ vanish. For the stated criterion take $alpha=1$. The matrix determinant at the origin is two, proving sufficiency. One can also insert the least possible power of $t$ for $alpha$ to study the first stationary exponent.

#pagebreak()
#tag[LOSS OF PRECISION   /   260]
= The exact first stationary exponent
Keep the reciprocal presentation. With $v(0)=infinity$, put
$ m=min(a,b-a), quad
 h=max(0,min(a,b-a+v(H_3))-v(H_1)). $
Thus $t^h$ is the smallest power that works as $alpha$ on page 259.

#band[For every analytic reciprocal family,
$ e=2b+a+min(h,m). $
In rank five the term $H_3$ can affect the threshold itself.]

For a stationary lift of first weight $l<d_*+m$, the analysis on page 257 still applies. Indeed $l<3b$ and $l<2b+2a$. In the equation for $f_Y$ the polynomial $R$ may now have degree up to $p+2$ but $p+3<n$ in odd rank, and the old bound $p+1$ holds in even rank. The degree of $Q$ stays at most $r+1$. Thus the term $x y^2$ has coefficient of order $l-d_*$. Comparing the coefficient of $y^2$ at $x=0$ in $F_x=A L+M G$ identifies it with $alpha$ modulo $(B,C,D_0)$, all of order at least $b$. The congruence of page 259 shows $l-d_*>=h$. This proves the lower bound.

For the reverse bound let $g=min(h,m)$ and take $alpha=t^h$. If $h<=m$, choose any solution for the other two coefficients on page 259. If $h>m$ then $n=5$ and $v(B)+m<min(v(C),v(D_1))$. In this case instead take $gamma=1$, $phi=0$, $alpha=D_1 slash B$. This has order above $m$.

The three contributions to $F$ from $alpha,gamma,phi$ start at weights at least $d_*+v(alpha),3b, d_*+a$, respectively. At weight $d_*+g$ the gradient restricted to $X Y=1$ after setting $t=1$ is nonzero as a pair of rational functions. In the first case its first component contains $(1+c X) H(X)|_(t=0) slash X^2$ for some $c$, by page 259. In the second case use the second component with coefficient one. The leading values cannot all agree. Otherwise the restriction minus a constant, multiplied by $X^3$, has $n$ double roots and degree at most $n+3<2n$. If identically zero, the transverse derivative also vanishes identically, as verified on page 261.

#pagebreak()
#tag[WHAT THE SIGNS CAN DECIDE   /   261]
= Compatibility with a gradient order
To finish page 260, if the leading polynomial minus a constant vanishes on $X Y=1$, divide it by $X Y-1$. The quotient has weight at most $b+g<=a+b$, using highest weights with $t$ set to one. It vanishes at every node by stationarity. On the hyperbola its exponents in $X$ run from at least $-1$ to at most $p+1$ since $a<b$. Multiplication by $X$ gives degree at most $p+2<n$. So the quotient also vanishes identically on the hyperbola, contradicting the nonzero gradient there. #h(1fr) □

== The signed classification over the real disk
Assume the ordinary table on page 253. The signed triple observations recover the order of the $u_i$ up to reversal by page 244. Choose one of the two orders. Orient each maximal minor below by listing its columns in that order.

#band[With that order fixed, there are exactly $n$ signed valuation sets. One is realized by polynomial leading directions or a reciprocal pole outside the positions. The other $n-1$ correspond to an interior gap for the pole. Precisely the latter sets are compatible with a gradient realization.]

In the bases on pages 254–255 order the rows by increasing weight, placing $x^p$ before $y$ in a tie. On the polynomial side each leading prefix is a Vandermonde matrix. In the reciprocal case the prefixes through size $p+1$ are the same. Every later leading prefix of size $j$ has determinant, up to a common sign for that size,
$ product_(i in S) (1/u_i) product_(i<l " in " S) (u_l-u_i) $
on a $j$-set $S$, by moving the reciprocal row and multiplying the columns by their nodes. Thus only the side of the pole can matter. Indeed all conditional differences are successive exponent gaps. At a strict step after $j$ rows, the binary answers on $j+1$ labels are ratios of the two $j$-minors with a common ordered prefix of $j-1$ columns, by expanding the cofactor relation after setting the prefix entries to zero in the leading space, as on page 244. The answers and the colengths give the whole signed set by page 238.

#pagebreak()
#tag[SHARP SIGNED TESTS   /   262]
= One binary answer after sorting
For two labels $i,k$ choose any other $p+1$ labels $J$. The step after $p+2$ rows is strict. Compare $i,k$ in $J i k$ by page 244. Use as reference the answer for polynomial leading directions. It is positive precisely when an even number of elements of $J$ lie strictly between $i$ and $k$, by the Vandermonde formula.

#band[Disagreement with the reference means the pole lies strictly between $i,k$. Using the two extremes therefore decides compatibility with a gradient order in one bit. It takes exactly $ceil(log_2 n)$ bits in the worst case to recover the whole signed set after sorting.]

An interval of gaps is tested by its endpoints. Number the internal gaps consecutively and place the outside case last. Successively test the first half of the remaining list, rounding down. The $n$ possibilities give the matching lower bound. A reciprocal gradient needs nodes on both sides of zero by page 257. Conversely put a pole in any specified internal gap by translating fixed distinct real positions so that the reciprocal sum is zero. This is possible by the endpoint limits on page 395. Use constant nodes and page 259. All claims on page 261 follow.

== The number of labels is also sharp
On fixed distinct constants $u_i$, take the polynomial rows of pages 254–255 with exactly the indicated powers of $t$ and of $u$, with no higher terms. They form an order. Indeed these are consecutive powers of $u$ with the weights on page 253. Products up to degree $n-1$ have at least the prescribed weight, and beyond that degree they have weight at least $2b$. The symmetric weights give invertible dual as on page 252. In even rank the special algebra is $k[x,y] slash (x^(p+1), y^2)$ after translating the nodes to have sum zero. This follows by reducing $u^(2p+2)$ by the polynomial of the nodes. In particular these are complete intersections, by lifting the two special relations and comparing ranks.

Compare with a reciprocal gradient on the same positions translated as above. Every projection through $p+2$ labels agrees *integrally*. The rows below weight $b$ are weighted polynomial evaluations unchanged in span by translation, and at weight $b$ every such projection is full. Even all ordinary scalar readings agree. The polynomial signed data exclude every gradient by the test on the extremes.

#pagebreak()
#tag[THE POLYNOMIAL CASE   /   263]
= The opposite endpoint of the range
There is also an exact formula for the order with polynomial leading directions. Keep the notation of pages 253–256. In this case put $U=x slash t^a$, $V=y slash t^b$ and, in odd rank, $W=z slash t^((p+1)a)$. These are integral position vectors in the normalization.

#band[In the polynomial case $e=d_*+m$ where $m=min(a,b-a)$. Thus in the entire class on page 253 we have
$ d_*<=e<=d_*+m. $
Every integer in this interval occurs.]

We prove the lower bound by removing the initial terms of a stationary polynomial or series without changing its values, apart from constants. Suppose its first weight $l$ is less than $d_*+m$. This is at most $3b$, so only quadratic terms in $Y,Z$ are possible. In even rank the proof on page 256 is unchanged. Indeed $l<(2p+2)a$ leaves the same bounds on $R,Q$ and the coefficient of $Y^2$. There is no such nonconstant term.

== The additional coordinate in odd rank
Now $l<(2p+3)a$. In the scaled polynomial $f$, write $A(X),B(X),C(X)$ for the coefficients of $Y^2,Y Z,Z^2$. They have degrees at most one, one and zero respectively. The linear coefficients of $Y,Z$ have degrees at most $p+2,p+1$, and the pure polynomial degree is at most $2p+2$.

The equations $f_Y=f_Z=0$ on $Y=X^(p+1)$, $Z=X^(p+2)$ hold identically by degree, using all $n=2p+3$ nodes. The top powers first force $B$ constant and then $C=0$. Now $f_X$ on the graph has degree at most $2p+2$ so it too vanishes identically. The restriction is constant.

Expanding about the graph therefore gives, up to constants,
$ A(X)(Y-X^(p+1))^2+B(Y-X^(p+1))(Z-X^(p+2)). $
The pure polynomial degree bound forces the coefficient of $X$ in $A$ to be $-B$. Hence the only terms to remove are a square and a product of two relations.

#pagebreak()
#tag[LIFTING THE TWO RELATIONS   /   264]
= Exact stationarity in the extra coordinates
Denote the polynomial relation at the end of page 255 by $G$. For odd rank, expand $x y$ in the same basis to get a second exact relation $K$ of initial part $x y-t^(a/2)z$. This follows since the scaled product has leading vector $u^(p+2)$. The two terms at the end of page 263 lift to multiples of $G^2,G K$. Their weights are $d_*$ and $d_*+a/2$. When present in $f$ they fit the weight $l$, as seen from $X^(2p+2)$ and $X^(p+2)Y$, respectively. Multiply by the corresponding powers of $t$ and subtract. Products of relations have zero value and zero derivative on the sheets. This increases $l$ and proves the lower bound in finitely many steps.

== Attainment for $n>=6$
Write $d=d_*+a=n a$. In even rank first take $F^0$ with $F^0_y=x G$, integrating in $y$ with zero constant. This has weight at least $d$, with leading part at $t=1$
$ X Y^2/2-X^(p+2) Y. $

In odd rank $K=(x-c)y-N(x)z-R(x)$ with $v(c)>a$ and $N(0)$ of order $a/2$ with leading coefficient one. Replace $y$ by
$ y-(N(x)-N(c))z slash (x-c). $
The change preserves all leading terms. Now $K_z=-N(c)$ is constant in the states. Also $G_y$ is a series in $t$ alone of order $a/2$ with leading coefficient one, by the basis expansion on page 255.

#band[Take $F^0$ by integrating the compatible equations
$ F^0_y=x K, quad F^0_z=x (K_z slash G_y) G. $]

The ratio is a unit. Compatibility follows by taking the two cross derivatives. Set the integration term in $x$ alone to zero. The first weight is $d$ and the polynomial there at $t=1$ is
$ X^2 Y^2/2-X Y Z+X^(p+2) Z. $
These constructions use exact relations, so all derivatives except possibly the first already vanish on the actual analytic sheets.

#pagebreak()
#tag[THE LAST INTERPOLATION   /   265]
= Correcting the first derivative
For $n>=6$, $F^0_x$ has values of order at least $d-a=(n-1)a$. Interpolate their negatives in $x$ alone at the $n$ positions. This polynomial of degree at most $n-1$ has weight at least $(n-1)a$. Indeed divide the values by $t^((n-1)a)$ and use the unit Vandermonde determinant on $U$. Undoing the scaling is integral. Add its primitive in $x$ to $F^0$.

On the leading graph the restriction at weight $d$ has degree $n+1$ with leading coefficient $-1/2$ in even rank or $1/2$ in odd rank by page 264. The correction has degree at most $n$. The derivative vanishes at all nodes, so the values cannot coincide by the double root count. This proves attainment.

== The earlier threshold at five
Write $a=2c$ and use weights $2,3,4$ on $X,Y,Z$ in units of $c$. Translate the leading nodes to sum zero, keeping the graph $Y=X^2,Z=X^3$ by triangular adjustments of $y,z$ with lower powers and powers of $t$. Start with
$ f=X Y Z-Y^3/3-Z^2/2+Q(X), quad
 Q'(X)=product_i (X-u_i)-X^5. $
This has weight at most nine since $deg Q<=4$. Its gradient vanishes at the leading nodes and its restriction has degree six, so its values do not coincide.

#band[It suffices to correct this polynomial to a stationary one at the normalized positions $U,V,W$ by terms vanishing at $t=0$, using monomials of weight at most nine and one monomial of weight ten with coefficient divisible by $t^c$.]

Indeed substitute $x slash t^(2c), y slash t^(3c), z slash t^(4c)$ and multiply by $t^(9c)$. All coefficients are then integral, the derivatives vanish on the sheets and the first differences occur at $9c=d_*+m$.

Consider the three derivative columns in blocks of five evaluations each. On the leading nodes the following monomials of weight at most nine give rank fourteen. We list them on the next page together with the final column needed for the correction.

#pagebreak()
#tag[A LIFT AT FIVE   /   266]
= One missing derivative direction
Use the following fourteen polynomials at the five leading points. In the first two blocks of derivatives they give all directions, with zero third block, by the first two rows of this list.
$ X,X^2,X^3,X^4,X Y^2-2 X^3 Y, $
$ Y,X Y,X^2 Y,X^3 Y,Y^3, $
$ Z,X Z,X^2 Z,Z^2. $
Indeed the fifth polynomial has first derivative $-5X^4$ and second derivative zero on the graph. The last four give third derivatives spanning powers through degree three. Adjoin $Y^2 Z$, of weight ten, to obtain $X^4$ there. This gives a unit determinant for the fifteen derivative vectors at $U,V,W$.

Solve with these columns to cancel the derivatives of $f$ on page 265. All corrections vanish at zero. The last coefficient is divisible by $t^c$. To see this, reduce modulo $t^c$ and consider just the third block. The derivative $f_Z= X Y-Z$ belongs there to the span of $1,U,V,W$ since $U V$ lies in that span modulo $t^c$ by the order basis $1,x,y,z,x z$. The same is true of $U^2$. More precisely the $x z$ term has weight $6c$, and these products have weights $5c$ and $4c$. Independence of the normalized basis excludes any lower coefficients. Thus $1,U,U^2,W$ span these same four directions modulo $t^c$, by reduction at zero. The last coefficient vanishes modulo $t^c$ as asserted. #h(1fr) □

== All intermediate exponents
In every rank take reciprocal constants $v_i=1/u_i$ distinct, nonzero and summing to zero. At rank five require $H_3!=0$, for instance take $1,2,3,4,-10$ for the $v_i$. Vary one $v_i$ by $t^l$ for $l>=1$. Then $e=d_*+max(0,m-l)$ by page 260. A sufficiently small nonzero constant variation gives the upper endpoint.

All perturbations with $l>=1$ preserve every signed projection and even all initial linear spaces. Indeed a conditional sign or ratio is needed only at a strict step, where the two leading minors on page 261 compute the actual residue ratio. Apply page 242. Thus if $m>=2$ those data can miss the existence of a potential even for complete intersections with the same special algebra.

#pagebreak()
#part[XVIII   /   From small projections back to the action][THE MARKED INVERSE   /   267]
= An inverse in every dimension <ordinary>
Consider an analytic potential on a disk. Remove the nonsingular quadratic directions, retaining their ranks. In $k>=2$ residual variables assume the first homogeneous part at the central point has degree $d>=3$ and its gradient has no nonzero complex zero. The central germ may have higher terms. Put
$ n=(d-1)^k, quad L=k(d-2). $
On the chosen side let all $n$ critical sheets be real and simple. Use common splitting units with parameter $t$. Assume all ordinary pair colengths equal one integer $s>0$.

Give the ordinary scalar readings on labelled projections through a size cutoff. At a positive conditional difference retain also the actual successful real coefficient of page 244, with either sign. For heights subtract the first label's height throughout. Use the marked values over the same splitting as the order.

#band[*Reconstruction theorem.* The sharp label cutoff is $k+2$. With this cutoff the following assertions hold.
+ The height coefficients through order $d s$ determine every Morse index and the central homogeneous part up to linear equivalence.
+ The heights modulo $t^T$ recover the entire integral evaluation action with its labels, where
$ T=(L+d-1)s. $
+ The complete height germs recover the analytic right class over the original base, up to a parameter-dependent additive term.]

In the band the observations on the indicated projections are always supplied. The sharpness for the indices persists even with the full labelled height germs, all integral projections through $k+1$ and the entire scalar tables at every separate stationary order. Page 273 gives a separate sharpness result for height precision in recovering the order.

== The geometric meaning of the data
The first observations give the affine configuration at the common separation scale. One linear system gives a polynomial with these positions as its simple critical points and the assigned leading heights. Higher coefficients are then determined successively modulo coordinate changes. The proof uses the stationary order on page 292 to describe exactly which choices of higher heights give the same integral action.

#pagebreak()
#tag[WHY ONE SCALE SUFFICES   /   268]
= A homogeneous tangent cone
Translate the critical branch at the first label to zero on the splitting disk and subtract its value. Let $f$ be the central homogeneous part of degree $d$. Its partial derivatives form a homogeneous regular sequence. Their quotient has Hilbert series
$ (1+z+dots+z^(d-2))^k, $
of total dimension $n$ and last degree $L$. The same representatives give a basis at the central germ with higher terms. Reduce one degree at a time up to $L$. For the rest $frak(m)^(L+1) subset.eq (nabla F_0)+frak(m)^(L+2)$ by the same reduction, so Nakayama gives spanning. For independence, cancellations of the first terms of the partials are generated by the Koszul relations. Lift these relations on the full partials to increase the order of the coefficients until the lowest degree in question is reached. Nakayama and flatness lift the basis over the disk.

== Detecting the scale from the critical points
Write $c_alpha (t)$ for the coefficients in the translated function. Take the smallest ratio
$ r=min_(2<=abs(alpha)<d) nu(c_alpha) slash (d-abs(alpha)). $
The minimum is finite since the branch is simple away from zero. Scale the variables by $t^r$ and divide the function by $t^(d r)$ after ramification. On bounded sets the limiting polynomial $P$ has top part $f$, a nonzero lower term and a critical point at zero. No critical sheet escapes to infinity in these units. Otherwise at its smaller position order the gradient of $f$ alone would have to vanish on a nonzero vector.

#band[The polynomial $P$ has another critical point. Hence $r=s$ and the limiting positions are all distinct.]

Suppose zero were its only critical point over $CC$. Its local length would be $n$ by reduction with the highest parts of the derivatives. Thus $H(z,w)=w^d P(z slash w)$ is a family of isolated singularities of constant Milnor number at zero. By the #link("https://arxiv.org/pdf/1202.5177#page=2")[Lê–Saito–Teissier criterion, as stated by Plénat and Trotman] the ratio $abs(H_w) slash norm(nabla_z H)$ tends to zero. Along $z=w u$ it is constant for any noncritical $u$, forcing $d P(u)=u dot nabla P(u)$. This contradicts the lower term. All the critical positions of $P$ are accounted for by the sheets by conservation of local length. This proves the assertion.

#pagebreak()
#tag[THE FIRST OBSERVATIONS   /   269]
= An affine configuration from the probes
Write $u_i$ for the distinct limiting critical points on page 268. They span the affine space. Indeed the gradient ideal of $P$ is radical, and contains no nonzero polynomial of degree below $d-1$. Here and below reduction by the highest parts has the following degree property. A polynomial of degree at most $h$ vanishing at the points is in the gradient ideal with multipliers of degree at most $h-d+1$. Cancel any excess highest degrees in a presentation by lifting homogeneous Koszul relations. This terminates by decreasing degree.

A subset of $j$ labels has colength at least $(j-1)s$, with equality exactly when it is affinely independent. Subtract one column in each minor. Equality can use just the unit and linear functions, and is attained by them precisely with this independence.

#band[Choose one affine basis, using the colengths. At most $k(n-k-1)$ numerical coefficients on $k+2$ labels recover the configuration up to a common affine change.]

Take the basis to zero and the $k$ coordinate vectors. For another label replace one of the latter by this label. Its corresponding coordinate is zero if the new set is dependent. Otherwise it is the ratio of the new oriented simplex determinant to the old. These leading determinants come from the unit and all linear rows. On their union any full minor must use at least one row of weight at least $2s$ after the linear rows. Thus the conditional difference is at least $s$. In scaled coordinates take the affine form vanishing on the $k$ shared moving vertices, one at the old vertex. Its coefficients are integral by independence. Multiply it by $t^s$ to lift it. Its two remaining values after division by $t^s$ give the pair on page 244, with residue ratio as claimed.

== First heights
The values of $P$ at these positions are the coefficients of the centered heights at order $d s$. They are not all equal. If they were, the difference from this constant would be an affine field applied to $P$, by the degree property. Differentiating at the simple critical points forces the field to vanish there. It must be zero since they span. Hence the first separation order of the heights is exactly $d s$.

In particular if only this class of germs is specified, the ratio of the first height order to the pair order gives $d$ and the rank gives $k$. In a fixed number of state variables the split quadratic ranks already give $k$.

#pagebreak()
#tag[INTERPOLATING A POTENTIAL   /   270]
= The leading polynomial and its Hessians
Seek a polynomial $P$ of degree at most $d$ with all the assigned values and zero first derivatives at the recovered positions. The linear system is consistent by page 268. A difference of solutions vanishes at all the positions, so it is $V dot nabla P$ with $V$ affine. At each position its gradient is the invertible Hessian times the value of $V$. Thus $V$ is zero as on page 269.

#band[The unique solution determines the central form by its homogeneous part of degree $d$. The negative ranks of its Hessians, plus the negative rank removed by splitting, give the actual indices.]

The state scaling has a positive factor on the chosen parameter side. The scaled Hessians are nonsingular at zero and their inertia is constant there. This proves the first assertion of page 267. It uses only the real coefficients and an elementary interpolation problem once the configuration has been measured.

== The full lattice in the same coordinates
Take a homogeneous basis modulo the partials of the central form, with degrees $e_1<=dots<=e_n$. On the original disk it gives evaluation rows
$ t^(s e_j) V_j (t) $
in coordinates with the first point translated to zero. The matrix $V(0)$ is invertible by reduction at the distinct positions. Its columns are labelled as in the original problem. In particular
$ c=L s $
is the largest Smith order and $t^c O^n$ is contained in the order. Each individual conductor also equals $c$, by the inverse Hessian determinant on page 122.

The top degree occurs once. The other leading rows have a normal vector with all coordinates nonzero. Indeed take the leading terms of the inverse Hessian determinants after multiplication by $t^c$. They pair to zero with every row of smaller weight by integrality of the trace pairing. Thus every proper projection contains $t^((L-1)s)$ times its entire normalization, using those $n-1$ rows. This gain of one homogeneous degree will matter for sharpness.

#pagebreak()
#tag[THE HIGHER COEFFICIENTS   /   271]
= A finite reconstruction of the order
Work on the splitting disk. In the scaled variables the potential, after centering its heights, has the form
$ P(z)+sum_(q>=1) t^q P_q (z), quad deg P_q<=d+floor(q slash s). $
The bound follows from undoing the scaling. An affine change in the scaled variables lifts integrally, with the translation multiplied by $t^s$. Fix the affine coordinates on page 269 once.

#band[At step $q$ compute the critical heights of the polynomial already constructed through degree $q-1$ in $t$. On the $n$ positions $u_i$ interpolate the missing height coefficients of order $q$ in scaled units by a polynomial $P_q$ of the displayed degree. *Any* solution works.]

To prove this, suppose the true potential has been matched through the previous step by an analytic state change. Since the scaled critical points are simple they lift by the implicit function theorem. Changing the next coefficient by $R$ changes the corresponding height coefficients exactly by $R(u_i)$, since the first derivatives vanish. This gives consistency. A discrepancy vanishing on the positions is
$ V(z) dot nabla P(z), quad deg V<=1+floor(q slash s) $
by page 269. Correct it by a state change $z mapsto z plus.minus t^q V(z)$. In the unscaled variables each correction term of degree $m$ has a factor $t^(q+s-s m)$ of nonnegative order. The state derivative at the total origin is the identity. Thus the correction is analytic, and future steps still satisfy the degree condition.

== The stopping rule
Run this for $q<(L-1)s$, omitting zero. The normalized positions now agree with the true positions in the new coordinates modulo $t^((L-1)s)$. Undoing the scale gives agreement modulo $t^c$ with $c=L s$. The candidate polynomial in the original variables has the same central form of degree $d$ and the same leading positions, so its order too contains $t^c O^n$. Evaluating the coordinates themselves in the two orders proves equality. No infinite composition of coordinate changes is used. The highest height coefficient requested has original order $d s+(L-1)s-1=T-1$.

#pagebreak()
#tag[THE FIBERS OF RECONSTRUCTION   /   272]
= Exactly which height changes are invisible?
Keep the leading configuration in one affine frame and the heights through order $d s$. Write $A$ for the order at one given height vector $h$, and
$ P_A=ker(d\:A arrow.r Omega^1_(A slash O)). $
The following comparison is on the splitting disk. Constants may be restored in the height vectors.

#band[Within these leading data, a second height vector $h'$ gives the same labelled integral action if and only if
$ h'-h in P_A. $
Every such stationary change agreeing through order $d s$ occurs.]

Necessity is immediate by page 292. For sufficiency lift the stationary difference to an analytic function on the original state space with gradient zero on the same sheets, using Theorem O. In its expansion with weights one on $t$ and $s$ on the states there can be no nonzero term of weight at most $d s$. Indeed set $t=1$ in the first nonzero part of such a weight. Its values and all state derivatives vanish on the $u_i$, contradicting uniqueness on page 270. Use the centered state coordinates of the reconstruction for this argument.

Add this lift to the original potential. The central homogeneous part is unchanged, the marked positions are all stationary, and the central length is still $n$. Hence these points account for the whole gradient order. This realizes $h'$. Any other family with the same leading data and these heights has exactly this order by page 271. This proves both assertions.

== Why the full height germs give analytic equivalence
In comparing families over a common base we now have equality of labelled lattices on the splitting disk. The deck action on the labels is already visible. Subtract the centroid of the positions in the original variables, which is analytic on the base by the trace. If the base parameter is $t^e$, a rotation by an $e$th root $zeta$ multiplies all the centered leading positions by $zeta^s$. These positions are distinct, so the permutation is determined in any affine frame. Conjugation fixes the labels since all the series are real on the chosen side. Theorem L now gives the required analytic equivalence on the original disk.

#pagebreak()
#tag[SHARPNESS OF THE HEIGHT PRECISION   /   273]
= One last coefficient can be necessary
At the scaled polynomial $P$ of page 270 put $J=det D^2 P$. On the unscaled order the first stationary conductor $d_i (1)$ satisfies
$ (L+d-2)s<=d_i (1)<=T. $
Indeed the Hessian is $t^((d-2)s)$ times an invertible matrix, and differentiating its determinant in state variables costs at most another $s$ in the logarithmic derivative of page 295. Equality at the top holds exactly where $nabla J(u_i)!=0$.

Such a position always exists. If all these derivatives vanished, the polynomial
$ J-(z dot nabla J) slash L $
of degree below $L$ would give the same values as $J$. But the first $n-1$ rows on page 270 are orthogonal to $(1 slash J(u_i))_i$, whereas the values of $J$ give a pairing of $n$.

#band[If $T-1>d s$, the precision on page 271 is sharp at *every* leading configuration. Even every proper integral projection and every numerical coefficient test on the full set can be kept the same.]

Work on the splitting disk as base. At a label with top conductor change its height by $t^(T-1)$, leaving all other heights fixed. To see existence, on the scaled disk vary $P$ or the actual scaled potential by coefficients of a basis of degrees at most $L$ from page 270. The value derivative is invertible. Thus the prescribed change is obtained with coefficients divisible by $t^q$, $q=(L-1)s-1$. Undoing the scaling is integral since $d s+q-L s=(d-1)s-1>0$.

By page 272 the action changes. Yet each original position changes only at order $s+q=c-1$ or higher. Every proper projection agrees by the last paragraph on page 270. On the full set the colength is unchanged and each probe compares two proper minors, or equivalently uses the leading trace-dual ratios on page 250, unchanged because the leading Hessians agree. This proves sharpness. When $T-1=d s$ there is no additional precision beyond the initial height data.

#pagebreak()
#tag[THE LABEL LOWER BOUND   /   274]
= A real pair with the same first height
We prepare a configuration with two different Morse indices at equal height. We need the further condition that *every* $k+1$ positions be affinely independent. For $k=d-1=2$ we will instead give a separate cubic argument on page 278.

#band[For $k>=2,d>=3$ outside that exception there is a polynomial of degree $d$ with smooth projective top part, all $n$ critical points real and simple, two marked points of equal value and different indices, and the stated affine independence.]

For a starting example at $d=3,k>=3$ sum the cubics $a_i (x_i^3/3-x_i)$ with positive $a_i$, $a_1=a_2+a_3$. Take the first three critical coordinates to be $(-1,1,1)$ and $(1,-1,-1)$ respectively, keeping the other signs positive. These two values coincide and the numbers of negative directions are one and two.

For $d>=4$ use a sum of univariate polynomials of degree $d$ with simple real critical points. In one variable take two minima of unequal values. In a second take a maximum and a minimum and rescale by a positive factor so the height differences cancel. All other coordinates can be held the same. The projective top is smooth. For the minima use the derivative
$ (x^2-1)(x-b) product_(j=2)^(d-3) (1-x slash j), quad -1<b<1. $
The minima at $plus.minus 1$ have equal value precisely for the mean of $x$ on this interval with weight $(1-x^2) product_j (1-x slash j)$. Use any other $b$ here.

== The system with two marks
By an affine change and subtraction of a constant, fix the two points at $P=0$ and $Q=e_1$ with value zero. Consider the complex vector space of polynomials of degree at most $d$ with vanishing values and gradients at $P,Q$. Restrict to the open set with smooth projective top and simple critical points. The other $n-2$ points form a finite étale cover. Finiteness follows by homogeneous reduction or projective closure using the top derivatives, and the Jacobian test gives étaleness.

The example gives a nonempty real open subset where every point is real and the two specified indices persist. We will show that the monodromy on the remaining points is symmetric. This lets us impose the affine independence simultaneously for every labelling.

#pagebreak()
#tag[MONODROMY WITH TWO MARKS   /   275]
= Two further critical points
Call two different remaining points $R,S$. We first prove double transitivity. Generically neither point lies on the marked line. On that line with coordinate $x$, the polynomial $x^2 (x-1)^2$ and the transverse terms $x(x-1)y_j$ give independent gradient conditions at a further point, except at the midpoint where we lose one. Since $k>=2$, counting also the one position parameter excludes this incidence generically. For cubics, three critical points on a line would force a critical line.

For $k>=3$ consider first affinely independent $P,Q,R,S$. The four first jets are freely prescribable by cubics. For each vertex multiply an arbitrary affine function by the square of an affine function equal to one there and zero at the other three. Thus prescribing the two extra gradients imposes $2k$ independent conditions. The incidence over this open set of positions is a vector bundle.

== What if the four lie in a plane?
The coplanar condition costs $k-2$ dimensions, including zero when $k=2$. Fix a plane and use coordinates
$ P=(0,0), quad Q=(1,0), quad R=(r,1), quad S=(s,h), quad h!=0. $
The transverse gradient entries can all be varied independently by a transverse coordinate times $y$ times an affine function. In the plane use
$ x(x-1)y, quad x y^2, quad y^2, quad y^3. $
For $h!=1$ the last two give both $y$ derivatives. The first two give both $x$ derivatives except when $2s-1=h(2r-1)$. In this exception $x y^3$ supplies the missing direction. For $h=1$ we have $r!=s$, so the first two still give both $x$ derivatives and $x y^2 (y-1)$ supplies the extra $y$ derivative.

Hence for $d>=4$ the full rank always holds. For cubics the loss of at most one occurs on a locus of codimension at least one more, and $k>=3$. Thus when $k>=3$ no coplanar incidence is dominant. For $k=2$ the plane calculation itself gives the vector bundle. In either case the ordered pair cover has only one dominant component. Every component is dominant by finite étaleness, proving the assertion.

#pagebreak()
#tag[ONE TRANSPOSITION   /   276]
= Keeping just one double critical point
We show that within the marked space one can make a simple fold at a further point, keeping all other points simple. We can fix any two distinct marked positions first and take them to $0,e_1$ at the end.

For cubics take the first $k-1$ variables $x$ and a cubic $G(x)$ with simple critical points, smooth projective top and two marked points of equal height. In the first two variables use $C_q$ on page 281, marking its tied points. Use independent cubics with simple critical points in the remaining variables. There is a further critical point $R$ off the line of the marks. Normalize the marked height to zero.

Take a last coordinate $z$ and an affine function $L(x)$ vanishing at $R$ and no other critical point. Use
$ G(x)+z^3/3+epsilon z^2 L(x). $
For small nonzero $epsilon$ the point $(R,0)$ is a fold. Each other point over $z=0$ is simple, and each gives one further simple point on $z=-2epsilon L(x)$ by the implicit function theorem. These exhaust the length. Adding a small multiple of $z M(x)$ with $M$ affine and zero at the marks but nonzero at $R$ opens the fold.

== Degrees four and higher
Take $G(x)$ a sum of $k-1$ univariate polynomials of degree $d$ with simple critical points. Arrange a pair of equal values using the equal minima on page 274 in the first variable. Let $H(z)$ have degree $d$ with a simple critical point at zero and one double critical point at one, all others simple. Mark the two points of $G$ at $z=0$ and adjust the common constant.

For $G+H$ choose any one point $R$ of $G$ and let $L$ vanish only there among those points. Add
$ epsilon z^2 (z-1)L(x)+a z^2 (z-1)^2. $
This preserves the marks and the critical point $(R,1)$. Choose $a=O(epsilon^2)$ to keep its Schur complement zero, possible since the derivative in $a$ is two. Its third derivative after splitting stays nonzero. Every other fold opens to first order by $L$. Smoothness at infinity persists. Varying the coefficient of $z^2$ now opens the single remaining fold without changing the marks.

In both constructions a loop gives a transposition. With page 275 this proves full symmetric monodromy.

#pagebreak()
#tag[THE ORDERED CONFIGURATION   /   277]
= A label exchange over the given field
The ordered cover with the two fixed marks is irreducible by pages 275–276. Indeed it is smooth and connected. The residual positions always span the affine space. To see this recall that $L=k(d-2)>=3$ here. If an affine function vanished at all remaining points, its values would be supported at the two marks. Pair with each affine function using the inverse Hessian determinants. The pairing vanishes by page 270 since the product has degree at most two. Independent values at the two marks force the original affine function to vanish everywhere.

Consequently there exists an affine basis avoiding the marks, one including exactly either prescribed mark, and one including both. For each case use the spanning set just proved. By monodromy every given choice of $k+1$ labels of that kind is generically independent. These are finitely many open conditions. The real open subset on page 274 is Zariski dense since it is open in the real part of a smooth variety of full dimension. This proves the assertion there.

== Letting the marked positions vary
Allow the two labelled marks to move, still at value zero. The ordered incidence remains irreducible, since affine transformations and the preceding fixed-mark incidence map onto it. It is smooth by the independent conditions on the two first jets and simplicity of the other points.

#band[Fix any countable subfield $K$ of $RR$. We can choose the real example so that its coefficient field over $K$, including all labelled positions, has an automorphism fixing the polynomial, interchanging the two marks and leaving the other labelled positions fixed.]

Indeed choose a point generic over $K$ in the indicated real open set of the moving incidence. Each proper closed condition over $K$ has empty interior there and there are only countably many defining polynomials. The resulting evaluation embeds the function field into $RR$. The exchange is a rational automorphism on the ordered incidence, so it induces the required field automorphism. It need not preserve the order of the field. In particular it can interchange two real critical points with different Morse indices.

The use of moving marks is important for this last argument. Points fixed to be rational would have no such field symmetry.

#pagebreak()
#tag[SHARPNESS FOR THE LABELS   /   278]
= Making the two heights different
Use the example on page 277 and one basis modulo the gradient, of degree at most $L$, chosen from monomials using the polynomial alone. In scaled coordinates vary the polynomial by coefficients on this basis. The differential of the ordered critical values is the evaluation matrix, which is invertible.

Prescribe the initial values plus distinct rational multiples of $t^q$, with $q>L s$. Use two assignments of the limiting positions to the labels, interchanging just the marked pair of equal value. The implicit function theorem gives two analytic solutions with these very same assigned value germs. All Taylor coefficients at the second are obtained from those at the first by the field automorphism. Indeed the system defining them has fixed coefficients and the recursion starts at the exchanged labelled points. Undo the scaling by multiplying the potential by $t^(d s)$ and substituting $z=x slash t^s$. Even higher basis terms are integral because of the choice of $q$.

#band[Every projection on at most $k+1$ labels agrees integrally. Every scalar table of every separate stationary order also agrees, even after adjoining arbitrary common rows with entries in $K[[t]]$. The labelled indices differ.]

For the integral projections the unit and linear rows already generate all rows agreeing modulo $t^s$ by affine independence. For the scalar assertions the automorphism preserves every valuation of every minor. Indeed for stationarity through any order $m$ take monomials generating the evaluations of values and jets through $m$ on the positions. A finite list suffices by reduction in each variable modulo the product of the $(m+1)$st powers of its linear factors. Eliminate the derivative columns by integral row operations to obtain the value lattice of stationary functions. The field map commutes with this calculation, and scalar extension to the real valuation ring preserves the resulting Smith lists. The two exchanged labels have different indices and distinct actual height germs. Hence the labelled integral actions differ by Theorem L as well.

== The plane cubic
For $k=2,d=3$ use the two cubics of page 281 with the same four distinct real heights and different labelled indices. The isomorphism of their coefficient fields fixes those heights and matches the labelled positions. Scale directly, without further perturbation. The same proof applies and completes the label lower bound of page 267. #h(1fr) □

#pagebreak()
#tag[REALIZABILITY   /   279]
= Which analytic height germs can occur?
Prescribe distinct real positions $u_i$ in one affine frame and centered analytic heights $h_i$ divisible by $t^(d s)$ on the splitting disk. Keep $k,d,s,n$ as on page 267. Require an ordinary central germ of degree $d$ and these limiting positions at scale $s$. The leading homogeneous form itself is free.

#band[*Finite existence test.* Require the interpolation on page 270 to succeed with invertible Hessians. Then run the height interpolation on page 271 only at the positive integers $q<(L-d)s$. The data occur exactly when all these steps succeed.]

First, smoothness of the projective top is automatic in the leading test. Homogenize the $k$ derivatives to degree $d-1$. If there were a common zero at infinity, perturb these homogeneous equations independently, keeping this point and making it simple. This is possible arbitrarily close, since forms vanishing there have arbitrary first derivatives in a local projective chart. The $n$ simple finite zeros persist. A further general perturbation would have at least $n+1$ simple projective zeros, contradicting Bézout.

For sufficiency, let $b_j$ represent a homogeneous basis as on page 270. In scaled variables use
$ P(z)+sum_j a_j (t)b_j (z), quad a_j (0)=0. $
The map from the $n$ coefficients to the values at the labelled simple points has invertible derivative, the evaluation matrix. Apply its analytic inverse to the scaled heights. The resulting coefficients give an analytic potential after undoing the scaling precisely when
$ nu(a_j)>=max(1,s(e_j-d)). $
These are exactly the tests above. Indeed the evaluations of the basis elements of degrees at most $h$ span all evaluations through that degree by the reduction on page 269. At each stage the inverse uses their unique coordinates. After the indicated stages the entire basis is allowed. This proves the equivalence, necessity following from page 271.

For fixed admissible leading data the higher height germs therefore have
$ sum_j max(0,s(e_j-d)-1) $
independent scalar constraints. This counts codimension in sufficiently long jets, since the coefficient inverse is an analytic change of coordinates at each order. Centering removes only a free additive parameter.

#pagebreak()
#tag[RECONSTRUCTION IN PRACTICE   /   280]
= A degree-five example
For a plane germ of degree five, $n=16$, $L=6$. Take $s=2$. The first height data are at order ten. There is exactly one constraint on the higher coefficients. At order eleven the residual values must be evaluations of a polynomial of degree at most five. There are fifteen independent evaluations by the Hilbert series. Equivalently the residuals must pair to zero with the vector of inverse Hessian determinants of the first polynomial. At order twelve there is no constraint.

#band[The integral order needs the heights through order nineteen. Once the leading data are fixed, the stationary order describes all height changes preserving that integral order. The indices do not use any of these later coefficients.]

For instance take a sum of two primitives of polynomials with simple real roots $0,1,4,9$, using weights one and two in the sum. Its sixteen critical points form a grid. Starting from just this scaled polynomial, changing a single height at order eleven is impossible, since every entry of the inverse Hessian vector is nonzero. A change at order nineteen is possible. At the corner $(0,0)$ the gradient of the Hessian determinant is nonzero, so the action must change by page 273. This is a distinction between the precision for existence, for the integral action and for the right class.

== Reproduction
#raw("foundation/ordinary_inverse.py") implements the frame, inertia calculation, interpolation constraints and reconstruction over rational coefficients. It takes the affine independence tests and the successful coefficients, with heights as polynomials in the splitting parameter. The returned module generators are used together with $t^(L s) O^n$. They do not require choosing how to continue the height series above the input precision.

#raw("foundation/check_ordinary_inverse.py") exercises seven examples in two through four variables. A separate elimination tests membership in the original order one digit at a time. In six examples a change at the final order is detected on the whole set but on no proper subset. The three examples with a nonempty obstruction range reject an incompatible height jet. The planar ranks on page 275 and both cubics on page 281 are checked symbolically. The general position and monodromy arguments for sharpness are written proofs.

#pagebreak()
#tag[THE EXCEPTIONAL PAIR   /   281]
= Four critical points of a plane cubic
We supply the plane calculation needed on page 278. For $q=plus.minus sqrt(3)$ set
$ C_q=x^3/3-x y^2+q y^2-x. $
The four labelled critical points are
$ (1,0), quad (-1,0), quad (q,sqrt(2)), quad (q,-sqrt(2)). $
Their values in order are $-2/3,2/3,0,0$. The last two Hessians have negative determinant. At the first two points the diagonal entries are $2x,2(q-x)$. Thus changing $q$ changes both of the first two indices. The homogeneous cubic has three distinct projective roots.

#band[Vary the coefficients of $1,x,y,y^2$. The derivative of the four labelled values is evaluation, invertible since a linear combination vanishing on the first two points and then on the last two has all coefficients zero. Both solutions persist for the same open set of values.]

No three positions are collinear and the lines of two disjoint pairs are never parallel. These open conditions hold by inspection for both configurations. Choose a common value tuple in the open set algebraically independent over the countable field $K$.

== A rational description
Send the first three points by an affine map to $0,(1,0),(0,1)$ and write the fourth as $(a,b)$. Vanishing of the first three gradients leaves exactly
$ c+A(x^3/3-x^2/2)+B(y^3/3-y^2/2)+C x y(x+y-1). $
At the last point the remaining equations are
$ A a(a-1)=-C b(2a+b-1), quad B b(b-1)=-C a(a+2b-1). $
None of the factors on the left multiplying $A,B$ vanishes, by the two open conditions. All four values are therefore the same rational expressions in $a,b,C,c$ for each solution. These four parameters must themselves be algebraically independent. Matching them gives a field isomorphism over $K$ that fixes every labelled height. Affine normalization preserves the indices by congruence. This gives the two normalized configurations required on page 278.

#pagebreak()
#part[XIX   /   Analytic equivalence and a distance on orders][MARKED ACTIONS   /   282]
= Recovering an analytic family <families>
Let $F(x,u)$ be real or complex analytic with an isolated complex critical point in the state variables at $u=0$, $x=0$. The parameters $u$ range in a smooth germ. Write $O$ for their analytic local ring, $S=O\{x\}$ for the ambient analytic ring and
$ I_F=(nabla_x F), quad A_F=S slash I_F, quad n="rank"_O A_F. $
This algebra is finite by analytic finiteness [10]. The state derivatives followed by the parameters form a system of parameters of a regular local ring. Hence the sequence is regular and $A_F$ is free over $O$ by flatness over the regular base. Assume the generic critical points are simple. Use the centered function and its critical values
$ F^∘=F-1/n "Tr"_(A_F slash O)([F]), quad h_F=[F^∘] in A_F. $
Right equivalence here allows an additive function of the parameters. It is a change of state coordinates, analytic in all variables, fixing the total origin and preserving the parameters. The quadratic data are the positive and negative ranks of the central state Hessian over $RR$, or its rank over $CC$.

#band[*Theorem L.* A prescribed $O$-algebra isomorphism $A_G arrow.r A_F$ is induced by such a right equivalence if and only if it sends $h_G$ to $h_F$ and the quadratic data agree.]

For one parameter use a common analytic splitting $u=pi^e$ after complexification. The data are the integral action with its vector of centered heights, descent on the labels and the quadratic data. A match means an equality of row lattices under a permutation preserving heights and commuting with deck transformations and, over $RR$, conjugation. This is the marked form of Theorem A.

Indeed an isomorphism gives such a permutation. Conversely matching the lattices gives an isomorphism in the split bases. Equivariance makes the transition entries in the original bases invariant, hence convergent functions of $u$, real in the real case. Even equality of completed lattices suffices. The entries are quotients of convergent series in $pi$ with nonnegative orders. The same holds for the inverse. This proves descent without choosing labels at a multiple central point.

== Why two marks appear
The functions $x^2$ and $-x^2$ have identical critical algebras and centered heights. Their real quadratic data differ. For a different omission take $x^3/3-t^2 x$ and twice this function. Their ideals and quadratic data agree. Their two height gaps differ by a factor of two, so no parameter-preserving right equivalence exists. If positive rescaling is permitted, compare the heights after the same rescaling.

#pagebreak()
#tag[LIFTING AN ISOMORPHISM   /   283]
= Why the height mark suffices
*Proof of L.* Necessity follows from the chain rule, congruence of Hessians and trace invariance. For sufficiency center both functions. The analytic splitting lemma with parameters separates a common nonsingular quadratic form. One can solve the corresponding state derivatives, translate, then complete squares with analytic unit pivots. This identifies the critical algebras and preserves the marks. We now have zero central state Hessians.

The residual state coordinates form a basis of the cotangent space of the special critical algebra. Thus analytic representatives of their images under the given isomorphism have invertible state derivative at the origin. Lift by the inverse function theorem and pull back $G$. The two ideals now coincide with $I=I_F$. The difference $H=G-F$ belongs to $I$ and $nabla_x H in I S^k$, where $k$ is the residual number of variables and the last inclusion means entrywise membership.

== A second-order consequence
Write $H=v^("T") nabla_x F$. Modulo $I$ we have $("Hess"_x F)v=0$. The Hessian is invertible at the generic points, and $A_F$ is torsion free over the base. Consequently all entries of $v$ belong to $I$, giving $H in I^2$. Differentiating this quadratic expression gives $nabla_x H=C nabla_x F$ with $C(0,0)=0$, since the central Hessian vanishes.

For $0<=r<=1$ take $F_r=F+r H$ and integrate the analytic vector field
$ X_r=-(1+r C)^(-"T") v. $
The inverses exist near the origin uniformly in $r$. The field fixes the origin and vanishes on the critical scheme, so the local flow exists up to time one and induces the identity there. Along the flow the derivative of $F_r$ is zero. Restoring the quadratic variables proves the assertion with the prescribed isomorphism. #h(1fr) □

For one complex function, the marked Milnor algebra criterion is classical [10]. Page 351 gives the real sign test with fixed quadratic data. The square of the critical ideal also appears in Joyce's critical charts [11]. Here we use relative derivatives. Generic simplicity makes the relative conormal map injective, so equality in the critical algebra already forces equality modulo the square in the common coordinates.

== Where generic simplicity enters
Without it a prescribed algebra automorphism need not lift. For the constant family $F=x^3$ the algebra is $O[x] slash (x^2)$. Its automorphism $x mapsto 2x$ fixes the zero height. Any equivalence preserving $F$ has linear coefficient whose cube is one at the central point, excluding this automorphism. This example concerns lifting a given isomorphism. The unmarked existence of an equivalence is a different assertion.

#pagebreak()
#tag[ONE ARC   /   284]
= A test over several parameters
Define $P_F (z)=det(z-"mult"_(h_F))$ over the full base. Its roots are the centered critical values with multiplicity. Suppose $P_F=P_G$ as analytic polynomials and this common polynomial is generically squarefree. Choose *one* analytic arc $u=gamma(t)$ through the origin along which the discriminant is not identically zero. A generic line works, also over $RR$. After splitting along the arc each height singles out one sheet, giving a unique matching compatible with descent.

Let $L,M$ be the two evaluation lattices along the arc in this common labelling. Stack their generators to measure $L+M$. Use any one interior site and positive scale.

#band[*Theorem M.* Under the polynomial identity and with equal quadratic data, right equivalence over the full base is equivalent to
$ 2 Z_s (L+M)-Z_s (L)-Z_s (M)=0. $
It suffices that this hold on one such arc. It then holds on every such arc.]

*Proof, first step.* Theorem C gives equality precisely when $L=M$. By L this means right equivalence along the arc. Conversely an equivalence over the base restricts to one on the arc. It remains to extend from the arc. The polynomial identity supplies information transverse to it.

== A distance between the two orders
The first derivative at scale zero of the displayed expression is
$ delta(L)+delta(M)-2delta(L+M)
= ℓ((L+M) slash (L ∩ M)). $
Here $delta$ denotes full colength. This is a metric on labelled full lattices. Indeed write it as the sum of $ℓ(L slash (L ∩ M))$ and the reverse term. Each satisfies the directed triangle inequality by inserting a third lattice $N$, first intersecting with $N$ and then with $M$. With a splitting extension divide lengths by the ramification index.

Thus the test also has a classical implementation by minors. The additional measurement is joint. Neither the full reading nor the table of all restrictions of each order separately supplies the stacked reading. The statistics chapter, pages~47–48, gives a pair with the same four distinct heights and different absolute local degrees.

== What the arc cannot test
Let $F=x^3/3-u_1 x$ and $G=x^3/3-(u_1+u_2^q)x$ with $q>=1$. Their restrictions agree on $u_2=0$, where the critical values separate generically. Their full polynomials are $z^2-4u_1^3/9$ and $z^2-4(u_1+u_2^q)^3/9$. Thus the global polynomial identity cannot be replaced by a test on this arc, even together with jets of any fixed order if $q$ is free to grow.

#pagebreak()
#tag[EXTENSION FROM A CURVE   /   285]
= Transverse uniqueness
*Completion of M.* Center both families, add independent variables $w$ and substitute $u=gamma(t)+w$. Apply the equivalence on the arc, extended independently of $w$. Both restrictions at $w=0$ are now the same function $D(x,t)$, since centering removed the additive term. Choose representatives $phi_1,dots,phi_n$ of a basis of its central critical algebra. Put
$ U(x,t,a)=D(x,t)+sum_j a_j phi_j (x). $

Each pulled-back family $D+sum_i w_i B_i (x,t,w)$ is right equivalent, with exact equality of values, to $U(x,t,a(t,w))$ for some analytic $a(t,0)=0$. To see this introduce $V=U+sum_i v_i B_i$. By analytic finiteness and Nakayama, modulo the state gradient of $V$ the $phi_j$ generate over the parameter ring in $t,a,w,v$. Write
$ B_i=sum_j b_(i j)(t,a,w,v) phi_j + X_i · nabla_x V. $
Move from $v=w$ to $v=0$ at velocity $-w$, starting at $a=0$, with $a'_j=sum_i w_i b_(i j)$ and $x'=sum_i w_i X_i$. The value is constant. Both velocities vanish at $w=0$, giving the claimed local equivalence by analytic flow.

At any sufficiently small good $t != 0$, the derivative in $a$ at zero of the vector of critical values of $U$ is the evaluation matrix of the $phi_j$. It is invertible by freeness and generic simplicity. Passage to the coefficients of the monic polynomial of these *uncentered* values has invertible derivative as well, by the Vandermonde determinant. Complexify if necessary. Thus the two parameter maps coincide near $(t,0)$ by local inversion, since their polynomials agree and both maps vanish on the arc. The analytic identity theorem gives equality of germs at zero. Restrict to $t=0$ to obtain the required equivalence over $u=w$. #h(1fr) □

[10] Greuel, Lossen and Shustin, #link("https://webhomes.maths.ed.ac.uk/~v1ranick/papers/greuel.pdf#page=145")[*Introduction to singularities and deformations*], I, §§1–2, especially Theorems 1.66 and 2.28. In the latter the extra algebra structure marks the function itself.

[11] D. Joyce, #link("https://arxiv.org/pdf/1304.4508#page=7")[*A classical model for derived critical loci*], Theorem 2.1 and Definition 2.5, for the absolute complex analytic comparison.

#pagebreak()
#tag[TRACE COORDINATES   /   286]
= A comparison without finding the roots
Along the arc of Theorem M work first over the original analytic disk. For each critical algebra $A$ with mark $h$ form the full lattice
$ D(A,h)= { ("Tr"(a h^j))_(0<=j<n) : a in A } subset.eq O^n. $
Take a basis of $A$ to generate its rows. All entries use multiplication and trace over $O$. No split coordinates are needed. This is the image of the differential of the Lyashko–Looijenga map in power-sum coordinates, using all state-function perturbations and retaining the translation direction.

Indeed start at the centered function and perturb by $epsilon a$ with any representative of $a$, without recentering. Differentiate the sum of the $(j+1)$st powers of the critical values divided by $j+1$. Motion of each critical point contributes zero, giving the displayed trace on the simple locus. The identity extends analytically. Newton identities give an invertible change to monic coefficient coordinates.

#band[*Trace test.* In Theorem M one may replace $L,M$ by their trace lattices and stack those rows over the original disk. The equality test and the metric after normalization are unchanged.]

*Proof.* Over the splitting disk the transformation from $L$ to its trace lattice is right multiplication by $W^("T")$, $W_(j i)=h_i^j$ for $0<=j<n$. Distinct heights give an invertible Vandermonde matrix over the fraction field. It is the same for both lattices, so equality, sums and intersection quotients are preserved. Flat base extension multiplies lengths by the ramification index. Apply Theorem C on the original disk. The positive-scale readings themselves can change. #h(1fr) □

== Two determinants
Measure orders in base units. The colength of $D(A,h)$ is
$ delta(L) + 1/2 v("disc" P_F)=delta(L)+sum_(i<j) v(h_i-h_j). $
The second summand is the colength of $O[h]$ after splitting. Across the full base the determinant of the moment differential thus has square equal to the product of the discriminants of the critical algebra and its critical-value polynomial, in the chosen basis. This also follows directly by taking determinants of the two trace pairings. Only the first summand measures interpolation by all functions on the critical scheme.

#pagebreak()
#tag[COMPARING ROW MODULES   /   287]
= A metric at every positive scale <metric>
Fix $n=abs(E)$, an interior position $a$ and $s>0$. Allow any submodule $L subset.eq O^E$, even of smaller rank. The reading $Z_s (L)$ uses a generating matrix. Delete identically zero columns, since they make no contribution. For $q=exp(-s/a)$ define
$ G(L)=sum_j q^(alpha_j (L)), quad
 d_f (L,M)=2f(L+M)-f(L)-f(M), $
where $alpha_j$ runs over finite Smith orders and $f$ is any function on submodules. Write $d_s=d_(Z_s)$ and $d_G$ for the two comparisons. The sum is always the sum of row modules, even for algebras.

#band[*Theorem N.* The reading $Z_s$ is strictly increasing under inclusion and submodular on the lattice of row modules. Consequently $d_s$ is a metric. For $L,M$ containing the unit vector $bold(1)$,
$ a d_G (L,M) <= d_s (L,M) <= a n^(1-a) d_G (L,M). $
Both constants are sharp uniformly in scale for $n>=2$. The lower bound holds without the unit hypothesis.]

This concerns changing the functions with the sheet coordinates held fixed. The results for selecting columns in the earlier #link("../invariants/rank-inequalities.pdf")[*Rank inequalities for evaluation actions*] concern a different operation. The proof below varies the row module and the prices simultaneously.

== Removing the probability constraint
For $b_i>0$ let $G(L,b)$ be the priced Smith sum of page 101, namely $exp(M(V;u)/a)$ with $u_i=-(1-a)log b_i$. Then
$ Z_s (L)=inf_(b>0) B(L,b), quad
 B(L,b)=a G(L,b)+(1-a)sum_i b_i. $
Indeed replacing $b$ by $r p$ with $p$ a probability vector multiplies the priced sum at $p$ by $r^(-(1-a)/a)$. Minimizing in $r$ gives $G(L,p)^a$. An unused coordinate can tend to zero. For rational $u_i/s$, $G(L,b)$ is the ordinary Smith sum after dividing coordinate $i$ by $t^(u_i/s)$ in a common extension, keeping the original valuation units.

#pagebreak()
#tag[JOINT SUBMODULARITY   /   288]
= Comparing two moving kernels
For price variables $b,c$ let $∨,∧$ denote coordinatewise maximum and minimum. We claim
#band[$ G(L+M,b ∨ c)+G(L ∩ M,b ∧ c)
 <= G(L,b)+G(M,c). $]
First work at rational shifts $p_i=-(1-a)log(b_i)/s$, using one finite extension for both lists. Write $K_b (r)$ for the coordinate lattice with exponents $r+p_i$ at each rational threshold $r$. Increasing $b_i$ enlarges this lattice. For rational $r$ the length in base units
$ H(L,b,r)=ℓ((L+K_b (r)) slash K_b (r))
=sum_j (r-alpha_j (L,b))_+ $
uses the shifted Smith orders. Take a further extension if necessary. This formula follows by scaling both modules back to the common scalar threshold $r$.

The two kernels have sum $K_(b ∨ c)$ and intersection $K_(b ∧ c)$ at this threshold. The two numerators have sum $L+M+K_(b ∨ c)$, and their intersection contains $(L ∩ M)+K_(b ∧ c)$. Flat extension preserves intersections. Quotient by a common sufficiently deep lattice, then use additivity of length in the sum and intersection sequence, first on the numerators and then on the kernels. This proves the indicated inequality for $H$.

By continuity it holds at all real thresholds. With $lambda=s/a$ use
$ exp(-lambda x)=lambda^2 integral_(-infinity)^infinity
 exp(-lambda r)(r-x)_+ d r. $
Integration proves the claim. Continuity of the priced orders gives all real shifts. The charge in $B$ is modular, so the same inequality holds for $B$. Taking infima proves submodularity of $Z_s$.

== The triangle inequality
For any increasing submodular $f$, applying the inequality to $L+N$ and $M+N$ gives
$ f(L+M)+f(N)<= f(L+N)+f(M+N). $
This is the triangle inequality for $d_f$. Strict increase separates distinct modules. The argument is the classical metric construction from an upper valuation [12]. We prove strictness and the sharp estimates next.

#pagebreak()
#tag[SHARP COMPARISON   /   289]
= Controlling the optimal prices
Suppose first that $L$ has full rank. By page 105, $G(L,b)$ is a maximum over permutations of
$ sum_i q^(h_i) b_i^(-beta), quad beta=(1-a)/a. $
Each summand has positive coefficient and each candidate is strictly convex. Hence the finite maximum is strictly convex. The charge prevents escape to infinity, and the inverse powers prevent approach to zero. Denote the unique minimizer of $B$ by $b(L)$. Then $sum_i b_i (L)=G(L,b(L))=Z_s (L)$ by scalar minimization.

If $L subset.eq U$ are full, page 288 compares their two minima with $b(L) ∧ b(U)$ at $L$ and $b(L) ∨ b(U)$ at $U$. Uniqueness forces $b(L)<=b(U)$ coordinatewise. Thus $b_i (L)<=1$ by comparison with $O^E$. If $bold(1) in L$, use instead the lower comparison with $O bold(1)$. The latter has one finite priced Smith order and $G(O bold(1),b)=max_i b_i^(-beta)$. Its unique minimizer after adding the charge as in $B$ is constant $n^(-a)$. The same comparison gives $b_i (L)>=n^(-a)$.

== An increment between nested modules
At any common price set $D(b)=G(U,b)-G(L,b)$. Page 288 with the smaller prices on $U$ shows that $D$ is decreasing. Using the optimizer at either end gives
$ a D(b(U)) <= Z_s (U)-Z_s (L) <= a D(b(L)). $
At constant price $z$ the difference is $z^(-beta)(G(U)-G(L))$. The bounds on prices prove the desired inequalities for nested modules. Add the two comparisons into $L+M$ to obtain Theorem N for full lattices.

The lower estimate extends to arbitrary ranks by replacing both lattices by their sums with $t^k O^E$ and sending $k$ to infinity. Both readings converge, since submodularity bounds the increase by the reading of $t^k O^E$, tending to zero. The same argument extends the upper estimate for modules containing $bold(1)$. Strict increase of $G$ follows from the finite quotients on page 290. #h(1fr) □

#pagebreak()
#tag[PRECISION   /   290]
= The first disagreement
Let $L_j,M_j$ be the images modulo $t^j$ and put
$ D_j=ℓ((L_j+M_j) slash (L_j ∩ M_j)). $
The Smith sum is submodular by page 288 at constant prices. It is strictly increasing since
#band[$ d_G=(1-q)^2 sum_(j>=1) q^(j-1) D_j. $]
Indeed $ℓ(L_j)=sum_i (j-alpha_i (L))_+$, and summing a single ramp against the displayed weights gives $q^(alpha_i)$. Apply length additivity at each level. Distinct modules differ at finite precision by Smith reduction of the quotient.

For $L != M$ containing $bold(1)$ write $m$ for the largest nonnegative integer at which the reductions agree. Then $D_(m+1)>=1$ and $D_j<=2n(j-m)$ for $j>m$, by bounding the two relative quotients by the size in length of the kernel of reduction. Hence
$ a(1-q)^2 q^m <= d_s <= 2 a n^(2-a) q^m. $
At fixed scale this is uniform bi-Lipschitz equivalence to the ultrametric $q^m$. Equivalently $m=lim_(s arrow.r infinity) -(a/s)log d_s$.

== A leading coefficient for a single collision
Suppose both reductions modulo $t$ consist of constants. Then
$ d_s (L,M) tilde.op a n^(1-a) D_(m+1) q^m quad (s arrow.r infinity). $
For full lattices, every optimizing coordinate is at least $n^(-a)$ and the sum is at most $n^(1-a)G(L)^a$ by uniform probabilities. Here $G(L)$ tends to one, also for $M$ and $L+M$. All prices thus tend to $n^(-a)$. Squeeze the nested comparisons on page 289 between the extreme constant prices and use the series above. For lower ranks approximate by adding $t^k O^E$ with $k>m$, using the upper bound already proved.

For $L=O bold(1)+t O^E$ and $M=O bold(1)+t^2 O^E$ this attains the upper constant asymptotically. At small scale $d_s tilde.op s D$ and $d_G tilde.op (s/a)D$ for full distinct lattices by pages 102 and 284, where $D=ℓ((L+M) slash (L ∩ M))$. This gives the lower constant.

#pagebreak()
#tag[COMPLETION AND PRODUCTS   /   291]
= Geometry of the space of orders
With fixed labels, identify a split order with its image in $O^E$. Its isomorphism class forgets the labelling by Theorem A. The minimum of $d_s$ over permutations of one argument is a metric on these classes, since the finite group acts by isometries. For marked orders one can restrict to the permissible permutations. The minimum still detects the largest precision at which *some* permissible permutation gives equality, by page 290.

#band[*Completion.* Complete the base to $hat(O)$. The metric completion of labelled full split orders consists of all unital $hat(O)$-subalgebras of $hat(O)^E$, allowing smaller rank. With labels forgotten take the finite permutation quotient. For finite residue field these spaces are compact.]

*Proof.* A Cauchy sequence stabilizes modulo each $t^j$, and conversely by page 290. The stabilized subalgebras form an inverse system with surjective transition maps. Their inverse limit is a unital subalgebra and has precisely the prescribed reductions by successive lifting. Every such algebra is closed by Smith reduction. Its approximants in $O^E$ are the full inverse images of its reductions, which contain $t^j O^E$. These facts prove the assertion for labelled orders. For the finite quotient take a rapidly Cauchy subsequence and align successive terms by permutations with summable distances. Finite residue fields give finitely many reductions at each depth, hence total boundedness. #h(1fr) □

== Operations on the distance
Adding the same row module to both arguments contracts the distance. Indeed for $L subset.eq U$, submodularity gives $Z_s (U+N)-Z_s (L+N)<=Z_s (U)-Z_s (L)$. Apply this twice into the sum. For disjoint unions the distances add. For a common tensor factor $R$, the product and direct sum laws give
$ d_s (L ⊗ R, M ⊗ R)= Z_s (R) d_s (L,M). $
The product uses the paired labels, and $(L+M) ⊗ R=L ⊗ R+M ⊗ R$ in the product coordinates. These identities concern labelled distances before optimization over relabellings.

[12] C. Orum and C. A. Joslyn, #link("https://arxiv.org/pdf/0903.2679#page=3")[*Valuations and metrics on partially ordered sets*], Proposition 1, for the classical metric construction in the finite case.

#pagebreak()
#part[XX   /   Stationary heights and Morse indices][ADMISSIBLE HEIGHTS   /   292]
= Which functions can be critical values? <stationary>
Work over a real or complex analytic disk with local ring $O$. Let $S=O\{x_1,dots,x_k\}$ and let $A=S slash I$ be local, finite flat and generically simple, with $I=(G_1,dots,G_k)$ a complete intersection. Write $G$ as a column. A function $F$ is stationary on this scheme if each state derivative belongs to $I$. Generation of the entire ideal will be tested separately. Use relative differentials over $O$ throughout.

#band[*Theorem O.* The classes of stationary functions form the intrinsic order
$ P=ker(d\:A arrow.r Omega^1_(A slash O)). $
Each class has a unique stationary lift modulo $I^2$. After splitting, write $D=delta(A)$ in the normalization. Then
$ delta(P)=3D-ℓ(Omega^1_(A slash O) slash d A). $
The correction is zero exactly when the special algebra has embedding dimension at most one.]

*Proof.* The conormal sequence is
$ 0 arrow.r I slash I^2 arrow.r A^k arrow.r Omega^1_(A slash O) arrow.r 0. $
In the chosen generating basis of the conormal module the first map is the transpose of the Jacobian matrix of $G$. It is injective by generic invertibility and flatness. Thus if a lift has zero differential in the quotient, subtract a linear combination of the $G_j$ to kill its gradient on the scheme. Injectivity gives uniqueness modulo the square.

The length of the differential module is the valuation of the determinant of this map over $O$, namely the sum of the Jacobian orders, equal to $2D$ by page 113. Since $A slash P$ is the image $d A$ as an $O$-module, the formula follows. Flat splitting commutes with these kernels and images.

If the special algebra is generated by one element, lift that generator by Nakayama. Every differential is exact by integration of a polynomial in that element. Otherwise let $r$ be its embedding dimension. Exterior differentiation kills exact forms and maps onto the residue space of two-forms, since $d(x_i d x_j)=d x_i ∧ d x_j$. Hence the correction has length at least $binom(r,2)$. #h(1fr) □

One can also write $P$ by requiring the absolute differential to be a multiple of the base differential. Compare the ramification module for smooth map germs in [13]. Here the source may be singular and the differentials retain torsion.

#pagebreak()
#tag[JET EVALUATION   /   293]
= An exact conductor from a column deletion
Work over the split analytic disk, with uniformizer $pi$ of order one and fraction field $K$. Write $p_i$ for the sheet coordinates, $H_i=D_x G(p_i)$, $J=det D_x G$, $J_i=J(p_i)$ and $b_i=v(J_i)$. For $m>=0$ let $P_m$ consist of values of functions whose state derivatives of orders one through $m$ vanish on the scheme. Thus $P_0=A$ and $P_1=P$. These orders are independent of the chosen presentation, since lifting the coordinates from one to another and composing preserves the vanishing by the chain rule.

Map $S slash I^(m+1)$ to the array of all Taylor coefficients through order $m$ on each sheet. It is a full lattice $T_m$. Indeed with new parameters $z=G(x)$, $S$ is finite free over $O\{z\}$ by the parameter argument on page 282. After inverting $pi$, formal inversion of $G$ at each simple point identifies the truncated algebra with a product of truncated Taylor algebras. This proves injectivity before inversion by freeness.

#band[Let $d_i (m)$ be the least $d$ with $pi^d e_i in P_m$. Then $d_i (m)$ is the full colength of $T_m$ minus the colength after deleting the single *value* column on sheet $i$.]
The kernel of that projection is the supported lattice with all derivatives zero. This proves the assertion as on page 114. Thus first variations of evaluation readings measure the conductors, using enlarged matrices whose extra labels signify derivatives.

== Total cost of first jets
For $m=1$ the colength of $T_1$ is $(k+3)D$. Projection to the values contributes $D$. The kernel comes from $I slash I^2$ by the conormal injection of page 292. Its image in the gradient columns has colength $k D+2D$ by factoring through $A^k$.

If the image order $P$ is given directly, ordinary value-column deletion in $P$ gives the same $d_i (1)$. The first-jet construction shows how to obtain it without finding generators of the differential kernel.

#pagebreak()
#tag[INVERSE BRANCHES   /   294]
= Computing one conductor locally
Let $p_i (z) in K[[z]]^k$ solve $G(p_i (z))=z$ with constant term $p_i$. Put $X_i (z)=p_i (z)-p_i$. For a vector of series, $v$ of a coefficient means the minimum component order, with $v(0)=+infinity$.

#band[*Theorem P.* With multi-indices $alpha,beta$, the exact order is
$ d_i (m)=max_(abs(alpha),abs(beta)<=m)
  -v([z^beta] frac(X_i (z)^alpha,J(p_i (z)))). $
Only inverse series at the selected sheet occur.]

*Proof.* The family $G(x)=z$ has a perfect residue pairing over $O\{z\}$, given generically by summing products divided by the Jacobian. Here is a verification using just the different identity on the disk.

Write $G(x)-G(y)=B(x,y)(x-y)$ by divided differences with $B(x,x)=D_x G(x)$. Express $det B$ in the tensor square of the free algebra over $O\{z\}$ in a fixed basis. Its coefficient matrix $C$ is integral. Evaluating the two variables at $p_i (z),p_j (z)$ yields zero off the diagonal, since the difference of the points is a nonzero kernel vector. On the diagonal it gives $J(p_i (z))$. Thus $C$ is the inverse Gram matrix of the indicated pairing over $K[[z]]$. At $z=0$ this pairing is perfect over $O$ by page 113, so $C$ has unit determinant at the closed point. This proves perfection over the full parameter ring and after reduction modulo $(z)^(m+1)$.

The required element on the inverse branches is the constant vector $pi^d e_i$ modulo $(z)^(m+1)$, because inverse substitution preserves vanishing of positive jets. By perfection it is integral exactly when the pairings with all functions are integral. Test the monomials $(x-p_i)^alpha$. Degrees above $m$ vanish after substitution, and Taylor expansion at $p_i$ shows that degrees through $m$ suffice. Their pairings are the series in the theorem multiplied by $pi^d$. This proves the formula. #h(1fr) □

This argument uses no convergence radius for the inverse branches uniform in $pi$. All coefficient tests take place at finite order in the new variables.

#pagebreak()
#tag[PRECISION BOUNDS   /   295]
= Two sharp bounds for every jet order
Write $u_i$ for the largest Smith exponent of $H_i$, equivalently the smallest $u$ making $pi^u H_i^(-1)$ integral. Use $k>=1$. The following bounds include cancellation among the coefficients of the inverse series.
#band[$ b_i + m u_i <= d_i (m) <= b_i+2m u_i. $
For the first derivative the exact result is
$ d_i (1)= b_i + max{u_i, -v(H_i^(-"T") nabla_x J(p_i) slash J_i)} <= 3 b_i. $]

*Proof.* The linear inverse term is $H_i^(-1) z$. Taking the $m$th power of one component and a pure $m$th power of one input attaining the worst pole gives the lower bound on page 294. For the upper bound solve recursively. Each degree-$j$ coefficient of $X_i$, $j>=1$, has pole order at most $(2j-1)u_i$. Indeed, multiplying at least two earlier terms of degrees summing to $j$ costs at most $(2j-2)u_i$, followed by one inverse matrix.

The normalized Jacobian is
$ frac(J(p_i (z)),J_i)=det(1+H_i^(-1)(D_x G(p_i (z))-H_i)). $
Every degree-$j$ entry in the correction costs at most $2j u_i$. The same estimate survives the determinant and reciprocal with constant one. Apply Theorem P. At degree one direct differentiation of the reciprocal gives the stated vector, and $u_i<=b_i$. #h(1fr) □

== Sharpness and cancellation
For $G=x^2-pi^(2b)$, $b>=1$, the inverse branch $sqrt(pi^(2b)+z)$ gives reciprocal Jacobian with nonzero coefficient of order $-(2m+1)b$ in degree $m$. For the lower bound take $G=pi^(m+1)x+x^(m+2)$ at the zero sheet over $CC$. Through degree $m$ the reciprocal Jacobian is constant and the inverse has only the term $z/pi^(m+1)$.

For monic $G=product_j (x-r_j)$ in one state variable,
$ d_i (1)=2b_i+max(0,-v(sum_(j!=i) 1/(r_i-r_j))). $
For $(-pi,0,pi)$ the middle order is four and the outer two are five, despite identical ordinary conductors of two.

#pagebreak()
#tag[THE GRADIENT CONDITION   /   296]
= An intrinsic test for a critical order <inertia>
Work over the original analytic disk, with parameter $t$ and residue field $K_0$. Use a minimal presentation on page 292, so $D_x G(0,0)=0$ and the number of variables $k$ is the special embedding dimension. One obtains it by solving out independent linear equations. Write $frak(m)$ for the ambient maximal ideal.

Given $h in P$, take its stationary lift $F$. Write
$ nabla_x F=C_F G, quad R(h)=C_F (0,0) in "Mat"_k (K_0). $
Rows are the coefficients of the state derivatives in $I slash frak(m) I$, in the basis of the equations. They are well defined since the $G_j$ are minimal generators. Changing the stationary lift by an element of $I^2$ changes its gradient by elements of $frak(m) I$, by minimality. Thus $R$ factors through a linear map on $P slash t P$, killing constants.

#band[*Theorem Q.* A height $h in A$ comes from a function with critical ideal exactly $I$ if and only if $h in P$ and $det R(h) != 0$. In particular, a minimal complete intersection presentation admits a potential if and only if the determinant of this linear matrix on $P slash t P$ is not the zero polynomial.]

*Proof.* Use the exact lift criterion on page 292 and Nakayama on the ideal. The last assertion uses that the residue field is infinite and every residue class lifts. A different minimal presentation lifts to an analytic change of variables as in L. Equation changes and the chain rule only change the bases on the two sides of the matrix at the origin. #h(1fr) □

== Constructing the data
The order as an algebra supplies this test. Lift a basis of the cotangent space of its special algebra to generators, compute relations, and use the relative conormal map. In a basis of the resulting kernel $P$ choose stationary lifts and form the constant matrices above. This requires the coefficient data of the order. Ordinary restriction values do not give these matrices, as the same-height example demonstrates.

The theorem concerns minimal coordinates. Any prescribed extra nonsingular quadratic form can be added independently. For a nonminimal potential, first split it off and retain its inertia as on page 282.

#pagebreak()
#tag[INTEGER MORSE INDICES   /   297]
= Reading inertia from the special fiber
Take a real potential as in Q. On a real normalization branch use a parameter $w$, positive or negative on the chosen half-branch. Evaluate the equation Jacobian along it and choose a Smith decomposition over convergent series
$ U (D_x G) V=T="diag"(w^(e_j)), quad e_1<= dots <=e_k. $
For each distinct exponent $e$ take the corresponding principal block $B_e$ of the constant matrix $V(0)^("T") R(h) U(0)^(-1)$. Denote by $n_-$ the number of negative eigenvalues counted with multiplicity.

#band[*Index formula.* The $B_e$ are symmetric and invertible. With $epsilon="sign"(w)$ the index on the half-branch in minimal coordinates is
$ sum_e n_- (epsilon^e B_e). $
Add the index of any quadratic part removed earlier. In particular the mark in $P slash t P$ suffices for every labelled index.]

*Proof.* At the moving point the gradient vanishes and the Hessian is $C_F D_x G$. Congruence by $V$ gives $B(w)T$ with $B=V^("T") C_F U^(-1)$ invertible. Symmetry gives $B_(i j) w^(e_j)=B_(j i) w^(e_i)$. Thus $B(0)$ is block upper triangular and its diagonal blocks are symmetric and invertible. Congruence by $"diag"(abs(w)^(-e_j/2))$ gives a matrix tending to the direct sum of the signed blocks, since all cross terms tend to zero. Inertia is locally constant at this invertible limit. #h(1fr) □

== Every compatible assignment
Fix the real order and vary the mark. Form the indicated real symmetric matrices of linear forms in the coordinates of $P slash t P$. Their symmetry also holds for singular choices by the same differentiated identity. The attainable lists of indices are exactly the simultaneous inertia patterns off $det R=0$. This is a finite real algebraic feasibility problem. A single height variable in this vector space must work on every branch.

By the statistical realization theorem on pages~17–21 of the application, every such pattern for fixed $k$ and bounded rank occurs locally at positive data in one rational covariance model. The additional square is positive. The realized heights are subject to the positive scale and common additive term of that theorem.

#pagebreak()
#tag[FINITE HEIGHT DATA   /   298]
= A conductor threshold for every index
Fix an order and a matching of its sheets including descent. Compare heights of stationary functions after splitting, with all valuations in split units. Write $d_i=d_i (1)$. If all differences have orders *strictly larger* than $d_i$, their difference lies in $pi P$ after splitting. By flat base change the marks agree in the original residue space $P slash t P$. Thus Q and the index formula apply identically. By page 295, orders through $b_i+2u_i$ always suffice.

The strict inequality is needed for some small ranks. The two potentials $plus.minus(x^3/3-t^(2b)x)$ have the same order and exchange the two labelled indices. Their height differences have exact order $3b=d_i$.

#band[*Theorem R.* At a single collision of rank $n>=5$ it suffices to have
$ v(h_i-h'_i)>=d_i quad "on every sheet". $
If one mark generates the critical ideal, the other does as well. The two give identical labelled indices on every real half-branch with the same extra quadratic data. Equivalently, one may discard the entire conductor of $P$.]

*Proof.* Use a stationary potential $F$ for the first mark and choose $G=nabla_x F$ in minimal coordinates. The conductor is the sum of the supported lattices $pi^(d_i) O e_i$. We work after splitting, and prove the assertion for any combination of their generators. The argument at the closed point then descends, since the matrices for real potentials at the origin are real.

Write $S_0$ for the central ambient ring, $I_0=(G(x,0))$, $A_0=S_0 slash I_0$ and $frak(n)$ for the maximal ideal of $A_0$. This is an Artinian local Gorenstein algebra with a one-dimensional socle. We have $frak(n)^3 != 0$. Otherwise $frak(n)^2$ has dimension at most one, and the dimension over the residue field is at most $k+2$. For $k>=3$, the $k$ equations can eliminate at most $k$ of the $binom(k+1,2)$ quadratic monomials modulo cubes, a contradiction. For $k<=2$ the rank bound contradicts $n>=5$. Consequently the socle is contained in $frak(n)^3$.

#pagebreak()
#tag[PROOF OF THE THRESHOLD   /   299]
= A nilpotent change of the gradient
Let $H$ be a stationary lift of a supported generator on sheet $i$. Since $u_i>0$ in minimal coordinates, $d_i>b_i$. The mark therefore belongs to $pi A$, so $H(x,0)=v^("T") G(x,0)$ for a column $v$ over $S_0$. Write $W="Ann"_(A_0)(frak(n)^2)$. We claim that modulo $I_0$
$ v_j in W, quad tau(x_l v_j)=tau(x_j v_l), $
where $tau$ is the residue functional of page 294 at the closed point, with perfect multiplication pairing.

Indeed $(x_l-p_(i l))(x_r-p_(i r)) H$ has zero values and first derivatives on every sheet, hence lies in $I^2$. Specialize and use the conormal basis to get $v_j in W$. For symmetry pair $H$ with $x_l-p_(i l)$ in the deformation $G(x)=z$ on page 294. The coefficient of $z_j$, reduced modulo $pi$, equals $tau(x_l v_j)$ since the central $H$ equals $v^("T") z$. On the inverse branches $H$ is constant through first order, supported at $i$. Thus the same coefficient is the reduction of
$ pi^(d_i) (H_i^(-1))_(l j) slash J_i. $
It is integral by page 295 and symmetric since $H_i$ is a Hessian. Both claims are linear, hence hold for arbitrary combinations of the supported changes.

Let $D=v · nabla_x$. Differentiating $H(x,0)$ shows $D G in I_0 S_0^k$ by stationarity and Hessian symmetry. Thus $D$ induces a derivation of $A_0$ with image in $W$, killing $frak(n)^3$. For $a,b in frak(n)$ the products $b D(a),a D(b)$ are in the socle and equal by the pairing symmetry, since only linear terms matter. If $b in W subset.eq frak(n)$, then $a b$ is in the socle, so $0=D(a b)=2b D(a)$. Perfect pairing gives $D(a) in W^⊥=frak(n)^2$.

Thus $v$ has no constant or linear terms. The derivation raises order, so induces a nilpotent on $I_0 slash (x) I_0$ since $I_0$ contains a power of $(x)$. This is the matrix $R([H])$ up to transpose, since the derivatives of $v$ vanish at zero. The segment from the identity to $1+R([H])$ stays invertible. Apply Q and continuity of the inertia blocks to finish. #h(1fr) □

#pagebreak()
#tag[THE FOUR-SHEET BOUNDARY   /   300]
= Rank four genuinely differs
For a real example with four simple real sheets, all with distinct generic values, take
$ F=x^3/3-x y^2+t(x^2+y^2)/2+t^3 y,
quad F'=t^3/3-F. $
The gradient ideals coincide. Set $(x,y)=t(X,Y)$, and divide $F$ by $t^3$. At $t=0$ the limiting function has critical points
$ (0,0), quad (-1,0), quad (1/2,plus.minus sqrt(3)/2). $
Its Hessian is $mat(1+2X,-2Y;-2Y,1-2X)$. The determinants are $1,-3,-3,-3$. All points lift analytically. They exhaust the germ since the leading central score quadratics have no common projective zero. Each equation Jacobian has Smith orders $(1,1)$, so $b_i=2$ and $u_i=1$.

== The critical values
For the scaled function the perturbation term is $t Y$. At the first point the value is $O(t^2)$, while at the outer three it is $1/6+t Y_i+O(t^2)$, with $Y_i$ the distinct limiting second coordinates. This follows by differentiating along the critical points. Thus $F'-F$ has order three on the first sheet and order at least four on the other three.

== The conductors
The initial sheet has $(x,y)=O(t^2)$ and $J=t^2-4(x^2+y^2)$. Its Jacobian gradient has order at least two. Page 295 gives $d_1=3$. On the outer sheets the Jacobian gradient has order one and the inverse Hessian is $t^(-1)$ times an invertible integral matrix. Thus $d_i=4$ there.

#band[The marks agree modulo the conductor of $P$. Yet for $t>0$ the first sheet has index zero for $F$ and index two for $F'$. On the three outer sheets both functions have index one. The rank hypothesis in R is sharp.]

[13] G. Ishikawa, #link("https://www.math.sci.hokudai.ac.jp/~ishikawa/IshikawaGoo-Kobe11-revised.pdf#page=3")[*Openings of differentiable map-germs and unfoldings*], definition preceding Definition 1.1. The relative differential kernel and finite-order calculations on pages 292–299 are developed here for the complete intersection source.

#pagebreak()
#tag[MINIMAL LINEAR INFORMATION   /   301]
= The determinant decides which marks matter
Assume some mark generates the critical ideal. On $V=P slash t P$ form $D(h)=det R(h)$ and the linear subspace
$ N={v in V : partial_v D " is the zero polynomial"}. $
This uses the directional derivative as a polynomial on all of $V$. It can be computed by a coefficient matrix. Changes of bases multiply $D$ by a nonzero constant and preserve the intrinsic subspace.

#band[*Theorem S.* The quotient $V slash N$ suffices for gradient generation and every real labelled index. It is the smallest linear quotient for deciding generation over $CC$. If some real generating mark has a definite Hessian on some real half-branch, it is also the smallest linear quotient for recovering all real labelled indices, even among marks already known to generate.]

*Proof.* Translation by each $v in N$ preserves $D$ along entire lines. Every segment between generating marks with the same image stays invertible, so the block indices on page 297 are constant. Conversely over $CC$, if $partial_v D$ is nonzero, choose $h$ with $D(h) partial_v D(h) != 0$. The polynomial $D(h+s v)$ is nonconstant and has a complex root. A linear statistic killing $v$ cannot detect the loss of generation.

In the real case use the definite half-branch and one generating mark $h_0$ giving definiteness. Up to a constant the determinant is the product of the determinants of the signed blocks on this branch, by block triangularity. Thus a direction outside $N$ changes at least one block by a nonzero real symmetric matrix. A quadratic form of this change is nonzero on some vector. For one sign of sufficiently large $s$, that vector in the changed block of $h_0+s v$ has sign opposite to the original definite sign. Avoid the finitely many roots of $D$ on this line. The total index has changed, proving necessity. #h(1fr) □

For a linear observation of the heights, consider the possible differences in its kernel intersected with $P$, reduced into $V$. If this image is a vector subspace, containment in $N$ suffices and in the definite case is necessary. In particular testing successive truncations gives the optimal common jet precision by finite linear algebra. The upper bound on page 298 terminates the search.

#pagebreak()
#tag[PRODUCT ORDERS   /   302]
= One sign per factor
Suppose a real order comes with the presentation
$ G_j (x)=product_(l=1)^(n_j)(x_j-r_(j l)(t)), quad 1<=j<=k, $
where $n_j>=2$ and the analytic real roots in each factor are generically distinct and vanish at zero. Use the product labelling. Allow *every* potential with this gradient ideal, including potentials coupling the variables.

#band[*Theorem T.* On either side of zero, order the roots in each factor increasingly. At the point with positions $(l_1,dots,l_k)$, the index in minimal coordinates is the number of negative signs in
$ (sigma_j (-1)^(n_j-l_j))_(1<=j<=k). $
All $2^k$ sign lists $(sigma_j)$ occur. A comparison of the two heights on any one adjacent edge in each factor determines the list, and $k$ binary answers are necessary in the worst case.]

*Proof.* The displayed equations give a minimal presentation. For any stationary lift, $C_F D_x G$ is symmetric modulo the ideal. In the central algebra with relations $x_j^(n_j)=0$, the off-diagonal identity reads
$ (C_F)_(i j) n_j x_j^(n_j-1)=(C_F)_(j i) n_i x_i^(n_i-1). $
Compare the pure power of $x_j$ to obtain $R(h)_(i j)=0$ for $i != j$. The diagonal entries are nonzero by Q. Choose their signs as $sigma_j$. Smith reduction of the diagonal Jacobian on each sheet gives the formula by page 297, since the sign of the derivative at a root is $(-1)^(n_j-l_j)$.

Hold the other variables at roots. Along an edge the remaining derivative is exactly $(C_F)_(j j) G_j$. Its sign on an adjacent open interval is $sigma_j$ times the sign of $G_j$ there, so the sign of the oriented height difference determines $sigma_j$. Taking sums of independently signed primitives of the $G_j$ realizes every list. Two different lists give different labelled indices, since moving along an edge changes the index by a signed unit determined by that factor. The binary lower bound follows. #h(1fr) □

The presentation, order of roots and edge labels are part of this comparison. The result concerns the additional information about the potential once the order and its factors are known.

#pagebreak()
#tag[OPTIMAL PRECISION FOR PRODUCTS   /   303]
= The closest pair need not set the precision
In Theorem T put
$ a_j=min_(l!=r) v(r_(j l)-r_(j r)), quad
 p_j=(n_j+1)a_j, quad p=max_j p_j. $
All valuations on this page use $v(t)=1$. The exponents $a_j$ are read from two-sheet colengths along factor edges. Terms through degree $p$ of all labelled height differences suffice, and terms through degree $p-1$ do not suffice in general for this very same order.

*Proof.* On $t>0$, pick adjacent roots in factor $j$ belonging to two consecutive distinct clusters after subtracting one root and dividing by $t^(a_j)$. The integral of $G_j$ between them has exact valuation $p_j$. The change of variable contributes one power of $t^(a_j)$ and all factors together contribute $n_j$ more. The limiting polynomial has constant nonzero sign inside the limiting open gap and its integral cannot vanish. Including $(C_F)_(j j)$ multiplies this limit by the nonzero central coefficient. Page 302 now recovers $sigma_j$ and hence the indices on both sides.

All edge integrals of $G_j$ have order at least $p_j$ by the same change of variable. In the separated potentials used on page 302, choose a primitive based at one root and flip its sign in a factor attaining $p$. All heights still agree through degree $p-1$ while the labelled index function changes. #h(1fr) □

== Examples
For $G=x(x-t)(x-t-t^N)$ with $N>1$, precision four suffices although the conductor of the ordinary order at either close root grows with $N$. For $G_j=x_j^2-t^(2a_j)$ the answer is $3 max_j a_j$ for $2^k$ real sheets.

The second example makes the quotient on page 301 explicit. Write $h=sum_S c_S product_(j in S)x_j$ with $c_S in O$. Then $h in P$ precisely when $v(c_S)>=2 max_(j in S) a_j$ for every nonempty $S$. Indeed the derivative in direction $j$ must be in $2x_j A$. Subtracting $G_j$ times that derivative divided in $A$ by $2x_j$ kills it. The singleton coefficients give $R(h)_(j j)=-3/2 (c_({j})/t^(2a_j))(0)$, and higher products contribute zero by degree. Thus the minimal linear quotient has dimension $k$.

#pagebreak()
#tag[REAL DETERMINANT FACTORS   /   304]
= A minimal quotient without definiteness
In the real setting of page 301 suppose the input is promised to generate. Factor $D$ over $RR$ and retain the distinct irreducible factors $p$. At a real point of $p=0$ with $d p != 0$ and all other factors nonzero, a small ball has two sides. The vector of labelled indices is constant on each side, by page 297. Call $p$ active if at some such point the vectors differ. Put
$ N_R=⋂_(p " active") {v in V : partial_v p=0 " identically"}. $
Use $N_R=V$ for an empty intersection.

#band[*Theorem U.* A linear observation of the residue mark recovers all real labelled indices on $D != 0$ if and only if its kernel is contained in $N_R$. Thus $V slash N_R$ is the unique smallest quotient for this problem.]

*Proof.* Suppose $v$ is in the kernel and $partial_v p$ is nonzero for an active factor. At some point of a relatively open patch with a jump the directional derivative is nonzero. Indeed a polynomial vanishing throughout a smooth real patch is divisible by $p$. This follows by choosing a transverse coordinate and taking the resultant in that coordinate, since the patch projects onto an open set. But $partial_v p$ has smaller degree. Moving a short distance in each direction along $v$ now gives two indistinguishable inputs with different answers.

Conversely take $v in N_R$, $v != 0$. Consider any segment parallel to $v$ with generating endpoints. Perturb both ends by a common small translation. For a generic such translation the whole line misses every factor constant along $v$ and meets all other factors only at simple mutually disjoint roots. Indeed in coordinates with last axis $v$, the nonconstant factors are squarefree and pairwise coprime over the rational function field of the remaining coordinates. Avoid the finitely many nonzero discriminants, leading coefficients and resultants. The real crossings are then smooth crossings of inactive factors. None changes the answer. The endpoint indices are unchanged by small perturbations. This proves sufficiency. #h(1fr) □

The criterion also works if only a specified list of branches or a single side matters. Use just those indices in the definition of activity. It does not decide generation on the omitted determinant factors.

#pagebreak()
#tag[TESTING A REAL FACTOR   /   305]
= Which crossings change an index?
For one half-branch assemble the signed blocks on page 297 into a single real symmetric matrix $B(h)$ of linear forms. Over the localization of the polynomial ring at an irreducible factor $p$, diagonalize by congruence as
$ B(h) tilde.op "diag"(p^(a_j) u_j), quad a_j>=0, $
where every $u_j$ is a unit there. This ring is a discrete valuation ring. Pick an entry of least order. If no diagonal entry attains it, add the corresponding two basis vectors to obtain a diagonal pivot, using that two is a unit. Clear its row and column and continue.

#band[*Test for activity.* Avoid the zeros of the denominators, the specialized units and the change-of-basis determinant. At a smooth real point of $p=0$ away from the other factors, the index on the negative side of $p$ minus that on the positive side is
$ sum_(j : a_j " odd") "sign"(u_j). $
A factor is active exactly when this sum is nonzero at some such point for at least one selected half-branch.]

This is immediate from the signs of the diagonal entries. Excluding the extra polynomial zeros loses no open patch by the divisibility argument on page 304. Thus deciding activity reduces to finitely many polynomial sign conditions. An odd determinant multiplicity forces a jump wherever a smooth real patch exists and a half-branch is selected. Even multiplicity requires the signed sum. Compare the classical partial-signature approach to spectral flow [14].

== A real loss of information that is harmless
In two real variables put $z=x+i y$ and take the real part of $z^3/3-t^2 z$. On complexification the order is the product presentation $z^2=t^2$, $w^2=t^2$ in independent coordinates $z,w$, with conjugation interchanging them. The two real sheets satisfy $z=w=plus.minus t$.

By page 302 the central gradient matrix in these coordinates is diagonal. Its entries are conjugate for real potentials and all such pairs occur by taking real parts of complex multiples of the displayed function. Thus the determinant is proportional to $a^2+b^2$ in two independent real coordinates on the mark space. There is no active factor. All generating marks give index one on both real sheets. The generation test still uses both coordinates.

[14] Giambò, Piccione and Portaluri, #link("https://comptes-rendus.academie-sciences.fr/mathematique/articles/10.1016/j.crma.2004.01.004/")[*Computation of the Maslov index and the spectral flow via partial signatures*].

#pagebreak()
#part[XXI   /   Caustic, Maxwell and Stokes multiplicities][GENERIC DEFORMATIONS   /   306]
= Multiplicity of the caustic <caustic>
Let $f:(CC^n,0) arrow.r (CC,0)$ have an isolated critical point of Milnor number $mu$. The *caustic* of a versal deformation is the reduced locus of parameters with a degenerate critical point nearby. Let $C(f)$ be its multiplicity at the origin, zero for the empty germ. Vassiliev [15, p. 2] asks whether $C(f)<=n mu$ in general. The following argument gives an affirmative answer.

Put $G=nabla f$, $I=(G_1,dots,G_n)$ and $c="lct"_0(I)$. On the inverse image of a generic line $G(x)=t a$ take the evaluation action of the original finite algebra, split with $v(t)=1$. Set $b_i=v(det D G(x_i))$ for its geometric sheets. With redundant quadratic variables retained we have

#band[*Theorem V.* The caustic multiplicity and its bounds are
$ C(f)=-2 Z'_0 = sum_i b_i <= mu(n-c)
 <= n mu (1-mu^(-1/n)). $
In fact $b_i<=n-c$ separately on each sheet. Equality of the two ends holds exactly when the first nonzero homogeneous part of $f$ has an isolated critical point.]

Here $b_i$ is itself the loss in colength on deleting one label, by page 114. Thus the bounds concern measurements of the evaluation action. The proof of the bound on $b_i$ uses ordinary inverse branches. Even the assertion $C(f)<n mu$ requires no threshold estimate. The threshold gives a sharp improvement in terms of $n$ and $mu$ and specifies its equality cases.

One may first split off nonsingular quadratic variables and use the residual dimension in the last bound. The Milnor number and the caustic are unchanged. The case of residual dimension zero has $mu=1$ and $C(f)=0$.

== Sources and scope
[15] V. A. Vassiliev, #link("https://arxiv.org/pdf/1701.03909#page=2")[*Multiplicities of bifurcation sets of Pham singularities*], question after (5). We address the stated inequality here. We make no assertion about priority or whether that question remained open.

#pagebreak()
#tag[REDUCED DISCRIMINANT   /   307]
= Why a norm counts once
Use a large polynomial unfolding
$ F(x,a,b)=f(x)-a dot x - sum_j b_j phi_j (x), $
including all nonlinear monomials through at least degree five and enough to span the central critical algebra together with linear functions and one. A free constant can be added. This is versal by the flow on page 285. In general we use right versality with constants included or supplied separately.

All such versal families have the same reduced caustic multiplicity. Indeed take a basis of the central algebra as on page 285. The map to the corresponding unfolding has differential given, up to coordinates, by reduction of the parameter derivatives modulo $I$. This is onto for a versal family, by applying versality to the basis unfolding and differentiating. Thus the map is a submersion. The caustic pulls back and adding smooth parameters preserves multiplicity.

#band[In the displayed unfolding a reduced local equation of the caustic, up to a unit, is the norm of the state Hessian determinant in the finite critical algebra.]

*Proof.* The critical incidence is smooth since the equations solve for $a$. Its projection to the parameters is finite flat of degree $mu$ locally, by the parameter argument on page 282. The norm vanishes precisely over a degenerate point. On the incidence, quadratic perturbations give all symmetric Hessians and cubic perturbations give all third derivatives after lower jets are fixed. Generically on the determinant divisor there is exactly one null direction with nonzero third derivative along it. The exceptional conditions have codimension at least two in the incidence.

Two distinct degenerate points also project to codimension at least two. At fixed distinct positions the two gradients and both Hessians can be specified independently. To prescribe jets of order two at one, multiply by the cube of an affine form zero at the other and invert this factor to order two at the first. Degree five suffices. The $2n+2$ conditions on the parameters have $2n$ free position coordinates. Finiteness of the projection preserves the dimension bound on taking closure.

At the remaining general point eliminate the nonsingular variables. The last derivative has a double zero, and a linear perturbation varies its constant term transversely. Weierstrass preparation gives a quadratic with simple discriminant divisor. The product of its two root derivatives is minus that discriminant. All omitted factors are units. #h(1fr) □

#pagebreak()
#tag[LINEAR PERTURBATIONS   /   308]
= Which slice computes the multiplicity?
An arbitrary subfamily can overcount the caustic. We show that the special perturbations $f-t a dot x$ suffice for the multiplicity in the entire versal base.

For general $a$ in a small ball write $X_i (t,a)$ for the $mu$ solutions of $G(x)=t a$. After a common substitution $t=u^L$ these are holomorphic in $(u,a)$ and zero at $u=0$. Indeed the first nonzero homogeneous term of the discriminant of $G$ is nonzero on a suitable ball. The punctured disk times this ball has cyclic fundamental group. After killing the finite permutation, bounded branches extend across zero. Shrink further so the leading coefficients under consideration do not vanish.

Take a general line $(t a,t b)$ in the larger family of page 307. Its equations have the form
$ G(x)=t(a+R_b (x)), quad R_b (0)=0. $
On branch $i$ solve
$ a_i=a+R_b (X_i (t,a_i)), quad Y_i=X_i (t,a_i). $
The implicit derivative in $a_i$ of the equation with all terms on the left is the identity at $u=0$. Thus $a_i$ is holomorphic with initial value $a$. The resulting solutions are distinct. If two $Y_i$ agreed then their $a_i$ would coincide, contradicting simplicity over that direction.

#band[The Hessian determinant on $Y_i$ has the same order as on $X_i$. The order of every pairwise difference of positions is also unchanged.]

Indeed $D_a X_i=t(D G(X_i))^(-1)$ has entries vanishing at zero. Factoring $D G(Y_i)$ from $D G(Y_i)-t D R_b (Y_i)$ leaves a determinant with constant term one. Substitution of $a_i$ preserves the original leading term. For positions subtract $X_j (t,a_i)$ between $Y_i$ and $Y_j$. The term due to changing $a_i$ to $a_j$ has order strictly larger than $v(Y_i-Y_j)$, since $a_i-a_j$ has at least that order and $D_a X_j$ vanishes. Here vector order is the minimum of its coordinate orders.

The norm on a general line therefore has order $sum_i b_i$. This proves the first equalities of V by pages 113 and 307. No assumption that the image of a branch divisor of $G$ occurs with multiplicity one is needed.

#pagebreak()
#tag[INVERSE BRANCHES   /   309]
= Two bounds on each sheet
These estimates work for every finite holomorphic map germ $G:(CC^n,0) arrow.r (CC^n,0)$. Let $r_i=v(X_i)>0$ in the notation of page 308. Differentiation with respect to the direction does not decrease the generic order, since the coefficients of the series vary holomorphically and the first nonzero term was chosen generically. Hence
$ n-b_i=v(det D_a X_i)>=n r_i. $
In particular $sum b_i<n mu$. This already proves the inequality asked in [15]. On a branch of ramification index $e$, every one of its $e$ sheets has $r_i>=1/e$. Thus each branch saves at least $n$ in this estimate.

== The threshold bound
Use the convention that $c$ is the supremum of $s$ for which $norm(G(x))^(-2s)$ is locally integrable in complex volume at zero. For $0<s<c$ change variables to $y=G(x)$ off the branch locus. The integrand in $y$ becomes
$ norm(y)^(-2s) sum_(G(x)=y) abs(det D G(x))^(-2). $
All summands are nonnegative. Integrate in a small open set of directions $y=t(1,z)$ where the leading coefficients of page 308 stay bounded away from zero and infinity after shrinking. A fixed angular sector of the punctured $t$-disk suffices to follow a single sheet. The complex volume factor is $abs(t)^(2(n-1))$ and $norm(y)$ is comparable with $abs(t)$ there.

#band[The radial integral for sheet $i$ is comparable to
$ integral_0^epsilon rho^(2(n-1)-2s-2b_i+1) dif rho. $
Its finiteness forces $s+b_i<n$. Letting $s$ increase to $c$ gives $b_i<=n-c$.]

This use of a generic sector gives an inequality only. More special directions can affect integrability. For example $G=(x^p,y^q)$ has $b_i=2-1/p-1/q$ on all sheets and $c=1/p+1/q$ by direct integration. The bound can therefore be sharp even with unequal exponents.

#pagebreak()
#tag[SHARP CONSTANT   /   310]
= When the homogeneous bound is attained
Keep the gradient ideal $I$. Let $e_j$ be the mixed multiplicity of $j$ copies of $I$ and $n-j$ copies of the maximal ideal. Then $e_0=1$, $e_1="ord"(I)$ and $e_n=mu$, the last equality because $I$ is a parameter ideal. Write $p=e_1$.

By the threshold inequality of Demailly and Pham [16] in the ideal form of [17],
$ c >= sum_(j=1)^n e_(j-1)/e_j >= n mu^(-1/n). $
The second inequality is the arithmetic-geometric mean inequality. Thus the mixed multiplicities give an intermediate upper bound in V. The last bound also follows from [18].

== Equality
If $C(f)=n mu(1-mu^(-1/n))$, all the ratios are equal. In particular $mu=p^n$. The degree $p$ parts of the $G_i$ must have no common projective zero. Indeed, otherwise put such a direction on the first axis. Every monomial of $I^k$ has total degree at least $p k$ and degree at least $(p+1)k$ for weights $(1,2,dots,2)$. In addition to all monomials of degree below $p k$, these inequalities exclude a region containing a positive constant times $k^n$ monomials, near the first axis above $p k$. This contradicts the leading term $mu k^n/n!$ of the colength.

Conversely suppose the initial gradient forms have no common projective zero. Put $t=u^p$ and $x=u z$. The limiting equations after division by $t$ are a finite homogeneous map over a generic value $a$, with $p^n$ simple solutions by Bézout. All lift, and all solutions have bounded $z$ by the uniform lower bound on the initial map on the unit sphere. Hence $mu=p^n$ and every Jacobian order is $n(p-1)/p$. This proves V. #h(1fr) □

[16] J.-P. Demailly and P. H. Hiệp, #link("https://arxiv.org/pdf/1201.4086#page=2")[*A sharp lower bound for the log canonical threshold*], Theorem 1.5.

[17] C. Bivià-Ausina, #link("https://arxiv.org/pdf/1502.05163#page=2")[*Log canonical threshold and diagonal ideals*], (3) and Remark 7.

[18] T. de Fernex, L. Ein and M. Mustaţă, #link("https://arxiv.org/pdf/math/0205171")[*Multiplicities and log canonical threshold*], Theorems 1.2 and 1.4.

#pagebreak()
#tag[CRITICAL VALUES   /   311]
= A derivative in a generic direction <maxwell>
Return to a full versal deformation $F(x,u)$, taking $f(0)=0$ and including a constant parameter. Write $u=t a$ and choose a generic direction. Work over a small ball of directions with holomorphic labelled branches after a common power substitution, as on page 308. Let $p_i$ be the critical points and $h_i=F(p_i,t a)$ their values. The parameter derivatives evaluated there form a matrix
$ V_(j i)=(partial_(u_j) F)(p_i,t a). $
Its rows generate the entire evaluation order $A$ by versality, finiteness and Nakayama. For a fixed nonzero complex column $w$ put
$ lambda(w)=min_j v((V w)_j). $
This is the order of the ideal of contractions of the rows with $w$. Thus it is independent of generators. As a measurement it uses the single column $V w$ in the evaluation construction. Ordinary labelled restrictions only supply columns and submatrices selected from $V$.

#band[*Generic height formula.* For any prescribed finite collection of nonzero constant weights and all their permutations, a general direction gives
$ v(sum_i w_i h_i)=1+lambda(w). $]

*Proof.* Set $H=sum_i w_i h_i$. Since every state gradient is zero, $D_a H=t (V w)^("T")$. The right side is nonzero by full column rank. Differentiating the holomorphic coefficients in the direction variables does not lower the generic order. Conversely
$ sum_j a_j partial_(a_j) H=t partial_t H. $
This follows on the punctured family by varying $t a$ radially. The first nonzero exponent of $H$ is positive, so the right side has the same order as $H$. The two bounds coincide. Finitely many generic requirements can be imposed together. #h(1fr) □

For $w=e_i-e_j$ one gets $lambda(w)=v(p_i-p_j)=delta({i,j})$. The coordinates are among the available analytic functions and every analytic difference belongs to their difference ideal. This order is also unchanged in the passage to a linear perturbation on page 308. The formula for general $w$ uses the full versal directions. Special perturbations can leave a linear relation between distinct heights identically zero.

#pagebreak()
#tag[MAXWELL MULTIPLICITY   /   312]
= Two loci from one evaluation action
Let $M(f)$ be the multiplicity of the reduced closure of the locus of two distinct Morse points of equal value in the versal base. Write $D=delta(E)$ and $c_(i j)=delta({i,j})$ for the full and pair colengths over a generic line, in base units. One can use the gradient line of page 306.

#band[*Theorem W.* With $N=binom(mu,2)$, the two multiplicities are
$ C(f)=2D, quad M(f)=N+sum_(i<j)c_(i j)-3D. $
In particular the full and pair first variations determine both. Moreover
$ N-C(f)<=M(f)<=3/2(N-C(f)). $]

*Proof.* The first formula is V. The discriminant of the monic polynomial of critical values is the product of all squared height differences. On the simple locus the heights are independent local coordinates after retaining unused smooth parameters, by the rank of $V$ on page 311. Hence a generic Maxwell point contributes order two. At a generic caustic point there is a single fold as on page 307. The two nearby critical values differ to order $3/2$ in a transverse parameter, by integrating the quadratic derivative times a unit between its two roots. Other values are generically distinct and different from the fold value. Indeed on the caustic the evaluations at the distinct points are independent even with the null derivative prescribed to be zero, by surjection onto the whole critical algebra.

Thus the discriminant divisor is three times the caustic plus twice the Maxwell divisor, as in [15, p. 4]. Taking the multiplicity on a general line, page 311 gives $3C+2M=2N+2 sum c_(i j)$. This proves the formula.

A generic linear state coordinate separates at the exact pair orders. Its powers give a Vandermonde determinant, so $D<=sum c_(i j)$. For the other bound, restrict the function to the segment between two critical points. Its first derivative vanishes at both ends and its third derivative has order at least $3c_(i j)$ in the segment parameterization. Taylor expansion gives $1+c_(i j)>=3c_(i j)$, hence $c_(i j)<=1/2$. Substitution gives both inequalities. #h(1fr) □

#pagebreak()
#tag[EXTREMES   /   313]
= The two equality cases
Assume $mu>1$ and first split off nonsingular quadratic variables. Write $k$ for the remaining dimension. Pair contacts are preserved under analytic state isomorphism and by adjoining the zero coordinates in a split presentation.

#band[The lower bound of W is attained exactly at corank one. The upper bound is attained exactly when the residual cubic has an isolated critical point. The cases overlap at $mu=2$.]

For the lower bound, equality says that the projected linear coordinate of page 312 generates the order, since the suborder has the same colength. This forces embedding dimension at most one on the special fiber, whose cotangent dimension is $k$. Conversely in one variable that coordinate generates the full order. In particular the lower endpoint at $mu$ is $(mu-1)(mu-2)/2$ for the univariate power.

For the upper bound all contacts have to be $1/2$. Use the gradient inverse $G(x)=t a$ of page 308. The average of the positions is a holomorphic trace divided by $mu$, zero at the origin. Thus each sheet has position order at least $1/2$. In the variables $x=t^(1/2) z$ all positions stay bounded and specialize to solutions of
$ Q(z)=a, $
where $Q$ is the degree-two part of $G$. This holds over an open set of $a$, so $Q$ is dominant and its generic affine fiber is simple and finite. The specialized solutions are distinct because all contacts are exactly $1/2$. Bézout gives $mu<=2^k$. On the other hand $I$ is contained in the square of the maximal ideal, so its multiplicity is at least $2^k$ by comparing powers. The monomial argument on page 310 forces absence of common projective zeros. The converse follows from the same scaling with $p=2$.

== Example
For the sum of $k$ cubes, $mu=2^k$, $C=k 2^(k-1)$ and $M=3(N-C)/2$. At $k=2$ this gives $C=4$, $M=3$. A univariate germ of the same Milnor number has $C=3$, $M=3$. The two origins of the equal Maxwell count are visible in the full and pair readings.

#pagebreak()
#tag[GENERALIZED STOKES SETS   /   314]
= A measurement for each linear relation
Fix a nonzero vector $w in CC^mu$ of sum zero, considered up to scaling. Let $W$ be its orbit of distinct lines under permutations. Except for the pair-difference orbit, consider the closure of the locus on the Morse part of the versal base where
$ sum_i w_i h_i=0 $
for some ordering. Take the reduced structure. Examples include the mixed Stokes relation $2h_i=h_j+h_k$ and the pure Stokes relation $h_i+h_j=h_k+h_l$, on distinct indices.

#band[*Theorem X.* The multiplicity of this locus is
$ sum_([w] in W)(1+lambda(w)), $
using the contracted evaluation columns of page 311 on one generic versal line. For the pair-difference orbit the sum counts $M+3 C/2$, as in W.]

*Proof.* Form a polynomial in the ordered values by multiplying one linear form per line in $W$. Permutation acts on this product by a character. If a transposition changed its sign the product would vanish on that pair hyperplane, which would force a pair factor. Thus the polynomial is symmetric and gives a holomorphic function of the critical-value polynomial.

There is no extra caustic component. At a generic fold the only forced linear relation is equality of the two coalescing values, by the independent evaluations on page 312. Off the caustic the map to ordered values is submersive. Each factor occurs simply there and distinct hyperplanes have intersection of codimension two. This proves that the symmetric product is a reduced equation of the specified closure. Take its order on the line using page 311. #h(1fr) □

== What the tensor supplies
For W ordinary colengths suffice, with no height labels or signs. For X one can ask for one additional column per relation by a specified linear combination before forming the one-sheet tensor. Its negative first variation is $lambda(w)$. Classically this is the valuation of the ideal of weighted row sums. In particular the answer uses cancellation of leading coefficients. A calculation using the orders of individual entries of $V$ alone would miss it.

#pagebreak()
#tag[SECTIONAL LOWER BOUND   /   315]
= A lower bound using only the Milnor number <polar>
The inequalities on page 312 still involve $C(f)$. There is a sharp minimum for $M(f)$ at fixed $mu$. Split off nonsingular quadratic variables and write $k$ for the residual dimension. Assume $mu>1$. For $k>=2$ let $d$ be the Milnor number of a generic hyperplane section of the residual germ. Put $d=1$ for $k=1$.

#band[*Theorem Y.* For an arbitrary isolated holomorphic critical point,
$ M(f)>=binom(mu-1,2). $
Equality holds precisely for $k=1$ or for $k=2$ with nonzero residual cubic. In fact if $d>=3$ the right side can be increased by $d-1$.]

The equality class includes all simple types and also germs with moduli. For $k>=2$ the derivatives of a generic section have order at least two, so $d>=2^(k-1)$ by comparison of powers of ideals. When $k=2$ the section is univariate and $d$ is the multiplicity of the residual function minus one. Thus the asserted equality class is exactly $d<=2$.

== Change the parameter on the same curve
Work in residual variables $z$. Choose a generic direction $a$ and put $x=a dot z$, completing this to coordinates $(x,y)$. The curve of page 308 is the polar curve
$ B: quad f_y=0, quad t=f_x. $
Here $B$ also denotes its local ring. Over $t$ it has degree $mu$. Over $x$ it has degree $d$. To check finiteness in the second direction, write $z_i (t,a)$ for the inverse sheets and $H_i=f(z_i)-t a dot z_i$. The proof of page 311 applies to single values and pair differences with *only* the linear parameters, since $D_a H_i=-t z_i^("T")$. Differentiating in $t$ gives $partial_t H_i=-x_i$. Consequently
$ v_t (x_i)=v_t (z_i), quad v_t (x_i-x_j)=v_t (z_i-z_j). $
In particular no branch lies over $x=0$. The degree over $x$ is the length cut out by $f_y (0,y)=0$, as claimed. Every position over $x$ has $v_x (y)>=1$ by the first equality.

#pagebreak()
#tag[THE POLAR CURVE   /   316]
= Comparing the two plane projections
Use $D_t$ and $D_x$ for full colengths of $B$ over the respective disks. All orders are in the indicated base units. In the plane $(x,t)$ let $R$ be the image of $CC\{x,t\}$ in $B$. By separation on page 315 this is a finite birational inclusion. Write $e=dim_CC (B slash R)$ and $mu_B$ for the Milnor number of the reduced curve. Page 113 gives
$ mu_B=2D_t-mu+1=2D_x-d+1. $

Over $t$ the order $R$ is generated by $x$, so its colength is $sum c_(i j)$ by page 315 and Vandermonde. Subtracting the proposed minimum from W gives
$ M(f)-binom(mu-1,2)=e-mu_B. $

Over $x$, let $g_i (x)=f(x,y_i (x))$ be the values on the $d$ polar sheets. They vanish at zero. Their derivatives are the $t_i$, since $f_y=0$. These are distinct as series by birationality of $R$. For $H_x=sum_(i<j)v_x (g_i-g_j)$, the colength of $R$ over this second disk is $H_x-binom(d,2)$. Indeed $R$ is now generated by $t$, and differentiating each difference lowers its order by one. Both colength comparisons add the same $e$ by flat splitting and normalization in base units. Hence
#band[$ M(f)-binom(mu-1,2)=H_x-3D_x-binom(d-1,2). $]

If $d=1$ this vanishes. At $d=2$ the residual section has one state variable $y$ with a cubic leading term. Its derivative is a unit times $(y-y_1)(y-y_2)$. Integration between the two roots gives $H_x=3v_x (y_1-y_2)=3D_x$, since the rescaled integral of $u(u-1)$ is nonzero.

For $d>=3$, the contact estimate on pages 317–318 gives $H_x-3D_x>=binom(d,2)$ since all the positions have order at least one over $x$. The difference is then at least $d-1$. This proves Y subject to that estimate.

#pagebreak()
#tag[CONTACTS ON THREE SHEETS   /   317]
= The cost of a third stationary point
On a split analytic disk consider distinct positions $p_i$ through the origin and values $h_i$ of one analytic function stationary at them. Write $v$ in split units. On any subset $S$ let $D(S)$ be the colength of the values of *all* analytic functions. Put
$ c_(i j)=v(p_i-p_j), quad E(S)=sum_(i<j, i,j in S)c_(i j)-D(S). $
Choose a linear coordinate $z$ separating at the exact orders $c_(i j)$. Its powers show $E(S)>=0$. For a triple $T$, let $b$ be its minimum contact. Then

#band[$ 0<=E(T)<=b, quad v(h_i-h_j)>=3c_(i j)+b-E(T) quad (i,j in T, i!=j). $]

*Proof.* Interpolate the position vector on the three $z$-values by a quadratic. In the Newton basis $1,z-z_1,(z-z_1)(z-z_2)$ the first two coefficients are integral. Choose the third point so that $v(z_3-z_1)=b$. The last coefficient is a difference of integral first divided differences divided by $z_3-z_1$. Let $e<=b$ be its pole order, clipped at zero.

The order on this triple has basis the same three rows with the last divided by $pi^e$, where $pi$ is the uniformizer. Indeed the new last row is supported on the third point and integral, so the span is closed under multiplication. It contains the coordinates, and conversely a coordinate attaining the pole supplies the new row if $e>0$. This proves $e=E(T)$.

After translating $z$ by $z_1$ and writing $z-z_1=pi^b X$, the positions are on
$ p=p_1+pi^b u X+pi^(2b-e) w Y, quad Y=X^2 $
with integral vectors $u,w$. Substitute in the function to get $L(X,Y)$. The two partial derivatives restricted to the parabola vanish at the three $X$-values, hence are divisible by their monic cubic. Division of restricted series by a monic polynomial works by reduction to each finite precision. The remainder vanishes by interpolation over the fraction field. Modulo $pi^(4b-e)$, $L(X,X^2)$ has degree at most four and its only possible fourth-degree term comes from $Y^2$. Indeed $X^i Y^j$ costs at least $b i+(2b-e)j$. Now $L_Y (X,X^2)$ has degree at most two modulo that power, so it vanishes there, eliminating the fourth-degree term. The derivative of $L(X,X^2)$ likewise vanishes modulo the power since it now has degree at most two.

Divide that derivative by the monic factors at $i$ and $j$. The quotient retains the same divisibility by monic division. Integration between the two arguments contributes at least $3(c_(i j)-b)$ more. This proves the claim. #h(1fr) □

#pagebreak()
#tag[CONTACT TREE   /   318]
= A bound on every labelled subset
Use the notation of page 317. For each pair let $r_(i j)$ be the largest minimum contact of a triple containing it, using only the given subset $S$. Set it to zero on a pair alone. Let $H(S)=sum_(i<j, i,j in S) v(h_i-h_j)$, allowing infinity.

#band[*Contact estimate.* For every $S$,
$ H(S)-3D(S)>=sum_(i<j, i,j in S) r_(i j). $
All quantities on the right are determined by pair readings. The inequality holds in base units as well as split units.]

*Proof.* Set $q_(i j)=v(h_i-h_j)-3c_(i j)>=0$ by the segment argument on page 312. We need $sum q_(i j)+3E(S)>=sum r_(i j)$. Order the labels. The increment of $D$ at label $i$ is the minimum order of an analytic function there vanishing at all earlier points, by projection and its supported kernel. A linear factor costs $c_(i j)$ to kill $j$. To kill $j,k$ together costs $c_(i j)+c_(i k)-E({i,j,k})$ by the same increment formula. Products add costs. Thus any disjoint pairing of earlier labels saves at least the sum of these triple terms.

For $n=abs(S)>=3$ let $b$ be the smallest contact. Group labels by contact strictly greater than $b$, splitting groups of size two into singletons. Each pair across groups has $r_(i j)=b$. If some group has at least three labels, process such a group first and keep groups consecutive. Use optimal separators inside each group. For each new label with $l>=3$ preceding outsiders, pair the outsiders uniformly, leaving one unpaired if necessary. Each paired triple saves at least the average of $(b-q_(i j))_+$ on its two edges from $i$, by page 317. The expected saving is at least $floor(l/2)/l>=1/3$ times the sum of these deficits. Induction within the groups proves the result.

If all groups are singletons use a random order and uniform pairings. There are $floor((n-1)^2/4)$ paired triples, uniformly distributed. Their mean saving is at least the mean deficit over edges. Since $3 floor((n-1)^2/4)>=binom(n,2)$ this suffices. The cases of at most two labels start the induction. This also completes Y. #h(1fr) □

#pagebreak()
#tag[POLAR EXAMPLES   /   319]
= A plane family with two exponents
Take $f=x^p/p+x y^m/m$ with $p>=3,m>=2$. Then $mu=p(m-1)+1$. Let $L=M(f)-binom(mu-1,2)$. The calculation gives

#table(columns: (23%, 37%, 40%), stroke: none, inset: 6pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Range], [$C(f)$], [$L$],
 [$p<=m+1$], [$2(m-1)(p-1)$], [$(m-1) binom(p-2,2)$],
 [$p>m+1$], [$2p m-3p-m+3$], [$(m-2)(p m-3p+4)/2$])

In particular $m=2$ or $p=3$ gives equality in Y. For $m=3$ and $p>=4$ the increase is exactly two for every $p$. Thus the sectional improvement at $d=3$ persists for arbitrarily large $mu$.

*Calculation.* Use the gradient line with direction $(a,b)$. Eliminate $x=b t/y^(m-1)$ to get
$ y^mu - m a t y^((p-1)(m-1)) + m(b t)^(p-1)=0. $
For $p<m+1$ the initial balance is between the first and last terms. The $mu$ leading $y$-coefficients are distinct, with orders $(p-1)/mu$ below the $x$-orders $m/mu$. Every Hessian determinant
$ (p-1)(m-1)x^(p-1)y^(m-2)-y^(2m-2) $
has order $(2m-2)(p-1)/mu$ since $x^(p-1)$ has leading term $-y^m/m$. The homogeneous case $p=m+1$ follows from page 310.

For $p>m+1$ there are $m$ sheets of position order $1/m$ with distinct leading $y$ and determinant order $2-2/m$. The other $(p-1)(m-1)$ sheets have $x$-order $1/(p-1)$ and $y$-order $r=(p-2)/((p-1)(m-1))$. Their determinant order is $1+(m-2)r$. Each of the $p-1$ leading $x$-values gives $m-1$ different leading $y$-values. Within such a group contact is $r$ by the first gradient equation. All other pairs involving this second collection have contact $1/(p-1)$. Now use W.

#text(size: 10pt)[The script #raw("invariants/lab/bifurcation.py") checks fifteen gradient lines by resultants and ten of the corresponding polar projections independently.]

#pagebreak()
#tag[PHAM SINGULARITIES   /   320]
= Stokes multiplicities from a product of roots <pham>
Consider a Pham singularity
$ f(x)=sum_(i=1)^n x_i^(a_i+1)/(a_i+1), quad mu=product_i a_i. $
Discard quadratic summands. Thus $a_i>=2$. Put $rho_i=1/a_i$ in increasing order, allowing ties. Label the critical points by $z$ in the grid $E=product_i mu_(a_i)$, where $mu_a$ denotes the group of complex $a$-th roots of unity.

#band[*Grid formula.* On a general versal line the evaluation order is that of the points $(t^(rho_i) z_i)_i$. For any nonzero weight vector $w$ on the labels, the contracted order on page 311 is
$ lambda(w)=min_(0<=beta_i<a_i) {sum_i rho_i beta_i : sum_(z in E) w_z z^beta != 0}. $]

*Proof.* Use a polynomial versal deformation on a general line, with critical equations $x_i^(a_i)=t B_i (x)$ and $B_i (0)!=0$. Choose analytic $a_i$-th roots of the units $B_i$. The coordinate change $x_i arrow.r x_i/B_i (x)^(1/a_i)$ has invertible linear part and carries all equations to the product model. Evaluations of the monomials in the given box are a basis. The character table is invertible, so the minimum is finite. #h(1fr) □

This works on the full line even when the unperturbed product has extra cancellations. A relation among the *values of an additive potential* on a rectangle may hold identically for pure linear perturbations. Page 311 instead uses derivatives in the entire versal space, whose evaluation order we have just computed.

[15] gives the caustic, Maxwell and mixed Stokes counts for Pham germs and the pure Stokes count in one variable and for two odd derivative exponents. We derive one counting formula for the pure locus in arbitrary dimension and parity. It involves products over the coordinates rather than a search over the $mu$ points.

#pagebreak()
#tag[FOUR LABELS   /   321]
= Which moments can be first?
For a tuple of four grid points use signs $(+,+,-,-)$ in order. Write $lambda$ for the minimum weight of a monomial with nonzero signed sum. Allow repeated labels for now, taking $lambda=infinity$ if all sums vanish. The entries in a single coordinate have one of the following types.

#table(columns: (14%, 53%, 33%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Type], [Ordered entries], [Number at exponent $a$],
 [$C$], [All the same], [$a$],
 [$P$], [$(x,y,x,y)$ with $x!=y$], [$a(a-1)$],
 [$Q$], [$(x,y,y,x)$ with $x!=y$], [$a(a-1)$],
 [$R$], [$(x,-x,y,-y)$ with $y!=plus.minus x$], [$a(a-2)$ for even $a$, else zero],
 [$D$], [The signed first moment is nonzero], [All remaining choices])

Indeed two unordered pairs on the unit circle with the same nonzero sum are the same chord, including a collapsed chord. If the sum is zero, each pair is antipodal.

#band[Let $d,p,q,r$ be the least coordinate weights $rho_i$ of types $D,P,Q,R$ respectively, using infinity for an absent type. Then
$ lambda=min(d,2r,p+q,p+r,q+r). $]

*Proof.* Type $D$ gives a first moment and type $R$ gives a nonzero second moment. A coordinate of type $P$ and one of type $Q$ have a signed product equal up to sign to the product of the two nonzero differences. For a type $R$ coordinate paired with $P$ or $Q$ the analogous product uses $x-y$ or $x+y$ from $R$, also nonzero.

Conversely any monomial cheaper than the displayed minimum avoids $D$. If it uses $R$ it can use only one such variable to power one and constants. Otherwise it uses just constants and at most one of the two matching types. Its signed sum is zero in each case. #h(1fr) □

For mixed signs $(2,-1,-1)$ and three distinct points the least weight is simply the first coordinate weight where they are not all equal. A point on the circle cannot be the midpoint of two different points on it.

#pagebreak()
#tag[PURE STOKES FORMULA   /   322]
= A count without listing quadruples
For $j=2,3,4$ let $B_j (u)$ count ordered tuples of $j$ distinct points with $lambda>=u$, using a pair difference, the mixed relation and the pure relation respectively. Use $u>0$ and write $(v)_j=v(v-1) dots (v-j+1)$. Let $I={i:rho_i<u}$ and $L={i:rho_i<u/2}$. Put $b=product_(i in I)a_i$, $h=mu/b$. The pair and triple counts are $B_j (u)=b(h)_j$ for $j=2,3$.

Let $s_i$ be the number of choices at coordinate $i$ other than type $D$, namely $2a_i^2-a_i$ plus $a_i (a_i-2)$ for even $a_i$. Count all quadruples before deleting coincidences. Coordinates outside $I$ have $h^4$ choices together. For each $i in L$ put $J_i={j in I:j>i, rho_j<u-rho_i}$.

#band[*Theorem Z.* The unrestricted count $A$ satisfies
$ A/h^4= product_(i in L) a_i product_(j in I without L)s_j
 + sum_(i in L) 2 a_i (a_i-1)
 (product_(j<i) a_j) (product_(j in J_i) a_j^2)
 (product_(j in I, j>i, j in.not J_i) s_j). $
The desired count is
$ B_4 (u)= A-(2mu^2-mu)-(4mu-3) B_2 (u)-2B_3 (u). $]

*Proof.* The first term has constant entries on $L$. In the sum, $i$ is the first nonconstant coordinate. It must have type $P$ or $Q$ by page 321. For $j in J_i$ only that matching type and constants are possible. Every remaining active coordinate can use all types except $D$. The strict cutoffs account for ties.

Exactly $2mu^2-mu$ tuples have the same two multisets. With three distinct labels, repeating across signs contributes $4(mu-2) B_2$ and repeating on one side contributes $2B_3$. With two distinct labels remaining, the patterns of multiplicities three and one or two on each side of opposite sign contribute $4 B_2+B_2$. This proves the subtraction. #h(1fr) □

#pagebreak()
#tag[INTEGRATING THE COUNT   /   323]
= Four multiplicities for every grid
Form the sorted set $0=u_0<u_1<dots<u_s$ consisting of zero, the coordinate weights and all sums of two coordinate weights, permitting repetition. For $j=2,3,4$ put
$ T_j=(mu)_j+sum_(l=1)^s (u_l-u_(l-1)) B_j (u_l). $
On distinct tuples all weights are finite by the character table. The list contains every possible first nonzero weight by page 321. Thus the sum adds up $1+lambda$ over the ordered tuples.

#band[For every list of positive integer derivative exponents the four multiplicities are
$ C=sum_i mu(1-1/a_i), quad M=(T_2-3C)/2, quad
 "mixed"=T_3/2, quad "pure"=T_4/8. $]

The first follows from the diagonal Hessian for a linear perturbation. The next is W. For the last two apply X. A mixed relation occurs twice among ordered triples. A pure relation occurs eight times by interchange within each pair and interchange of the two pairs. Repeated numerical weights in different coordinates pose no difficulty.

#table(columns: (26%, 11%, 11%, 13%, 16%, 23%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Exponents], [$mu$], [$C$], [$M$], [Mixed], [Pure],
 [$(2,2)$], [4], [4], [3], [18], [5],
 [$(2,3)$], [6], [7], [10], [80], [62],
 [$(4,4)$], [16], [24], [114], [2100], [6850],
 [$(3,4,6)$], [72], [162], [2778], [209076], [3620127])

== Calculation
Run #raw("python3 -B invariants/lab/pham_stokes.py 3 4 6") for the last row. Prefix products evaluate page 322 using at most a linear number of integer products and divisions per threshold, with binary searches for the cutoffs. There are at most quadratically many thresholds in the number of coordinates. The bit lengths of the counts grow with $log mu$.

Without arguments the program checks [15, Theorems 3–5] for 199 univariate cases and 231 odd plane cases. Independently it enumerates signed tuples up to symmetry on 32 small grids and checks every tail count by direct evaluation of the character table in cyclotomic fields.

#pagebreak()
#tag[INDEPENDENT ELIMINATION   /   324]
= Checking the counts without labelling
Let $P$ be the monic critical-value polynomial and $Q$ the monic polynomial at the pair sums $h_i+h_j$ for $i<j$. Put $P_2 (z)=2^mu P(z/2)$. Suppose the arc meets the simple locus and avoids all the relations generically. Write $A=v("disc" P)$. In the versal base let $U$ and $W$ denote the orders along the arc of the reduced mixed and pure equations.

#band[$ U=v("Res"(Q,P_2))-A, quad
 W=(v("disc" Q)-(mu-2) A)/2. $]

*Proof.* In the resultant a repeated label in $h_i+h_j-2h_k$ supplies one of $plus.minus(h_i-h_j)$. Taking both possibilities accounts for $A$. In the pair-sum discriminant every two overlapping pairs leave an ordinary difference. For any two labels the shared third index can be chosen in $mu-2$ ways. The disjoint pairs give the square of the pure equation by the argument of X. #h(1fr) □

These identities work directly on the coefficients. For instance, with $p_j=sum h_i^j$ and $p_0=mu$, the $k$-th power sum of the roots of $Q$ is
$ 1/2 (sum_(j=0)^k binom(k,j)p_j p_(k-j)-2^k p_k). $
Newton identities give $Q$.

== A separate check
The script #raw("invariants/lab/stokes_resultants.py") perturbs each plane example by
$ -t(2x+3y+5x^2/2+7y^2/2+11x y). $
It eliminates $y$ from the first critical equation over the punctured disk and obtains $P$ by a resultant. For three univariate examples it uses $-t(2x+3x^2/2)$. It then computes the orders above for seven examples through nine sheets. At a singular constant Sylvester matrix, replace the dependent rows by their relations with the independent rows and divide each by its largest common power of the parameter. This records the determinant order exactly and terminates for a nonzero determinant.

These checks compare particular lines with the generic answers. The proof of the general counts is on pages 311 and 314 and 320–323.

#pagebreak()
#part[XXII   /   Four measurements of a Milnor algebra][FROM THE SPECIAL FIBER   /   325]
= Four measurements of the Milnor algebra <four>
An input on page 311 still involved a whole versal deformation. We can remove it for the four principal bifurcation loci. Let $A_0$ be the abstract complex Milnor algebra of length $mu$. We do not specify a class of the potential in it. Use any minimal analytic complete intersection presentation with equations $G$ and take the generic line $G(x)=t a$.

Choose a generic polynomial $g$ of degree at most two in the state variables. Write $A$ for the finite algebra on the line and $T$ for multiplication by $g$. On the exterior and symmetric squares of $A$ use the endomorphism induced by $T ⊗ 1+1 ⊗ T$. Denote these by $T_-$ and $T_+$. With valuations in base units measure the full colengths
$ D=delta(A), quad S=delta(O[T]), quad
 L_-=delta(O[T_-]), quad L_+=delta(O[T_+]). $
Each is a negative first variation of a full evaluation reading. Take zero for a space of dimension zero. The powers of each endomorphism are evaluated on its eigenvalues, including each unordered pair once in the two squares.

#band[*Four measurements theorem.* The numbers are intrinsic to $A_0$. In a versal deformation of any germ with that Milnor algebra, the caustic, Maxwell, mixed and pure Stokes multiplicities are respectively
$ 2D, quad binom(mu,2)+S-3D, $
$ 3 binom(mu,3)+L_+-L_- -3S, quad
3 binom(mu,4)+L_- -(mu-2)S. $
Conversely these four multiplicities and $mu$ determine the four colengths.]

The last two formulas use a generic quadratic probe even if the original perturbation is linear. The special fiber by itself is usually nonreduced. We first form a generic deformation of its *equations*, then use the actions on that deformation. This is an invariant of the special algebra, with no claim that this algebra classifies analytic functions.

#pagebreak()
#tag[GENERIC EVALUATION   /   326]
= Independence of the equations
More generally let $A_0$ be any finite local analytic complete intersection over $CC$. In minimal coordinates $x$ use a minimal system of equations $G$. Consider $G(x)=t a$ with $a$ generic. For a subset $J$ of the geometric sheets split with $t=pi^e$ and keep the labels. In the projected evaluation lattice $A_J$ define
$ F_d (J)={pi^(-d) u mod pi : u in A_J, u in pi^d O'^J}, $
where $O'=CC\{pi\}$. Its dimension counts the Smith orders at most $d$ in split units.

#band[*Invariance of the generic readings.* Replace the equations by
$ G(x)=t(a+R(t,a,x)), quad R(0,a,0)=0. $
For matched generic directions the spaces $F_d (J)$ are unchanged for every $J,d$ under the implicit matching of page 308. In particular every projected Smith list and every ordinary collinear scalar table is unchanged.]

*Proof.* Write $X_i (t,a)$ for the original sheets and $Y_i=X_i (t,a+R(t,a,Y_i))$ for the new ones. The branch construction on page 308 uses only finiteness. Choose rows adapted to the Smith filtration of a projection of the original lattice. They can be taken as evaluations of functions $P(pi,a,x)$ analytic jointly near a generic direction. Indeed a finite monomial generating list exists by Nakayama. Perform the finitely many Smith operations with the direction variable, shrinking around a general point to make all leading divisors units after removal of the required powers of $pi$.

If a row starts at degree $d$ with leading vector $v(a)$, use $P(pi,a+R(t,a,x),x)$ on the new sheets. Entry $i$ is obtained from the old series by substituting $a+R(t,a,Y_i)$ for $a$. It has the same coefficient through its first possible degree $d$. Thus all the old leading spaces are contained in the new ones. For fixed $(t,x)$ the substitution $a arrow.r a+R(t,a,x)$ is analytically invertible with the same initial identity. Use its inverse in the reverse argument. #h(1fr) □

The spaces may depend on direction. Their numerical ranks are generic up to permutations. One may equivalently perform Smith reduction at the generic point in the direction variables and then specialize the finitely many nonvanishing leading minors.

#pagebreak()
#tag[CONTRACTIONS ON FOUR LABELS   /   327]
= The second moments that matter
A leading space alone need not specify the order of every contraction. For the following three patterns we can control the contractions directly. Use the signed tuples
$ (i,j;k,l) quad "with signs" quad (+,+,-,-), $
allowing $i=j$ for a mixed relation. First take either four distinct labels or $i=j$ with $i,k,l$ distinct. The two sides have disjoint supports. Use $c_(u v)=v(X_u-X_v)$ for the contact of two sheets.

Write $[A]=A_i+A_j-A_k-A_l$ for any list. Put $m_X=v([X])$ and
$ kappa=min_(u) sum_(v " opposite " u) c_(u v), $
where $u$ runs through the four slots, counting the opposite slots with multiplicity. Then for the corresponding weight $w$,
#band[$ lambda_X (w)=min(m_X,kappa). $
A general quadratic polynomial $g$ realizes this order by $v([g(X)])$. A general linear polynomial suffices for a pair.]

*Proof.* For two lists of scalar values the identity
$ [A B]= A_i [B]+B_j [A]-(A_k-A_i)(B_k-B_j)-(A_l-A_i)(B_l-B_j) $
is immediate by expansion. For lists of analytic functions on the positions the last two terms have order at least $kappa$. By induction on monomials this bounds every signed evaluation below by the claimed minimum. Passage to convergent series follows by truncation since the positions vanish at zero.

Coordinates attain $m_X$. Choose a general linear coordinate $u$ separating at the pair orders. Permute the two sides and their entries so the minimum in $kappa$ occurs at $i$. Then
$ [u^2]=(u_j+u_k+u_l-u_i)[u]+2(u_i-u_k)(u_i-u_l). $
If $kappa<m_X$ this attains $kappa$. The degree-two space therefore suffices, and a general linear combination avoids cancellation simultaneously on finitely many tuples. #h(1fr) □

For a repeated positive slot the same proof applies. The mixed and pure orders are at most one when the pair orders are at most $1/2$. This will give a finite precision bound for all four readings.

#pagebreak()
#tag[CHANGE OF GENERATORS   /   328]
= Preserving the contracted orders
We show that $lambda(w)$ on page 327 is also unchanged under the perturbations of page 326. Write $m_Y=v([Y])$. Pair contacts are unchanged, so $kappa$ is common. Let $eta>0$ be a lower bound for all position orders and for the order of $t$.

Taylor expansion in the direction gives
$ Y_i-X_i=sum_(abs(alpha)>0) A_i^alpha B_i^alpha, quad
 A_i^alpha=frac(partial_a^alpha X_i,alpha!), quad B_i^alpha=R(t,a,Y_i)^alpha. $
Here $A_i^alpha$ is a vector, and the remaining factor is a monomial in the components of the direction change. These series converge in the split parameter, since the latter factor has order at least $eta abs(alpha)$.

Every entry of both lists has order at least $eta$. Their pair differences have at least the original contacts. For $A$ this follows by differentiation in generic directions, and for $B$ by analytic substitution. Also $v([A])>=m_X$ and $v([B])>=lambda_Y (w)$. Apply the product identity on page 327 componentwise.
#band[$ v([Y]-[X])>=min(m_X+eta, lambda_Y (w)+eta, kappa). $]
If $lambda_X (w)$ and $lambda_Y (w)$ differed, the smaller would be strictly below $kappa$ and would equal the order of the left side. This contradicts the inequality. Thus the contractions agree, including their leading coefficients when the common order is below $kappa$.

== Why the input is an abstract algebra
An isomorphism between minimal presentations lifts by choosing representatives of the coordinates. Its derivative on the cotangent spaces is invertible, hence the lift is an analytic coordinate isomorphism. Two minimal generating lists of the same ideal differ by an invertible analytic matrix $U(x)$ by Nakayama. The equations $U(x)G(x)=t U(0)a$ have exactly the form on page 326. The preceding arguments therefore apply. State coordinate changes also preserve every evaluation order and its contractions by composition. A general direction is carried to a general direction by $U(0)$.

#pagebreak()
#tag[THE FOUR FORMULAS   /   329]
= Removing the versal family
We now prove the theorem on page 325. First take the minimal gradient presentation after splitting off nonsingular quadratic directions. Page 308 matches a generic line of the large versal family to $G(x)=t a$. Pages 326–328 preserve its pair, mixed and pure contraction orders, as well as its full colength. Consequently the orders needed on page 311 may all be read on this one gradient line. The same conclusions hold for any minimal presentation by page 328. For $mu=1$ take the constant one-point family.

Write $u_i=g(X_i)$ for the probe values. All relevant differences are nonzero over the fraction field by page 327. The three power orders are monogenic, with colengths given by the Vandermonde formula. Thus
$ S=sum_(i<j)c_(i j), quad
 L_-=sum_(A<B) v(u_A-u_B), quad u_({i,j})=u_i+u_j, $
where $A,B$ are two-element subsets with an arbitrary ordering. In $L_+$ also include the doubled indices with values $2u_i$.

#band[The sum of the contraction orders for pure relations is $L_- -(mu-2) S$. The corresponding sum for mixed relations is $L_+-L_- -3S$.]

Indeed the overlapping pairs in $L_-$ contribute exactly $(mu-2) S$, leaving the disjoint pairs. Among the extra comparisons in $L_+$, two doubled indices contribute $S$ in total. A doubled index against a pair containing that index contributes $2S$ in total. The rest are the mixed relations. Adding one per distinct relation as on page 311 gives the formulas. V and W give the other two. All operations are reversible at fixed $mu$. #h(1fr) □

== What is actually measured
This is a comparison of four constructed actions. One ordinary full reading on the original action is not asserted to suffice. A classical computation takes trace determinants instead of derivatives at scale zero. The constructions work on the original disk. Splitting was used in the proof to explain the answer and to establish invariance.

#pagebreak()
#tag[FINITE PRECISION   /   330]
= Trace matrices on the original disk
Let $r=mu(mu+1)/2$. With a generic direction and probe as above, set $K=2r-1$. For a matrix $B$ over the parameter disk put $q(B)=dim_CC "coker"(B mod t^K)$, as a map of truncated free modules. Use the trace pairing $B_A$ of $A$. For $T,T_-,T_+$ take the Hankel matrices of their power traces $(p_(i+j))_(0<=i,j<d)$, where $d$ is the dimension of the space acted upon and $p_0=d$.

#band[In the order on page 325 the four numbers are $q(B)/2$. Thus all four multiplicities can be computed with coefficients through degree $mu(mu+1)-2$.]

*Proof.* For a matrix of powers $V$ on $d$ distinct integral eigenvalues, $B=V V^("T")$. Every difference has order at most one by pages 312 and 327, including all comparisons with doubled labels. The entries of $V^(-1)$ are coefficients of Lagrange interpolation polynomials and have order at least $-(d-1)$. Hence $B^(-1)$ has entries of order at least $-2(d-1)$, so every Smith order of $B$ is at most $K-1$. For $B_A$ the same bound follows from the inclusion of $O[T]$ in $A$. The inverse of an evaluation matrix for $A$ is the inverse of the powers matrix times an integral matrix. Truncation therefore retains the full determinant order, which is twice the colength. #h(1fr) □

No exterior powers need be constructed. If $p_j="Tr"(T^j)$ then the traces of the two squares are
$ p_k^plus.minus = frac(1,2) (sum_(j=0)^k binom(k,j)p_j p_(k-j) plus.minus 2^k p_k). $
The plus sign includes doubled labels. The same identity at $k=0$ gives the two ranks.

A computation may terminate earlier when all four residue reductions have reached full rank. The stated precision is a uniform sufficient bound. It does not assume that the determinant order itself is smaller than $K$.

#pagebreak()
#tag[COMPUTATION IN A FIXED BASIS   /   331]
= Lifting the multiplication matrices
Here is an implementation of page 330 with no root finding. Choose a monomial basis $m_1=1,dots,m_mu$ of $A_0$. The same monomials form a basis on the generic line over the local base by freeness and Nakayama. Let $X_i$ be the unknown matrix of multiplication by coordinate $x_i$ in this basis and $e_j$ the coordinate columns. Impose
$ X_i X_j=X_j X_i, quad G_i (X)e_1=t a_i e_1, quad
 m_j (X)e_1=e_j. $
Use any fixed word order in each monomial.

#band[Starting from the known special matrices, lifting from one precision to the next uses a consistent linear system with the same injective coefficient matrix at each step.]

*Proof.* Existence follows from the actual algebra. By commutation the relations on $e_1$ hold as operator identities for the equations, since $e_1$ is cyclic. A solution therefore gives the regular module of the truncated quotient, with the basis already specified. This proves uniqueness at every precision. For injectivity of the linearization apply the same argument over dual numbers at fixed $t=0$. A vector in the kernel would be a first-order change of the matrices of multiplication in a fixed basis of the unchanged quotient. It must be zero. #h(1fr) □

One can retain extra smooth equations in a presentation. Eliminate them by the implicit function theorem and subtract their multiples from the other equations. The product with equations $y_i=0$ adds only common coordinates $y_i=t a_i$ to the sheets. The invariance proof applies before elimination as well.

== Exact examples
The program #raw("invariants/lab/four_readings.py") returns the following tuples in the order $D,S,L_-,L_+$.
$ A_4: (3/2,3/2,4,23/2), quad D_4: (2,3,8,23), $
$ D_5: (5/2,7/2,31/2,36), quad E_6: (7/2,11/2,39,151/2). $
It tests symbolic and rational specializations and changes of generators. For the product of two squares, a linear probe alone forces a repeated pair sum on the rectangle. The quadratic term separates the diagonals.

#pagebreak()
#tag[NEWTON DIAGRAMS   /   332]
= A finite formula from the allowed exponents <newton>
On p. 3 of [15] Vassiliev asks for computations for generic functions with specified Newton diagrams. We give a rank formula. Its inputs are the exponent vectors. It uses symbolic linear algebra and can be more expensive than a closed formula on a particular class.

Specify the Newton polyhedron $P$ as the convex hull of a finite list of nonnegative integer vertices plus the positive orthant, with total degrees at least two. Take all lattice points in $P$ as allowed, with generic coefficients including the vertices. The genericity conditions below involve only a finite jet.

#band[*Isolation test.* For each nonempty set $J$ of variables, either a vertex is supported on $J$, or there are at least $abs(J)$ different indices $i$ outside $J$ with a vertex $alpha+e_i$ supported off $J$ only by the single factor $x_i$. Here $alpha$ is supported on $J$. The generic critical point is isolated exactly when every test succeeds.]

Indeed in the absence of a monomial supported on $J$, only those outside derivatives can survive on the coordinate subspace. The vertex condition detects every possible such derivative since the total degree outside $J$ is then at least one everywhere in $P$. Fewer than $abs(J)$ equations cannot cut out the origin alone there.

Conversely use a finite support through degree $B=1+max abs(alpha)$ over the vertices. On the stratum of points with exactly $J$ nonzero, the differential in coefficients of the gradient has rank at least $abs(J)$. For an inside vertex $alpha$ use its products with $x_j$ for $j in J$. After scaling rows and columns their exponent matrix is a rank-one update of the identity of determinant $1+abs(alpha)$. In the other case use the distinct outside derivatives. Thus the critical incidence has dimension at most that of the coefficient space on each stratum. A generic polynomial has finite critical locus and local length at most $(B-1)^n$ by Bézout.

[19] G. Oleksik, #link("https://doi.org/10.1007/s00025-020-1183-8")[*On a Generic Dimension of the Critical Locus*], Definitions 2.1–2.2 and Theorem 3.1 for the Kouchnirenko support condition in the nondegenerate setting. The argument here uses upward closure.

#pagebreak()
#tag[SYMBOLIC RANKS   /   333]
= How much of the diagram is needed?
For an isolated diagram on page 332 give each allowed monomial an independent indeterminate as coefficient. Compute over the rational function field. Put $h_0=1$ and for $s>=1$ let $h_s$ be the dimension of the local polynomial quotient by the gradient and the $(s+1)$-st power of the maximal ideal $frak(m)$. This is the number of monomials through degree $s$ minus the rank of the truncated rows $x^beta partial_i f$. Only coefficients through degree $s+1$ occur.

#band[*Newton rank formula.* Stop at the first $h_s=h_(s-1)$. Set $mu=h_s$ and form the four trace matrices of pages 330–331 from the gradient of this jet, using independent direction and probe coefficients. For each matrix $B$ of size $d$, form the lower triangular block matrix $L_K (B)$ with block $(i,j)$ the coefficient of $t^(i-j)$ in $B$ for $0<=j<=i<K$. Insert
$ (K d-"rank" L_K (B))/2 $
in the corresponding slot of page 325. This gives the four generic multiplicities from the diagram.]

*Proof.* The finite example on page 332 bounds all generic $h_s$ by $(B-1)^n$ with $B$ there denoting the degree cutoff, since specialization can only lower matrix rank. A plateau therefore occurs by that step. At the first plateau, Nakayama gives $frak(m)^s subset.eq I$ for the gradient ideal of the truncated function. Higher terms change the gradient by elements of $frak(m)^(s+1) subset.eq frak(m) I$. Hence the ideal is unchanged. This also shows why higher coefficients required to keep the specified vertices do not invalidate the stopping rule.

Page 325 now applies, including with redundant smooth variables by page 331. The rank is that of multiplication by the trace matrix modulo $t^K$ in coefficient coordinates. This proves the formula by page 330. Only finitely many ranks, pivot choices and leading coefficients were used. Their generic values hold on a nonempty Zariski open set of the corresponding finite jet space. #h(1fr) □

A rational specialization gives a test instance. Equality to the generic ranks requires a separate justification whenever parameters are specialized.

#pagebreak()
#tag[AN ISOLATED INITIAL FORM   /   334]
= Which leading coefficients matter?
Suppose the lowest homogeneous part $F$ has degree $p+1>=3$ and isolated gradient zero. Put $mu=p^n$. For a generic direction $a$ let $Z$ be the $mu$ solutions of $nabla F(z)=a$. Let $R$ count the partitions of four distinct points into two pairs of equal *vector* sum. Count all choices of the four points and the partition. Then

#band[$ C=n(p-1)p^(n-1), quad M=(1+1/p) binom(mu,2)-3C/2, $
$ "mixed"=3(1+1/p) binom(mu,3), quad
"pure"=3(1+1/p) binom(mu,4)+R/p. $]

*Proof.* The scaling on page 310 makes all pair contacts $1/p$. Each sheet has expansion $t^(1/p) z+O(t^(2/p))$. All mixed and pure contractions on page 327 therefore have order $1/p$ unless the linear vector sum vanishes, in which case the order is exactly $2/p$ by the quadratic test.

No mixed relation can persist on an open set of directions. The finite homogeneous gradient map has connected simple covering over the complement of its discriminant. Indeed the preimage is a nonempty Zariski open subset of affine space. Thus the solution germs $z_i (a)$ form one orbit under analytic continuation. Their finite-dimensional complex span as vector-valued germs is acted on by a finite group, since continuation permutes the generators. Average a positive definite Hermitian form over that group. The distinct germs now have the same norm, so one cannot be the midpoint of two others. Shrink to generic directions to exclude all nonidentical equalities.

Every leading pure relation contributes one extra unit of $1/p$ to X. This proves the formulas by pages 312 and 329. #h(1fr) □

The directions $a$ are generic throughout. The integer $R$ measures special features of the initial homogeneous polynomial. All higher terms of the potential disappear from these four formulas.

#pagebreak()
#tag[THE HOMOGENEOUS SIMPLEX   /   335]
= A closed Newton formula
For the polyhedron of all exponents of total degree at least $p+1$, take a generic initial form $F$. With the notation of page 334,
#band[$ R=cases(0 & "if " p " is odd", binom(mu/2,2) & "if " p " is even"). $]
This determines all four multiplicities without symbolic elimination.

*Proof.* If a pure relation persists under variation of $F$ and $a$, the corresponding signed sum of critical values of $F(z)-a dot z$ is identically zero. Indeed its value at a critical point is $-p a dot z/(p+1)$ by Euler's identity. Differentiate in an arbitrary homogeneous coefficient direction $B$ of degree $p+1$. The same signed sum of $B(z)$ must vanish.

There are at most four different projective directions in the relation. Forms of degree $p+1>=3$ separate these directions by products of linear forms. Within a direction the points are multiples by $p$-th roots of unity, on which the degree $p+1$ power is the identity. Hence the signed sum of the roots of unity must vanish separately on each direction. A direction occupied only once is impossible. In a direction occupied twice with opposite signs the points would coincide. With equal signs the two must be antipodal. For all four in one direction use the chord argument on page 321. Thus the only persistent relations are pairs of antipodal pairs. These occur exactly as counted above. The argument applies on the finite étale space of labelled simple solutions. Relations not identically satisfied on a component disappear generically. #h(1fr) □

== Two checks with the same diagram
In two variables take $(x^4+y^4)/4+b x^2 y^2$. At $b=0,1$ one gets $R=9,0$ and pure counts $507,504$. For $(x^3+y^3+z^3)/3+b x y z$ the counts are $R=12,6$ and $321,318$. The program #raw("invariants/lab/newton_bifurcation.py") eliminates at directions $(2,3)$ and $(2,3,7)$ using the projection by the direction itself. It counts equal projected sums by squarefree factorization. At $b=0$ the grid supplies that many vector relations. At $b=1$ the mandatory relations already exhaust the projected count. Thus the specializations certify both extremes in these comparisons.

#pagebreak()
#tag[ONE POSITIVE SCALE   /   336]
= A finite measurement with error tolerance <sampling>
The four numbers on page 325 have a second interpretation at a single positive scale, with no subset queries. Here $mu>=2$ is given. Put $r=mu(mu+1)/2$ and $B=sum_(j=0)^(r-1) j^2$. Use the same interior site $0<a<1$ for each action.

#band[*Finite measurement.* At scale $s=a/(4B)$ measure the four full readings, each with absolute error at most $s/16$. For a reading $Z$ on $d$ sheets, round
$ (d-Z)/s $
to the nearest half-integer. This recovers the corresponding colength. The four rounded results determine all four bifurcation multiplicities.]

*Proof.* Each colength belongs to $(1/2) ZZ$ because the trace determinants on the original disk have integer order. For each action let $0<=alpha_1<=dots<=alpha_d$ be its Smith orders in base units. We have $alpha_j<=j-1$. Indeed on any $j$ labels the projected order contains the powers of a separating function with all contacts at most one, by page 330. Lagrange interpolation bounds the largest Smith order on those labels by $j-1$. Projection cannot decrease the $j$-th smallest order. This follows from the determinantal ideals in Smith coordinates, or from the number of generators needed for the images modulo each power of the uniformizer.

Put $D=sum alpha_i$. The two estimates on page 102 give
$ 0<= Z_s-(d-s D) <= frac(s^2,2a) sum_i alpha_i^2. $
For the upper bound take the tangent line to the concave power at the unweighted sum $d$ and use $exp(-x)<=1-x+x^2/2$ for $x>=0$. Thus the systematic error after division by $s$ is at most $1/8$. With the stated measurement error it is at most $3/16$, strictly below $1/4$. #h(1fr) □

The choice of scale is sufficient. No optimality in scale or number of queries is asserted. The measurement model supplies the constructed actions. In an exact symbolic calculation one can instead use the trace matrices directly.

#pagebreak()
#tag[SMALLER DEFORMATIONS   /   337]
= How many parameter directions are needed?
Let $F(x,u)$ be an analytic deformation of a complex isolated critical germ. Include constants in the space of infinitesimal variations
$ W="span"_CC {1, [partial_(u_j)F(x,0)]} subset.eq A_0. $
Fix $l=2,3$ or $4$. Require that $W$ map onto every algebra quotient of $A_0$ of length at most $2l$. For example it suffices to span $A_0 slash frak(m)^(2l)$, since the maximal ideal of any such quotient has $2l$-th power zero.

#band[*Small quotient criterion.* In the given parameter space the reduced caustic and Maxwell multiplicities are the versal ones. For $l>=3$ so is the mixed Stokes multiplicity, and for $l=4$ so is the pure Stokes multiplicity. The conclusion applies even if $W$ is a proper subspace of $A_0$.]

*Proof of the orders.* The condition persists near zero. In a local frame of the finite critical algebra, a sequence of failing quotient maps would have a subsequence with kernels converging in a Grassmannian to an ideal of the same codimension. Failure of surjectivity is closed by minors. This contradicts the hypothesis.

After splitting off quadratic variables the parameter derivatives span the entire cotangent space, since a missing direction would give a failing length-two quotient. Thus a generic parameter line has a generic constant force in the gradient equations. Choose that force as part of the direction coordinates. The other terms constitute an analytic perturbation as on page 326. The full colength and the needed contraction orders are unchanged by pages 326–328.

For any selected set of at most $l$ labels along this line, the projected order after splitting is a quotient of the finite algebra. Its special fiber is a quotient of $A_0$ of the corresponding length. By Nakayama, the parameter rows and one generate that entire projection. The proof on page 311 therefore applies to the signed weights on those labels, since constants have zero contraction. We obtain the versal orders of the products of linear relations and the Hessian norm. It remains to check that no multiplicities were added by pullback.

#pagebreak()
#tag[REDUCED PULLBACK   /   338]
= Excluding simultaneous events in codimension one
Suppose a component of the caustic is given. Work on a general smooth open part with distinct support points moving analytically and local lengths constant. Such parts exist by taking the reduced critical incidence over the component and removing the branch and rank-drop loci of these finite maps. We need only local labels.

For a tangent variation $H=dot(F)$ within that component, differentiation of the critical equations makes its differential zero on every Hessian null space. Corank at least two would impose two independent conditions on $H$. Indeed take the local critical algebra modulo the square of its maximal ideal and retain any two independent cotangent directions. Surjectivity onto this length-three quotient contradicts codimension one.

At corank one reduce locally to a single state coordinate by eliminating the nonsingular directions, also in the family. If the local length were at least three, the first three state derivatives would vanish. Differentiating the first two along the component forces the linear and quadratic coefficients of the variation to vanish. Again these are independent in a length-three quotient. Two separate degenerate points would similarly give independent null derivatives in the direct sum of their length-two quotients. Thus there is just one ordinary fold. Its smoothing direction is available, and the Hessian norm is reduced as on page 307.

#band[No further relation of the specified types is forced along this fold. On the simple locus each occurs simply and two distinct relations cannot share a divisor.]

At the fold retain the derivative in its null direction and the values on the distinct points of a proposed relation. These are independent using the fold algebra of length two and at most $l$ further values, since $l+2<=2l$. A relation remaining nonzero as a linear form after the two labels merge cannot vanish on the whole component. Only their pair difference becomes the zero form.

Off the caustic, take any two distinct relations as projective weight vectors. Their differentials are independent by surjectivity onto the values on the union of their supports, of size at most $2l$. A single relation is transverse for the same reason. This proves the assertion about reduced pullbacks and finishes the criterion. #h(1fr) □

#pagebreak()
#part[XXIII   /   Higher stationary jets][STATIONARY JETS   /   339]
= Colength and a truncated de Rham complex <jets>
Return to the complete intersection $A=S slash I$ on the split disk on page 292, with $k>=1$ state variables. Write $D=delta(A)$ and $P_m$ for the order of values with state derivatives of orders one through $m$ zero on the scheme. For $0<=j<=min(k,m)$ take
$ C_m^j=(S slash I^(m+1-j)) ⊗_O Λ^j O^k, $
with the relative exterior derivative in the state variables. The differential is well-defined since differentiation reduces the power of $I$ by at most one.

#band[*Colength formula.* The zeroth cohomology is $P_m$, higher cohomology has finite length, and
$ delta(P_m)=(2m+1)D-sum_(j>=1)(-1)^(j-1) ℓ H^j (C_m). $]

*Proof.* Evaluate Taylor coefficients on the sheets as on page 293, including the form components. This embeds $C_m$ in the direct sum of ordinary polynomial de Rham complexes at the individual points, truncated at total degree $m$ counting each differential as degree one. The target contracts to the constants by the radial homotopy in each positive total degree. The inclusion is generically an isomorphism. A closed element in degree zero has precisely the indicated stationary Taylor data. This proves the cohomology assertions.

Let $T_l$ denote the Taylor lattice through degree $l$. In homogeneous Taylor degree $i$ the corresponding increment of its colength is
$ binom(k+i-1,i) (1+2i/k)D. $
Indeed $I^i slash I^(i+1)$ has the monomial basis in $G$ over $A$. Each copy costs $D$ for evaluation. Changing leading variables on each sheet applies the $i$-th symmetric power of its Jacobian. Its determinant uses exponent $i binom(k+i-1,i)/k$ by counting on diagonal matrices. The sum of Jacobian orders is $2D$.

Thus $sum_(l>=0)delta(T_l) z^l=D (1+z)/(1-z)^(k+2)$. Alternation over the form degrees multiplies by $(1-z)^k$. In degree $m$ the quotient complex has Euler length $(2m+1)D$. Its long exact sequence gives the formula. #h(1fr) □

#pagebreak()
#tag[PLANE JET ORDERS   /   340]
= A strict correction in two variables
For one state variable every one-form in the complex on page 339 has a primitive by ordinary integration. In two variables every two-form has a primitive by integrating one coefficient. Both operations can be performed on representatives before passing to the quotients. Hence, for $k<=2$,
#band[$ delta(P_m)=(2m+1)D-ℓ H^1 (C_m). $
For positive $m$ the correction vanishes in one variable. It is strictly positive in a minimal presentation in two variables.]

*Proof of strictness.* In minimal coordinates the special ideal $I_0$ has order $b>=2$. Choose a generator $G$ attaining $b$ on the special fiber. For a polynomial $Q$ of degree at most $b-2$ integrate the two-form $Q G^(m-1) dif x ∧ dif y$ to a one-form. This is closed in $C_m$. If it were exact there, its exterior derivative before reduction would be the differential of a form with coefficients in $I^m$. At the special fiber these differential coefficients have order at least $m b-1$. For nonzero $Q$ the given two-form has order at most $m b-2$, a contradiction. The classes are independent over the constant field, giving length at least $binom(b,2)$. #h(1fr) □

== A product example
Take $x^p=t^p, y^q=t^q$ with $p>=q>=2$. For character $(i,j)$ in the standard box $0<=i<p,0<=j<q$, the least interpolation degree stationary through $m$ is
$ i+j+m max(p bold(1)_(i>0), q bold(1)_(j>0)). $
Indeed on the directions use character averaging. A representative is $X^i Y^j R(X^p-1,Y^q-1)$. The Taylor coefficients of $R$ through total degree $m$ are forced by the product $(1+u)^(-i/p)(1+v)^(-j/q)$. Truncation attains the bound, and the required pure coefficient in a variable of largest active degree forces it. After $x=t X,y=t Y$ each coefficient of $t^h$ has degree at most $h$, and every such polynomial lifts by homogenization. Summing the degrees gives $ℓ H^1 (C_m)=m q(p-1)(q-1)$.

#pagebreak()
#tag[DISCRIMINANTS OF HIGHER JETS   /   341]
= The residual factor of a value polynomial
Let a finite flat critical scheme over a smooth analytic base be generically simple. Let $h$ be the class of an analytic function whose state derivatives of orders one through $m$ vanish there. It need not itself generate the gradient ideal. For $d=2m+1$ and its monic value polynomial $P_h$ one has, in a local frame,
#band[$ "disc" P_h = ("disc" A)^d M_m^2, quad
 M_m=frac(det U,("disc" A)^m), $
where $U$ is the coordinate matrix of $1,h,dots,h^(n-1)$ in that frame. The quotient $M_m$ is holomorphic.]

The trace determinant identity gives the formula over the fraction field. On a split arc with positions $p_i$, contacts $c_(i j)$ and values $h_i$, restrict the analytic function to the line through each pair. Its derivative on that line has endpoint zeros of multiplicity at least $m$. Monic division and integration give
$ v(h_i-h_j)>=d c_(i j). $
Indeed parameterize the line by a separating linear coordinate realizing the contact. The direction vector per unit of that coordinate is integral. After division by the two monic powers integrate over the coordinate difference. Points not specializing together require only integrality.

As before, $D<=sum c_(i j)$ by linear projection. Therefore $M_m$ has nonnegative order on every generically simple arc. A pole would be detected at a general smooth point of a polar divisor by a transverse arc. The smooth base is normal. This proves holomorphy, including the zero case of an identically repeated height.

== Separating the two contributions
On a split disk with distinct generic heights put $H=sum_(i<j) v(h_i-h_j)$. Then $v(M_m)=H-d D$. For at most two state variables the inclusion $O[h] subset.eq P_m$ gives
$ ℓ(P_m slash O[h])=v(M_m)+ℓ H^1 (C_m). $
In particular the residual factor measures only part of the index. For $m=1$ on the versal gradient family, with its own height, this is the Maxwell factor of page 312 up to a unit. The next estimate strengthens the pair argument at deeper collisions.

#pagebreak()
#tag[HIGHER CONTACT ESTIMATE   /   342]
= Real and complex contact costs
For any finite set of distinct positions through the origin on a split disk take heights from one analytic function stationary there through order $m>=1$. Keep $d=2m+1$. On each labelled subset $S$ use $D(S),H(S)$ and the largest triple depths $r_(i j)$ of pages 317–318. Write
$ L=floor((3m+1)/2), quad J=floor((3m+2)/2). $

#band[*Higher contact theorem.* In base or split units
$ H(S)-d D(S)>=A_m sum_(i<j, i,j in S) r_(i j). $
One may use the following constants.
$ A_m^CC=d/3 min(m/(L-1),(m+1)/J), quad A_m^RR=(2d+3)/9. $
The second applies when the positions are real. Both are sharp through $m=3$ for the class of triples considered here.]

At $m=1$ both give one. At $m=2$ the constants are $5/4$ and $13/9$. At $m=3$ they are $7/4$ and $17/9$. They bound the order of the residual factor on page 341 when $S$ is the entire fiber. More generally the inequality involves only the projected position and height orders. It imposes no complete intersection condition on $S$.

== Reduction to triples
For a triple $T$ with minimum contact $b$ use $e=E(T)$ from page 317. For each of its pairs put $q_(i j)=v(h_i-h_j)-d c_(i j)$. It suffices to prove
$ q_(i j) + d e/3 >= A_m b. $
Indeed the proof on page 318 sums nonnegative deficits at each node of the contact tree. Use $(A_m b-q_(i j))_+$ for the deficit there. Every paired triple with an incident edge of that node contributes at least $3/d$ times its deficit as a saving. The factor $1/3$ from pairing is now multiplied by $d$, since the excess to be bounded is $sum q_(i j)+d E(S)$.

#pagebreak()
#tag[PARABOLIC INTERPOLATION   /   343]
= Two competing weighted degrees
Use the same parameterization of a triple as on page 317, changing the letter for the substituted function to $F(X,Y)$. The three arguments are $(z_i,z_i^2)$, where $v(z_i-z_j)=c_(i j)-b$ and not all $z_i$ coincide modulo $pi$. The coefficient of $X^i Y^j$ has order at least $b(i+2j)-e j$. Keep $L,J$ from page 342.

#band[For all three pairs,
$ q_(i j)>=max(0,min(m b-(L-1)e,(m+1)b-J e)). $]

*Proof.* Set $n=3m+1$ and $B=min(n b-(L-1)e,(n+1)b-J e)$. Work modulo $pi^B$. At parabolic degree $k=i+2j$ the lowest possible cost is $k b-floor(k/2)e$, nondecreasing because $e<=b$. Degrees at least $n+1$ disappear and at degree $n$ only the term with $j=L$ can survive.

Now $F_Y (X,X^2)$ has degree at most $n-2=3m-1$. Before reduction it is divisible by the $m$-th power of the monic cubic of the arguments. This follows from the vanishing derivatives through order $m$, including all mixed derivatives. Thus its reduction is zero. Its top possible coefficient is $L$ times the sole candidate just found, so this candidate vanishes too.

Consequently the derivative of $F(X,X^2)$ has degree at most $3m-1$ after reduction. The same divisibility shows it vanishes there. Monic division by the two endpoint powers and integration give
$ v(h_i-h_j)>= B+d(c_(i j)-b). $
Combine with the pair bound on page 341. #h(1fr) □

For complex positions this is enough. Put $x=e/b$ in $[0,1]$. Both descending affine functions of $x$ on the right after division by $b$ have slope of absolute value at least $d/3$. Adding $d x/3$ therefore gives its minimum at the first zero of either affine function, the constant stated on page 342.

#pagebreak()
#tag[REAL CANCELLATION   /   344]
= The signed sum around a triple
Assume now that the three positions are real. We claim $q_(i j)>=b-e$ for each pair. Use the same $F$ and $z_i$ as on page 343. Let $a$ be the coefficient of $X^d$ and set $s=b-e$. On the line joining the points with arguments $u,v$ write
$ f(X)=F(X,(u+v)X-u v). $
Every coefficient of ordinary degree at least $d$ in $f$ vanishes modulo $pi^(d b+s)$, except for the contribution $a X^d$. Indeed an original monomial of ordinary degree $d$ involving $Y$ costs at least $d b+s$.

Divide $f'$ by $(X-u)^m (X-v)^m$ and integrate from $u$ to $v$. The remainder is zero at our pairs by stationarity. The quotient has constant term $d a$ modulo that precision, with all other coefficients zero there. Substituting $X=u+z(v-u)$ gives
#band[$ h(v)-h(u)=(v-u)^d (K_m a+pi^(d b+s) R(u,v)), $
where $K_m=d integral_0^1 z^m (z-1)^m dif z !=0$.]
Here $R$ is integral and analytic in the arguments. In fact take the quotient of the monic division for arbitrary $u,v$ and integrate it against the fixed weight. This defines the same remainder function for all three pairs, so changing one argument costs at least the order of that change.

Let $u,v$ be a closest pair and $w$ the other argument. Add the differences from $u$ to $v$ and $v$ to $w$ and subtract that from $u$ to $w$. After dividing by $v-u$ the error is still zero modulo $pi^(d b+s)$. The coefficient of $K_m a$ is
$ ((v-u)^d+(w-v)^d-(w-u)^d)/(v-u). $
It is a unit. For three distinct real residues this follows by strict superadditivity of the odd power on positive lengths. When $u,v$ coincide in residue the limit is $-d(w-u)^(d-1)$. Thus the order of $a$ is at least $d b+s$, proving the claim.

After division by $b$ include the bound $1-x$ in the maximum on page 343. It meets the smaller descending affine function at $x=2/3$. The minimum after addition of $d x/3$ is $(2d+3)/9$. This proves the inequality.

#pagebreak()
#tag[SHARP TRIPLES   /   345]
= Examples through third order
These examples concern three prescribed positions and stationary interpolation on them. We make no assumption that the positions exhaust a critical scheme. Put
$ (x,y)=(t^b X,t^(b+1) X^2). $
For the real examples use $b=3$ and $X=0,1,3$. For the complex ones use $b=4$ and the three cube roots of unity. All contacts are $b$. The position order has basis $1,x,y$ by the calculation on page 317, so $D=2b+1$.

Seek $t^a F(x/t^b,y/t^(b+1))$ with $F$ a polynomial in $X,Y$ without constant term. Use just the monomials $X^i Y^j$ with $b i+(b+1)j<=a$. Require all derivatives of orders one through $m$ to vanish at $(X,X^2)$, and normalize the coefficient of $X^d$ to one.

#table(columns: (16%, 12%, 14%, 58%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Field], [$m$], [$a$], [Values of $F$ on the three points],
 [Real], [1], [10], [$(0,-5/16,27/16)$],
 [Real], [2], [16], [$(0,13/120,-81/40)$],
 [Real], [3], [22], [$(0,-19/576,729/320)$],
 [Complex], [2], [20], [$-3X^2/2$],
 [Complex], [3], [28], [$27X/20$])

The finite linear systems are reproduced in #raw("invariants/lab/jet_contacts.py"). Reduce each derivative at $Y=X^2$ modulo $X(X-1)(X-3)$ or $X^3-1$. Equating the three coefficients gives a rational matrix. Before normalization its null space has dimension one in every row. The script also substitutes the solution into every equation.

In particular the complex second-order example is
$ F=X^5-10X^3 Y/3+5X Y^2-5Y^4/6-10Y/3. $
Each list is distinct, so $H=3a$. The ratio $(3a-d(2b+1))/(3b)$ is exactly the corresponding constant on page 342. The real example for $m=1$ also proves complex sharpness in that case. No optimality beyond order three is asserted. #h(1fr) □

#pagebreak()
#part[XXIV   /   Recovering a real modulus from the height mark][HEIGHT AND MULTIPLICATION   /   346]
= A number in the socle <socle>
Theorem L recovers a family using the evaluation order with its heights. What part of the heights must remain even to recover a central germ? Here are two infinite series for which the answer is a single nonzero real number in a canonical coordinate.

Work with the profile after splitting off nonsingular squares, retaining their signs separately. Take a member of one of the following normal form families, in the convention of [20] with the variables interchanged. Put $n=m+k$, $k>=1$, and
$ f=c y^p+b x^2 y^2+d x^n, quad b in {1,-1}, quad d !=0. $
#table(columns: (26%, 11%, 11%, 22%, 30%), stroke: none, inset: 6pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Series], [$p$], [$m$], [$c$], [Milnor number],
 [$X_(9+k)$], [4], [4], [$plus.minus 1$], [$n+5$],
 [$J_(10+k)$], [3], [6], [1], [$n+4$])
When $k$ is odd take $d>0$ by reflection. We fix the scale of the function. Positive multiplication changes the question.

#band[*Reconstruction theorem.* Let $R$ be the real Milnor algebra with maximal ideal $frak(m)$. Its abstract multiplication canonically specifies a generator $kappa$ of the socle $frak(m)^n$. Writing the centered height class as $[f]=omega kappa$, we have
$ abs(omega)= k/m (2/n)^(n/k) abs(d)^(-m/k). $
The multiplication and this signed number recover the full real normal form, including all signs. For fixed signs and exponent, multiplication alone is independent of $abs(d)$.]

The input may be obtained by reducing an integral evaluation order with its centered heights on any generically simple deformation. The rest of the construction uses ordinary local algebra. The separate scalar table of that order is a different input.

[20] Böhm, Marais and Steenpaß, #link("https://arxiv.org/pdf/1512.09028#page=7")[*The classification of real singularities using Singular*, Part III], Table 1. We assume membership in the indicated series. Our input is an algebra with a mark, in place of a power series in chosen state coordinates.

#pagebreak()
#tag[THE SPECIAL ALGEBRA   /   347]
= Two multiplication tables
Write $h=-2b/(p c)$ and $s=-n d/(2b)$. Both are nonzero. The critical equations in $R$ read
$ y^(p-1)=h x^2 y, quad x y^2=s x^(n-1). $
They have the following consequences in the local ring.

== Fourth power
For $p=4$, computing $x y^3$ in two ways gives
$ (h-s x^(n-4))x^3 y=0. $
Thus $x^3 y=0$ and multiplying by $y$ gives $x^(n+1)=0$. The basis is
$ 1,x,dots,x^n, quad y,x y,x^2 y,y^2. $
Reduce $y^3,x y^2,x^3 y,x^(n+1)$ in this order of leading monomials, using lexicographic order with $y$ first. The overlap at $x y^3$ reduces to zero by either substitution, and so does $x^3 y^2$. All other overlaps are multiples of these or vanish by the final power.

== Third power
For $p=3$, $x^3 y=(s/h)x^(n-1)$. Reducing $x^3 y^2$ gives
$ s x^(n+1)=(s/h)^2 x^(2n-5). $
As $n>=7$ we again obtain $x^(n+1)=0$. The basis is
$ 1,x,dots,x^n, quad y,x y,x^2 y. $
Use the three leading monomials $y^2,x^3 y,x^(n+1)$. The overlap just computed vanishes on both reductions and the remaining overlaps are immediate. These finite tables have nilpotent generators, so passing to convergent series does not change them.

All reductions weakly increase ordinary degree. The last nonzero power of the maximal ideal is the line spanned by $x^n$, the socle by complete intersection duality. The two cases are distinguished by the presence of a quadratic relation in the associated graded algebra, precisely for $p=3$. Thus $p,n,m,k$ are intrinsic.

#band[Apply the weighted Euler field with weights $1,m/p$ to $f$. The first two terms have weight $m$. In the critical algebra this gives $[f]=-(k/m) d x^n$.]

#pagebreak()
#tag[CHOOSING DIRECTIONS   /   348]
= A normalization using only products
Here is an algorithm on the abstract algebra. Write $T=frak(m) slash frak(m)^2$. Relations of degree $j$ mean the kernel of $"Sym"^j T arrow.r frak(m)^j slash frak(m)^(j+1)$.

+ For $p=4$, the two cubic relations have a common linear factor. Take its line for $overline(Y)$. Choose a complementary direction $overline(X)$ with $overline(X) overline(Y)^2=0$ in degree three.
+ For $p=3$, take the line whose square generates the quadratic relation for $overline(Y)$. Any complementary direction $overline(X)$ works.

In the first case the relations are $x y^2,y^3-h x^2 y$. They specify the $y$-line and then the $x$-line uniquely. In the second they specify the $y$-line. Lift $overline(X)$ arbitrarily to $X$. Choose a lift $Y$ of $overline(Y)$ in the annihilator of $frak(m)^l$ with $l=4$ for $p=4$, $l=5$ for $p=3$. Such lifts exist by page 347. Compute $H,S$ by
$ Y^(p-1) equiv H X^2 Y mod frak(m)^4, quad X Y^2 equiv S X^(n-1) mod frak(m)^n. $
These equations specify nonzero numbers, as proved on page 349.

== Fixing the freedom
First normalize $abs(H)=1/2$ if $p=4$, or $H=-2/3$ if $p=3$, by scaling $Y$. Then scale $X,Y$ by $a,a^(m/p)$ respectively. This preserves $H$ and replaces $S$ by $S/a^k$. Choose
$ S=1 " for odd " k, quad abs(S)=1 " for even " k $
in the final coordinates. The sign of $S$ for even $k$ is retained.

#band[Set $kappa=X^n$ after these normalizations. Only products, linear algebra and real roots of nonzero scalars have been used. In particular there is no choice of a Hessian determinant or a volume form.]

The annihilator condition is relevant. An arbitrary higher-order term in a lift of the distinguished line could contribute a pure power to $X Y^2$ before the order where we need to read $S$.

#pagebreak()
#tag[INDEPENDENCE OF LIFTS   /   349]
= Why the normalization works
In the presentation of page 347 write the linear parts of $X,Y$ as $alpha x+gamma y,beta y$, with $alpha beta!=0$ and $gamma=0$ for $p=4$. Write $Y=U y+P(x)$ with $U(0)=beta$. Because $x^l y=0$ and $x^l Y=0$, the first possible pure term of $P$ has degree $r=n-l+1$. Thus $r=n-3$ or $n-4$ respectively. We claim
$ H= h beta^(p-2)/alpha^2, quad
 S=s beta^2/alpha^(n-2), quad X^n=alpha^n x^n. $

For $H$ the formula follows in degree three. In the cubic case $P$ has order at least three and $y^2=h x^2 y$ already has order three. Thus the $gamma y$ term of $X$ contributes nothing to $X^2 Y$ modulo the fourth power. For the last equality, every monomial of degree $n$ containing $y$ vanishes.

For $S$, the term $X P^2$ lies in $frak(m)^n$ since $1+2r>=n$. Also $X U y P$ lies there. For $p=4$ use $x^3 y=0$ and $gamma=0$. For $p=3$ use $x^(r+1)y=(s/h)x^(r+n-3)$ with $r>=3$ and $x^r y^2=s x^(r+n-2)$. Finally $frak(m)^2 y^2 subset.eq frak(m)^n$ in either case and $y^3 in frak(m)^n$ for $p=3$. Hence $X Y^2$ gives exactly $alpha beta^2 s x^(n-1)$ at the required precision.

== The remaining scalar
In normalized coordinates $abs(beta)=abs(alpha)$ for $p=4$ and $beta=b alpha^2$ for $p=3$. Thus the normalized $S$ is $s/alpha^k$ and $abs(alpha)=abs(s)^(1/k)$. When $k$ is odd even its sign is fixed. When $k$ is even, $n$ is even as well. This proves independence of $kappa$ in both cases.

Combining $[f]=-(k/m)d x^n$ with $kappa=alpha^n x^n$ proves the absolute value formula on page 346.

== Exact arithmetic in a given presentation
With rational multiplication matrices there is no need to adjoin the normalizing root. Before either scaling let $w$ be the coefficient of the mark on $X^n$. Set $S_0=S/(2 abs(H))$ for $p=4$ and $S_0=4 S/(9 H^2)$ for $p=3$. Then
$ abs(d)^m=(k/m)^k (2/n)^n abs(S_0)^n/abs(w)^k, quad
 "sign"(omega)="sign"(w) "sign"(S_0)^n. $
The program #raw("check_socle.py") takes the matrices of two centered generators, the unit and the mark. It computes the powers of the maximal ideal by matrix multiplication, finds the distinguished line by the low-degree relations and corrects its lift by solving a linear system. Its tests start from derivative ideals, change both generators by nonlinear terms and conjugate the matrices before reconstruction.

#pagebreak()
#tag[RECOVERING THE MARK   /   350]
= The signs and the missing real number
For odd $k$, $d>0$ and $"sign"(alpha)="sign"(s)=-b$. Thus $b="sign"(omega)$. For even $k$,
$ "sign"(d)=-"sign"(omega), quad b=-"sign"(S) "sign"(d). $
For $p=4$ the remaining sign is $c=-b "sign"(H)$. This completes the reconstruction. Conversely, keeping the signs fixed, the weighted rescaling on page 348 identifies the unmarked algebras for all $abs(d)>0$. Indeed the normalized monomial relations of page 347 then agree exactly. #h(1fr) □

== From heights on a split fiber
Take a real one-parameter deformation as on page 282 and pass to a splitting extension with uniformizer $pi$. Reconstruct the row lattice $L$ from the integral action, using the real structure for descent. Compute products by multiplying evaluation vectors coordinatewise and expressing the answers back in a lattice basis. Reduce the resulting tables and the centered height vector modulo $pi L$. This gives the complexified special algebra and its mark with their real structure. Equivalently use a descended basis first. At the central point the normalized trace subtracts exactly the common critical value, since the remaining class is nilpotent.

In particular reducing the entries of the evaluation vector separately would lose the mark. Every centered height vanishes on the closed sheet, while its coordinates in the order can be units. Only the class modulo $pi L$ is needed here. For example, if $pi^e O^E subset.eq L$, knowledge modulo $pi^(e+1) O^E$ suffices.

#band[*First example.* For $f=c y^4+b x^2 y^2+d x^5$ with $d>0$,
$ omega=b/(4 (5/2)^5 d^4). $
The companion constructs one positive covariance model for every real value of this nonzero invariant and both choices of $c$.]

The same unmarked family of critical ideals can occur for any two positive multiples of a potential. Their height vectors scale. The mark measures precisely this distinction for the normal forms on page 346. This computation concerns the special algebra. The equivalence of entire generically simple families still uses the relative data of Theorem L.

#pagebreak()
#part[XXV   /   Real forms of a marked Milnor algebra][THE REAL CENTRAL INVERSE   /   351]
= How many real functions can remain? <realforms>
In Theorem L generic simplicity gives a unique stationary lift modulo the square of the critical ideal. On a special fiber alone this uniqueness can fail. We describe the exact extra information for a single real analytic function with isolated complex critical point.

Split off nonsingular squares, keep their positive and negative ranks fixed, and subtract the critical value. Write $k$ for the remaining number of variables, the Hessian corank, $R$ for the real Milnor algebra and $h in R$ for the centered class of the function. Use real analytic right equivalence. The scale of the function is fixed.

#band[*Real classification theorem.* For fixed $(R,h)$ there are at most $2^k$ right-equivalence classes. For $h!=0$ necessarily $k>=2$ and there are at most $2^(k-2)$. Both bounds are attained at every allowed $k$. In particular a nonzero centered mark determines the real right class in corank two once its algebra and the nonsingular quadratic part are given.]

More precisely, form the affine space of stationary lifts of $h$ and the determinant polynomial on it defined on page 352. Count its distinct complex irreducible factors preserved up to scalar by complex conjugation. Choose real representatives. If the determinant is nonzero as a polynomial, every choice of their signs occurs. The signs distinguish the connected components of the generating locus exactly. The ordinary right classes are the orbits of these sign choices under the real automorphisms of $(R,h)$.

== Why the qualification about automorphisms?
For $x^3$ the two leading signs lie in distinct components of lifts with identified algebra. Reflection identifies the two functions. For $x^4$ both signs remain distinct even after allowing every automorphism. Multiplicity of a determinant factor does not count as another sign.

The argument for the signs is classical algebraic group theory applied to the stationary lift space. The evaluation action supplies the algebra and can retain the lift in a generically simple family. Pages 360–361 explain the distinction between these inputs.

#pagebreak()
#tag[STATIONARY LIFTS   /   352]
= An affine space of stationary lifts
Use a minimal presentation $R=S slash I$ with $S=RR\{x_1,dots,x_k\}$, $I subset.eq frak(m)^2$, $frak(m)=(x)$, and $I=(G_1,dots,G_k)$ primary to $frak(m)$. The equations form a regular sequence. Write $cal(K)=ker(d\:R arrow.r Omega^1_(R slash RR))$. For $h in cal(K)$ of residue zero form
$ W_h={F in S slash I^2 : F mod I=h, quad nabla F=0 mod I}. $
This is a nonempty affine space. In fact a lift of $h$ has gradient in the image of the conormal map. Subtract an element of $I$ to kill that gradient modulo $I$. Use the same construction after complexification.

== The determinant
For any representative in $S$ write $nabla F=C_F G$ with $G$ a column and put
#band[$ D(F)=det C_F (0), quad U_h={F in W_h:D(F)!=0}. $]
As on page 296, this matrix is well defined since differentiation sends $I^2$ into $frak(m) I$. Its entries are affine linear on $W_h$. Nakayama identifies $U_h$ with precisely the lifts having gradient ideal $I$. If $D$ vanishes identically the mark has no such realization. Otherwise there is a real point since the real affine space is Zariski dense. At $k=0$ the determinant is one and the result is immediate.

All these tests are finite. If the length is $mu$, then $frak(m)^(2mu) subset.eq I^2$. Polynomials of degree below $2mu$ suffice. A change of minimal presentation identifies the lift spaces by substitution. The determinant changes by a nonzero constant factor, coming from changes of basis of the cotangent space and of $I slash frak(m) I$.

The kernel $cal(K)$ is taken on the special algebra. It can contain nonconstant elements even though the scheme is supported at one point. The class on page 347 is an example.

#pagebreak()
#tag[WHAT AN ISOMORPHISM MUST PRESERVE   /   353]
= One layer more for a specified map
An algebra isomorphism lifts to a local analytic coordinate change in minimal presentations. Choose representatives of the images of the state coordinates. Their linear parts are independent on cotangent spaces. This identifies the defining ideals by the inverse function theorem and the given isomorphism.

The induced map on stationary lifts is independent of the choice. Changing the representatives by elements of $I$ changes a stationary function by an element of $I^2$ by Taylor expansion. Thus the automorphism group of $R$ acts by substitution, transporting the mark as well. Its action on the finite space of stationary classes modulo $I^2$ is algebraic, since fixed linear sections for representatives and finite polynomial substitution suffice.

#band[*Prescribed map.* With matching quadratic data, an isomorphism carrying the centered mark is induced by a right equivalence if and only if it carries the stationary class modulo the square of the defining ideal.]

Indeed in common minimal coordinates the condition is $H=F'-F in I^2$. Write $H=v^("T") nabla F$ with entries of $v$ in $I$. Differentiating the quadratic expression gives $nabla H=B nabla F$ with $B(0)=0$. The flow on page 283 gives a right equivalence inducing the identity on $R$. Necessity follows directly from the independence of the lift.

== Splitting off squares
Even if a given equivalence mixes the split variables and the remaining ones, restrict it to zero values of the split variables on its source. The images of the split target coordinates lie in the source critical ideal there, by the chain rule and the invertible quadratic form. Their squares vanish modulo $I^2$. The map on the remaining variables induces the given isomorphism and is invertible in minimal presentation. Conversely a minimal equivalence extends by a linear isometry of the split terms.

Consequently the right classes with the specified abstract marked algebra are exactly the orbits in $U_h (RR)$ under $"Aut"(R,h)(RR)$. The next pages give the components of this space without tracing paths between the lifts.

#pagebreak()
#tag[THE TANGENT TO THE ORBIT   /   354]
= Every generating lift has an open orbit
Let $G$ now denote the algebraic identity component of $"Aut"(R)$, defined over $RR$. Its Lie algebra is $"Der"(R)$, by the product rule for infinitesimal automorphisms. Every derivation kills $cal(K)$ by the universal property of differentials. Hence $G$ fixes it pointwise. Indeed stabilizers have full Lie algebra and algebraic groups in characteristic zero are smooth.

Take a generating lift $F$. Its derivatives supply a free $R$-basis for $I slash I^2$. Write an arbitrary difference over the same mark as
$ H=sum_i v_i partial_i F quad mod I^2, quad v in R^k. $
Its gradient modulo $I$ is $("Hess" F)v$. Thus $H$ is stationary precisely when the assignment $x_i mapsto v_i$ defines a derivation of $R$. These are exactly the conditions obtained by differentiating the relations $partial_j F=0$.

#band[The differential of the orbit map at the identity is an isomorphism
$ "Der"(R) arrow.r T_F W_h, quad v mapsto sum_i v_i partial_i F. $
In particular the stabilizer is finite. The possible isomorphisms induced on the critical algebra by right symmetries form a finite group.]

All assertions hold over $CC$ as well. Every complex orbit in $U_h$ is open by the differential calculation and local closedness of algebraic orbits. The nonempty open subset $U_h$ of an affine space is irreducible, hence there is just one complex orbit. This recovers the existence implication of the classical marked theorem [10]. It does not assert that every marked isomorphism lifts.

Over $RR$ distinguish $G$ from the ordinary identity component of its real points. The latter has open orbits by the real inverse function theorem. These orbits are connected and partition $U_h (RR)$ into open pieces, so are precisely its connected components. It remains to describe those pieces algebraically.

#pagebreak()
#tag[THE SOLVABLE GROUP   /   355]
= A torus controls the components
Schulze's solvability theorem [21] applies to the zero-dimensional complete intersection $R_C=R ⊗_RR CC$. Hence $G$ is solvable. Indeed Lie's theorem triangularizes its complex Lie algebra in the faithful representation on $R_C$. The corresponding flag is preserved by the connected group, since its stabilizer has the full Lie algebra.

Choose $F_0 in U_h (RR)$ and let $H$ be its finite stabilizer in $G$. By the orbit calculation we have $U_h=G slash H$ as varieties over $RR$. We use the usual algebraic homogeneous space. The isomorphism can be checked after complexification by [22]. Surjectivity from $G(RR)$ on real points is not assumed.

Let $V$ be the unipotent radical of $G$ and $T=G slash V$ its torus quotient [22]. Write $overline(H)$ for the image of $H$ in $T$. Then
#band[$ rho: U_h arrow.r B=T slash overline(H) $
is a smooth surjection of varieties. Its complex fibers carry a simply transitive action of $V(CC)$.]
Indeed two cosets with the same projection differ by a left translation in $V$ and an element of $H$ on the right. No stabilizer meets $V$ nontrivially since finite-order unipotent matrices in characteristic zero are identities. Smoothness follows from the quotient maps, or from surjectivity of the differential at the identity and translation. The quotient of a torus by a finite subgroup is a torus, as seen on its character lattice.

Over $CC$ the dimension of $B$ is the rank of $G$, meaning the dimension of a maximal torus. The action of this torus on the cotangent space of $R_C$ is faithful. An automorphism acting trivially there acts identically on each graded piece for the maximal ideal, hence is unipotent. A torus element is semisimple.

[21] M. Schulze, #link("https://arxiv.org/pdf/0909.1471#page=2")[*A solvability criterion for the Lie algebra of derivations of a fat point*], Corollary 2.

[22] J. S. Milne, #link("https://www.jmilne.org/math/Books/iAG2022.pdf#page=153")[*Algebraic Groups*], Corollary 7.13 and #link("https://www.jmilne.org/math/Books/iAG2022.pdf#page=347")[Theorem 16.33].

#pagebreak()
#tag[THE FACTORS OF THE DETERMINANT   /   356]
= Independent coordinates on the torus
Factor $D$ over $CC$ on the affine space $W_h$. Denote the distinct irreducibles by $p_1,dots,p_l$, each normalized to equal one at $F_0$. Their classes form a free basis of the multiplicative group of regular units on $U_h$ modulo constants. This follows immediately by localizing a polynomial ring at $D$.

The same group of units is the character lattice of $B_C$. To see this pull a unit back along $G_C arrow.r U_(h,C)$. By [22] the group $G_C$ as a variety is a product of its unipotent radical and a maximal torus. The unipotent group is an affine space in exponential coordinates. In characteristic zero exponential and logarithm on unipotent groups and their Lie algebras are inverse polynomial maps, by triangularization. Equivalently the powers of each unipotent element extend to its full polynomial one-parameter subgroup.

A unit on this product is a scalar times a Laurent monomial from the torus. Invariance under right multiplication by $H$ means exactly that this character of $T_C$ is trivial on $overline(H)$. Conversely every such character pulls back from $B_C$ and gives a unit on $U_(h,C)$. Normalization at the identity removes the scalar.

#band[Thus $l=dim B$, and the list $(p_i)$ is exactly the projection $rho$ in character coordinates. In particular $l<=k$. The degree bound also follows from the determinant of size $k$.]

== Conjugate factors
Normalization at a real point makes conjugation act by a permutation of these coordinates. Write $a$ for the number of fixed factors and $b$ for the number of conjugate pairs. On real points we obtain
$ B(RR) ≃ (RR^*)^a times (CC^*)^b. $
Only the fixed factors can give sign choices. For example a real polynomial irreducible over $RR$ but splitting into two conjugate factors contributes a single complex coordinate. Its zero set need not separate the real generating locus.

#pagebreak()
#tag[ALL SIGN PATTERNS   /   357]
= Why every sign occurs
We show that the projection on page 355 is onto on real points with connected real fibers. Fix a real point of $B$ and a complex point $u$ above it. There is a unique $v in V(CC)$ with $overline(u)=v u$. Then $overline(v) v=1$ by freeness. Let $w=v^(1/2)$ be the unipotent square root. This element belongs to $V$ since the polynomial powers of $v$ belong to $V$ at all integer arguments, hence at all arguments. We have $overline(w)=w^(-1)$ and
$ overline(w u)=w^(-1) v u=w u. $
This gives a real point in the fiber. Every other real point in it is a translate by a real element of $V$, again by uniqueness. Polynomial powers give a real path from the identity to each such element.

The projection is open on real points by the submersion theorem. A connected component of $U_h (RR)$ is open and is a union of full fibers. Its image is connected and open, and these images are disjoint. They are exactly the components of $B(RR)$. By page 356 there are $2^a$ and the signs of the fixed factors distinguish them.

== Allowing all automorphisms
A real automorphism preserving the mark acts by an affine automorphism of $W_h$ preserving the determinant complement. It therefore permutes the irreducible factors up to constant multiples, and on the fixed factors these constants are real. It acts on the sign patterns by permutation and sign changes. By page 354 each pattern already forms one orbit of the ordinary identity component. This proves the asserted finite classification and the first upper bound on page 351.

#band[*A decision procedure.* Compute $W_h$ by linear equations and factor the determinant. To check any proposed action on its real factors, the entries of an invertible multiplication-preserving matrix on $R$ must fix $h$ and induce the indicated polynomial identities up to scalars of the prescribed signs. This is a finite real algebraic feasibility test.]

The open-orbit step is also why a determinant factor of even multiplicity may carry a necessary sign, even when the determinant itself has constant sign.

#pagebreak()
#tag[THE EFFECT OF A NONZERO MARK   /   358]
= A drop of two in the bound
Assume $h!=0$ in the maximal ideal of $R$. Let a maximal complex torus of $G_C$ have dimension $r$. Choose an eigenbasis of the cotangent space with characters $w_1,dots,w_k$ and lift its vectors to eigenvectors in the maximal ideal. This is possible by diagonalizability. The weights span rank $r$ by faithfulness on page 355. These generators give an equivariant minimal power series presentation of $R_C$.

Since $G_C$ fixes $h$, at least one nonconstant monomial of weight zero survives. Indeed expand $h$ in a finite spanning set of monomials in the generators and project to the zero weight space. The relation among the weights implies $r<=k-1$.

== Excluding equality
If $r=k-1$, the integer relations among the $w_i$ are generated by a single primitive vector $v$. It can be chosen nonnegative by the weight-zero monomial. Any two monomials of the same weight then have exponents differing by an integer multiple of $v$, so one divides the other.

The defining ideal is monomial. To see this, truncate above the nilpotence order and separate the weight components of any relation. Each nonzero component factors into the least monomial in its chain and a unit. The least monomial therefore belongs to the ideal, as do all the others. Terms beyond the truncation already vanish.

But a monomial quotient admits the ordinary Euler derivation. In characteristic zero its kernel consists only of constants. This contradicts the nonzero centered element $h$ annihilated by every derivation. We conclude
#band[$ a<=r<=k-2. $]
For $k=2$ the group $G$ is then unipotent. Its real points act simply transitively on the generating lifts with fixed mark, since the finite stabilizer is trivial. A prescribed marked isomorphism may still require correction. There is a unique correction in $G(RR)$ making it liftable.

This is a statement about one germ. For an entire generically simple family the distinction disappears at the level of prescribed maps by Theorem L.

#pagebreak()
#tag[SHARPNESS   /   359]
= Signs that no coordinate change identifies
Choose distinct even exponents $d_1,dots,d_l>=8$. Use
$ F_e=F_0+sum_(i=1)^l e_i z_i^(d_i), quad e_i in {1,-1}. $
For the first bound take $l=k$ and omit $F_0$. For the nonzero-mark bound take $l=k-2$ and use $F_0=y^4+x^2 y^2+x^5$ in the two remaining variables. In either family the gradient ideal is independent of the signs and so is the centered mark. In the second it is nonzero by page 347.

Suppose $F_e=F_(e') ∘ phi$. Restrict to the $j$-th source axis $z_j=t$. Every target derivative evaluated there has order at least $d_j-1$ by the chain rule and invertibility of $D phi$. Hence a target coordinate of order at least two contributes to the derivative along the axis only in order at least $d_j$.

The two target coordinates of $F_0$, when present, have order at least two on this axis. Their sixth powers vanish in the common critical algebra. Since the ideal on this axis is $(t^(d_j-1))$ and $d_j-1>6$, a linear term would be impossible. Among the power coordinates, a linear term is possible only for $d_i>=d_j$. A larger exponent cannot contribute to the desired coefficient. Thus the unique coordinate with $d_i=d_j$ gives
$ e_j=e'_j (partial_(z_j) phi_j (0))^(d_j). $
All signs must agree. This proves sharpness in both cases. #h(1fr) □

== A small calculation
The program #raw("check_forms.py") takes a derivative ideal and computes the kernel of its Hessian on $R$, the matrices on page 352 and the determinant on that affine space. For $x^3+y^3$ it gets $(1+3u)(1+3v)$ in the two effective directions. For $x^3-3x y^2$ it gets $(1+3u)^2+9v^2$, with one conjugate pair. The first has four sign components and the second has one. Reflections identify all four in the first example. For $F_0$ the determinant is constant and for $F_0+z^4$ it has one real linear factor.

#pagebreak()
#tag[THE INPUT FROM THE ACTION   /   360]
= Specializing two kinds of height data
Return to a generically simple critical order $A$ over a real analytic disk, with parameter $t$ and minimal presentation $S slash I$ as on page 292. Let $R=A slash t A$. The action supplies this algebra, after descent if necessary. In the stationary order $P$ on page 292 center the height by subtracting its normalized trace.

There are two reductions. Its image in $R$ is $h$, the mark on page 351. Its class in $P slash t P$ retains the stationary lift modulo the square. Indeed the relative gradient map from $S slash I^2$ to $A^k$ has kernel identified with $P$ by page 292. Its image is free over the disk, so taking the special fiber gives an injection
$ P slash t P arrow.r (S slash I^2) slash t(S slash I^2). $
The target is the special presentation modulo the square of its defining ideal. Thus this second reduction supplies a point of $W_h$. By page 353 it tests the lifting of a specified isomorphism of special algebras.

#band[For ordinary right equivalence of the central germs, the second reduction can be replaced by the real factor signs of page 357, allowing the action of marked automorphisms. In corank two with nonzero $h$ even these signs are unnecessary. The quadratic data are retained throughout.]

== What multiplication alone leaves open
For fixed real $R$ admitting a potential, vary the centered mark. Its allowed locus is a nonempty Zariski open set in the residue-zero part of $cal(K)$. Choose linear sections of $W_h$ in $h$, then expand the determinant in the difference variables. At least one coefficient must be nonzero at the chosen $h$. This is also sufficient over the reals.

The algebraic identity component fixes $cal(K)$, so the entire automorphism group has finite image on this vector space. Hence the dimension of the continuous freedom at fixed multiplication is exactly $dim cal(K)-1$. Over each marked class only the finite ambiguity above remains. In particular, any local family of pairwise distinct mark parameters survives up to a finite identification.

#pagebreak()
#tag[THE LIMIT OF AN UNMARKED ACTION   /   361]
= Exponentially many independent coefficients
One can keep the entire critical scheme fixed while varying all the continuous parameters of page 360. Let $f=y^4+x^2 y^2+x^5$ and let $R_0$ be its Milnor algebra. It has length ten, and
$ ker(d\:R_0 arrow.r Omega^1_(R_0))=⟨ 1,[f] ⟩. $
For example, compute the kernel by reducing the ordinary derivatives of the basis on page 347 modulo the image of the Hessian, as verified over the rationals by #raw("check_forms.py"). For tensor products the kernel is the tensor product of the kernels. Indeed the two differential components take values in separate summands, and the two kernels intersect in the tensor product.

Use $r$ disjoint pairs of variables. For copies $f_i$ form
$ G_lambda=sum_(emptyset != S subset.eq {1,dots,r}) lambda_S product_(i in S) f_i, quad lambda_({i})>0. $
Each gradient block is the gradient of $f_i$ multiplied by a unit with positive constant term. The Milnor algebra is $R_0^(⊗ r)$ and the nonempty products of the classes give a basis of the centered kernel. The coefficients therefore give $2^r-1$ independent mark parameters. Only a finite group can identify them. An open set around a point outside the fixed spaces of all nonidentity transformations has no identifications after shrinking. Even up to a common positive rescaling there are $2^r-2$ parameters, by the same argument in projective space.

== A common deformation
Replace each $f_i$ by a generically simple deformation with zero central constant, for instance by adding independent linear perturbations. The unit calculation is unchanged. All $G_lambda$ have the same relative critical ideal, the same evaluation action and the same real Morse indices on nearby simple real points. Indeed at a critical point the Hessian is block diagonal with positive multiples of the separate Hessians. The heights themselves vary.

The statistical realization on pages~173–180 of the companion applies to this joint family near a chosen parameter, with $k=2r$, $M=10^r$. A common scale and the additional positive square preserve the distinction. This is ambiguity for the full unmarked action, even before passing to any scalar measurements.

#pagebreak()
#part[XXVI   /   What a direction remembers about a plane germ][THE PLANE DETERMINANT   /   362]
= In the plane the mark has one linear test <plane>
Suppose a plane Milnor algebra $R$ in minimal coordinates has a nonconstant element of $cal(K)=ker d$. Denote the residue-zero part by $K$. Fix a potential $f$ and write $I=J(f)$ for the ideal of state derivatives. By page 358 there is no positive-dimensional torus in the algebraic identity component of the automorphism group. The proof there uses only the existence of a nonzero element of $K$.

#band[*Plane criterion.* For a stationary function $g$ write $nabla g=C nabla f$. Then $L([g])="tr"(C(0))/2$ is a well-defined linear form on $K$ and
$ det C(0)=L([g])^2. $
In particular the admissible centered marks are exactly the complement of one hyperplane.]

*Proof.* Suppose $C(0)$ has distinct eigenvalues over $CC$. The two analytic eigenline fields of the transpose are transverse near the origin. Take first integrals of these two nonsingular line fields as coordinates. Then $g_x=lambda f_x$ and $g_y=nu f_y$ for distinct analytic eigenvalues. Equality of mixed derivatives gives $f_(x y)=a f_x+b f_y$ since $lambda-nu$ is a unit.

Let $p=f_x (x,0)$, $q=f_y (0,y)$. Integrate the mixed derivative in $y$ and $x$ respectively to recover $f_x,f_y$ from $p,q$. The ideal $(p,q)$ is generated by pure powers up to units, allowing an absent generator. Both integrations send this monomial ideal into $frak(m)(p,q)$. Iterating the two integral equations gives $f_x=p$, $f_y=q$ modulo $frak(m)(p,q)$, since the remainders gain an order at each step. Thus $I=(p,q)$, contradicting page 358 by the Euler derivation.

Hence the eigenvalues coincide. On $W_0$ the determinant vanishes identically. Otherwise by page 356 its nonzero polynomial would have no factors, yet vanish at zero. Thus the trace vanishes there as well. This proves the claim. #h(1fr) □

#pagebreak()
#tag[ONE FIXED PLANE ALGEBRA   /   363]
= Contact equivalence can depend on the arc
A weaker question than recovering a function is recovering its zero hypersurface, allowing multiplication by any analytic unit as well as a coordinate change. We call this contact equivalence. We will work even over $CC$, with explicit examples defined over $RR$.

For $m>=4$ put
$ n=2m, quad Z=(x y)^m, quad s=x+y, quad f=x^n+2 y^n+Z s. $
Let $R$ be its Milnor algebra, $h=[f]$ and $K$ the centered kernel on page 362.

#band[*Plane theorem.* The Milnor number is $(2m-1)^2$ and
$ dim K=(m-2)^2+1, quad dim "im"(K arrow.r R slash (h))=m-3. $
There is a polynomial family of $m-3$ parameters, containing $f$, with exactly the same gradient ideal, in which distinct parameters are never contact equivalent. All the Tjurina numbers equal $(2m-1)^2-(m-1)(m-2)$.]

Now give the complete integral evaluation action on the critical points of
$ F_a=f+t(x+a y) $
after a common splitting. No height vector is given. Among plane potentials realizing this action consider the contact class of the central function, after subtracting its constant.

+ Outside a finite set of slopes $a$ the action determines this class.
+ For $a=1$ a family of $floor((m-2)/2)$ parameters with pairwise distinct contact classes gives the very same action. All critical heights separate. Even their labelled leading coefficients and all their pairwise orders agree.

These statements concern comparison over the same parameter. Over $CC$ a contact equivalence identifies the reduced hypersurface germs. By the Mather–Yau theorem [10, I, Theorem 2.26], inequivalent members also have nonisomorphic Tjurina algebras. Thus the unmarked action in the second case even misses the isomorphism type of a natural quotient of the special algebra.

#pagebreak()
#tag[THE TWO TRUNCATIONS   /   364]
= A square of monomials inside the algebra
Use $P=(m+1)x+m y$, $Q=m x+(m+1)y$. The initial derivatives of $f$ generate $(x^(n-1),y^(n-1))$ and form a regular sequence. Thus $R$ has basis $x^i y^j$ for $0<=i,j<=n-2$ and the corresponding graded quotient. For example any cancellation of lowest terms of derivative multiples can be removed to the next order by subtracting the exact Koszul relation. In $R$ we have
$ x^n=-Z P/n, quad 2 y^n=-Z Q/n, quad h=-Z s/n. $

#band[Multiplication by $Z$ identifies
$ B=CC[x,y] slash (x^(m-1),y^(m-1)) quad "with the module" quad Z R. $]
Indeed $x^(2m-1)y^m$ becomes a sum of terms divisible by $x^(m-1)y^(2m)$ upon using the first derivative. A second reduction, now using the other derivative, puts it in $frak(m)^2 x^(2m-1)y^m R$. Thus it vanishes, and likewise with the variables interchanged. The surviving rectangle consists of independent basis monomials.

== Locating every stationary mark
We claim $K subset.eq Z R$. Work modulo $Z R$. In addition to $x^n=y^n=0$, the boundary relations are
$ x^(n-1)=-x^(m-1)y^(m+1)/2, quad
 y^(n-1)=-x^(m+1)y^(m-1)/4. $
The monomials of the original basis outside the rectangle remain a basis. A position in it can receive at most two contributions from a power series. Besides its own coefficient, the only possibility is one boundary substitution in the displayed formulas. A second substitution reaches a vanishing power.

In a stationary lift both $x partial_x$ and $y partial_y$ of the lift vanish in this quotient. At a position receiving two contributions the two exponent vectors are linearly independent. One coordinate strictly increases and the other strictly decreases. Thus both contributions vanish. The same holds for a single contribution except at the constant, proving the claim.

#pagebreak()
#tag[HOMOGENEOUS EQUATIONS   /   365]
= Producing functions with a common gradient ideal
For $d>=1$ take homogeneous forms $U,V$ of degree $d-1$. Write $N=n+d-1$, $T=P U+Q V$, $theta=x partial_x$, and set
$ C_d=mat(U+x U_x/n, y V_x/n; x U_y/n, V+y V_y/n), $
$ g_d=x^n U+2 y^n V+frac(N,n(N+1)) Z T. $
Use the linear test
#band[$ E=(N+1)((n P-(m+1)x)U-m x V)-N m T+theta T=0. $]
If it holds, direct differentiation gives
$ nabla g_d=C_d nabla f, quad [g_d]=-frac(Z T,n(N+1)) " in " R. $
Indeed the two derivative equations on the pure powers hold identically. For the remaining terms the first discrepancy multiplied by $x$ is $-Z E/(n(N+1))$. The second multiplied by $y$ is its negative by Euler's identity. The mark formula follows from page 364.

== Necessity in low degrees
Subtract the constant from a stationary lift $g$. Its terms below degree $n$ vanish. At the first step $d=1$, then successively for $d<=m-2$, suppose the remainder starts in degree $N$. Its degree-$N$ part must have the form $x^n U+2y^n V$. In fact both its derivatives belong to the initial ideal. A monomial outside $(x^n,y^n)$ could only have both exponents at least $n-1$, impossible in this range.

In $nabla g=C nabla f$ the matrix must start in degree at least $d-1$ and that component must be $C_d$. Any discrepancy at these orders would be a syzygy of the initial derivatives with coefficients of degree below $n-1$. This proves the first step of the coefficient comparison. The next degree will force $E=0$.

#pagebreak()
#tag[NECESSITY AND DIMENSION   /   366]
= The two rows at the next degree
At degree $n+d-1$ in the gradient, the two derivatives of the next term of $g$ must equal $C_d nabla (Z s)$ modulo the initial ideal. All monomials in this column are standard since their exponents are at most $m+d<=n-2$. The first row is divisible by $x^(m-1)y^m$ and the second by $x^m y^(m-1)$.

A term contributing to one of these rows must be divisible by $Z$ before differentiation. Terms outside $(x^n,y^n)$ and not divisible by $Z$ must vanish since they have at least one standard derivative. Hence the required two rows must be precisely the gradient of $Z W$ for a form $W$ of degree $d$. Euler's identity forces $W=N T/(n(N+1))$ and the first equation forces $E=0$. Subtract $g_d$ and continue.

For $d=1$ the test gives $U=V$, hence a multiple of $f$. For $d=2,dots,m-2$ the test will leave exactly $d-1$ parameters. After the last subtraction the possible term in degree $n+m-2$ consists only of multiples of $x^n,y^n$. Those multiples gain an order in $R$. Thus in $Z B$ this final part of the *class* starts at degree $m-1$ in $B$.

== The linear calculation to be used
#band[For $2<=d<=2m-4$, the solutions of $E=0$ map isomorphically onto the list of the $d-1$ mixed coefficients of $T$, omitting only $x^d$ and $y^d$.]

In particular at $d>=m-1$ the discarded pure powers already vanish in $B$. Hence all of the higher part described above is attainable. Pages 367–368 give the linear calculation, including a check that no rank is lost for any $m$.

#pagebreak()
#tag[THE MIXED COEFFICIENTS   /   367]
= A determinant of order two
Fix $2<=d<=2m-4$. There are $2d$ coefficients in $U,V$ and $d+1$ equations in $E=0$, so it suffices to prove injectivity on the mixed coefficients. Eliminate $V$ from $T=P U+Q V$ and the equation on page 365. Write
$ A=2m^2 (m+1), quad Delta=n P Q-(n+1)x y=A(x+y)^2-x y. $
Then
$ (N+1) Delta U=B_0 T-Q theta T, quad
 B_0=m((N+1)x+N Q). $
Conversely divisibility of the right side by $Delta$ suffices. Indeed the two linear equations have determinant up to sign $(N+1) Delta$, and the other Cramer numerator is then divisible as well since $Q$ is coprime to $Delta$.

== Testing a pure pair
If $T=b x^d+c y^d$ then at both roots of $Delta(x,1)$ we must have
$ b x^d (B_0-d Q)+c B_0=0. $
The roots are conjugate. Neither is real since the discriminant is $1-4 A$. The two functions of $x$ multiplying $b,c$ have real coefficients. We show their quotient is nonreal at the root in the upper half-plane, so the equations at the two roots are independent even over $CC$.

Put $u=1/sqrt(4A-1)$, $phi=arctan u$. That root and the two factors there are
$ z=(-1+i u)/(1+i u)=-exp(-2i phi), quad
 Q(z,1)=frac(1+(2m+1)i u,1+i u), $
$ B_0 (z,1)=m frac(-1+i a u,1+i u), quad a=1+2N(m+1). $
Here $i$ denotes the imaginary unit. In particular neither coefficient of the two equations vanishes.

The phase estimate on the next page is only needed for the dimension count. The individual deformations on page 373 can be verified directly from the coefficient test on page 365.

#pagebreak()
#tag[THE RANK IN ALL DEGREES   /   368]
= A strict phase inequality
The quotient on page 367 has argument modulo $pi$
$ -2d phi+arctan(a u)-arctan(b u), quad
 b=frac(m a-d(2m+1),m+d). $
Indeed this follows by taking the arguments of $z^d$ and $(B_0-d Q)/B_0$. Here $0<b<a$ since $m>=4$ and $2<=d<=2m-4$. Moreover $2d phi<pi/2$ since $phi<u$ and $4m u<1$.

Write $T_0=4A-1$. For the positive difference of the two arctangents we have
$ tan(arctan(a u)-arctan(b u))
=frac(d(a+2m+1) u,(m+d)+a(m a-d(2m+1))u^2)
<d tan(2phi). $
For the last strict comparison use $tan(2phi)=2u/(1-u^2)$. Clearing denominators leaves the positive difference
$ 2(m+d)T_0+2a(m a-d(2m+1))-(a+2m+1)(T_0-1) $
$ =4(d-1)(m+1)(2d m^2-d+4m^3+2m^2-2m). $
Convexity gives $d tan(2phi)<=tan(2d phi)$. Thus the argument lies strictly between $-pi/2$ and zero. The pure pair must be zero. The determinant calculation then gives $U=V=0$, proving the assertion on page 366. #h(1fr) □

== Counting the marks
The contribution in degree one in $B$ is one. Up to degree $m-2$ no truncation occurs. In degrees $d>=m-1$ every surviving monomial is mixed, so pages 365–367 give every class there. We obtain
#band[$ dim K=1+sum_(d=2)^(m-2)(d-1)+sum_(d=m-1)^(2m-4)(2m-3-d)
=1+(m-2)^2. $]
The marked classes that generate are exactly those with a nonzero coefficient in degree one, since this coefficient is supplied by a multiple of $f$ and all other derivative matrices vanish at the origin.

#pagebreak()
#tag[THE CONTACT PARAMETERS   /   369]
= Quotienting by multiplication by units
In the module of page 364 we have $h R=Z s B$ and
$ B slash (s) ≃ CC[x] slash (x^(m-1)), quad y=-x. $
This gives $dim h R=(m-1)(m-2)$. The image of $K$ in the Tjurina algebra $R slash (h)$ lies in the span of $Z x^d$ for $2<=d<=m-2$. We show that it fills this span. It suffices to obtain $T(1,-1)!=0$ in each of these degrees on page 365.

+ At $d=2$, take $U=m(2m+3)x/((m+1)(2m+1))+y$ and $V=U(y,x)$. Direct substitution gives $E=0$ and $T(1,-1)=-2/((m+1)(2m+1))$.
+ At $d=3$, take $V=-U(y,x)$ and
$ U=-frac(m(m+2),(m+1)^2)x^2+frac(2x y,4m^3+8m^2+2m-1)+y^2. $
Again $E=0$ and $T(1,-1)$ equals
$ frac(2(2m+3)(2m^2-1),(m+1)^2 (4m^3+8m^2+2m-1)). $
+ For $d>=4$ prescribe $T=Delta^2 (x-y)^(d-4)$ and use the two linear equations on page 367. Divisibility holds and $Delta(1,-1)=1$.

== The family
Choose one such pair for each available degree. Use arbitrary scalars $b_d$ in
$ f_b=f+sum_(d=2)^(m-2) b_d g_d. $
Its gradient ideal is $I$ since the matrix relating the gradients is the identity at zero. Its mark generates $Z(s+"higher terms")B$ up to a nonzero scalar. The quotient of $B$ by the parenthesized function still has length $m-1$. Indeed eliminate $y=-x+O(x^2)$ and impose $x^(m-1)=0$, which already kills $y^(m-1)$. This proves the Tjurina count throughout.

The calculation gives the contact tangent directions. We still have to exclude separate points in the same contact orbit.

#pagebreak()
#tag[SEPARATING THE ORBITS   /   370]
= No two parameters give equivalent curves
Suppose $f_c=u (f_b ∘ phi)$ for a unit and a change of state coordinates. In degree $n$ the linear substitution must preserve $x^n+2 y^n$ up to a scalar. The determinant of its Hessian is proportional to $(x y)^(n-2)$, so the substitution preserves or exchanges the two axes.

In degree $n+1$ reduce modulo $(x^(n-1),y^(n-1))$. Only $Z(x+y)$ remains on both sides. Indeed higher terms in the coordinate change of the degree-$n$ form, and the first change of the unit, are killed. The two nonzero coefficients force the two axis multipliers to be equal. Exchange is then impossible because the leading coefficients are $1,2$. Comparing the two degrees now forces both the common multiplier and $u(0)$ to equal one.

== Taking a logarithm in finite jets
Let $d$ be the first differing parameter. Work through degree $n+d$. The operator $L:p mapsto u (p ∘ phi)$ is unipotent, with $L-1$ raising order. Its finite logarithm applied to $f_b$ belongs to $(f_b)+I$ in these jets. To see this, the binomial powers $L^t$ are polynomial in $t$ and satisfy
$ L^t (p q) L^t (1)= L^t (p)L^t (q) $
for every nonnegative integer, hence identically. Differentiating at zero gives a derivation plus a multiplication operator. This proves the membership claim.

But $(L-1) f_b=f_c-f_b$. The first term has degree $n+d-1$ and belongs to $(x^n,y^n)$. Applying $L-1$ once more gives only multiples of $x^(n-1),y^(n-1)$ in degree $n+d$, hence zero modulo $I$ to this precision. The same is true of the first term of $g_(d+1)$. Higher terms disappear. The logarithm therefore gives the nonzero multiple of $Z T$ on page 365 in degree $n+d$.

In $B$ the lowest term of a multiple of the mark of $f_b$ in this degree must be divisible by $s$, since $d<=m-2$ and no truncation has yet occurred. This contradicts $T(1,-1)!=0$. #h(1fr) □

#pagebreak()
#tag[THE DIRECTION TEST   /   371]
= Which marks extend along a gradient line?
For $F_a=f+t(x+a y)$ set $I_a=J(F_a)$ using only the two state derivatives. Let $K_a$ be the centered special marks of stationary functions along this family. We determine the image of $K_a$ in $R slash (h)$. When the generic fiber is simple, this is precisely the reduction of the stationary order of page 292, followed by removing constants and projecting to the Tjurina algebra.

#band[For $2<=d<=m-2$ include the line generated by $Z x^d$ precisely when the following linear tests have a solution,
$ E=0, quad U_y=a V_x, quad T(1,-1)!=0. $
The direct sum of the included lines is exactly the image in question.]

*Proof.* Let a stationary lift have gradient $C(x,y,t) nabla F_a$. Comparing coefficients of $t$ shows that $C(x,y,0)(1,a)^("T")$ must be a gradient modulo $I$. In the low degrees on pages 365–366 the successive homogeneous terms of the matrix are $C_d$. Indeed the initial gradients have no syzygy of coefficient degree below $n-1$. Thus the indicated column of each $C_d$ must be an exact gradient. The difference of the two cross derivatives is
$ (1-1/n)(U_y-a V_x). $
Terms of $I$ have too high an order to affect this condition. The only possible images of the special mark are consequently the stated lines, by page 369.

Conversely when the equality holds take a homogeneous polynomial $H_d$ with gradient $C_d (1,a)^("T")$. Then $g_d+t H_d$ has gradient $C_d nabla F_a$ exactly. This supplies the line whenever the last inequality holds. #h(1fr) □

The same necessity holds after replacing $t$ by $w^e$ for any integer $e>=1$. Compare the coefficient of $w^e$ instead. This matters when the only observations are on the split disk.

#pagebreak()
#tag[GENERAL DIRECTIONS   /   372]
= Most slopes recover the contact class
The two equalities on page 371 give $2d$ equations for the $2d$ coefficients of $U,V$. We show the determinant is nonzero at $a=0$. This specialization is just a test of a polynomial. We do not require a simple deformation at zero slope.

Order coefficients by increasing power of $x$ and set
$ e_j=m(N(m+1)-j), quad h_j=(m+1)(N m-j). $
In the row list for $E$ beginning at row zero, the coefficient of $x^j y^(d-1-j)$ in $U$ contributes $e_(d-1-j),h_(d-1-j)$ to rows $j,j+1$. In $V$ it contributes $-h_j,-e_j$. This follows by expansion of page 365. Now $U_y=0$ leaves only $U=u x^(d-1)$. Successive rows force all coefficients of $V$ below $x^(d-1)$ to vanish. The last two rows give $u=0$ and the last coefficient of $V$ zero because $e_0=h_0$ and $e_(d-1)-h_(d-1)=d-1!=0$.

== Why the algebra of the arc suffices
Outside the finitely many roots of these determinants, page 371 gives zero image. Consider a plane potential with the same split integral action as $F_a$. Theorem A identifies the orders. For $a!=0$ the splitting and generic simplicity are verified on page 374. Lift the algebra isomorphism to state coordinates over the split disk as on page 283. Its special function $G$ has gradient ideal $I$ and lies in $(f)+I$ after subtraction of the constant. Its degree-$n$ part is $lambda (x^n+2y^n)$ with $lambda!=0$. In fact
$ G=lambda f+H, quad H=beta f+v^("T") nabla f, quad beta(0)=0, quad v(0)=0. $
For $beta$ use the degree-one mark in $B$ from page 368. For $v$ use the order of the derivatives.

Along $G_r=lambda f+r H$, the gradient change has constant matrix $lambda$ times the identity, so is invertible. Write
$ H=frac(beta,lambda+r beta) G_r+frac(lambda,lambda+r beta) v^("T") nabla f. $
Rewrite the last term in $nabla G_r$ and integrate the negative vector field. The remaining multiple of $G_r$ integrates to a unit. This proves contact equivalence.

#pagebreak()
#tag[AN EXCEPTIONAL DIRECTION   /   373]
= An explicit solution in every even degree
Take $a=1$. Write $z=x-y$, $s=x+y$ as before. The equation $U_y=V_x$ is equivalent to $U=L_x,V=L_y$ for a homogeneous form $L$ of degree $d$. Its contribution to $T$ is
$ T=(n+1)s L_s+z L_z. $
The action of $E$ on the monomial $s^(d-j) z^j$ of $L$, from page 365, is
$ n/2 (d-j)(d-j-1)s^(d-j-1)z^(j+1) $
$ +n/2 j ((n+d)(n+1)+d-j-1) s^(d-j+1) z^(j-1). $
A zero prefactor means the term is omitted. For example, substitute $P=((n+1)s+z)/2$, $Q=((n+1)s-z)/2$ in the two rows on page 365 to obtain these expressions.

#band[There is one solution line. Put $L=sum_j c_j s^(d-j) z^j$ with $c_0=1$, all odd coefficients zero, and
$ c_(j+2)=-frac((d-j)(d-j-1)c_j,(j+2)((n+d)(n+1)+d-j-3)) $
for even $j<=d-2$.]
Indeed the first equation kills $c_1$ and the others give precisely this recurrence. The last potential term vanishes by the factor $(d-j)(d-j-1)$. Thus $T(1,-1)=2^d d c_d$ is nonzero exactly in even degrees.

The homogeneous primitive in the converse on page 371 can be taken as $(N/n)L$, by Euler's identity. Consequently the following family, with a parameter for each even $d$ in the stated range, has exactly the same relative critical ideal as $F_1$,
$ F_1+sum_(2<=d<=m-2, d " even") b_d (g_d+t N_d L_d/n), quad N_d=n+d-1. $
Indeed each $C_d$ vanishes at the origin. By page 370 distinct parameters give inequivalent central curves. This realizes all $floor((m-2)/2)$ of the independent contact directions found by the test.

#pagebreak()
#tag[SEPARATED HEIGHTS   /   374]
= What the leading values miss
Set $t=w^(n-1)$, $x=w X$, $y=w Y$. For $a!=0$ the leading critical points of $F_a$ are the grid
$ n X^(n-1)=-1, quad 2n Y^(n-1)=-a. $
The leading derivative matrix is invertible at every grid point. Each therefore lifts analytically and the count on page 363 proves exhaustion. The critical heights have leading polynomial in order $n$ given by $(n-1)(X+a Y)/n$. Distinctness holds except at finitely many slopes, by comparing the two finite lists of differences after taking $(n-1)$st powers.

At $a=1$ all the sums $X+Y$ are nonzero and pairwise distinct. Equality of two different sums would put $2^(-1/(n-1))$ in the cyclotomic field of the $(n-1)$st roots of unity. Its inverse has degree $n-1$ by Eisenstein, whereas that field has degree strictly smaller. Nonvanishing follows already from the absolute values. There is one real grid point and its Hessian is positive definite on either real half-arc. The family on page 373 preserves the index by continuity of its invertible gradient matrix along the parameter segment.

== Exact order of first disagreement
Suppose two parameters first differ at degree $d$. On the very same labelled solutions the first difference, divided by that parameter difference, occurs in order $n+d-1$ with coefficient vector
$ X^n U+2Y^n V+N_d L_d/n=frac(n-1,n)L_d (X,Y). $
The grid equations and homogeneity give the equality. The vector is nonconstant since $d<n-1$ and grid interpolation is injective through that degree. Thus the order is exact also after centering. Even the height power orders on every subset have the same Smith lists throughout the family, by Vandermonde and the common order $n$ of every pairwise gap.

The full unmarked action distinguishes the general and exceptional directions, since the set of possible central contact classes is an invariant of that action. This proves the assertions of page 363. #h(1fr) □

#pagebreak()
#tag[THE FIRST EXAMPLE   /   375]
= A calculation with 49 sheets
Put $m=4$. Here $n=8$, $Z=x^4 y^4$ and the entire contact image has dimension one. The construction at slope one takes
$ L=(x+y)^2-(x-y)^2/89, quad U=L_x, quad V=L_y. $
Form $g_2$ on page 365 with $N=9$. Every member of
$ x^8+2y^8+Z(x+y)+t(x+y)+b(g_2+9t L/8) $
has the same critical ideal over the disk. The special Tjurina number is 43, and the Tjurina algebra distinguishes every two values of $b$. Over $t=w^7$ the leading heights have order eight. Their first difference on changing $b$ occurs in order nine. At slope two the degree-two determinant is nonzero, so page 372 applies.

== Repeating the checks
#table(columns: (12%, 18%, 18%, 26%, 26%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [$m$], [Milnor], [Tjurina], [Centered marks], [Contact image],
 [4], [49], [43], [5], [1],
 [5], [81], [69], [10], [2],
 [6], [121], [101], [17], [3],
 [7], [169], [139], [26], [4],
 [8], [225], [183], [37], [5])

The program #raw("check_plane.py") computes the last three columns by ordinary jet reduction. For the last column subtract the dimension of the intersection of the centered kernel with $h R$, using the differential restricted to that ideal. It also checks the homogeneous equations, the exact identities on the gradient line and the leading height calculation. The option #raw("--pencil 6") prints the slope determinants for $m=6$.

#band[*Statistical reading.* Locally in all the parameters at once, the uniform theorem on pages~173–180 of the companion realizes the family on page 373 by positive samples in one rational three-dimensional diagonal covariance model, up to the common positive scale, additive term and scale square. The residual plane contact distinction survives. The order and its matching of the critical points survive by the chain rule.]

#pagebreak()
#part[XXVII   /   A test on the unmarked order][PRINCIPAL IDEALS   /   376]
= Which contact classes does an action allow? <contact>
Work now over $CC$ in minimal state dimension, with contact equivalence of the centered central functions. Fix a generically simple complete intersection order $A$ on a disk as on page 292. Suppose it admits a potential. The data can be the full unmarked evaluation action on the split disk. Use that disk throughout, or keep the original order with descent. Let $R=A slash w A$ for parameter $w$.

Reduce the stationary order $P$ to $R$ and remove constants. Denote the resulting linear subspace by $V$. The admissible centered marks form a nonempty Zariski open subset $V^*$ of $V$. Indeed page 296 gives one polynomial on $P slash w P$ for generation. Expand it in the kernel coordinates of the linear projection to $V$. At least one coefficient must be nonzero for a mark to be admissible. The same description works for a special algebra alone, with $V=K$ the entire centered kernel and using page 352.

#band[*Contact criterion.* For $h in V^*$ record the principal ideal $h R$. It determines the central contact class. Only finitely many of these ideals can give the same class. In particular the unmarked input determines a unique contact class exactly when all the ideals agree.]

The criterion is over a fixed algebra with its own elements. Isomorphic quotients can occur at distinct ideals. The assertion of finiteness is needed to pass from ideal comparisons to actual recovery.

== From the order to potentials
When comparing to another realization, lift its order isomorphism in minimal coordinates as on page 372. Its centered height thus contributes to $V^*$. Conversely each member of $V^*$ is represented by a generating potential. Keeping its state derivatives as the equations gives the same order. The result is about central contact classes, with no assertion of contact equivalence of whole families.

In particular $V$ can differ greatly between orders with the same special algebra. We compute the difference for the plane problem on pages 380–385.

#pagebreak()
#tag[THE FINITENESS STEP   /   377]
= A contact orbit meets only finitely many ideals
The Tjurina algebra of a central potential with mark $h$ is $R slash (h)$. By the complex Mather–Yau theorem [10], equality of the principal ideals is sufficient, and isomorphism of the quotients is equivalent to contact equivalence.

Stratify $V^*$ by $p=dim h R$. On such a stratum the map
$ h mapsto h R in "Gr"(p,R) $
is algebraic, given by the image of the multiplication matrix. Fix a Tjurina algebra. Its isomorphism locus is constructible. Locally on an invertible minor write the quotient multiplication in a basis and project the polynomial equations for an invertible algebra map. We show that on every irreducible locally closed piece of this locus the ideal map is constant.

== The differential
At a smooth point lift varying marks locally to central functions $G$ with the same critical ideal $I$. Use the stationary classes of page 352, or the subspace of page 360 in the relative case. A linear section adjusted to pass through one generating lift gives such a choice nearby by openness. Polynomial representatives suffice.

The jets of the functions lie in a single orbit of the finite jet group of contact transformations. Use degree at least $2 mu$ for $mu=dim R$. The orbit is smooth and locally closed, and its tangent is the image of the infinitesimal action in characteristic zero. Thus for any tangent vector the derivative of $G$ lies in $(G)+I$ to the chosen precision. Indeed the infinitesimal operations are multiplication by a function and differentiation along a vector field vanishing at the origin. In $R$ this gives $dot(h) in h R$.

The differential of the ideal map sends $h r$ to $dot(h) r$ modulo $h R$, hence vanishes. This expression follows by varying the columns with $r$ fixed. A morphism on an irreducible complex variety with zero differential on a dense smooth open is constant, by separability. There are only finitely many pieces. Finally, if all contact classes agree, rank is constant and the image of the irreducible $V^*$ is finite, hence a point. #h(1fr) □

#pagebreak()
#tag[ONE COMPARISON AND A DETERMINANT   /   378]
= An intrinsic test for uniqueness
Fix any admissible $h$ and choose any lift $z in A$ of it. Define two full lattices
$ L_h=O dot 1+z A+w A, quad M_h=L_h+P. $
They do not depend on the lift. The first is the inverse image of $CC+h R$ and the second of $CC+h R+V$. Thus
#band[$ q(h)=dim "im"(V arrow.r R slash (h))=delta(L_h)-delta(M_h). $
The equality $q(h)=0$ can be tested by equality of the two full readings at any one positive scale and interior site, by Theorem C.]

If this test fails, contact uniqueness fails by page 376. Otherwise $V subset.eq h R$. For $h=0$ we are done. For nonzero $h$, project $P slash w P$ to $V$ as on page 376 and restrict the generation determinant to the inverse image of
$ V ∩ frak(m)_R h R, $
where $frak(m)_R$ is the maximal ideal. Uniqueness holds exactly when this restricted polynomial is identically zero. Indeed every other element of $V$ generates the same ideal as $h$ by Nakayama. An admissible mark on the indicated subspace gives a strictly smaller ideal and a larger Tjurina number.

== Counting finite possibilities
A recursive version uses only linear subspaces and polynomial tests. At a stage with admissible marks in a subspace $W$ starting at $V$, form the ideal $J=R W$. If $J$ is not principal, infinitely many contact classes occur. Indeed if only finitely many classes occurred, by page 377 finitely many principal ideals would cover a dense open of $W$ and one would contain $W$, forcing $J$ principal.

If $J$ is principal and nonzero, the open part outside $frak(m)_R J$ gives one class. Count it and continue on $W ∩ frak(m)_R J$, testing again for any admissible mark. If $J=0$ and a mark is admissible count just one. Each continuation strictly lowers the ideal dimension, so the counted classes have different Tjurina numbers. This is a finite decision procedure for uniqueness, finite ambiguity or infinitely many classes.

#pagebreak()
#tag[MEASURING MODULI   /   379]
= How many parameters can vary?
The answer can be expressed without selecting normal forms. For each dimension of principal ideal take the Grassmannian image on page 377. Consider the maximum of the dimensions of these constructible images. This counts continuous contact parameters in the following precise sense. Each ideal determines a class and the fibers of the identification of equal classes are finite. A smooth patch of the image therefore parametrizes classes up to finite identification. Conversely the image dimension bounds the dimension of any algebraic family in the given locus with finite identifications.

If $dim h R$ is constant on $V^*$, the number is
#band[$ max_(h in V^*) q(h). $]
Indeed the differential of the ideal map on the open set has kernel $V ∩ h R$ by page 377, using $r=1$ for the reverse implication. The generic rank equals the image dimension and is maximal. With different ideal dimensions one instead uses the tangent spaces to smooth rank strata.

For example at the special algebra of page 363 all marks with nonzero degree-one coefficient are admissible. In $B$ of page 364 the corresponding relation is $s$ plus higher terms, up to a scalar. Its quotient has length $m-1$ as on page 369. The image of $K$ consists of powers starting at degree two on the resulting truncated curve. All these powers occur, by the triangular list on page 369, so the dimension $m-3$ is exact for this whole special-algebra problem.

== The number of right parameters
Over the disk the analogous right-equivalence count in the central fiber is $dim V$, by page 360 and the complex marked criterion. It also has a lattice formula,
$ dim V=mu-1+delta(A)-delta(P+w A). $
These tests assume the constructed lattices are supplied. The full action recovers the underlying multiplication and the differential kernel used to build them. A fixed scalar table of the original action alone is a weaker observation.

#pagebreak()
#tag[THE FULL SPECIAL IMAGE   /   380]
= Two ranks along a gradient line
Return to $n=2m$ and $F_a$ on page 363. Write $A$ for the critical order on the splitting disk $t=w^(n-1)$, and $V_a$ for its space $V$ of centered special marks. We now count all the independent coefficients, including the ones lost on passage to contact equivalence.

#band[*Full rank theorem.* The following are the numbers of central parameters at a fixed unmarked order, with the meaning on page 379.
#table(columns: (34%, 28%, 38%), stroke: none, inset: 5pt,
 [Slope], [Right], [Contact],
 [General $a$], [$2m-4$], [$0$],
 [$a=1$], [$3m-7$], [$floor((m-2)/2)$])
In both rows every admissible mark gives the listed $q(h)$.]

The contact rank at $a=1$ needs only the low degrees already computed. In the rectangle $B$ a generating mark has the form
$ Z (lambda s+sum_(d=2)^(m-2) b_d T_d + "higher terms"), quad lambda!=0, $
where $T_d$ is from the one solution line on page 373. All those $T_d$ are even in $z=x-y$. To compute in the quotient by the mark, eliminate $s$ as a function of $z$ in the parentheses. This gives an even series beginning in degree at least two through degree $m-2$, by uniqueness in the implicit function theorem. The truncations on $x,y$ give $z^(m-1)=0$ since each has a nonzero linear coefficient after elimination. The image consists of even powers starting at two, and each is attained to leading order by the corresponding $T_d$. This proves the stated dimension, and page 379 applies since the ideal dimension is constant.

For general slope all low coefficients except the one of $s$ vanish by page 372, so the contact rank is zero. To compute the right column we need the higher terms as well.

#pagebreak()
#tag[BOUNDARY COEFFICIENTS   /   381]
= Continuing beyond the contact quotient
Use the notation of page 365 with degrees $d>=m-1$. For $d<=2m-4$ put
$ l=d-m+2, quad b=m-2, quad J_d={l,dots,b}. $
An empty range gives no indices. The monomials of $Z B$ at this degree have the form $Z x^i y^(d-i)$ with $i in J_d$. Use subscript $i$ for a coefficient of $x$-exponent $i$ in a form of fixed degree.

#band[For $a!=0$, the possible degree-$d$ parts of a mark in $V_a$, omitting the common factor $Z$, are precisely the multiples by $-1/(n(N+1))$ of the lists $(T_i)_(i in J_d)$ subject to
$ E_i=0, quad (d-i) U_(i-1)=a i V_i quad (i in J_d). $
The choices at different degrees are independent.]

To see the boundary issue, write any stationary representative, after removal of its constant, as a sum of terms
$ x^n U+2 y^n V+Z W, $
where $U,V$ have degree $d-1$ and $W$ has degree $d$. In the low degrees use page 366. For higher degrees the decomposition exists since any term of degree at least $n+m-1$ outside $(x^n,y^n)$ is divisible by $Z$. Keep $W$ only on exponents less than $m$ in each variable, assigning the others to the pure-power summands of the next degree.

After using $C_d$ from page 365, the remaining column to be represented in the critical ideal is
$ nabla (Z W)-C_d nabla (Z s). $
Its first component is divisible by $x^(m-1)y^m$, and its second by $x^m y^(m-1)$. Every nonstandard monomial of this column vanishes in $R$. Indeed it is divisible by $x^(n-1)y^(m-1)$ or its transpose. The first derivative substitution then forces the other variable up to exponent at least $n-1$, and the second brings back a multiple of the first monomial with a factor of order at least two. This is the argument on page 364 with one less power.

#pagebreak()
#tag[THE RECURSION   /   382]
= Why there are no hidden compatibility tests
At index $i$ the equations for $W_i$ concern the two derivatives of $Z x^i y^(d-i)$. Both are standard exactly for $i in J_d$. Then page 365 applies at this coefficient. The equations impose $E_i=0$ and the indicated value of the mark. With one standard derivative the corresponding coefficient of $W$ is fixed by that one equation. It does not affect the mark since its exponent in $W$ reaches $m-1$. With neither standard there is no condition. This analysis applies to the sum over all degrees because the remaining standard monomials are a basis.

The nonstandard remainder on page 381 is represented by a matrix times $nabla f$, of order at least $d$ with entries in
$ (x^(m-1), y^(m-1)). $
Indeed in reducing a monomial by one initial derivative, the quotient retains at least $m-1$ powers of the other variable. Subsequent substitutions retain this property, increasing the order at each step. Thus the expression exists in formal series.

== The curl
To make the matrix times $(1,a)^("T")$ a gradient, at degree $d-2$ in its curl the contribution from $C_d$ is
$ (1-1/n)((d-i)U_(i-1)-a i V_i) $
at $x^(i-1)y^(d-i-1)$ for $1<=i<=d-1$. Earlier remainders contribute only in $(x^(m-2),y^(m-2))$. This misses exactly the displayed interior positions. Necessity follows as on page 371, since changing the gradient matrix adds syzygies with entries of order at least $n-1$.

For sufficiency correct the known curl at every outside position. At $i<l$ use $U_(i-1)$, absent from every interior equation. At $i>b$ use $V_i$, also absent there. These choices do not interfere, and $a!=0$. For $d>2m-4$ all positions are free. Now choose $W$ and represent the remaining column as above, continuing recursively. This gives a formal matrix with exact curl zero and therefore a stationary lift linear in $t$. Formal marks suffice since completion of the disk is flat and commutes with the finite kernel on page 292. This proves page 381.

#pagebreak()
#tag[THE TWO FREE ENDS   /   383]
= Only two coefficients per higher degree
Let $k_d=abs(J_d)=2m-3-d$. The terms of $U,V$ entering the equations and the $T_i$ on page 381 are
$ V_(l-1), V_l,dots,V_b, quad U_(l-1),dots,U_b. $
Eliminate $U_(i-1)$ for $i in J_d$ by the curl equation. The equations $E_i=0$ then allow exactly two free values. Start with $V_(l-1),V_l$. In successive rows solve for $U_i$ using the nonzero coefficient $e_(d-1-i)$ of page 372. If $i<b$, the curl equation supplies $V_(i+1)$. For the last row $U_b$ itself is the endpoint.

When $k_d=1$, taking $U_(i-1)=V_i=0$ and $U_i=V_(i-1)=1$ gives nonzero $T_i$. For $k_d>=2$ we test when the two free values map injectively into the list of $T_i$.

== Vanishing of all interior coefficients
Put $r_i=a i/(d-i)$ and $c=(m+1)/(m(n+1))$. Setting both $E_i$ and $T_i$ zero gives
$ U_i=-c(n r_i+1)V_i, quad V_(i-1)=-c(r_i+n)V_i. $
Indeed in the coefficient formula of page 365 both $T_i$ and the corresponding coefficient of $theta T$ vanish. Solve the remaining two equations and substitute $U_(i-1)=r_i V_i$.

If one interior $V_i$ vanishes all entries vanish. This follows in both directions by the recurrence, using $r_j!=0$. A nonzero kernel thus requires, for every adjacent pair,
#band[$ r_(i+1)=c^2 (n r_i+1)(r_(i+1)+n). $]
After clearing denominators this is a quadratic in $a$ with nonzero constant term. Hence the map is injective for general $a$.

#pagebreak()
#tag[THE EXACT RANK   /   384]
= Counting the extra marks
At $a=1$ the left side of the boxed equality on page 383 is strictly larger. After multiplication of the difference by $m^2 (n+1)^2 (d-i)(d-i-1)$ the result is
$ d(4m^4+6m^3+4m^2-1-2d m(m+1)^2) $
$ +(4m^2+2m-1)i(d-1-i)>0. $
Indeed the expression in the first parentheses is at least $8m^3+20m^2+10m-1$ since $d<=2m-5$ when there are adjacent positions. Thus at both slopes in the theorem the higher part has dimension
$ sum_(d=m-1)^(2m-4) min(2,2m-3-d)=2m-5. $
The mark from $f$ adds one. At $a=1$ each degree from $2$ to $m-2$ adds one more by page 373 and injectivity on the mixed coefficients. For a general slope none does, by page 372. This proves the full rank theorem. #h(1fr) □

== A finite procedure at any nonzero slope
Take the rank of the map $T$ on the solution space at each degree. Up to $m-2$ use all rows of $E$ and of the curl. From $m-1$ use just the rows of page 381. This computes $dim V_a$ exactly. For contact dimensions, keep the low polynomials $T$ and eliminate $s$ as on page 380, allowing arbitrary coefficients on a basis of the low image. The quotient by a generating mark always has the same dimension, so page 379 gives the generic rank of the resulting list.

Only one high degree can have an exceptional drop. For three or more consecutive positions the necessary quadratics on page 383 for $i=l$ and $i=b-1$ have reversed coefficients, since the indices sum to $d-1$. Their leading and constant coefficients are unequal. A common root must thus be $1$ or $-1$. The strict inequality above excludes $1$. The quadratic of the cleared difference has negative leading and constant coefficients and is positive at one, so both roots are positive. This leaves $d=2m-5$ as the sole possible high exception.

#pagebreak()
#tag[THREE FULL READINGS   /   385]
= Measuring the ambiguity at a positive scale
For the family of page 363 the closed fiber rank is $mu=(n-1)^2$. In the splitting parameter $w$ the Smith orders of the full evaluation lattice are $i+j$ with $0<=i,j<=n-2$, independent of nonzero $a$. Indeed evaluate the monomial basis on page 364. The row of $x^i y^j$ has factor $w^(i+j)$, and the remaining rows reduce to the invertible grid matrix on page 374.

Thus $delta(A)=mu(n-2)$. Use the three suborders of pages 378–379. For general slope or slope one and any one admissible $h$, the number of right parameters and the number of contact parameters are respectively
#band[$ mu(n-1)-1-delta(P+w A), quad delta(L_h)-delta(M_h). $]
All the lattices are constructed from the order. Pick the mark by the determinant test on page 296. A supplied height vector is unnecessary. These are readings of additional actions and require the coefficients of the original order to construct them.

== The scale
Each of these orders lies between $w A$ and $A$. Thus all Smith orders in nonnegative $w$-units are at most $2n-3$. At an interior site $b$, take
$ s=b/(4 mu (2n-3)^2). $
Round $(mu-Z_s)/s$ to the nearest integer. The estimate on page 336 bounds the systematic error by $1/8$ and a measurement error at most $s/16$ is allowed. The three colengths also follow from ordinary determinants or Smith reduction without the placed functional.

For the 49-sheet case with $h=[f]$,
#table(columns: (22%, 26%, 26%, 26%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Slope], [$delta(P+w A)$], [$delta(L_h)$], [$delta(M_h)$],
 [1], [337], [336], [335],
 [2], [338], [336], [336])
The program #raw("check_plane.py") checks the formulas through $m=8$ at both slopes, including an independent upper bound on the possible marks by direct jet reduction with $t$ of weight $n-1$. Agreement with the constructive lower bound gives the exact ranks.

#pagebreak()
#part[XXVIII   /   Reciprocal directions and all stationary jets][RECIPROCAL DIRECTIONS   /   386]
= A full Smith list in every jet order <reciprocal>
Let $n=r+2>=4$. Take distinct nonzero real numbers $u_i$ satisfying $sum_i 1/u_i=0$, and set
$ H(X)=product_i (1-X/u_i), quad H_0=1, quad H_1=0. $
Subscripts on polynomials denote coefficients. Evaluate on the $n$ sheets
$ (x_i,y_i)=(t^2 u_i,t^r/u_i). $
Write $P_s$ for the order with all state derivatives of orders one through $s$ zero, as on page 293. In particular $P_0=A$ is the ordinary order.

#band[*Stationary interpolation theorem.* Suppose $n>=6$. The ordinary Smith list consists of $0,2,4,...,2r$ and one extra $r$. For $s>=1$ put
$ e_s=bold(1)_(((H^s)_(2s-1)=0)). $
The Smith list of $P_s$ consists of one zero and $2r s$ added to each member of the multiset
$ 4-2e_s, quad 6,8,...,2r, quad r, quad r+2. $
Sort after adjoining both extra entries. In particular $e_1=1$.]

The list is for the full order. Its truncations give all projected lists for general choices in the sense of page 396. The formula itself holds even for exceptional real configurations. Pages 392–394 treat the smaller ranks.

== Why a critical algebra occurs
Give $x,y,t$ weights $2,r,1$. Take $Q'(X)=(H(X)-1)/X^2$ and $Q(0)=0$. The weighted homogenization of
$ F(X,Y)=X Y^2-2Y+Q(X) $
has degree $2r+2$. Its critical points on the disk are precisely the displayed sheets. At $t=1$ use $X Y=1$ and then $H(X)=0$. At zero the critical algebra has equations $x y=y^2+H_n x^r=0$ and basis $1,x,...,x^r,y$. This is a finite flat complete intersection of rank $n$, by lifting the basis and using the distinct generic points. The central potential is of type $D_n$.

#pagebreak()
#tag[WEIGHTED INTERPOLATION   /   387]
= From functions to a sequence of spaces
At the fixed points $(u_i,1/u_i)$ let $W_s (d)$ be the space of value vectors of polynomials of weighted degree at most $d$ whose derivatives of orders one through $s$ vanish at every point. The weights are $2,r$.

#band[For any set $S$ of labels, the number of Smith exponents at most $d$ on the projection of $P_s$ to $S$ equals
$ dim "pr"_S W_s (d). $]

Indeed a power series in $x,y,t$ has pieces $t^d L_d (x/t^2,y/t^r)$ for arbitrary polynomials $L_d$ of weighted degree at most $d$. Differentiating a fixed number of times in each state variable lowers each exponent by the same weight. Vanishing on all the sheets therefore imposes the derivative conditions separately at each $d$. Any finite sequence of qualifying polynomials can be used. Computing the image modulo $t^(d+1)$ and taking first differences proves the assertion.

For $s=0$ the exponents of $X$ on restriction to $Y=1/X$ run consecutively from $-floor(d/r)$ to $floor(d/2)$. Consecutive Laurent powers have the usual Vandermonde ranks on any subset. This proves the ordinary formula in every rank, including truncation to subsets. In particular $delta(A)=n r$.

== The derivative conditions in two coordinates
Put $z=X Y-1$. On $X!=0$ substitute $Y=(1+z)/X$ to obtain a Laurent polynomial
$ sum_(j>=0) q_j (X) z^j. $
The coordinates $X,z$ are regular at every point in question. The complete conditions for membership in $W_s (d)$ on these coefficients are
$ H^s ∣ X q'_0, quad
 H^(s+1-j) ∣ q_j quad (1<=j<=s), $
with divisibility in the Laurent ring. The values are $q_0 (u_i)$. Among the solutions their common kernel consists of $q_0$ divisible by $H^(s+1)$, since vanishing of the value adds one order at each point. We must still decide which coefficients can be obtained with the given weight bound.

#pagebreak()
#tag[THE LAURENT COEFFICIENTS   /   388]
= Which coefficients are free?
Write $L=floor(d/r)$, $U=floor(d/2)$. We use $s>=1$ and $2r s<=d<=2r(s+1)$. For $0<=j<=s$ set
$ E_j=d-n j, quad U_j=floor(E_j/2), quad L_j=floor(E_j/r). $
Here $E_j>=0$. When choosing $q_j$ after the preceding coefficients, its exponents lie in $[-L,U_j]$. Those in $[-L_j,U_j]$ are free.

#band[For each fixed exponent $p$ of $X$, put $a=max(0,-p)$. The polynomial in $z$ at that exponent is $(1+z)^a$ times an arbitrary polynomial of degree at most
$ floor((d-2p)/n)-a. $]

In fact the monomials there are $X^(p+b)Y^b$ for $b>=a$ with $2p+n b<=d$. Their images give the consecutive powers of $1+z$. For every allowed $j$ in the displayed bound on the degree, the new coefficient at $z^j$ can be set freely. At larger $j$ it is forced by the earlier ones. For nonnegative $p$ beyond $U_j$ it vanishes. This proves the claim and gives an explicit rule for the forced coefficients. At a forced $j$, the coefficient of $z^j$ after dividing by $(1+z)^a$ must be zero. The equations are triangular with diagonal one, so the same calculation realizes every permissible initial segment by an actual polynomial.

If $E_j>=2r(s-j+1)$, $j>=1$, the free interval has at least $n(s-j+1)$ consecutive exponents. These span the quotient by $H^(s-j+1)$ since $H(0)=1$. We can then satisfy that divisibility condition with no obstruction.

== Integrating the derivative
If the allowed range for $q_0$ is $[-a,U]$ then
$ X q'_0=X^(-a) H^s V, quad
 deg V<=a+U-n s, quad (H^s V)_a=0. $
The coefficient condition removes the constant term of the derivative. Once imposed, the primitive has one free constant. Two consecutive coefficients of $H^s$ inside its degree range cannot both vanish. Otherwise a derivative has a multiple zero at zero. By Rolle's theorem each multiple zero of a derivative of a real-rooted polynomial is inherited from the polynomial, whereas $H(0)=1$.

#pagebreak()
#tag[THE FIRST POSSIBLE JUMP   /   389]
= The low weights
Assume $r>=4$. Write $d=2r s+h$, $0<=h<r$ and $b=floor(h/2)$. Here $L=2s$, $U=r s+b$. The whole range $[-L,U_1]$ has length less than $n s$. Thus $q_1$ divisible by $H^s$ must be zero. At $p=-2s$ the list on page 388 has only the power $(1+z)^(2s)$, so that coefficient of $q_0$ vanishes.

Now use $a=2s-1$ in the derivative formula. The degree of $V$ is at most $b-1$. For $h=0,1$ only constants occur, also accounting for all lower weights. For $h>=2$ a zero $q_1$ can be realized throughout the shortened range since $L_1>=2s-1$. When $h>=4$, all $j>=2$ are free enough to enforce the divisibilities, because
$ E_j-2r(s-j+1)=(j-2)r+h-2j>=0. $
The coefficient condition on $V$ then has rank one by page 388.

#band[For $h=2,3$ there is an extra dimension precisely when $(H^s)_(2s-1)=0$.]

Necessity follows because $V$ is constant. For sufficiency only $j=2$ can remain to check, and then only if $s>=2$. After $q_1=0$, the first two possible coefficients of $q_2$ are at $-a,1-a$. Both are forced. At either exponent $p$ the allowed polynomial is $(1+z)^(-p)$ times a linear polynomial, so the forced coefficient is
$ -binom(1-p,2) (q_0)_p. $
At $1-a$ this is zero since $1-a!=0$ and $H_1=0$. At $-a$ call the coefficient $C$. We may take $q_2=C X^(-a) H^(s-1)$, with precisely these first two coefficients. The upper exponent is $U_2$ and every other needed coefficient is free. All $j>=3$ satisfy the displayed inequality.

In this range evaluation on the directions is injective on the allowed $q_0$, since its exponent span is shorter than the degree of $H^(s+1)$.

#pagebreak()
#tag[THE LAST TWO RANGES   /   390]
= Completing the Smith list
For $r<=h<2r$ we have $L=2s+1$, $U=r s+b$ with $b=floor(h/2)$. All conditions from $q_2$ onward are solvable by page 389. First let $h=r$ or $r+1$. Then $U_1=r s-1$ and $L_1=2s-1$. Consequently $q_1$ has to be a scalar multiple of $X^(-L)H^s$.

The two forced coefficients at $-L,1-L$ are $L(q_0)_(-L)$ and $(L-1)(q_0)_(1-L)$. The second must vanish since $H_1=0$. Equivalently $V_1=0$ in the formula on page 388 with $a=L$. The first coefficient simply sets the scalar. We have $deg V<=b+1$. The condition $(H^s V)_L=0$ remains independent after $V_1=0$, since $V_2,V_3$ test consecutive coefficients, with $b>=2$.

For $r+2<=h<=2r$ even the first derivative condition in $z$ has enough free coefficients. At $h=2r$ the lower exponent changes again. The exponent span of $q_0$ reaches $n(s+1)$ for the first time, giving one dimension in the evaluation kernel. Thus $W_s$ is then the whole space.

#band[Combining all the ranges gives
$ dim W_s (2r s+h)=cases(
1 & quad 0<=h<=1,
1+e_s & quad 2<=h<=3,
b & quad 4<=h<r,
1+b & quad r<=h<=r+1,
2+b & quad r+2<=h<=2r.
) $]
The jumps give the list on page 386. In particular the last jump always occurs at $2r(s+1)$. Summing the exponents and using the plane formula on page 340 gives a cohomological interpretation of the exception.
$ delta(P_s)=2r s(n-1)+r(r+3)-2e_s, $
$ ℓ H^1 (C_s)=(2s-1)r+2e_s. $
All these conclusions use the initial real-root condition on $H$. The next page explains what the exceptional coefficient measures.

#pagebreak()
#tag[WHAT THE EXCEPTION MEASURES   /   391]
= A reflection test from stationary orders
Continue with $n>=6$. A coefficient condition in the coordinates of page 386 can be measured on the lattice itself. Choose one label $i$. Subtract that value from every other value in $P_s$ and delete label $i$. Denote the resulting lattice by $B_s$. Set
$ L_s=t^(-2r s-2) B_s. $
By page 390 this is integral. Its reduction has dimension $e_s$.

#band[At one prescribed positive scale and interior placement, measure the full evaluation action of $L_s+t O^(n-1)$. A strict increase over the known reading of $t O^(n-1)$ detects $e_s=1$, by Theorem C.]

This requires the indicated extra lattice. It also has a classical implementation by taking the rank modulo $t$. Knowing the full list of $P_s$ is sufficient as well.

== Detecting a symmetry
The directions are preserved by simultaneous negation of both coordinates exactly when $H$ is even. This is equivalent to
$ e_s=1 quad "for" quad 1<=s<=floor((n+1)/2). $
Indeed, if all lower odd coefficients of $H$ vanish, $(H^s)_(2s-1)=s H_(2s-1)$. Start with $H_1=0$ and proceed by induction. Conversely an even polynomial passes every test. For odd $n$ some test must fail.

One isolated jump need not indicate a symmetry. Take
$ H=1-5X^2+X^3/1000+4X^4+X^5/100-X^6/10000. $
It has six distinct real roots by Sturm's test. Here $(H^2)_3!=0$ while $(H^3)_5=0$. The third jet order sees the exceptional coefficient and the second does not.

For fixed $s>=2$ the exception is a proper condition. The polynomial $(H^s)_(2s-1)$ contains the term $s(s-1)H_2^(s-2)H_3$. The real polynomials in question contain open sets in the coefficient space with $H_0=1,H_1=0$, since simple real roots persist. Page 396 treats the simultaneous conditions and the ranks of projections.

#pagebreak()
#tag[FIVE DIRECTIONS   /   392]
= An additional condition in rank five
Let $n=5$, $r=3$, $s>=1$. Use the coordinates and polynomials of pages 386–388, and write $T=H^s$. Set
$ c_2=bold(1)_(s=1 " or " (H_3=T_(2s-1)=0)), quad
 c_3=2-"rank" mat(T_(2s+1),T_(2s-1);H_3,0). $

#band[The full list has a zero and the four entries obtained by adding $6s$ to
$ 2 quad (c_2 " times"), quad 3 quad (c_3-c_2 " times"), quad
 4 quad (2-c_3 " times"), quad 5,6. $]

Write $d=6s+h$. At $h=0,1$ only constants occur, by the same low exponent argument as on page 389. At $h=4$ the argument of page 390 at $r+1$ gives dimension three. At $h=5,6$ it gives dimensions four and five. We check the two weights between these ranges.

== The weight with $h=3$
Put $a=2s+1$. As on page 390,
$ X q'_0=X^(-a) T (V_0+V_2 X^2), quad q_1=a c X^(-a) T, $
where $c=(q_0)_(-a)$ and $V_0=-a c$. The first row of the matrix is the integration condition. For $s=1$ it already imposes the second row. For $s>=2$ only $q_2$ can give a further obstruction, by the inequality on page 389.

For this calculation use brackets $q[j]$ for the coefficient at $-a+j$. A possible $q_2$ must have the form $X^(-a) H^(s-1) R$ with $deg R<=2$. Its first four coefficients are forced by page 388. At these exponents the allowed polynomial in $z$ after removal of $(1+z)^(a-j)$ has degree at most one. Consequently for $M=a-j$ the forced coefficient is
$ q_2 [j]=M q_1 [j]-binom(M+1,2) q_0 [j]. $
We match the first three by choosing $R$. In particular $R_0=binom(a,2)c$, $R_1=0$. The fourth is tested on the next page.

#pagebreak()
#tag[FIVE DIRECTIONS   /   393]
= The last forced coefficients
For $h=3$, $s>=2$, the first two formulas on page 392 give
$ q_0 [3]=a s H_3 c/(a-3), quad q_1 [3]=a s H_3 c. $
At $j=3$ subtract the available coefficient $R_0 (s-1)H_3$ from the forced coefficient. The difference is $-a s H_3 c/2$. Its vanishing gives the second row of the matrix. The remaining coefficients are free, and evaluation of $q_0$ is injective in this weight range. Thus the dimension is $1+c_3$.

== The weight with $h=2$
Now take $a=2s-1$ and index the brackets from $-a$ again. As on page 389 we need
$ X q'_0=-a c X^(-a) T, quad q_1=0, quad c=(q_0)_(-a). $
A nonconstant solution requires $T_a=0$. For $s>=2$ we must use
$ q_2=B c X^(-a) H^(s-1), quad B=-binom(a+1,2). $
For $s=1,2$ this finishes the check. In the second case $T_a=2H_3$.

For $s>=3$ only $q_3$ remains to check, since $E_j>=6(s-j+1)$ for $j>=4$. It must have the form $X^(-a) H^(s-2) R$ with $deg R<=2$. Again its first four coefficients are forced. The allowed degree after removal of $(1+z)^(a-j)$ is at most two there. Since $q_1=0$, with $M=a-j$ the forced coefficient is
$ q_3 [j]=M q_2 [j]+binom(M+2,3) q_0 [j]. $
Match the first three coefficients. Then $R_0=C c$ where $C=-a(a+1)(a-1)/3$ and $R_1=0$. The fourth discrepancy divided formally by $c H_3$ is
$ (a-3)B(s-1)+binom(a-1,3) frac(a s,a-3)-C(s-2)
 =a s(s-1)/3. $
Thus a nonconstant solution needs exactly $T_a=H_3=0$. This gives the dimension $1+c_2$ and proves the rank-five list. #h(1fr) □

#pagebreak()
#tag[FOUR DIRECTIONS   /   394]
= When all higher orders coincide
Let $n=4$. For clarity first use the disk parameter $w=t^2$. All exponents on this page are in $w$ units. The four points $(u_i,1/u_i)$ are scaled by $w$. They are a parallelogram exactly when $H_3=0$. Indeed an even polynomial pairs them by negation. Conversely any parallelogram on this hyperbola has center zero. Substitution of its two independent half-diagonals into $X Y=1$ forces the polar form of each with the center to vanish.

#band[Outside the parallelogram case the first stationary order and every higher one are
$ P_1=O bold(1)+w^3 O h+w^4 O^4, quad
 P_s=O bold(1)+w^(2s+2) O^4 quad (s>=2), $
where $h$ lists the four values of $F$ on page 386.]

Write $A=F_X$, $B=F_Y$. The ideal of the points is $(A,B)$. For a stationary polynomial through order $s$, both derivatives belong to $(A,B)^s$ by comaximality at the four points. In degree at most $2s$ every element of that power is a homogeneous polynomial of degree $s$ in $A,B$. Indeed $1,X,Y,X^2$ are a free basis over $RR[A,B]$ compatible with degree. Reduce by $X Y$ and $Y^2+H_4 X^2$ at the top degree. The resulting spanning graded dimensions equal those of the polynomial ring by $(1+z)^2/(1-z^2)^2=1/(1-z)^2$.

In degree at most $2s+1$ write the two derivatives as $U(A,B),V(A,B)$. Equality of mixed derivatives gives $U_B=V_A=0$, $U_A=V_B$, since the three Hessian entries $2H_4 X+H_3,2Y,2X$ are independent over $RR[A,B]$. Only at $s=1$ can a nonzero multiple of the gradient remain. The upper bound of page 295 gives all values at $2s+2$ since the Hessian orders are both one. This proves the formulas. The passage between parameters is legitimate since the extension given by $w=t^2$ is flat and the jet condition is a kernel of maps on the finite Taylor image.

An affine change on the directions induces a linear change in the states and a translation by a multiple of $w$. Hence the formulas also apply after this change. In particular jets of order two and higher give the same labelled suborders for every nonparallelogram considered here.

For a parallelogram use an affine change on the directions and page 340 with $p=q=2$. The Smith list is $0,2s+1,2s+1,2s+2$. For the original parameter $t$ double each exponent in both cases.

#pagebreak()
#tag[RECOVERING THE POLE   /   395]
= How many labels locate the origin?
Assume $n>=5$. Given the integral evaluation action with labels, recover its order by Theorem A with labels retained. The coefficients at $t^2$ of rows vanishing to order two form the span of $bold(1)$ and $u=(u_i)$. Thus the positions are determined up to an affine change. At $t^r$, put $p=floor(r/2)$. The corresponding coefficient space is
$ "span"(bold(1),u,...,u^p,1/u). $

#band[The labelled order on all subsets through size $p+3$ recovers the $u_i$ up to simultaneous multiplication by one nonzero number. Size $p+2$ does not in general suffice.]

Indeed use all triples first to recover the affine chart. Fix two labels at zero and one. On each triple containing those labels the affine space of rows determines the third coordinate uniquely. In this chart let the recovered coordinates be $v_i$, with the missing pole at $c$. On any $p+3$ labels the layer at $r$ contains $1/(v-c)$. If $1/(v-b)$ is also there, clearing both denominators gives a polynomial of degree at most $p+2$ vanishing on the entire subset. It must vanish identically and the two poles coincide.

For sharpness, fix any distinct real $v_i$. In each successive gap there is one $c$ with $sum_i 1/(v_i-c)=0$, by strict increase and the endpoint limits. Each choice gives $u=v-c$ as on page 386. Below weight $r$ the coefficient spaces are ordinary polynomial evaluations, which ignore the translation. At weight $r$ every projection through size $p+2$ is already full. The projected orders agree since each weighted piece lifts independently as on page 387.

== Less information from a positive test
On three labels $i,j,k$ the row $t^2 (e_i+z e_j)$ belongs to the projected order for some $z>0$ exactly when $u_i,u_j$ are on the same side of $u_k$. The required number is $(u_j-u_k)/(u_i-u_k)$. Theorem C implements this test as on page 123. Thus the binary answers recover betweenness, hence the linear order up to reversal, without the magnitudes.

#pagebreak()
#tag[PROJECTED STATIONARY RANKS   /   396]
= When only the subset size matters
Keep the labels and $n$ fixed. Use coordinates $v_i=1/u_i$ on the hyperplane $sum v_i=0$, removing coincidences and zero coordinates. In each nonempty real open chart the following conclusion holds outside a countable union of proper algebraic subsets.

#band[For every $s>=0$ and every subset $S$, the projected Smith list of $P_s$ is the prefix of length $abs(S)$ of the generic full list. At the midpoint placement and a fixed positive scale with $q=exp(-2 "scale")$, its squared reading for $a=abs(S)>0$ is
$ a sum_(j=1)^a q^(alpha_j), $
where $alpha_j$ are the successive full exponents.]

*Proof.* For fixed $s,d$ project the space on page 387. Its rank is the rank of the matrix of all derivative rows together with the selected value rows, less the rank of the derivative rows. The entries are rational in the $v_i$. Each matrix has maximal rank on a nonempty Zariski open set. The hyperplane is irreducible and the set of positions is invariant under every permutation, so the generic projected dimension depends only on the subset size. A subspace of dimension $l$ has some independent projection to $l$ coordinates. Thus all projected dimensions are $min(l,a)$ simultaneously on the common open set. Apply page 387, take the countable intersection and use the symmetric formula on page 104. #h(1fr) □

In the generic full list on page 386 only $e_1$ is one. In rank five $c_2=c_3=1$ at $s=1$, and both vanish thereafter, by the coefficient test on page 391. In rank four use the first case on page 394. The conclusion about all subsets requires genericity even when the full list can be written down without it.

== Checks
The script #raw("foundation/check_reciprocal.py") verifies 70 full Smith lists by direct jet interpolation in $QQ[X] slash (H)$, including exceptional coefficients and the two smaller ranks. It checks 6037 maximal minors on rational examples with $4<=n<=10$, through jet order three. The proof for all orders uses the Laurent equations and density. In particular algebraic independence of $v_1,...,v_(n-1)$ over $QQ$ suffices, since the minors use only rational coefficients after substituting $v_n=-sum_(i<n) v_i$.

#pagebreak()
#part[XXIX   /   From a linear perturbation to a polar fiber][A CHANGE OF SCALE   /   397]
= Recovering the scaled order <radial>
The action has so far been observed on subsets, repeated on entire branches or enlarged by rows. We now study a different operation. Can we read the algebra obtained by rescaling a collision in the state variables, even if no state coordinates were supplied?

Let $A subset.eq O^E$ be a split order. Put $tau=t^s$ with $s>=1$ and suppose $A subset.eq O bold(1)+tau O^E$. This is exactly the requirement that every pair colength be at least $s$. Use
$ I=A ∩ tau O^E, quad B= A[I slash tau] subset.eq O^E. $
Here we adjoin all indicated fractions. This is the classical affine blowup algebra since $tau$ is a nonzero divisor, as in the #link("https://stacks.math.columbia.edu/tag/052Q")[Stacks Project, Definition 10.70.1]. For $s=1$ the center is the closed point.

#band[*Scaling rule.* The integral evaluation action determines $B$ up to the same permutation. If $A$ is generated by coordinate rows $x_j$, subtract any one sheet from each entire row. The new order is generated by the resulting rows divided by $tau$.]

Indeed call the translated coordinates $z_j$. Each belongs to $I$. A polynomial in them with values in $tau O^E$ has constant term divisible by $tau$, by evaluating at the translating label. After division all its terms belong to the algebra generated by the $z_j slash tau$. This proves both inclusions. For analytic coordinates one can work in the finite algebra, where monomials already span by reduction with the characteristic polynomials. Use page 98 for intrinsic recovery.

The construction commutes with labelled projection by the coordinate description. Two successive scalings add their exponents whenever both are defined. At the largest common pair order, the scaled algebra separates precisely those groups of sheets with different limiting positions. Indeed the residues of the new coordinates distinguish them.

The application below identifies the resulting algebra for a linear perturbation of a homogeneous potential. A finite symmetry then removes one state variable. The order on the original disk still records the cost of undoing the scaling.

#pagebreak()
#tag[THE POLAR MAP   /   398]
= One fewer variable
Let $C$ be a homogeneous polynomial of degree $d>=3$ in $k+1$ state variables, $k>=1$, over the real or complex numbers, with smooth complex projective hypersurface. Let $L$ be a nonzero linear form and set
$ F=L+C slash d, quad m=d-1. $
A critical point $v$ satisfies $D C(v)=-d L$. By the Euler identity its height is $m L(v) slash d$. Assume first that $C$ restricted to the linear hyperplane $L=0$ has no nonzero critical point. On the affine hyperplane $L=1$ put $g=C|_(L=1)$.

#band[*Polar comparison.* The critical algebra of $F$ is
$ A_F = A_g [lambda] slash (lambda^m+1 slash g), $
where $A_g$ is the critical algebra of $g$ and $g$ in that algebra is a unit. The projection to the smaller scheme is $v mapsto v slash L(v)$ and $lambda=L(v)$. The same formulas hold over an analytic disk with the hypotheses on the central forms.]

Indeed a critical point on $L=0$ would annihilate all derivatives of the restriction there, which is impossible. Write $v=lambda p$ in the chart $L(p)=1$. Then
$ F=lambda+lambda^d g(p) slash d. $
Its derivatives are equivalent to $1+lambda^m g=0$ and the derivatives of $g$. A zero critical value of $g$ would give a singular projective point of $C$. Thus $g$ is a unit. The coordinate change and the equations prove the statement also for nonreduced critical schemes. Over a disk the gradient algebras are finite free by reduction with their highest parts. Unit tests can be made on the central fiber.

== The converse
Start with any polynomial $g$ of degree $d$ in $k$ variables with smooth projective top and no zero critical value. Homogenize using one more variable $L$. The resulting $C$ is smooth in projective space by the same derivative tests in the two charts. An affine state change on $L=1$ extends uniquely to a linear change preserving $L$. Thus the two descriptions correspond also up to their respective changes of variables. All heights here are actual values, with their common additive normalization fixed.

#pagebreak()
#tag[THE CRITICAL MARK   /   399]
= Values and Hessians on the cover
In coordinates $L=x_0$, the scaled-to-affine substitution on page 398 has Jacobian determinant $lambda^k$. At a critical point the Hessian in the new coordinates is block diagonal, with blocks
$ -m slash lambda, quad lambda^d (nabla^2 g) slash d. $
Thus in the original coordinates
$ det(nabla^2 F)=-m d^(-k) lambda^(k(d-2)-1) det(nabla^2 g). $

#band[*A real cubic.* For $d=3$ an all-real fiber with no zero heights corresponds to an all-real fiber of $g$ with strictly negative heights. A point of value $b$ lifts to two points with
$ lambda=plus.minus 1 slash sqrt(-b), quad F=2lambda slash 3. $
If the smaller Morse index is $j$, the index at the positive height is $j+1$ and the index at the opposite height is $k-j$.]

Here all-real means that all the complex points are real, and the assertion about indices assumes simple points. The reverse implication on the hyperplane hypothesis is useful. A nonzero singular direction of the restriction to $L=0$ has derivative of $C$ a nonzero multiple of $L$. Over the complex numbers rescaling that direction produces a critical point of height zero.

== The action before the collision
Over a complex analytic disk the cover of page 398 splits as $m$ copies of the critical algebra on the hyperplane. Indeed on each local factor one can take an analytic $m$th root of the indicated unit, since the residue is nonzero. Over the real disk the same holds at $d=3$ if every center is real of negative height. The action tensor is then the direct sum of $m$ copies by page 97. For complete inverse images of label sets the scalar is multiplied by $m$ by the direct sum rule.

This comparison is directly computable with classical gradient algebras. It is useful precisely because it matches the mark and the integral action as well as the number of points. When the common scale of the points tends to zero the direct sum statement must be modified.

#pagebreak()
#tag[EVEN WHEN A HEIGHT IS ZERO   /   400]
= Keeping the projective directions
Allow $C,L$ to vary analytically with the hypotheses of page 398 on $C$ and with $L$ nonzero at the center. Drop the condition on the hyperplane $L=0$. The projective directions are the polar fiber over $[L]$ of the map $[v] mapsto [D C(v)]$. Its equations are the $k$ derivatives along a basis of $ker L$. The fiber is finite of length $m^k$. Indeed a positive-dimensional component would meet the zero locus of the remaining derivative, impossible by smoothness. The complete intersection length follows by Bézout.

Choose a linear coordinate $z$ nonzero on every central direction. On $z=1$ write $p=(1,p_1,dots,p_k)$. Let $B$ be the algebra of the polar fiber there. In this chart the top parts of the $k$ equations have no common projective zero. They give a basis of monomials modulo the equations of degrees at most $k(m-1)$ by regular sequence reduction.

#band[Writing $v=r p$, the critical algebra of $L+C slash d$ is
$ B[r] slash (r^m-u), quad u=-d slash D_b C(p), quad L(b)=1. $]

Indeed the remaining derivative on this chart is a unit. Choose $b$ over the disk. The directional equations give exactly the polar scheme after division by $r^m$, and the remaining equation gives the formula. The original affine hyperplane calculation is recovered by taking $z=L$ when allowed.

== Grouping the sheets
Use a splitting extension and assume simple generic critical points from now on. For the following statements assume the cover splits into $m$ copies over each local factor of $B$ and all the $m$th roots of unity are present. This holds over the complex disk, and in the all-real cubic case the unit is positive at every center. Each direction has one label for each root. We call these labels an orbit. For cubics the orbit is just an opposite pair.

The algebra $B$ consists exactly of the invariants under $r mapsto zeta r$. This gives a description by equality of sheet values on each orbit. The chosen hyperplane chart does not affect the invariant algebra. The next page compares its lattice to the observations on the unscaled family.

#pagebreak()
#tag[THE ORIGINAL ORDER   /   401]
= Restoring the common scale
Consider the analytic family
$ tau^m L(x)+C(x) slash d, quad tau=t^s, quad s>=1, $
with the conventions on page 400. Its critical positions are $x=tau v$, where $v$ is a critical point of $L+C slash d$, and its heights are multiplied by $tau^d$. For an orbit set $J$ write $B_J$ for the projected polar order and $V_h (J)$ for the evaluations there of polynomials in $p$ of degree at most $h$ over the disk. Denote by $A$ the order on the original critical positions and by $A[J]$ its projection to all labels above $J$.

#band[*Integral formula.* Inside the split scaled algebra one has
$ A[J]=limits(⊕)_(a=0)^(m-1) tau^a r^a W_a (J), $
$ W_a (J)=sum_(j>=0) tau^(m j) u^j V_(a+m j) (J). $
Stop each sum at the first $a+m j>=k(m-1)$.]

Indeed homogeneous functions of degree $h$ on the original positions give exactly $tau^h r^h V_h (J)$ since $p$ has a unit coordinate. Reduce powers by $r^m=u$. Once $V_h (J)=B_J$ every later term in that residue is already included. The sum is direct by the free basis of the cover on page 400. This basis is integral even in the normalization, by the unit Vandermonde determinant over each direction. Thus
$ delta(A[J])=m delta(B_J)+s abs(J) binom(m,2)+sum_a ℓ(B_J slash W_a (J)). $

== The full determinant
For all $m^(k+1)$ sheets the result simplifies to
$ delta(A)=m delta(B)+s m^(k+1)(k+1)(m-1) slash 2. $
Indeed a homogeneous monomial basis modulo the highest derivatives of $C$ is also a basis on the scaled critical scheme and on the original one by highest degree reduction. Passing to original positions multiplies a row of degree $h$ by $tau^h$. The average degree is $(k+1)(m-1)/2$ by symmetry of $(1+z+dots+z^(m-1))^(k+1)$.

#pagebreak()
#tag[THE TERNARY CUBIC   /   402]
= Four directions, eight sheets
Take $d=3$, $k=2$. The polar scheme is a complete intersection of two conics of length four. No subscheme of length three on the special fiber lies on a line, since both conics would then vanish identically on it. For any projection of length three the special fiber of the projected order is such a subscheme by surjectivity and flatness. Therefore $1,p_1,p_2$ are a basis there. They also generate every smaller projection. On all four labels they extend to a basis by one quadratic.

#band[*Scalar recovery of the polar order's colengths.* For $j=abs(J)$ positive,
$ delta(A[J])=2 delta(B_J)+s(3j-2+2 bold(1)_(j=4)). $
Thus colengths on complete opposite pairs recover all projected colengths of the polar order. The common $s$ is itself the colength within any pair.]

Indeed the even part in the notation of page 401 is $W_0=O bold(1)+tau^2 B_J$. The odd part after dividing off $tau r$ is $W_1=V_1 (J)+tau^2 B_J$. Their colengths in $B_J$ are $2s(j-1)$ and $2s bold(1)_(j=4)$. This proves the formula. Page 405 shows how to obtain the result with scalar readings only on unions of pairs and at one fixed scale.

== Integral recovery
The entire polar order is intrinsic to the unscaled action with its pairing. For general $d,k$ apply the blowup on page 397 and take orbit invariants. For the ternary cubic one can instead take the even rows of $A$, viewed on the four directions, intersect with $tau^2 O^4$ and divide by $tau^2$. This gives exactly $B$ by the even formula above.

At a nonzero central critical height on every orbit the affine gradient interpretation on page 398 applies. When some scaled height vanishes at zero, the projective formula continues to hold and the relative signs below can still be read on the original disk.

#pagebreak()
#tag[THE SIGNS OF A LINEAR RELATION   /   403]
= Two representatives and their common frame
Keep the ternary cubic hypotheses. Write its scaled critical positions in opposite pairs as $plus.minus v_i$ for $1<=i<=4$, with one representative chosen per direction. On the generic fiber any three directions are linearly independent by the conic argument of page 402. Let
$ sum_(i=1)^4 c_i v_i=0 $
be the unique relation up to scale. Every coefficient is nonzero.

#band[For any two representatives $i,j$, the sign of $c_i slash c_j$ on the real positive side can be read by one binary test on five *original* labels, given the projected colengths through size five. Arbitrary internal contact orders are allowed.]

First align the representatives. If several directions have the same limiting projective point, choose the same limiting lift in the scaled cover for all of them. This is determined up to reversing all the lifts in each such group. Two distinct orbits belong to the same group precisely if one of the two cross-pair contacts exceeds $s$. Exactly one choice then aligns them for a fixed first lift. This follows from the nonzero roots of $r^2=u$ in the limiting chart. Keep track of changes of sign to restore the original choices of the $c_i$.

== A determinant on four original labels
Let $k,l$ be the other two indices. Write $bar(k)$ for the opposite label and put $I=(k,bar(k),l)$. Compare $I i$ and $I j$. The determinants of the unit and the three original state rows have the same fixed factor up to sign,
$ 2 tau^3 det(v_k,v_l,v_i), quad 2 tau^3 det(v_k,v_l,v_j). $
All oriented representatives together form one section of the scaled split cover over the polar algebra. Indeed on each local factor a root of the unit is uniquely specified by its residue. Thus all scaled polynomial rows on these representatives belong to $B$.

On a triple of aligned representatives the three coordinates of $v$ form an integral basis of the projected order. They are $r$ times the affine basis on page 402, with $r$ a unit in that order. Hence the first displayed determinant has order $3s+delta(B_({k,l,i}))$, and similarly for the second.

#pagebreak()
#tag[AN EXCHANGE ON FIVE LABELS   /   404]
= The missing sign is measurable
Let $T={k,l}$ in the set of polar directions. On any subset containing the opposite pair at $k$, expand a determinant along the column at $bar(k)$. All other scaled entries are rows of the projected polar order. Before expansion remove the powers of $tau$ from the monomial rows. The five least possible row degrees are $0,1,1,1,2$.

#band[The colengths on $I i,I j$ attain the bounds of page 403 and
$ delta(A_I)>=2s+delta(B_T), quad
 delta(A_(I i j))>=5s+delta(B_(T i j)). $
Thus the conditional difference on the five labels is at least $s$ by supermodularity of the projected polar colengths.]

Expand a determinant of the first four rows on a variable last column following $I$ and divide by $t^(delta(A_I))$. Its cofactors are integral after this division and the row vanishes on $I$. It attains both coordinate minima on the remaining pair. The sign of the successful coefficient on page 244 is therefore the sign of
$ frac(det(v_k,v_l,v_j),det(v_k,v_l,v_i))=-c_i slash c_j $
after the indicated alignment. Undoing any sign changes proves page 403. #h(1fr) □

== A trace interpretation
The relation can also be read without choosing coordinates for the conics. In the scaled critical algebra take the inverse Hessian determinant vector. It is orthogonal to the original three linear rows in the sense that the weighted sums vanish. Indeed the highest degree of the homogeneous basis is three. The residue functional kills lower degrees by homogeneous reduction, or by dilating the whole configuration and applying integrality as on page 270. For the latter proof use a new independent parameter and work over the generic field.

The Hessian is negated at the opposite point and has odd size three. Thus the two contributions of a pair agree in each weighted sum and $c_i$ is proportional to the inverse Hessian determinant at $v_i$. The comparison above is a way to obtain this relative parity without a full conductor test. The odd real inverse in the statistics chapter uses it for all rates of collision.

#pagebreak()
#tag[PRICING THE ORBITS   /   405]
= Only complete pairs at one scale
Return to the unscaled ternary cubic. Give the opposite pairing and only the scalar on each union of pairs at one fixed midpoint discount $0<q<1$. In particular the single-pair squared reading $2(1+q^s)$ gives $s$ by transitivity. Use the notation of page 401.

#band[*Equivalence.* This table of fifteen readings and the data $s,(delta(B_J))_J$ determine each other. Thus the measurements on complete pairs give exactly the ordinary scalar table on the four projective directions together with the scale.]

On a set $J$ of directions take prices $y_i=q^(-w_i)$. Define
$ U_j=max_(S subset.eq J, abs(S)=j) q^(delta(B_S)) product_(i in S)y_i, quad U_0=1, quad V_j=U_j slash U_(j-1). $
For $B_J$ the discounted Smith sum is $sum_j V_j$ by page 105. At equal price on the two members of each pair pass by the invertible sum and difference operations to the even and odd parts on page 402. The unit factors in the odd part preserve all priced determinants.

For $b=abs(J)>0$ the even part has sum
$ V_1+q^(2s) sum_(j=2)^b V_j $
since its colength on a nonempty subset of size $j$ increases by $2s(j-1)$. The odd part has sum
$ q^s sum_(j=1)^b V_j-(q^s-q^(3s)) bold(1)_(b=4) V_b $
by the corresponding increase $s j+2s bold(1)_(j=4)$.

By simultaneous negation of the state variables the priced objective is invariant under exchanging all the pairs' ends at once. The unique optimum therefore has equal prices within every pair. By page 127 twice the reading is the minimum of the two displayed sums together with the charge $sum_i 2 slash y_i$.

Induct on $b$. With proper subset colengths known only $V_b$ involves the missing value. Its coefficient is positive, and $V_b$ is a positive multiple of $q^(delta(B_J))$ at every trial. The minimum is strictly increasing in that power, by using the minimizer for the larger power in both objectives. This proves the inverse and the claim.

#pagebreak()
#tag[THE EXPONENTS IN THE SIGN TEST   /   406]
= Using the polar conductor
The five-label sign test on page 404 can be prepared from just the orbit data of page 405 when the alignment is known. In particular, its exponents have a direct description. Let $E$ denote the four directions and set
$ b_i=delta(B)-delta(B_(E without {i})). $

#band[In the test comparing $i,j$ use the row
$ t^(2s+b_i-1) e_i+z t^(2s+b_j-1) e_j. $
The sign of its successful coefficient is the one on page 404.]

Indeed both lower bounds on page 404 are equalities. The three-label assertion follows by taking two of the three linear coordinates which give a basis on the two chosen directions. They exist since all three generate and we can reduce modulo the parameter. For the five labels use the unit, the three linear coordinates and one homogeneous quadratic $Q$.

Add the column at $k$ to the opposite column in the scaled matrix and expand. Up to sign and a factor two this gives the determinant on the four aligned representatives of the rows
$ v_1^*,v_2^*,v_3^*, quad Q(v)-Q(v_k) bold(1), $
where $v_l^*$ denotes the row of the $l$th state coordinate. The three linear rows are independent on reduction in $B$ by page 402. As $Q$ varies, its values on the representatives span all of $B$, since they give $u$ times all degree-at-most-two evaluations in the affine chart of the polar fiber. Subtracting the $k$th value spans the kernel of that evaluation, of rank three. On reduction this kernel cannot equal the span of the three coordinate rows, since $v_k$ has a unit coordinate. Thus a quadratic completes the basis, giving the required equality after restoring the powers of $tau$.

The cost of deleting $i$ on the five-set is therefore $2s+b_i$ by page 403, proving the claim. If the only change needed for alignment is to reverse the order of $k,bar(k)$, the actual query and answer are unchanged. No decision about which end is first is needed in this case.

#pagebreak()
#part[XXX   /   The algebra of the inverse problem][FOUR GIVEN HEIGHTS   /   407]
= A finite fiber of marked actions <inverse-ring>
Start with the heights. Let $P(w)$ be a monic quartic. Seek plane cubics with squarefree binary top for which multiplication by the potential in the critical algebra has characteristic polynomial $P$. We include the constant term. The state variables may undergo an invertible affine change.

#band[*Inverse algebra theorem.* Over the complex numbers take a monic quadratic $Q=w^2+a w+b$. Require $Q^2-P$ to be the cube of a polynomial of degree at most one, allowing zero. The three minor equations on page 409 define a finite free algebra of rank nine over the coefficients of $P$. It is the affine quotient of the cubic inverse problem, including over repeated heights.]

For distinct heights the nine solutions are the flex tangents of a smooth plane cubic determined by $P$. They also distinguish the nine possible marked integral actions after a simultaneous collision. More generally take a complex analytic disk of heights tending to zero, pairwise distinct off the center. After a common ramification these same nine branches classify the marked actions of cubic families with homogeneous central term. Their own evaluation action has colength twice the order of the quartic discriminant.

== Where the count comes from
The Lyashko–Looijenga map for the simple singularity $D_4$ has degree 162. See #link("https://arxiv.org/pdf/1806.00996#page=38")[Hertling and Roucairol, Theorem 6.1] and their #link("https://arxiv.org/pdf/1806.00996#page=46")[Corollary 7.3] for the related count of nine Stokes matrices modulo signs. We give an explicit quotient by the eighteen symmetries of a fixed binary top and a direct proof of its degree. No choice of vanishing paths is required for the equations here.

The classical Hessian construction identifies the algebra. The integral action enters twice. It distinguishes realizations with the same critical heights, and it measures the collision among the realizations themselves. The real comparison with a prescribed ternary cubic starts on page~344 of the statistics chapter.

#pagebreak()
#tag[AFFINE RIGIDITY   /   408]
= An analytic change can be taken affine
Let two analytic families be polynomials of degree $d>=3$ in the states. Suppose that at the central parameter each is homogeneous with smooth projective zero set. If they are analytically right equivalent they are equivalent by a parameter-dependent affine change of states. Use the same additive parameter function on both comparisons.

#band[Consequently with simple generic critical points, the marked integral action with descent on page 282 distinguishes exactly the affine classes over the disk, with constants centered. If the absolute heights agree, the added function is zero by the trace.]

Absorb the given additive term first. The derivative of the state change identifies the two central forms. Apply it to make them the same $f$ and the derivative the identity. For both families replace $x$ by $s x$, parameters $t$ by $s^(d+1)t$, and divide the function by $s^d$. Divide the similarly substituted state change by $s$. Everything is analytic at $s=0$. The functions reduce to $f$ and the change to the identity there.

== Removing one order
Work formally. Suppose $P=R compose phi$ in the scaled variables with $phi=x+s^j V+O(s^(j+1))$, $j>=1$. The discrepancy at order $j$ is $V dot nabla f$ and has degree at most $d$ in $x$. Thus the terms in $V$ of degree at least two give a syzygy on the derivatives of $f$. These form a regular sequence, so write that part as $M nabla f$ with $M$ skew, allowing formal coefficients. The flow of $M nabla R$ for time $-s^j$ preserves $R$. Compose it on the left of $phi$ to cancel this part.

Absorb the remaining affine change at order $j$ into $R$ and continue. This gives a formal affine comparison. The derivative of the affine coefficient equations is injective at the identity, since the Koszul generators have degree $d-1$. Choose a square invertible subsystem. Its analytic solution equals the formal one by uniqueness and satisfies the remaining equations by convergence. Fixing any sufficiently small nonzero $s$ and undoing the scaling proves the claim. The proof works over both real and complex bases.

#pagebreak()
#tag[THREE MINORS   /   409]
= A free basis over the space of heights
Write $P=w^4+p_1 w^3+p_2 w^2+p_3 w+p_4$, $Q=w^2+a w+b$. Define $A,B,C,D$ by
$ Q^2-P=A w^3+3B w^2+3C w+D. $
Take the algebra $R$ over $K[p_1,dots,p_4]$ generated by $a,b$ with relations
$ A C=B^2, quad A D=B C, quad B D=C^2. $
Use characteristic zero. The relations define the affine cone of pure binary cubes, including the vertex. Indeed eliminating the $p_i$ leaves the independent variables $a,b$ and the ring generated by $l^3,l^2 m,l m^2,m^3$. The three relations reduce every product of $B,C$ to the span of $1,B,C$ over $K[A,D]$. Their images in the two variables $l,m$ prove independence.

#band[*Free basis of $R$.* Take the nine monomials
$ 1,a,a^2,a^3, quad b,a b,a^2 b, quad b^2,a b^2. $]

Give $p_i$ weight $i$, $a,b$ weights one and two. Then $A,B,C,D$ have weights one through four. At $P=w^4$ substitution in the minors gives the relations
$ a^4=8 a^2 b-4 b^2, quad a^3 b=7 a b^2, quad a^2 b^2=0, quad b^3=0. $
For the last two, the third minor gives $a^2 b^2=6 b^3$, while multiplying the first two displayed reductions by $b,a$ and comparing gives $a^2 b^2=4b^3$. These reductions give spanning, first on the zero fiber and then by induction on weight over the parameter ring.

Divide the Hilbert series of the total algebra by that of the parameter ring. Using the three-element basis of the cone above gives
$ frac((1+z^2+z^3)(1-z^3),1-z)=(1+z^2+z^3)(1+z+z^2). $
These are exactly the nine weights counted with multiplicity. The spanning map from the free module is therefore an isomorphism. This argument gives the scheme structure even when the whole fiber is supported at one point.

#pagebreak()
#tag[THE AFFINE QUOTIENT   /   410]
= Eliminating a binary cubic and its symmetries
Over the complex numbers normalize the squarefree top and translate away the two pure squares. This gives
$ g=(x^3+y^3) slash 3+u x y+v x+r y+k. $
The normalization is unique up to exchanging the states and multiplying each by a cube root of unity. Indeed the top has three projective roots, so its linear stabilizer has at most eighteen elements, all displayed. No translation remains.

Set $d=w-k$, $n=v r$, and define
$ Q=d^2+5u^3 d slash 6+u^2 n-u^6 slash 72+4(v^3+r^3) slash 9, $
$ S=24 u d+16n+u^4. $

#band[The characteristic polynomial of multiplication by $g$ in its critical algebra is
$ P=Q^2-S^3 slash 72^2. $
The coefficients of $P,Q$ generate the full invariant ring of the normalized family, with exactly the relations on page 409.]

For the determinant use the basis $1,x,y,x y$. Reduce by $x^2=-u y-v$, $y^2=-u x-r$. In this basis $3(g-k)=u x y+2 v x+2 r y$. Taking the determinant of $w-g$ gives the formula. These degree reductions hold even at a multiple critical point.

After the two cube-root actions the monomials $u^i v^j r^h$ require $j,h$ congruent to $-i$ modulo three. Taking the interchange invariants leaves $k$, $v^3+r^3$ and the four degree-three monomials in $u,n$. Indeed the symmetric product $v^3 r^3=n^3$ is already included. Equivalently use $u$ and $m=16n+u^4-24u k$ in place of $u,n$. The change is triangular and both new variables transform by the same character. Their four monomials are recovered from $Q^2-P$ by the formula for $S$. The coefficient $a$ of $Q$ recovers $k$ and then $b$ recovers $v^3+r^3$. This identifies the two polynomial variables and the cone on page 409. It proves the quotient assertion.

#pagebreak()
#tag[THE NINE CHOICES   /   411]
= Classifying marked actions over a disk
For $P$ with distinct roots all critical points on page 410 are simple, since a multiple point repeats a root. The differential of the ordered heights in the parameters $k,v,r,u$ is evaluation of $1,x,y,x y$. This is an isomorphism by the basis calculation. Passage to unordered heights also has invertible differential, by the ordinary Vandermonde determinant.

#band[There are nine reduced points of $R$ and exactly eighteen normalized polynomials above each. There are nine different marked actions on a common splitting disk for any arc of distinct generic heights tending to zero.]

Indeed the stabilizer of a normalized polynomial must fix every critical point since the heights are distinct. Any three of the points are affinely independent by the conic argument on page 402. Thus the stabilizer is trivial. A free orbit of a finite group has disjoint isomorphic neighborhoods in the analytic quotient. This proves reducedness and the count by page 409. The quotient is finite since each parameter satisfies the monic polynomial obtained from its orbit.

== Extension to the central parameter
Take analytic $P$ with $P_0=w^4$. After finite ramification all nine choices and all the lifts on page 410 are analytic by finiteness and convergent Puiseux expansion. Above the central point $a=b=0$, the only normalized parameters are zero by the invariant description. Every lift thus gives a cubic family with central homogeneous form. Conversely any such polynomial family can be normalized analytically. The three simple projective roots of its top vary analytically, as do the scalar normalization and the translation removing the squares.

Two lifts of the same branch agree by a *constant* symmetry on the disk. One of the eighteen choices works identically by analyticity. If the marked actions agree with the absolute heights, pages 282 and 408 force affine equivalence and hence equality of $Q$. This proves the assertion. We always use a common base splitting the critical sheets as well. Over the original base there may be descent conditions on the lifts.

Multiplication on the nine solutions now gives a second action of the form on page 97, associated with the inverse problem itself.

#pagebreak()
#tag[THE DISCRIMINANT OF THE INVERSE   /   412]
= Measuring all nine branches at once
Use the trace over the coefficient ring of the monic quartic. Write $e_i$ for the ordered basis on page 409 and $Delta(P)=product_(i<j)(h_i-h_j)^2$ with $h_i$ the four heights.

#band[*Trace determinant.*
$ det("Tr"_R (e_i e_j))=-2^4 3^21 Delta(P)^4. $
On a common splitting disk with distinct generic heights the inverse order $R$ has colength
$ delta(R)=2 nu(Delta(P))=4 sum_(i<j) nu(h_i-h_j). $]

By page 411 the determinant can vanish only on the discriminant of $P$. This hypersurface is irreducible, as the closure of the image of a quartic with one prescribed double root and two simple ones, all three varying. The discriminant cuts it out with multiplicity one. For instance a quadratic factor $w^2-t$ splitting at zero gives a simple discriminant zero when the two other roots are fixed and distinct away from zero. The matrix determinant is homogeneous of weight twice the sum of the basis weights, or 48. The discriminant has weight 12. This gives the exponent.

== Checking the constant
For $P=w^4-1$ the four reductions in the given basis are
$ a^4=8a^2 b-4b^2, quad a^3 b=7a b^2+9a, $
$ a^2 b^2=21 a^2-12 b, quad b^3=3a^2-3b. $
These follow from the minors as on page 409. Form the two multiplication matrices by reducing $a e_i,b e_i$ and substitute in the nine monomials. Taking the traces of their pairwise products gives determinant $-2^36 3^21$. Since $Delta=-256$ this is the stated constant.

Over a splitting disk the trace matrix is the evaluation matrix times its transpose. This proves the colength and hence gives the first variation on page 102 in its colength normalization. For example if the four heights are $t^s$ times constants with distinct residues, the nine Smith orders are exactly the nine weights times $s$, by scaling $a,b$ by $t^s,t^(2s)$ in the basis. The sum is $24s$.

#pagebreak()
#tag[THE FLEX TANGENTS   /   413]
= A plane curve constructed from the heights
For $P$ with distinct roots take the projective closure of the plane curve
$ z^2-2 w^2 z-p_1 w^3-p_2 w^2-p_3 w-p_4=0. $
Writing $y=z-w^2$ identifies its affine part with $y^2=P(w)$. The projective curve is a smooth cubic. Indeed the affine assertion follows from the distinct roots. At infinity the two points in coordinates $[w:z:t]$ are $U=[0:1:0]$ and $V=[1:-p_1 slash 2:0]$, simple by the $t$ and $z$ derivatives respectively.

#band[The quadratic $Q=w^2+a w+b$ in the inverse corresponds to the line
$ z+a w+b t=0. $
This gives exactly the nine flex tangents. In particular for four distinct real heights exactly three of the choices are real.]

The tangent at $U$ is the line at infinity, meeting the cubic with multiplicity two there and once at $V$. Thus no flex tangent passes through $U$. Every other line has the displayed form. Its intersection polynomial is the degree-three homogenization of $Q^2-P$. Hence it meets at a single triple point exactly under the minor equations. The pure constant case gives the flex at $V$ when it occurs. The identically zero polynomial is impossible here. This proves the assertion, including the tangent at infinity case. For the real count see also #link("https://content.ems.press/assets/public/full-texts/serials/lem/63/1/15340/online/10.4171-lem-63-1-2-2.pdf#page=34")[Bonifant and Milnor, Corollary 6.5].

A real choice with four distinct real heights does give a real affine cubic class. To see this, choose a complex representative on page 410 and take three critical points to $(0,0),(1,0),(0,1)$ in the prescribed order. Complex conjugation preserves the quotient point and fixes the labels. The normalized polynomial and its conjugate must coincide since an affine map fixing the three points is the identity. This also gives uniqueness over the reals. The central real form after collision will matter in the application.

#pagebreak()
#tag[HESSIAN COEFFICIENTS   /   414]
= A formula independent of the binary chart
Let $H(F)$ be the Hessian determinant of a ternary cubic $F$. Use the following normalization of its classical invariants $S,T$, of weights four and six. See #link("https://www.dpmms.cam.ac.uk/~taf1000/papers/g1hessians.pdf#page=4")[Fisher, The Hessian of a genus one curve] for the general covariant setting. Here the formulas can be checked directly.
$ H(F+q H(F))=H(F)+12 q S F $
$ +q^2 (48 T F-12 S H(F))+q^3 (48 S^2 F-16 T H(F)). $
The first two coefficients after the constant give $S,T$ uniquely when $F!=0$. Under an invertible substitution of determinant $d$ the invariants acquire factors $d^4,d^6$ by the chain rule.

#band[Homogenize $g-w$ with a third variable $Z$ to get $F_w$. Write $D_0$ for three times the ordinary discriminant of the top binary cubic of $g$. Then
$ Q(w)=T(F_w) slash (72 D_0), quad
 T(F_w)^2-S(F_w)^3=(72D_0)^2 P(w). $
Here $S(F_w)$ has degree at most one. At each critical point of height $h_i$ with binary Hessian determinant $J_i$,
$ S(F_(h_i))=J_i^2, quad T(F_(h_i))=-J_i^3. $]

On page 410 the binary top has $D_0=-1$. Direct differentiation gives exactly the displayed expansion with $S$ as on that page and $T=-72 Q$. For the last two identities at a critical point $(x,y)$ substitute
$ v=-x^2-u y, quad r=-y^2-u x, quad
 w-k=-2(x^3+y^3) slash 3-u x y. $
This gives $S=(4x y-u^2)^2$ and $T=-(4x y-u^2)^3$.

An affine change of the binary variables has the same determinant in homogeneous coordinates. The binary discriminant has weight six. This proves the formulas in any chart. The expansion itself extends to arbitrary nonzero cubics by density, using any nonzero coefficient of $F$ to recover the two invariants locally.

#pagebreak()
#tag[THE RELATION AT FOUR POINTS   /   415]
= Reading the flex from the original action
Take four distinct constant heights $h_i$ and a cubic realization $g$ with critical positions $p_i$. Form the collision with positions $t p_i$, using the polynomial $t^3 g(x slash t,y slash t)$ and heights $t^3 h_i$. Write $L$ for the resulting order. Its first rows modulo $t^2$ after removing constants give
$ ((L ∩ t O^4) slash t) mod t= "span"(bold(1),x(p),y(p)). $
Indeed every term of degree at least two vanishes at this precision. There is a unique relation $rho$ on these three rows, up to a common factor.

#band[*Equivalence for the collision.* With the distinct heights marked, the integral action is equivalent to the flex tangent. To obtain $Q$, interpolate the four values $rho_i^(-3)$ by a quadratic and make it monic. Conversely
$ rho_i prop W(h_i) slash Q(h_i), $
where $W$ is any nonzero constant multiple of the linear or constant polynomial whose cube is proportional to $Q^2-P$.]

For the proof, $rho_i$ is proportional to $1 slash J_i$. In the coordinates of page 410 the residue functional which extracts the coefficient of $x y$ kills all affine rows. Its values on the four idempotents are $1 slash J_i$. Explicitly at a point $(l,m)$ use the polynomial
$ ((x+l)(y+m)-u^2) slash (4l m-u^2). $
It evaluates to one there and zero at every other solution, by subtracting the two gradient equations and taking the determinant. Page 414 now proves both formulas. The quadratic has nonzero leading coefficient. All the denominators on the four labels are nonzero.

The relation determines the labelled affine configuration. There is no further integral datum in this collision, since affine changes of the original positions extend by multiplying their translation by $t$. In contrast every projected colength is independent of which flex we chose. The full basis has degrees $0,1,1,2$ and the affine rows span on any triple. Thus the scalar table forgets the entire nine-way choice.

#pagebreak()
#tag[REPEATED HEIGHTS   /   416]
= The local lengths on the discriminant
The flex description of page 413 used a smooth curve. The minor equations still give the full inverse scheme for arbitrary repetitions. The following list is over the complex numbers. Multiplicities in the first column concern the critical *values*. In particular two equal values need not come from a multiple critical point.

#table(columns:(25%,34%,41%),stroke:none,inset:4pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f2")},
 [Heights],[Local lengths],[Extra description],
 [$1+1+1+1$], [Nine ones], [All reduced],
 [$2+1+1$], [$3,3,1,1,1$], [Both triples curvilinear],
 [$2+2$], [$3,3,3$], [One triple has square-zero maximal ideal],
 [$3+1$], [$8,1$], [The length eight has embedding dimension two],
 [$4$], [$9$], [Page 409])

Translate a repeated height to zero, so $P=w^2 (w-r)(w-s)$. The variable change on $Q$ is an invertible affine one. Now
$ A=2a+r+s, quad 3B=a^2+2b-r s, quad 3C=2a b, quad D=b^2. $

#band[On $b!=0$ the equations reduce, as scheme equations, to
$ b=(a^2+3r s) slash 6, $
$ 2a^3+9(r+s)a^2+54 r s a+27(r+s)r s=0. $]

Indeed solve for $B=C^2 slash D$ and $A=C^3 slash D^2$. This gives the two equations by clearing units. The cubic discriminant is $-78732 r s(r-s)^4$. If $r s!=0$, a root with $a^2+3r s=0$ would also satisfy $a^3=0$ by the equation for $A$, impossible. Thus these give three simple points for distinct nonzero $r,s$, a triple at $a=-3r$ when $s=r!=0$, and one simple point when exactly one of $r,s$ vanishes.

It remains to describe the local algebras at $b=0$. Two different kinds of length-three collision will occur, with different consequences for the evaluation action.

#pagebreak()
#tag[THE SPECIAL LOCAL ALGEBRAS   /   417]
= Two ways a triple can occur
When $b=0$, the minor equations force $a^2=r s$. First suppose $r s!=0$. At either root for which $A!=0$ the variables $B,b$ are local parameters. One can solve the minors by
$ 2 a b slash 3=B^2 slash A, quad b^2=B^3 slash A^2. $
The first equation eliminates $b$ as $B^2$ times a unit. The second then gives $B^3=0$. This proves the curvilinear triple assertions, including the root $a=r$ when $s=r$.

If $A=0$ here then $r=s$ and $a=-r$. We have $Q^2=P$, the vertex of the cone on page 409. All three equations have zero differential, and the remaining length is three by the free basis and page 416. The local algebra therefore has a square-zero maximal ideal of dimension two.

For $r=0$ and $s!=0$ the only root at $b=0$ has $a=0$. The two equations above with $A$ a unit have no linear part. The local length is eight by subtraction. For $r=s=0$ the basis calculation on page 409 applies. This proves the table. #h(1fr) □

== Distinguishing the triples
Take a splitting disk approaching a quartic with two double roots. The inverse order is a product of three orders on triples by the distinct centers just computed. Their numbers of generators as algebras over the disk are one, one and two respectively. Indeed these numbers on the special fiber follow from the embedding dimensions. Lift generators and apply Nakayama to the finite module quotient by the subalgebra that they generate.

In particular a single coordinate cannot describe the entire integral inverse near this collision. The rank-nine action still distinguishes all three local factors including the one at the vertex. At the complete collision $P=w^4$ two algebra generators are again necessary. Two always suffice, namely $a,b$ themselves.

The file `check_inverse_algebra.py` verifies the universal identities and computes the trace and local lengths in examples of every row of the table.

#pagebreak()
#tag[FROM A QUARTIC TO CUBICS   /   418]
= Exact coordinates for the inverse
The routine `InverseAlgebra` in `inverse_algebra.py` takes a rational monic quartic. It uses multiplication by $a,b$ in the basis on page 409. Let $r$ be the rank of the trace pairing. This is the number of geometric points. Indeed the trace of multiplication in a local factor over the algebraic closure is its length times the residue, by the filtration by powers of the maximal ideal.

#band[Take the first integer $j>=0$ such that multiplication by $z=a+j b$ has characteristic polynomial with squarefree part of degree $r$. Then $j<=binom(r,2)$. The exponents in the characteristic polynomial give all local lengths.]

Each pair excludes at most one integer. In powers of $z$ through $r-1$ the trace pairing is now invertible by the Vandermonde determinant with the lengths as weights. Pair $a,b$ with these powers and solve. The results express both coordinates as rational polynomials in $z$ on the reduced support. The original two matrices retain the local algebras.

== Recovering the affine representative
For four ordered real heights use the simple critical points. Under the condition $Q(h_i)!=0$ for every $i$, every critical point is simple by page 414, even at repeated values. The formula for $rho$ on page 415 still applies. In fact the idempotent calculation only requires distinct positions. In the coordinates on page 281 the last position is $x=-rho_2 slash rho_4,y=-rho_3 slash rho_4$. The two pure coefficients are $6(h_1-h_2)$ and $6(h_1-h_3)$. Recover the mixed coefficient $c$ from the fourth value by division by $x y(x+y-1)!=0$.

Even on a real fiber the quotient need not in general specify a real representative. Here the relation constructs one directly from real data. The coefficient $c$ alone separates these normalized cubics since it fixes the polynomial. The routine `solve_real` rewrites the residue field in powers of $c$ and isolates the real roots. With ordered values the assignments at ties are immaterial to the affine class. See pages~341–343 of the statistics chapter for an example.

#pagebreak()
#part[XXXI   /   The inverse order for simple singularities][ALL SIMPLE TYPES   /   419]
= Two evaluation actions over the same heights <ade-fiber>
Let $f$ be a complex simple singularity $A_n,D_n$ or $E_n$, with $n>=2$ the Milnor number. Remove the nondegenerate quadratic summands and keep their rank. Prescribe $n$ analytic critical values $h_i$ tending to zero, distinct off the center. Work after a common splitting of the disk. The critical action has $n$ sheets. The polynomial of heights is
$ P(w)=product_i (w-h_i), quad Delta=product_(i<j)(h_i-h_j)^2. $

#band[*Inverse order theorem.* There is a finite free algebra over the coefficients of $P$ whose sheets classify the marked integral actions of analytic unfoldings with these heights. For its pullback $R$ to the disk the number of sheets is $N$ and $2 delta(R)=r nu(Delta)$. The values of $N,r$ are on page 424. At complete collision its special algebra is Gorenstein exactly for $A_2,A_3$.]

Write $L_j$ for the original critical order belonging to class $j$. At a height label $i$ let $c_i (L_j)$ be the cost of deleting $i$ in $L_j$. The coefficient $C$ below is the top degree of the central critical algebra in units of the degree of the function.

#band[*Conservation of deletion costs.* For every label separately,
$ frac(1,N) sum_(j=1)^N c_i (L_j)=frac(C,n-1) sum_(l!=i) nu(h_i-h_l). $
In particular the average of the $delta(L_j)$ is $C nu(Delta) slash (2(n-1))$. There is no assumption on the rates of separation.]

The proof starts from the classical Lyashko–Looijenga map and uses traces of multiplication in the reverse direction. Over the reals its quotient also counts the possible real actions when the central form is unknown. At suitable rational heights all separate stationary scalar readings agree across these real classes, even though the marked integral actions distinguish them. See pages 429–431 for the arithmetic assertion and pages 432–433 for the real count.

#pagebreak()
#tag[THE NORMALIZED PARAMETERS   /   420]
= Keeping the constant in the value map
Give $f$ weighted degree $D$. Write $m_i$ for the monomials indicated below and $w_i$ for their weights. Consider
$ F=f+sum_i s_i m_i, quad "weight"(s_i)=D-w_i. $
Every table of monomials includes one. An interval of powers includes its endpoints.
#table(columns:(12%,31%,18%,39%),stroke:none,inset:4pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f2")},
 [Type],[$f$],[Weights],[$m_i$],
 [$A_n$],[$x^(n+1) slash (n+1)$],[$1$],[$1,dots,x^(n-1)$],
 [$D_4$],[$(x^3+y^3) slash 3$],[$1,1$],[$1,x,y,x y$],
 [$D_n$],[$x y^2+x^(n-1) slash (n-1)$],[$2,n-2$],[$1,dots,x^(n-2),y$],
 [$E_6$],[$x^3 slash 3+y^4 slash 4$],[$4,3$],[$1,y,y^2,x,x y,x y^2$],
 [$E_7$],[$x^3 slash 3+x y^3$],[$3,2$],[$1,dots,y^4,x,x y$],
 [$E_8$],[$x^3 slash 3+y^5 slash 5$],[$5,3$],[$1,dots,y^3,x,dots,x y^3$])

The second $D$ row uses $n>=5$. In the last row the second list runs through $x y^j$ for $0<=j<=3$. The monomials form a basis of the gradient quotient by reduction with the central derivatives. For $E_7$ use $x^2=-y^3$, $x y^2=0$, $y^5=0$. The same bases work over the entire parameter space by highest weighted degree reduction. Independence follows by lifting the Koszul relations on the highest parts, as in the local calculation of page 268. In particular the map to $P$, the characteristic polynomial of multiplication by $F$, is polynomial. The coefficient of $w^(n-j)$ has weight $j D$.

#band[This is a miniversal family by page 285. All parameter weights are positive, and $C=max_i w_i slash D$ in the statement on page 419.]

The value map is finite with only the origin above $w^n$ by the classical simple singularity theorem cited on page 407. Alternatively in one state count zeros of $F$ at the roots of its derivative, and for $D_4$ use page 411. Direct zero-fiber proofs for the two remaining rows of types $D,E$ are on pages~194 and~221 of the statistics chapter. The grading then gives finiteness by reduction from the finite central quotient.

#pagebreak()
#tag[RIGIDITY ON THE SLICE   /   421]
= Which parameters define the same action?
The following groups $G$ act on the normalized polynomials by linear substitution. Each preserves $f$. List the multipliers on $x,y$ respectively and allow the stated permutation.

#table(columns:(20%,50%,30%),stroke:none,inset:4pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f2")},
 [Type],[Substitution],[Order],
 [$A_n$],[$zeta$],[$n+1$],
 [$D_4$],[Independent cube roots and interchange],[18],
 [$D_n$, $n>=5$],[$zeta^(-2),zeta$],[$2n-2$],
 [$E_6,E_7,E_8$],[$zeta^("wt"(x)),zeta^("wt"(y))$],[$D$])

Use a primitive root $zeta$ of the indicated order and all powers in cyclic rows. The group of the cubic in two variables was checked on page 410.

#band[Two normalized arcs define the same marked action exactly when their parameters agree up to a single element of $G$. At a polynomial with distinct critical values the group acts freely.]

To prove the first assertion use page 282 retaining the actual critical values. At the center a state change has no terms below the weights of its coordinates. For $D_n$, $n>=5$, the ordinary cubic forces diagonal linear part. A term in $y$ of lower weight would start with a pure power of $x$, giving too low a weight in $x y^2$. A power of equal weight is excluded by the cross term in the square. For $E$ the ordinary cubic forces the first linear coordinate to be a multiple of $x$ and $2 "wt"(y)>"wt"(x)$. Comparison in weight $D$ gives exactly the table in every case.

Remove this initial symmetry. Repeat page 408 scaling each state by its own weight, the disk parameter by $s^(D+1)$ and the function by $s^D$. The change is the identity modulo $s$. At each step the discrepancy is in the span of the basis monomials and also in the gradient ideal of $f$, so is zero. Lift the entire syzygy as there. This proves equality to every order. For freeness a stabilizer would fix every critical point, hence every state coordinate in the reduced critical algebra. These coordinates are independent basis entries. This proves the claim.

#pagebreak()
#tag[THE RESIDUAL CYCLIC GROUP   /   422]
= A polynomial ring before the last quotient
Take the parameter space of page 420 and first divide out the subgroup generated by elements fixing a hyperplane. The result is a polynomial space with coordinates $u_i$. Write $b_i$ for their weights and $a_i$ for the exponents of the residual action $u_i mapsto zeta^(a_i) u_i$, now of order $m$. The following rules specify $(m;(b_i,a_i)_i)$.

+ *Type $A_2$.* Cube the coefficient of $x$. The pairs are $(3,0),(6,0)$ and $m=1$.
+ *Type $A_3$.* Square the coefficient of $x$. The pairs are $(4,0),(6,1),(2,1)$ and $m=2$.
+ *Type $A_n$, $n>=4$.* Use $m=n+1$ and $(D-j,j)$ for $0<=j<=n-1$.
+ *Type $D_4$.* In the notation of page 410 use $k,u,v r,v^3+r^3$. The pairs are $(3,0),(1,1),(4,1),(6,0)$ and $m=3$.
+ *Type $D_n$, $n>=5$.* Square the coefficient of $y$. Take $m=n-1$, with $(D-2j,-j)$ for $0<=j<=n-2$, together with $(2n,1)$.
+ *Type $E$.* Use $m=D$ and $(D-w_i,w_i)$ for each monomial.

#band[In this polynomial space no nonidentity element fixes a hyperplane pointwise.]

Indeed in the original cyclic cases any such element has to act nontrivially on a single variable. Inspecting the multipliers gives just the powers removed above. For $D_4$ the three interchanges with multiplier product one generate the subgroup of order six. Invariants in $v,r$ under inverse multipliers and interchange are freely generated by $v r,v^3+r^3$. The remaining action is as listed.

For the displayed residual groups deleting any one exponent still leaves a set generating $ZZ slash m$. Equivalently no element moves only one coordinate. In types $A,D$ with consecutive indices this follows already from the two ends or the first three indices together with the extra character in type $D$. The shorter lists can be checked directly. We use this fact twice, for the trace and for the number of generators of its dual.

#pagebreak()
#tag[THE INVERSE AS A GRADED ALGEBRA   /   423]
= A finite free model in every simple type
Let $B$ be the polynomial ring of coefficients $p_1,dots,p_n$ of $P$ and $T=CC[u_1,dots,u_n]$ the polynomial ring on page 422. The inverse algebra is $R=T^(mu_m)$ over $B$. Use the same letter after specialization. Quotienting the finite value map gives a finite map, étale at distinct heights. Indeed as on page 411 the derivative of the ordered height map is evaluation of a basis, and the symmetry action is free there.

#band[The weights of a homogeneous free basis of $R$ over $B$ have generating polynomial
$ Phi(z)=frac(product_(j=1)^n (1-z^(j D)),m)
 sum_(l=0)^(m-1) product_(i=1)^n (1-zeta^(l a_i)z^(b_i))^(-1). $]

The coefficient functions $p_j$ are a homogeneous system of parameters in $T$ by finiteness. Hence they form a regular sequence in this polynomial ring. The quotient $T_0=T slash (p_1,dots,p_n)$ has graded character at each element of the cyclic group given by the corresponding summand times the numerator product. This follows by successively dividing out the homogeneous invariant nonzero divisors, starting with the monomial basis of $T$.

Lift a homogeneous eigenbasis of $T_0$ by homogeneous eigenvectors. Graded induction gives spanning over $B$ and the Hilbert series gives independence. Keeping the invariant vectors gives a basis of $R$. Averaging the character gives the formula.

== The action on the classes
For a prescribed height disk take all lifts to the original parameter space on page 420. They exist after a common power substitution since the map is finite and the generic values are distinct. Their coefficients tend to zero by the central fiber assertion. Two lifts of the same inverse branch differ by a single fixed symmetry, since there are finitely many choices. Conversely every marked action of the type in question comes from such a lift by versality. Page 421 now proves the classification on page 419. In this argument $P$ includes the free additive parameter at all times.

#pagebreak()
#tag[THE TRACE OF THE INVERSE   /   424]
= Rank and discriminant exponent
Set
$ L=sum_(j=1)^n j D - sum_(i=1)^n b_i. $
Each nonidentity summand in $Phi$ on page 423 vanishes to order at least two at one, by page 422. Evaluating the identity summand and taking one derivative therefore gives
$ N=Phi(1)=frac(n! D^n,m product_i b_i), quad 2 Phi'(1)=N L. $

#band[The determinant of the trace pairing of $R$ is a nonzero constant times $Delta^r$ where
$ r=frac(N L,D n(n-1)). $]

Indeed it is homogeneous of weight $2 Phi'(1)$ and nonzero off the irreducible discriminant. Compare weights as on page 412. This proof includes the case of constant determinant. Taking orders on the splitting disk proves the claimed formula for $delta(R)$.

#table(columns:(24%,24%,13%,39%),stroke:none,inset:4pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f2")},
 [Type],[$N$],[$L$],[$r$],
 [$A_2$],[1],[0],[0],
 [$A_3$],[4],[12],[2],
 [$A_n$, $n>=4$],[$(n+1)^(n-2)$], [#text(size:10pt)[see below]], [$(n+2)(n+1)^(n-3) slash 2$],
 [$D_4$],[9],[16],[4],
 [$D_n$, $n>=5$],[$(n-1)^(n-1)$], [#text(size:10pt)[see below]], [$(n-2)(n+1)(n-1)^(n-3) slash 2$],
 [$E_6$],[3456],[210],[2016],
 [$E_7$],[118098],[217],[67797],
 [$E_8$],[2531250],[476],[1434375])

For the two variable rows of the table $L=n(n-1)(n+2) slash 2$ and $n(n-2)(n+1)$ respectively. The large ranks are obtained without enumerating the classes.

== One common order
If all height differences have order $s D$, subtract one height and divide by $t^(s D)$ after splitting. At these new distinct residues the inverse algebra is étale. Restoring the scale multiplies the rows of a homogeneous basis by $t^(s j)$ in weight $j$, and the subtracted translation acts integrally in both directions by the constant parameter. Thus the complete Smith list has entry $s j$ repeated $[z^j]Phi$ times.

#pagebreak()
#tag[CONSERVATION AT EACH LABEL   /   425]
= Summing the costs of one missing sheet
Return to the original parameters on page 420, before any quotient. The degree of this normalized value map is $M=N abs(G)$. Pull it back along the map from $n$ labelled heights to the coefficients $p_j$. This gives a finite free algebra over $CC[h_1,dots,h_n]$ by the same regular sequence argument as on page 423.

On a normalized realization at distinct heights denote by $J_i$ the state Hessian determinant at the critical point of height $h_i$. It has weight $D C$, since the determinant of the matrix of second derivatives of a weighted homogeneous function has weight the top degree of its gradient algebra. This also follows by adding the weights in a determinant term and using page 420.

#band[The product of $J_i$ over all $M$ normalized realizations is a nonzero constant times
$ product_(l!=i) (h_i-h_l)^(M C slash (n-1)). $]

To prove this take the norm over the labelled height base. The function $J_i$ is regular wherever $h_i$ differs from all other heights, even when *other* heights repeat. In the gradient algebra the factor of height $h_i$ has rank one, cut out by the idempotent $product_(l!=i)(F-h_l) slash (h_i-h_l)$. On it $J_i$ is a unit since a point of length one is simple. At all other places $J_i$ is integral on the generic branches by the finite gradient algebra. Thus the norm is polynomial by normality, and its only possible factors are the displayed differences. Symmetry of the remaining labels gives one exponent. Comparison of weights yields the formula.

At each normalized realization $nu(J_i)$ is the cost of deleting label $i$ by page 114. All lifts of a quotient class have the same cost. Taking orders and dividing by $M$ proves the first conservation identity on page 419. The second follows from $2 delta(L_j)=sum_i c_i (L_j)$.

This equality is an average over the full complex inverse. It does not assume that the real solutions have the same contact pattern as the nonreal ones.

#pagebreak()
#tag[THE TRACE DUAL   /   426]
= Relating the two costs on a single branch
Use the diagram of polynomial maps on pages 420–423, with original parameters $s$, reduced variables $u$ and coefficients $p$ of the height polynomial. Put
$ H=det(partial u slash partial s), quad J=det(partial p slash partial u), quad
 chi=-sum_i a_i mod m. $
Write $T_chi$ for the span of monomials $u^v$ of character $sum_i a_i v_i equiv chi mod m$. These include the constant when $chi=0$. Let $u_j$ denote the whole tuple on a lift of class $j$, and $s_j$ a choice above it. Define
$ beta_j=min_(u^v in T_chi) nu(u_j^v). $

#band[*Single-branch formula.* The trace dual of the inverse algebra is $R^∨=J^(-1) T_chi$. For the cost $d_j$ of deleting class $j$ from the inverse order,
$ d_j=nu(J(u_j))-beta_j $
$ =delta(L_j)+sum_(a<b) nu(h_a-h_b)-nu(H(s_j))-beta_j. $]

Indeed the trace dual of $T$ over $B$ is generated by $1 slash J$ as a $T$-module by the complete intersection formula on pages 113–114 applied to the equations for $p$. The derivative determinant has character $chi$. On taking invariants one obtains the claimed dual. To see this directly, an invariant trace functional on $T$ is its restriction to $R$ composed with averaging. The two trace pairings on $R$ differ by the unit $m$. This argument and duality of finite free modules commute with passage to the disk.

The projected dual at label $j$ has least order $-d_j$, since the ideal of supported values there is $t^(d_j) O$. This proves the first equality. For the second take the determinant of the differential of the original value map. It factors as $H J$, and also as the evaluation determinant at the $n$ critical points times the Vandermonde of the heights, by differentiating the elementary symmetric functions. This proves the comparison.

#pagebreak()
#tag[THE SOCLE OF THE INVERSE   /   427]
= Counting generators of the dual
In the notation of page 426, keep exactly those monomials of character $chi$ which have no nonconstant invariant divisor. Write $cal(M)$ for this list. At character zero the list contains just one, the constant.

#band[*Socle formula.* At $P=w^n$ the socle dimension of $R$ is $abs(cal(M))$. It equals one for $A_2,A_3$ and is greater than one in every other simple type under consideration.]

Indeed the trace dual, viewed as the module dual over the height base, specializes to the linear dual of the special algebra. The number of generators of the latter module is the socle dimension by duality of finite vector spaces. The special algebra is local with only the origin in its support. The required quotient of the module on page 426 is therefore $T_chi slash (R_+ T_chi)$, where $R_+$ here denotes all positive-weight invariants before specialization. This quotient has precisely the displayed monomial basis since the cyclic action is diagonal.

When $chi!=0$ there must be at least two monomials on the list. For each coordinate the remaining characters generate the character group by page 422. They therefore give a monomial of character $chi$ avoiding that coordinate. Remove all possible invariant divisors. A unique monomial on the list would have to avoid every coordinate, which is impossible.

== The character check
The two small $A$ cases give zero. For $A_n$, $n>=4$, summing the exponents gives $chi=-n(n-1) slash 2$ modulo $n+1$. For $D_n$, $n>=5$, the answer is $(n-1)(n-2) slash 2-1$ modulo $n-1$. Neither vanishes in the indicated range. For $D_4,E_6,E_7,E_8$ respectively one obtains
$ chi=1,6,8,4 quad "modulo" quad 3,12,9,15. $

The list is finite. In any product of at least $m$ variables two partial sums of the characters, starting with zero, coincide. The intervening factors give a nonconstant invariant divisor. Thus one only needs ordinary degrees less than $m$.

#pagebreak()
#tag[THE REMAINDER AFTER CENTERING   /   428]
= A positive first variation after the half shift
Let $b_*$ be the least weight in $cal(M)$. Put $s=min_(i<j) nu(h_i-h_j) slash D$. On the action of the inverse order lower the column of class $j$ by $d_j slash 2$, using its own deletion cost as in the prescription of page 114. Denote the reading by $Y$.

#band[For all the disks on page 419,
$ -2 Y'_0=2 delta(R)-sum_j d_j=sum_j beta_j >=N s b_*. $
The lower bound is sharp, simultaneously on every class. In particular for every simple type of rank at least four this derivative distinguishes the inverse order from a complete intersection.]

Indeed in the free algebra $T$ over the height base, the Jacobian exponents sum to twice its colength by page 113. The sum is $m sum_j nu(J(u_j))$ on the splitting disk. The colength of $T$ is $m delta(R)$ by the same discriminant calculation as on page 424, using the identity summand alone. Thus page 426 gives the equality. The derivative is the sum of the shifted Smith orders with reversed sign as in page 102.

Translate the first height to zero. This only changes the constant parameter, which has character zero and is absent from $cal(M)$. After dividing all heights by $t^(s D)$, finiteness bounds the corresponding reduced variables. Thus on restoring the scale the coordinate of weight $b_i$ has order at least $s b_i$. This proves the inequality. For general constant distinct normalized heights every reduced variable on every lift is nonzero. The excluded images are proper by finiteness. Equality follows for these heights times $t^(s D)$.

== The least weight
For $A_n$, $n>=4$, it is $n+2$ for even $n$ and $(n+3) slash 2$ for odd $n$. Indeed weights are negatives of the characters modulo $n+1$, and weights two through $n$ are available. For $D_n$, $n>=5$, half the weight is the character modulo $n-1$. Thus $b_*=2(n-2)$ for even $n$ and $n-3$ for odd $n$. For $D_4,E_6,E_7,E_8$ the list is $1,6,1,11$ by the same calculation with page 422.

#pagebreak()
#tag[COMPARING THE CLASSES   /   429]
= Ordering the points gives one irreducible cover
The following argument applies before the quotient, in the parameters on page 420. Avoid the discriminant of the height polynomial. Ordering all the critical points gives a finite étale cover of this open parameter space. Each point supplies its own height label.

#band[The ordered cover is irreducible over the complex numbers. In particular, considered over the space of *ordered* heights, its degree is still the full degree $M$ of the normalized value map, with all the lifts in one conjugacy class over the generic field.]

For a proof take the incidence of one critical point. It is an affine space since the gradient equations solve for the linear parameters. The monodromy on the $n$ points is therefore transitive off the branch locus. At a general point of each branch component there is just one double point and all others are simple. Indeed the versal calculation on page 307 applies at the center by submersion from the larger family. Positive weighted dilations take every component into that neighborhood. Locally the ramification at the double point is simple by the same calculation.

A loop in the complement is a product of conjugates of small circles around general smooth points of these components. To see this fill it by a disk in the affine parameter space, perturbing the interior to avoid the exceptional sets of complex codimension at least two and meet the smooth divisors transversally. Cut out small disks at the intersections. The corresponding permutations are transpositions. A transitive group generated by transpositions is symmetric by connecting the edges they move.

Consequently the cover ordering the points is connected off the branch locus, hence irreducible by smoothness. Removing the additional equal-height locus preserves irreducibility. Over ordered distinct heights each normalized polynomial has just one compatible labelling, proving the degree assertion.

== A consequence for determinants
Every square minor formed with any specified subset of the monomial basis rows and the same number of labelled points is nonzero generically. Some column choice works by independence, and all choices are transported by permutation on the irreducible cover. This is simultaneous for the finite set of minors.

#pagebreak()
#tag[THE ARITHMETIC AMBIGUITY   /   430]
= A common table for every realization
Choose distinct real constants $H_i$ algebraically independent over a countable subfield $K$ of the reals. Use the heights $t^D H_i$. All realizations arise by weighting the normalized lifts for the constants, as on page 424. Each critical position acquires the factor $t^a$ in a state coordinate of weight $a$.

#band[On these heights every one of the $N$ marked actions has the same ordinary and separate stationary scalar tables. For the ordinary action, every projected Smith list is the corresponding prefix of the sorted $w_i$ of page 420. One can also append arbitrary common labelled rows over $K(H_1,dots,H_n)[[t]]$ in each stationary order, including the ordinary order.]

For the prefix formula use page 429. In the normalized basis the rows acquire exactly these weight factors. For the stronger assertion the lifts with ordered points are conjugate over $K(H_1,dots,H_n)$ by the same page. The cover is defined over the rationals and geometrically irreducible. The coordinates of the labelled points are rational in the normalized parameters and ordered heights, by the idempotents on page 425. A field identification of the lifts therefore takes the labelled positions to each other.

Extend this identification coefficient by coefficient in the parameter. The stationary spaces of any given order are obtained by adjoining derivatives through that order and taking a kernel as on page 278. All operations may be carried out over the respective coefficient fields. For instance polynomial rows suffice by reduction with monic relations on the finite thickening. The Smith lists are unchanged by extending scalars, also from real to complex coefficients. Thus every valuation of minors needed for the comparisons agrees, even after adjoining the indicated rows.

The assertion is simultaneous in the stationary order and the rows. It concerns separate observations preserving vanishing of the derivatives. Test coefficients defined by a real existence condition, such as the signs on page 244, are a different source of information. The inverse comparison on page 421 still gives $N$ distinct marked actions on the same disk.

#pagebreak()
#tag[RATIONAL HEIGHTS   /   431]
= No transcendental heights are necessary
Fix a number field $K$ in the reals. The conclusion of page 430 also holds for a dense set of rational tuples in every open region of distinct real heights, with rows now allowed over $K[[t]]$.

#band[One rational tuple suffices for all the classes, all the separate stationary orders and the entire specified field of extra rows.]

Use the finite cover of the ordered height space on page 429. Over $K(H_1,dots,H_n)$ its function field has degree $M$. Over $QQ(H_1,dots,H_n)$ the combined extension including $K$ thus has degree $M [K:QQ]$. Choose one primitive element for this last extension. After inverting a nonzero polynomial of the heights its power basis presents the cover with the constants of $K$ adjoined. Indeed both sets of generators express one another over the rational function field, and denominators can be cleared. Exclude also the images of the zero sets of the finitely many minors on page 429.

By Hilbert irreducibility specialize the heights to rationals so this polynomial remains irreducible of full degree. For the density statement take rational centers $b_i$ in the prescribed region and first make the invertible rational change $H_i=b_i+1 slash z_i$. Clear denominators and take a primitive polynomial over the integer polynomial ring. Almost all integer specializations in growing boxes preserve irreducibility, by the quantitative Hilbert theorem, for example #link("https://arxiv.org/pdf/1602.00314#page=2")[Castillo and Dietmann, Theorem 1 and its consequence]. The polynomial exclusions and any fixed bounds on one or more $abs(z_i)$ discard a set of density zero. Thus the chosen tuple can lie arbitrarily close to the specified centers.

The specialized field contains $K$ with the stipulated degree over it. All normalized lifts therefore remain conjugate over $K$. Apply the proof on page 430. In particular the assertion for infinitely many stationary orders uses just one irreducibility condition. It does not require avoiding infinitely many exceptional hypersurfaces.

This is an existence theorem for rational tuples. Page~341 of the statistics chapter and the following two pages give a small explicitly certified instance for the cubic example with opposite heights.

#pagebreak()
#tag[THE REAL TRACE   /   432]
= Counting the real answers without choosing a form
At distinct real heights the signature of the ordinary trace pairing on the real inverse algebra equals the number of its real points. We mean the signature as positive rank minus negative rank. A real factor contributes one, and a conjugate pair contributes zero.

#band[This signature counts the real marked actions with the given split quadratic ranks, the complex central type specified and the real residual form allowed to vary. The assertion holds on any disk of distinct real height germs after a common ramification, using one chosen side.]

Here is why descent gives precisely this count. Order the heights on the chosen side. A real quotient point has a normalized lift whose conjugate differs by a unique element of $G$, by freeness. Composing conjugation on the states with the corresponding linear symmetry gives an antilinear automorphism preserving the polynomial with conjugation of its values. Its square is a stabilizer, hence the identity. Choose a real basis in its fixed space in each weight. The resulting polynomial is real, as is each critical point since its height is distinct and real.

The same reasoning works on a split positive disk. The symmetry relating the conjugate arcs is constant by finiteness of the choices. The fixed basis can therefore be chosen once. Two real representatives of the same point are equivalent over the reals. Indeed normalize the central forms first, using real forms of the same slice. The unique element of $G$ between the normalized parameters intertwines the two conjugations by uniqueness. It gives a real change in the fixed bases.

For clarity, any real central germ of the complex type can be treated this way. After splitting off its nondegenerate part, transport conjugation by a complex equivalence to $f$. Its leading weighted part is a graded antilinear symmetry by the central calculation on page 421. The higher terms can be removed by averaging a coordinate chart with its conjugate, followed by the equivariant elimination on page 433. This avoids any presupposition that a real quotient point has a lift in one particular real normalization.

Finally the count is constant over ordered distinct real heights. The finite map there is a covering, and the chamber is convex. Along an analytic disk all branches are accounted for after splitting by page 423.

#pagebreak()
#tag[REAL FORMS OF THE SLICE   /   433]
= Making the descent explicit
Let $kappa$ denote the transported analytic involution at the center and $kappa_0$ its leading graded part. It is antilinear in the graded coordinates and preserves the central function up to conjugation. Use the holomorphic map
$ Psi=( "id"+kappa_0 kappa) slash 2. $
It satisfies $Psi kappa=kappa_0 Psi$ and has graded leading part the identity. Its ordinary linear part is triangular unipotent in increasing order of weights. After the change the function is real for $kappa_0$ and has weighted initial form $f$.

#band[All higher weighted terms can be removed over this real structure. The monomials on page 420 represent a stable space of parameters, so the same slice handles its real unfoldings.]

Indeed interpolate by $f+q R$ where $R$ has weights above $D$. Divide $R$ by the gradient of $f$ in each weight. There is no remainder at these weights by page 420. The coefficients have strictly higher weights than the corresponding states. Substituting the gradient of $f+q R$ raises the error weight and repeating gives formal divisibility with the same coefficient bounds. Analytic divisibility follows by faithful flatness of completion for the ideal generated by each partial times the monomial ideal of its allowed coefficients. This works near every fixed $q$ on the real unit interval. Average the vector field under $kappa_0$, and integrate over finitely many subintervals as on page 285. This proves the assertion at the center.

Conjugation in the normalized coordinates is ordinary conjugation composed with an element of $G$ by page 421. It preserves the span of the monomial basis. Choose a real basis there and apply page 285 over the reals to the deformed germ.

== The signature counts
In type $A_n$ the total is the Euler zigzag number on $n$ letters by the alternating inverse on page~247 of the statistics chapter. In odd rank the two signs each give half by reversal, and in even rank there is just one sign. At $D_4$ it is three. For $D_n$, $n>=5$, sum the counts over cuts on page~196 there. At $E_6,E_7,E_8$ the totals are $82,768,4056$ respectively by pages~219–222 there, including both real forms at $E_6$.

#pagebreak()
#tag[COMPUTATION WITH LARGE RANKS   /   434]
= Computing the Smith orders without listing the sheets
The dimensions on page 424 can be large even at low Milnor number. For example in type $E_8$ the normalized value map has degree 37968750. The quotient has rank 2531250. The following computations use just the weights and characters on page 422.

Start with a coefficient array indexed by weight and character modulo $m$, initially supported with value one at $(0,0)$. Include a variable of weight $b$ and character $a$ by replacing the current entry at $(j,l)$ by its sum with the entry at $(j-b,l-a)$, reading in increasing weight and using zero at negative weights. This multiplies the series by the geometric series in that variable. Multiply next by $1-z^(j D)$ for each $j=1,dots,n$ by subtraction in decreasing order. One can stop all operations after weight $L$. Indeed the complete intersection character on page 423 has top weight $L$ already before projection onto the invariants.

#band[The character-zero row gives the full polynomial $Phi$. With equal scaled depths its coefficients give the uncentered Smith multiplicities. The least nonzero position in character $chi$ gives $b_*$ on page 428.]

For the second statement, reducing by the positive invariant equations cannot remove the first occurrence of a character, since such a multiple would require it at a lower weight. The top weight in character zero is $L-b_*$ by the perfect product pairing in the complete intersection. The top character is $chi$ by the leading term of the character formula on page 423.

The file `simple_inverse.py` implements this rule and enumerates the minimal monomials of page 427 for small ranks. For $D_4,E_6,E_7,E_8$ the socle dimensions of the inverse at complete collision are respectively
$ 2, quad 8, quad 11, quad 57. $
Thus even in the cases admitting a short numerical description by rank and discriminant, the trace dual can require many generators.

For the real search among the exceptional answers the chambers and the integral conditions matter. Page~352 of the statistics chapter counts each individual sign test in that search on certified sets of heights.

#pagebreak()
#part[XXXII   /   Symmetric matrix inverses as evaluation rows][GENERATING THE ACTION   /   435]
= One source of rows for many finite algebras <resolvents>
Let $x=(x_1,dots,x_k)$ and take a symmetric linear pencil $L=sum_i x_i A_i$ of size $n$. Put
$ K(x)=(I+L)^(-1), quad K_alpha=[x^alpha]K(x). $
Consider the linear functions of a symmetric sample matrix $W$ given by the coefficients of $"Tr"(W K(x))$. On a lower set $Lambda$ of monomials these can be independently prescribed precisely when the $K_alpha$ indexed by $Lambda$ are independent. We include the constant coefficient $I$. Work over the reals and use rational pencils.

#band[*Generation theorem.* For all monomials through degree $d>=1$ the smallest possible size has order $d^(k slash 2)$ for fixed $k>=2$. It is exactly $d+1$ for $k=1,2$. For the hyperbolic cross
$ cal(H)_N={alpha: product_i (1+alpha_i)<=N} $
the smallest size has order $N$ for every fixed $k$, $N>=2$.]

Indeed the dimension of the symmetric matrices gives $binom(n+1,2)>=abs(Lambda)$. The powers in a single coordinate through degree $h$ require $n>=h+1$ by Cayley–Hamilton. Distinct diagonal entries suffice in one variable. Page 436 treats two variables. For higher dimensions pages 437–439 give explicit pencils. Page 440 also allows restriction to a fixed collection of diagonal variations on each small lower set.

== Connection to the integral action
On a local finite algebra of length at most $N$, after a suitable dilation of the generators the entries of this one inverse span the algebra. On a finite flat family they give generating rows for the action on page 97. Page 441 explains the passage to nonmonomial relations. In the statistics chapter we impose a further constraint. The same matrices must allow a positive definite sample producing specified logarithmic coefficients. Pages~358–361 show this with the same growth rates, and the exact plane size is preserved as well.

#pagebreak()
#tag[THE PLANE CRITERION   /   436]
= Full rank at exactly the dimension bound
For two real symmetric $n$ by $n$ matrices write $M=x A+y B$. Call a complex matrix cyclic if its minimal polynomial has degree $n$, equivalently if all its eigenspaces have dimension one. Suppose $n>=2$.

#band[*Criterion.* The coefficients of $(I+M)^(-1)$ through degree $n-1$ form a basis of all symmetric matrices if and only if $x A+y B$ is cyclic for every nonzero complex pair $(x,y)$.]

Multiplication by the determinant with constant term one is invertible on these jets. Equivalently, the entries on and above the diagonal of $"adj"(z I+M)$ form a basis of the ternary forms of degree $n-1$, by homogenization. If the corank reaches two at a projective point then all these forms vanish there, which excludes a basis.

Conversely let a symmetric $W$ annihilate every coefficient by trace. At any nonzero complex pair it annihilates $I,M,dots,M^(n-1)$. Therefore
$ W=U M-M U $
for a unique skew-symmetric $U$. Indeed this map on skew matrices is injective. Every matrix commuting with a cyclic matrix is a polynomial in it, by testing on a cyclic vector. All these polynomials are symmetric. The image of the commutator consists of symmetric matrices and is orthogonal to the $n$ independent powers by cyclicity of trace, so dimensions prove the assertion.

The entries of $U$ are regular in the punctured plane by solving on invertible minors. They are homogeneous of degree minus one, hence zero. Explicitly the restrictions at $(1,t)$ and $(t,1)$ are polynomials and the change of chart would require one to be $t^(-1)$ times the other at $1 slash t$. This proves the criterion. For existence take $A$ diagonal with distinct entries and $B$ tridiagonal with nonzero entries just above and below the diagonal. For $y!=0$ an eigenvector is determined by its first coordinate.

The adjugate criterion is also a consequence of the classical symmetric submaximal minor resolution of Józefiak, stated for instance by #link("https://arxiv.org/pdf/2211.07020#page=6")[Deng and Kretschmer, Theorem 8]. The commutator proof uses just two pencil variables.

#pagebreak()
#tag[PATHS IN A TREE   /   437]
= Encoding a product by an entry of the inverse
A word in $1,dots,k$ represents a monomial by multiplication of its letters. Use two rooted trees of words. The vertices are the desired words and all their prefixes. An edge carries the letter appended to its parent. Identify the two roots and mark the sides $+$ and $-$. Assume that each desired monomial can be written as the product of one word from each side. The empty word is permitted.

Give each vertex a block of $q=2^k$ coordinates with a distinguished first coordinate. For an edge of side $sigma$ and letter $i$ put a linear block $a_e B_(sigma,i) (x)$ from parent row to child column, and its transpose in the reverse position. Use any nonzero rational $a_e$. All other blocks vanish. We specify $B$ on page 438. It satisfies
$ B_(sigma,i)^("T") B_(sigma,i)=(sum_j x_j^2)I. $

#band[For each desired monomial of degree $h>=1$ take the entry between the two first coordinates of its word vertices. Its series starts in degree at least $h$. For each degree the first homogeneous terms of these entries are independent on the desired monomials of that degree.]

Indeed terms in $K$ are signed sums over walks. The distance between the vertices is $h$ and the shortest walk is unique. Its block is the product along the path with transposes for the reversed edges. Divide off $(-1)^h$ and all edge scalars. The block identities on page 438 prove the assertion. The chosen entries are distinct even up to symmetry since the endpoints recover the product. A diagonal entry gives the constant. Ordering by degree gives an invertible triangular array of square blocks. Thus the coefficient matrices are independent as claimed on page 435.

== A simultaneous simplification for fixed states
For each real $x!=0$ change orthonormal bases separately at the vertices starting at the root. Since every $B$ is $norm(x)$ times an orthogonal matrix, one can make every edge block $a_e norm(x) I$. Each new vertex has just one parent, so there is no compatibility condition. In particular the determinant and each diagonal block of the inverse reduce to scalar calculations on the tree. This will be used to obtain a positive sample.

#pagebreak()
#tag[EXPLICIT RATIONAL BLOCKS   /   438]
= A rank certificate modulo five
On the exterior algebra of a real space of dimension $k-1$, take the standard orthonormal monomial basis and write $e$ for its unit. Use $Gamma_1=I$ and, for $2<=j<=k$, exterior multiplication by the $(j-1)$st vector minus contraction by that vector as $Gamma_j$. These are signed permutation matrices. The latter matrices are skew-symmetric, square to $-I$ and anticommute in distinct indices by the exterior algebra relations. Hence
$ U=sum_j x_j Gamma_j, quad U^("T") U=norm(x)^2 I, quad e^("T") Gamma_i^("T") U e=x_i. $

Double this space. On the plane of the two copies of $e$ let $D_sigma$ be
$ mat(3,-4sigma;4sigma,3), quad sigma=plus.minus 1, $
and on its orthogonal complement use $5I$. The first copy of $e$ is the distinguished coordinate. Set
$ 25 B_(sigma,i)=D_sigma "diag"(Gamma_i^("T") U,Gamma_i^("T") U)D_sigma. $
Since $D_sigma^("T")D_sigma=25 I$ this has the required norm property after division by 25.

#band[Modulo five, $25 B_(sigma,i)$ reduces to $x_i P_sigma$ where $P_sigma$ is supported on the distinguished plane, is idempotent, and satisfies $P_+^("T")=P_-$ and $(P_-)_(11)=3$.]

Indeed the two by two block of $D_sigma$ has determinant zero and trace one in the residue field. Use the last identity of the first display on its two copies. In a path from the plus side to the minus side all factors after transposition have the same projector $P_-$. Thus after the scalar divisions of page 437 and multiplication by $25^h$, the first entry of the shortest walk reduces to three times exactly the desired monomial. The coefficient matrix at degree $h$ reduces to three times the identity. This proves the independence over the rationals.

No generic choices of the blocks or cancellation estimates for longer walks are needed. The proof applies to any pair of word trees, including ones enlarged by new branches while the indicated paths remain shortest.

#pagebreak()
#tag[COUNTING THE VERTICES   /   439]
= A degree bound and a product bound
For $k=2r$ take nondecreasing words on the first $r$ and the last $r$ letters separately, each of length at most $d$. All prefixes are included and each list has $binom(d+r,r)$ vertices. For $k=2r+1>=3$ use the same groups with the last letter reserved. Put $l=1+floor(sqrt(d))$ and split the exponent of that last letter as $a l+b$ with $0<=b<l$.

Start the first word with $a l$ copies of the reserved letter and the second with $b$. On the first side the initial chain uses at most $d+1$ vertices, with a tree of at most $binom(d+r,r)$ vertices attached at each multiple of $l$. On the second side at most $l$ such trees suffice. This gives $O_k (d^(k slash 2))$ vertices for all degree-$d$ jets.

#band[For the hyperbolic cross, split each exponent by taking its binary digits in even places on one side and odd places on the other. On each side write the letters in increasing order. Including all prefixes costs only $O_k (N)$ vertices.]

Indeed each of the two sets of allowable exponents $E$ contains $O(sqrt(X))$ elements up to $X>=1$, by counting the available digit positions. Thus $sum_(a in E) 1 slash (1+a)$ converges by dyadic grouping. A nonempty prefix ending in letter $i$ has completed exponents $a_1,dots,a_(i-1)$ in $E$. The number of possible positive lengths of its last run is at most $N slash product_(j<i) (1+a_j)$. Sum over the preceding letters using the convergent series and then over $i$. This proves page 435.

== Earlier determinantal constructions
#link("https://arxiv.org/pdf/1607.04873#page=12")[Boralevi, van Doornmalen, Draisma, Hochstenbach and Plestenjak, Theorem 1.3] obtain the degree growth rate for uniform determinantal representations. Their proof splits variables and also uses the even and odd digit sets, crediting the latter construction to Blokhuis. Here the coefficients are read from the inverse of a *fixed symmetric* pencil, and the product bound uses the prefix count above.

#pagebreak()
#tag[DIAGONAL VARIATIONS   /   440]
= One orthogonal basis for many measurements
Let $V$ be a real linear space of symmetric $m$ by $m$ matrices containing $I$, of dimension $r<=m$. For an orthonormal basis $v_i$ consider the diagonal differences
$ H mapsto v_i^("T") H v_i-v_m^("T")H v_m, quad i=1,dots,r-1. $

#band[For a general orthogonal basis these differences are independent on $V$ modulo $I$. A single rational orthogonal matrix works for any finite list of such spaces, with their respective dimensions.]

Subtract traces to obtain a space $T$ of traceless matrices of dimension $r-1$. We first show that all the diagonal entries in a suitable basis separate $T$. The zero space is immediate. Otherwise choose a unit vector $v$ on which evaluation is nonzero as a functional on $T$, and such that compression to $v^perp$ is injective on $T$.

To justify the second requirement, a nonzero traceless form vanishing on $v^perp$ must be a product of two perpendicular real linear forms. Indeed one factor is the linear equation of that hyperplane, and their inner product determines the trace. Thus such a form has rank two with simple nonzero eigenvalues of opposite signs. The possible unit vectors $v$ are the normalized sums and differences of the two unit eigenvectors, with both signs allowed. They vary smoothly in local eigenvector charts. On the unit sphere in $T$ these images have dimension at most $r-2<m-1$, hence exclude no open region of the state sphere. This proves the choice.

The kernel of evaluation at $v$ compresses injectively to a traceless space of dimension $r-2$ on $v^perp$. Complete the basis by induction. All differences relative to one fixed coordinate now separate $T$, since the trace is zero. Permuting the remaining coordinates makes the first $r-1$ independent.

Change one column sign if necessary to give determinant one. The rank condition is open dense by analyticity on the connected special orthogonal group, so finitely many such conditions hold together. Rational rotations are dense by the Cayley parametrization near the identity and products. This proves the assertion including rationality.

#pagebreak()
#tag[FROM COEFFICIENTS TO ROWS   /   441]
= Generating a local algebra by dilation
Let $A_0$ be a local real algebra of length at most $N$ with residue field $RR$ and chosen generators in its maximal ideal, denoted by $x_i$. Write the algebra as a quotient by $I$. Use a pencil of page 435 giving independence on the cross. Alternatively require only independence on each lower set of size at most $N$.

#band[After a suitable positive diagonal scaling of the state coordinates the entries of $K$ generate $A_0$ as a vector space. In a finite flat family with this special fiber the same entries on the lifted coordinates generate the evaluation rows over the base.]

Indeed all monomials of degree $N$ vanish in $A_0$. In this truncation choose positive integer weights $b_i$ distinguishing all monomials. Order the columns of $I$ by increasing weight. The leading monomials are closed under multiplication within the truncation. The nonpivots thus form a lower set $Lambda$ of size at most $N$, contained in the cross by counting divisors.

Replace $x_i$ in the relations by $epsilon^(b_i)x_i$. Divide each reduced row by the power of its pivot. The projection modulo these rows onto $Lambda$ extends analytically to $epsilon=0$, where it reads just the indicated coefficients. Thus for small positive $epsilon$ the entries of the inverse still span on the quotient by the scaled relations. Undoing the change uses the generators $epsilon^(-b_i)x_i$ in $A_0$. In the family the matrix remains invertible by reduction, and the claim follows by Nakayama.

== A restricted choice of rows
The same argument uses only the constant and the diagonal differences of page 440 if the coefficient matrices on each required lower set stay independent in a common principal block of size at least $N$. Apply that page simultaneously and use the first $N-1$ diagonal differences. The block of original vertices in the tree construction qualifies even after adjoining extra vertices as in page 438. It contains at least $N$ scalar coordinates by the path for a pure power of degree $N-1$.

By page 97 these row generators give the original integral action with possible redundant inputs. The scaling need only be chosen after the particular quotient is known. The pencil and displayed measurements can be fixed before that choice.

#pagebreak()
#part[XXXIII   /   Recovering more rows from fewer inputs][THE OPTIMAL DEGREE   /   442]
= How large a degree is necessary? <optimal-degree>
Let $A$ be a local algebra of length $n$ with residue field $K$ of characteristic zero. Fix $k>=1$ generators in its maximal ideal, allowing redundancy. Equivalently take a quotient of the power series ring in $k$ variables. We allow an invertible change of these local coordinates. For the new generators $a$ let $V_j (a)$ be the span of all monomials in them of ordinary total degree at most $j$, including one.

#band[*Sharp degree theorem.* Put
$ W_k (d)=#text[cardinality of ]{alpha in NN^k: alpha_1+2 sum_(i>1)alpha_i<=d}, $
$ D_k (N)=max{d: W_k (d)<=N}. $
Every algebra of length at most $N$ admits coordinates with $V_(D_k (N))=A$. No smaller uniform degree works. A general choice works for a fixed algebra.]

Only the jets of the coordinate change through degree $n-1$ matter, with its invertible derivative understood. The result applies over the reals with analytic changes. It controls the degrees in the *new* generators. The generators themselves may have high degrees in the initial ones.

In particular $W_1 (d)=d+1$, $W_2 (d)=floor((d+2)^2 slash 4)$ and for fixed $k$
$ W_k (d)=frac(d^k,2^(k-1) k!)+O_k ((1+d)^(k-1)). $
Count by the sum in the last $k-1$ coordinates, or compare the unit cubes with the simplex enlarged by a strip of bounded width. Thus a degree of order $N^(1 slash k)$ always suffices.

== The evaluation question
On a finite flat disk one may generate all integral evaluation rows by the same monomials on lifts, by Nakayama. A second question asks how many initial rows suffice if only *pairwise* products may be taken. Page 446 gives a sharp result for large length. The degree theorem will determine the growth in the statistical realization problem on page~368 of the companion.

#pagebreak()
#tag[DIFFERENTIATING A RELATION   /   443]
= Why a monomial of high degree needs company
Choose coordinates simultaneously maximizing $dim V_j$ for all $j$. These are open conditions given by minors in the coefficients of the coordinate change. There are only finitely many relevant degrees since the $n$th power of the maximal ideal is zero. The intersection is nonempty by irreducibility of the open set of invertible jets and infinitude of $K$. Write $D$ for the first degree giving the whole algebra.

Choose a degree-compatible monomial order with $X_1$ its smallest variable. Make a linear change so $a_1^D$ is independent of $V_(D-1)$ when $D>0$. This is possible by polarization since powers of linear forms span the homogeneous forms in characteristic zero. Linear changes preserve all the ranks. The standard monomials form a lower set $Lambda$ of size $n$, including $X_1^D$. Here take the *largest* monomial as leading term, so the standard monomials through each degree give a basis of that span.

#band[If a monomial is standard, replacing any two of its factors by any one variable gives another standard monomial. Repeated factors are allowed.]

For a proof let $P$ of degree $j$ be any polynomial relation at the chosen coordinates. Change $a_i$ to $a_i+t a_p a_q$, holding all other generators fixed. This comes from an invertible change of local coordinates near $t=0$. The rank through degree $j$ stays constant locally since it is maximal at zero. Thus $P$ extends to a family of relations of degree at most $j$. Indeed keep its coefficients on nonpivot columns fixed and solve on a maximal minor. The solution is rational in $t$, regular at zero.

Differentiation gives $a_p a_q partial_i P(a) in V_j$. If the leading monomial $M$ of $P$ contains $X_i$, the polynomial $X_p X_q partial_i P$ therefore gives, after subtracting a polynomial of degree at most $j$, a relation with leading monomial $X_p X_q M slash X_i$. The coefficient is nonzero and the term order is preserved on the terms differentiated. This proves the contrapositive of the displayed rule.

#pagebreak()
#tag[EQUALITY AND RANK PROFILES   /   444]
= The exact obstruction
From $X_1^D$ take divisors and replace disjoint pairs of factors by arbitrary other variables. This produces every monomial of weighted degree at most $D$ for weights $1,2,dots,2$. Hence $W_k (D)<=n$ and gives the upper bound on page 442.

Conversely take the quotient killing all monomials of weighted degree greater than $D$. Every local change with identity linear part preserves this ideal in both directions. Indeed all added terms have weight at least two. Any linear change preserves the span through each ordinary degree, so factoring an arbitrary change into these two operations leaves the dimensions unchanged. The power $X_1^D$ still requires degree $D$. This proves sharpness. One may enlarge the lower set by further powers of $X_1$ to reach any intermediate length. The enlarged algebra surjects onto the extremal one. #h(1fr) □

#band[*Rank profiles.* A sequence of maximal dimensions $dim V_j$ in $k$ generators occurs exactly when it counts, through each degree, the members of a finite nonempty lower set closed under replacing two letters by one as on page 443.]

Necessity is page 443. For sufficiency use the monomial quotient defined by the complement. Every replacement of one variable in a forbidden monomial by a product of two variables still gives a forbidden monomial. Repeating the operation permits every higher-degree replacement. Thus changes tangent to the identity again preserve the ideal, and the argument of the first paragraph gives the entire sequence.

This last invariance is the monomial case of the derivation criterion in #link("https://www.math.purdue.edu/~wlodarcz/singularities/Seattle.pdf#page=46")[Kollár, Resolution of Singularities, Proposition 82], with the square of the maximal ideal. Here the rank argument applies it to the leading ideal reached by maximizing the dimensions in *any* given algebra.

== The first failure of a dimension count
In two variables the standard list $1,x,y,x^2,x y,x^3$ has length six. It obeys the replacement rule. The six monomials of degree at most two therefore have rank only five in every invertible local chart, even though their number equals the length.

#pagebreak()
#tag[A FINITE COORDINATE ALGORITHM   /   445]
= Improving a given system of generators
The proof gives a deterministic procedure over a field with exact linear algebra. Start with any generators and compute all ranks and an ordered basis by reduction of their values in the algebra. The evaluation matrix has one column per monomial, visited in increasing term order. Stop after the first degree $D$ at which the rank is $n$.

If $D<=D_k (n)$ the requested bound already holds. Otherwise make $X_1^D$ standard as on page 443. One can try $X_1+sum_(i>1) b_i X_i$ with $b_i in {0,dots,D}$. A nonzero polynomial of degree at most $D$ cannot vanish on this grid, and the power test restricted to coefficient one on $X_1$ is nonzero by homogeneity. A linear change alters none of the ranks.

#band[There must be a standard monomial whose contraction of two letters to one is nonstandard. The coordinate change determined by this violation strictly improves at least one rank, without decreasing any other rank.]

Indeed otherwise the counting argument on page 444 contradicts the value of $D$. Take the relation for the nonstandard contraction, in degree $j$. Under the corresponding quadratic perturbation of page 443 the derivative of its evaluation is outside $V_j$. Its leading monomial is precisely the standard one of degree $j+1$, and the smaller terms cannot generate this monomial. Thus some augmented minor of order $dim V_j+1$ has nonzero first derivative, using the old basis columns and this relation as the last column.

For each old rank also retain a minor that is nonzero at zero. The product with the improved minor is a nonzero polynomial in the perturbation parameter. Each minor has at most $n$ columns of degrees at most $D$. Thus testing more than $(D+2)n D$ different integers suffices to find a simultaneous improvement.

The sum of ranks through degree $n-1$ increases strictly and is bounded by $n^2$. This proves termination. If one continues to a list closed under the replacement rule, that condition alone need not certify simultaneous rank maximality for the starting algebra. The algorithm only needs the bound on the first degree of spanning.

#pagebreak()
#tag[PRODUCTS OF ACTION MATRICES   /   446]
= A dimension bound attained by two factors
Return to the split integral action of page 97. Restrict its first input to a list of $q$ rows from the order $A$. Keep the resulting tensor, allowing invertible changes of bases on all three legs. We want the span of the pairwise products of the input functions, including their squares, to be the entire order. This is a specified recovery operation, with dimension lower bound $binom(q+1,2)>=n$ at rank $n$.

#band[*Two-factor theorem.* Suppose the special algebra over a field of characteristic zero is generated by $k$ elements. Write $q_0$ for the least integer with $binom(q_0+1,2)>=n$. If $q_0>=2^(k+2)-1$, a general list of exactly $q_0$ rows suffices. In every rank at most $min(n,max(q_0,2^(k+2)-1))$ suffice.]

In particular the dimension lower bound is attained eventually at any fixed number of generators. Generality is an open condition in the special algebra. Once the products span there, any lifts work by Nakayama. We give the algebraic proof next. The length threshold is sufficient and is not asserted to be necessary.

== Recovery when the diagonal basis is hidden
View the slices of the restricted tensor as maps between the input and output modules. Choose an invertible linear combination $B$ of the slices, meaning one with unit determinant. It exists since the rows do not all vanish at any one label on reduction. Avoid the finite set of corresponding hyperplanes over the infinite residue field. If the diagonal entries of the combination in the original basis are the values of $b$, then $b$ is a unit in $A$. Indeed the determinant of multiplication by $b$ is their product.

For each slice $C_i$ take $B^(-1) C_i$. Compute the module spanned by all products of two of these endomorphisms. In the diagonal basis it represents precisely $b^(-2) A=A$. Changing the input and output bases merely conjugates this result on the input module. Thus a basis of the recovered module restores the original action, and page 98 recovers the order. This procedure uses the integral maps themselves.

#pagebreak()
#tag[FUNCTIONALS OF SMALL RANK   /   447]
= Bounding the obstruction by its tangent space
In this proof $A$ denotes the special algebra of dimension $n$, after extension to an algebraic closure. For a nonzero functional $lambda$ put
$ B_lambda (x,y)=lambda(x y), quad r="rank" B_lambda, quad I=ker B_lambda. $
Then $I$ is an ideal of colength $r$. The matrix entries of the form are linear in $lambda$.

#band[The projective locus of functionals of rank $r$ has dimension at most
$ min(n,2^k r)-1. $]

Indeed at a point of rank $r$, the tangent space of the determinantal scheme of rank at most $r$ consists of variations $mu$ with $B_mu$ zero on $I times I$. To see the necessity, use a basis completing the kernel by a nondegenerate block. Differentiate each minor extending this block by one kernel row and column. The only contribution is that block determinant times the indicated entry. This gives the upper bound $dim(A slash I^2)$ on affine tangent dimension. Sufficiency for the determinantal equations follows by the same block calculation, though the bound only needs necessity.

Write $A$ as a quotient of a polynomial ring in $k$ variables. Lift $I$ to an ideal $J$ there. Its colength is $r$, and the quotient by $J^2$ surjects onto $A slash I^2$. The leading ideal of $J^2$ contains the square of the leading ideal of $J$. If $x^alpha$ survives the former, then $x^(floor(alpha slash 2))$ survives the leading ideal of $J$, taking floors coordinatewise. Indeed otherwise the square of the latter monomial divides $x^alpha$. This gives at most $2^k r$ survivors. Passing to projective dimension proves the assertion.

== Why a low-rank functional matters
A bad list $v_1,dots,v_q$ with products failing to span is totally isotropic for at least one $B_lambda$. At large $r$ the independent equations of isotropy suffice to exclude such lists generically. At small $r$ this need not hold just by counting the ambient functionals. The bound above pays for those exceptional ranks.

#pagebreak()
#tag[ISOTROPIC LISTS   /   448]
= Counting constraints on the rows
Fix one functional of rank $r$ on page 447. In the nondegenerate quotient let the $q$ vectors span a space of dimension $s<=min(q,floor(r slash 2))$. Isotropy has codimension
$ (r-s)(q-s)+s(s+1) slash 2 $
in the full space of lists, on this stratum. Indeed select $s$ independent columns, for which the $s(s+1) slash 2$ pairing equations have independent differentials by nondegeneracy. One can prescribe the pairings of each column variation against the chosen columns arbitrarily and then symmetrize. Each remaining vector must lie in their span. Lifting back through the radical is unrestricted.

#band[The codimension is at least $binom(q+1,2)$ if $r>=2q$, and at least $r(q+1) slash 4$ otherwise.]

The displayed quadratic decreases to the last allowed $s$, as is seen by taking consecutive differences. For $r>=2q$ substitute $q$. For $r=2s$ or $2s+1$ at the smaller bound the values are $s q-s(s-1) slash 2$ and $(s+1)(q-s slash 2)$ respectively. Both satisfy the stated estimate.

If $binom(q+1,2)>=n$ and $q+1>=2^(k+2)$, the codimension exceeds the dimension of the projective locus on page 447 in every rank. The union of bad lists is contained in a proper closed subset by the incidence dimension estimate. The failure of spanning itself is closed by minors, so a general list works over the original infinite field. A full basis always works if the bound exceeds $n$. This proves page 446. #h(1fr) □

== A limitation without a generator bound
For $A=K ⊕ M$ with $M^2=0$ and $dim M=n-1$, at least $n$ rows are needed. After dividing by a unit in their span, one may include one and take all other rows in $M$. Pairwise products give nothing beyond that span. Such a special fiber occurs for the split order $O bold(1)+t O^n$. Thus a bound just in terms of the dimension of the symmetric square could not hold for unrestricted embedding dimension.

#pagebreak()
#tag[FIXING THE POLYNOMIAL LIST   /   449]
= One list before the algebra is known
The list on page 446 could be chosen using a particular multiplication table. In fact after allowing local coordinate changes there is a simultaneous version. Use $k,N$ as on page 442 and a number of rows $q$ sufficient by page 446 at rank $N$.

#band[There are $q$ polynomials with rational coefficients of degree at most $D_k (N)$ such that in every local algebra of length at most $N$ as on page 442, some invertible local coordinate choice makes their pairwise products span the algebra.]

If $q=N$ and the actual rank is smaller, a full basis and extra rows work there. In every other case the same upper bound on the number of rows applies at the smaller rank. Choose the standard monomials in the chart on page 443. There are only finitely many possible lists $Lambda$. On each corresponding monomial quotient all the elements can be represented in degree at most $D_k (N)$. Thus the spanning condition on $q$ polynomials of that degree is open nonempty by page 446. Take rational coefficients in the intersection, using the monomial presentations over the rationals.

== Lifting a choice
Use a graded lexicographic order on page 443. In the truncation below degree $n$, choose positive integer weights realizing that order, with one common large part to enforce total degree. Replace each variable in the relations by $t^(-b_i) X_i$ for these weights $b_i$. Normalize every pivot by its highest weight. The nonleading tails approach zero, so the quotient projection onto the standard monomials extends to $t=0$ with the specified monomial quotient. Page 441 used the lowest weight. Here the pivots have highest weight.

The chosen products still span close to zero, or over an arbitrary field outside the finite set of zeros of a suitable nonzero minor in $t$. Pulling back at a nonzero such value gives the promised coordinates. The same list generates by products on a finite flat family by taking lifts as before.

The degree theorem and the two-factor theorem thus limit different resources. One bounds the maximal polynomial degree in a chosen system of local coordinates. The other bounds how many input functions are needed when the endomorphisms may be composed once.

#pagebreak()
#tag[THE PLANE PROFILE   /   450]
= The fewest available rows in every degree
Take $k=2$. For a fixed length $n$ we can minimize the optimized ranks of page 444 in *all* degrees simultaneously. Let $D=D_2 (n)$, $r=n-W_2 (D)$, $c=ceil((D+1) slash 2)$. Put, for $0<=j<=D$,
$ e_j=min(j+1,D+1-j)+bold(1)_(c<=j<c+r). $

#band[For every plane algebra of length $n$ and general coordinates,
$ dim V_h >=sum_(j=0)^(min(h,D)) e_j. $
One monomial algebra gives equality at every degree in every invertible local chart.]

Start with the monomials of weight at most $D$ for weights one and two. On the next weight add $r$ monomials in decreasing order of the second exponent. The added list stops before $X_1^(D+1)$. This lower set obeys the contraction rule since the only change preserving the weight replaces two copies of $X_1$ by $X_2$. Its counts are precisely $e_j$, proving attainability.

== An inequality between two levels
Let $h_j$ denote the exact degree counts in any nonempty list of page 444. If $h_j>0$ for $j>=2$, then
$ h_(j-1)>=min(j,h_j+1). $
Indeed identify monomials by the exponent of $X_2$ in the path of vertices $0,dots,j$. Removing one letter corresponds to taking all incident edges, viewed as vertices of the shorter path. A nonempty set of $s$ vertices meets at least $min(s,j)$ edges, by counting the complementary runs. Remove two letters in this way and add either letter. The last operation increases cardinality by at least one. This proves the inequality.

If $h_j<e_j$ at some degree, then $h_(j+l)<=max(0,h_j-l)$ for all $l>=0$ by the inequality. Yet $e_(j+l)>=e_j-l-1$ up to degree $D$. Thus no later count can exceed the displayed extremal count. All counts above $D$ vanish by page 442. Since the two totals are $n$, the original cumulative counts can never fall below the claimed bound.

#pagebreak()
#part[Guide   /   Theory and applications][TOPIC INDEX   /   451]
= Theory and evaluation <routes>
Follow the first column to the start of each section. The next index covers real critical points, singularities and inverse problems.

#set text(size:11.4pt)
#table(columns: (13%, 29%, 58%), stroke: none, inset: 4.12pt,
 fill: (x,y) => if calc.even(y) {rgb("#f1f5f6")},
 [#link(<axioms>)[2–5]], [Introduction], [Rules, theorem, relation to prior work and one example.],
 [#link(<three-sites>)[6–18]], [Three sites], [Uniqueness, tensor products and the weighted Hall test.],
 [#link(<one-factor>)[19–21]], [Factorization], [Base change, evaluation and operator scaling.],
 [#link(<line-theorem>)[22–30]], [Line theorem], [Cut spaces, optimality and the subspace inequality.],
 [#link(<line-det>)[31–40]], [Determinants], [Noncommutative rank and simultaneous contractions.],
 [#link(<line-support>)[41–45]], [Rigidity], [Entropy, the cut bound and the upper quantum functional.],
 [#link(<canonical>)[46–55]], [Canonical lattices], [Uniqueness, entropy derivatives and the cut equality test.],
 [#link(<ideal-theorem>)[56–59]], [Stable lattices], [Fractional ideals and action through several orders.],
 [#link(<order-distance>)[60–65]], [Metric projection], [Two limits and the distance to the stable locus.],
 [#link(<norm-criterion>)[66–71]], [Ideal norms], [Module comparison and strict loss under normalization.],
 [#link(<norm-rank>)[72–75]], [Partial normalization], [A sharp reversal in rank four and its exact crossing.],
 [#link(<raw-branch>)[76–80]], [Branch ideals], [Ordered prices, Hilbert recovery and exact optimization.],
 [#link(<polynomial-data>)[81–89]], [Polynomial data], [Uniform invariants, minor orders and an entropy dual.],
 [#link(<spectrum-cost>)[90–92]], [Convex functions], [An intrinsic boundary and specialization in families.],
 [#link(<pencil>)[93–96]], [Two by two], [A discriminant missed by all flattenings.],
 [#link(<action>)[97–104]], [Action and scalar], [Restriction, placement, inversion and ambiguity.],
 [#link(<scale>)[105–112]], [Scale variation], [Second variation and statistical examples.],
 [#link(<curves>)[113–121]], [Critical curves], [Hilbert functions and a real index bound.],
 [#link(<orientation>)[122–124]], [Real orientation], [Positive probes recover sign data at a sharp binary cost.],
 [#link(<branches>)[125–141]], [Whole branches], [Adaptive queries, tie resolution and precision.],
 [#link(<quotas>)[142–168]], [Counts and indices], [Optimal costs with optional or compulsory branches.],
 [#link(<block-test>)[169–185]], [Block observations], [Conditional flags, exact inverse and sharp separations.],
 [#link(<trace-degree>)[186–189]], [Trace degree], [Unit, trace, Hermite form and multiplication.],
 [#link(<pairs-test>)[190–196]], [One polynomial], [Pair orientations and a four-root obstruction.],
 [#link(<flag-tree>)[197–204]], [Hidden triples], [Orthogonal recovery of contacts and its first failure.],
 [#link(<coincidence>)[205–216]], [Coincidences], [Diagonal, common frame and a sharp arity gap.],
 [#link(<arity-gap>)[217–227]], [Number of copies], [Moment theorem and unbounded arity separation.],
 [#link(<local-linear>)[228–232]], [Linear combinations], [Distinct sheets, trace duality and a tied critical value.],
 [#link(<stable-refinement>)[233–237]], [Refinement], [Coarsest pricing partition and an anonymous simulation.])

#band[*Next.* #link(<further>)[Real questions and inverse problems, 452]. The companion *Critical points of linear covariance models* specializes the evaluation action to likelihoods.]

#pagebreak()
#tag[TOPIC INDEX   /   452]
= Real questions and inverse problems <further>
The real and singularity theoretic arguments below use selected parts of the evaluation theory. The marked and signed results specify the additional data they require.

#set text(size:11.4pt)
#table(columns: (13%, 29%, 58%), stroke: none, inset: 4.95pt,
 fill: (x,y) => if calc.even(y) {rgb("#f1f5f6")},
 [#link(<signed>)[238–252]], [Signed tropicalization], [Generators, sparse probes and duality on small projections.],
 [#link(<recognition>)[253–266]], [Gradient orders], [One stationary reading and the signed inverse problem.],
 [#link(<ordinary>)[267–281]], [The marked inverse], [Affine configurations, height precision and sharpness.],
 [#link(<families>)[282–286]], [Analytic equivalence], [A joint comparison with given critical values.],
 [#link(<metric>)[287–291]], [A distance on orders], [Submodularity and the first order of disagreement.],
 [#link(<stationary>)[292–295]], [Stationary heights], [The relative differential kernel, interpolation by jets and conductor exponents.],
 [#link(<inertia>)[296–305]], [Real Morse indices], [Generation of a gradient ideal, precision, minimal data and product orders.],
 [#link(<caustic>)[306–310]], [Caustic], [A bound for the multiplicity in a versal deformation and its equality case.],
 [#link(<maxwell>)[311–314]], [Maxwell and Stokes], [Heights on generic lines, pair readings and linear relations.],
 [#link(<polar>)[315–319]], [The polar curve], [A sharp Maxwell minimum and a contact estimate on every subset.],
 [#link(<pham>)[320–324]], [Pham singularities], [All four multiplicities from a product of roots of unity.],
 [#link(<four>)[325–331]], [The Milnor algebra], [Four full readings on a generic line from the abstract special algebra.],
 [#link(<newton>)[332–335]], [Newton diagrams], [Symbolic ranks and a closed homogeneous formula.],
 [#link(<sampling>)[336–338]], [Measurement], [A positive scale and smaller parameter spaces.],
 [#link(<jets>)[339–345]], [Higher jets], [Colength, discriminants and real contact bounds.],
 [#link(<socle>)[346–350]], [The height class], [A real modulus in two infinite plane series.],
 [#link(<realforms>)[351–361]], [Real right classes], [A sharp sign bound for the central germ.],
 [#link(<plane>)[362–375]], [Plane contact classes], [Recovery in general directions and an exceptional family.],
 [#link(<contact>)[376–385]], [Principal ideals], [Contact uniqueness and three full readings.],
 [#link(<reciprocal>)[386–396]], [Reciprocal directions], [All stationary orders of a weighted $D_n$ family.],
 [#link(<radial>)[397–406]], [Polar fibers], [Scaling, cyclic covers, orbit readings and signs.],
 [#link(<inverse-ring>)[407–418]], [The inverse algebra], [Rigidity, the nine flexes, multiplicities and the trace.],
 [#link(<ade-fiber>)[419–434]], [Simple types], [The inverse order, conductors, socles and real classes.],
 [#link(<resolvents>)[435–441]], [Resolvents], [Plane pencils, trees, compression and finite quotients.],
 [#link(<optimal-degree>)[442–450]], [Degree and products], [Optimal local coordinates and shorter first legs.])

#band[*Back to the theory.* #link(<routes>)[Line theorem, ideal geometry, evaluation and matrix comparisons]. For a short entry to the real applications see the reader’s guide.]
