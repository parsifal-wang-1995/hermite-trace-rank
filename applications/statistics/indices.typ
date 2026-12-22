#set document(title: "Critical points of linear covariance models")
#let ink = rgb("#162e43")
#let teal = rgb("#00665f")
#set page(paper: "a4", margin: (x: 22mm, top: 23mm, bottom: 22mm),
 header: [#text(font: "Libertinus Serif", size: 9pt, fill: teal)[FINITE FIBERS   /   ARITHMETIC TENSOR GEOMETRY #h(1fr) RESEARCH DRAFT]],
 footer: context [#line(length: 100%, stroke: 0.45pt + rgb("#c7d9d6"))
 #text(font: "Libertinus Serif", size: 9pt)[22 December 2026 #h(1fr) #link(<contents>)[Contents]    /    Evaluation and recovery   /   #counter(page).display()]])
#set text(font: "Libertinus Serif", size: 11.6pt, fill: ink)
#set par(leading: 0.64em, justify: true)
#show heading: set text(font: "Libertinus Serif", fill: teal)
#show heading.where(level: 1): set text(size: 21pt, fill: ink)
#show heading.where(level: 2): set text(size: 14pt)
#show link: set text(fill: teal)
#let band(body) = block(width: 100%, fill: rgb("#eaf5f2"), inset: 11pt, radius: 3pt, body)
#let tag(body) = text(font: "Libertinus Serif", size: 10pt, weight: "bold", fill: teal, body)
#tag[01   /   STATISTICAL APPLICATION]
= Critical points of linear covariance models <contents>
Suppose we can observe likelihood values at labelled solutions of the score equations, but the coordinates of the solutions are hidden. When the solutions meet, can we tell which are local minima? Can we recover the analytic family?

The input from *Arithmetic tensor geometry on a line* is the action of integral functions on the sheets. On a subset read the scalar of the restricted action, equivalently the colength of the projected order. In the numerical test keep the real coefficient that makes a specified two-entry row belong to this order. A positive answer alone gives less information.

#band[*A sharp cutoff.* Suppose all nearby critical points are real and simple on a chosen side. Give their labelled height germs and the ranks of the split quadratic part. For any central $A,D,E$ singularity of Milnor number at least two the scalar and numerical tests through four labels determine all Morse indices. Four also suffice for the analytic right class except at $E_8$, where five are necessary and sufficient. At $X_9$ four suffice for both. In three variables at $P_8$ the exact cutoff is five for each problem. The central moduli may be hidden.]

== Why these questions occur in statistics
In fixed dimension one rational covariance model realizes all these germs through Milnor number $M$, with one extra positive square. The optimal matrix size grows linearly in $M$ for diagonal models. With at least two shape variables it grows as $sqrt(M)$ for general symmetric matrices and positive definite samples.

#table(columns: (12%, 88%), stroke: none, inset: 3.7pt,
 fill: (x,y) => if calc.even(y) {rgb("#f1f5f6")},
 [#link(<readings>)[2]], [Compute a measurement and solve a symmetric variance example.],
 [#link(<realization>)[17]], [Build one covariance model before choosing the germ.],
 [#link(<optimal-growth>)[368]], [Find the optimal growth for a Milnor bound.],
 [#link(<cubic-model>)[323]], [Realize every real $P_8$ unfolding with eight variances.],
 [#link(<nine>)[96]], [Realize the plane family through length nine on nine variances.],
 [#link(<lower>)[173]], [Sample many monomial lists on a common set of nodes.],
 [#link(<ambiguity>)[47]], [See identical critical values with different indices.],
 [#link(<product>)[102]], [Understand why separate scalar tables can still fail.],
 [#link(<coefficients>)[233]], [Read a numerical coefficient at the first separation.],
 [#link(<simple>)[273]], [Find the exact cutoffs by simple type and real form.],
 [#link(<quartic-inverse>)[280]], [Recover a continuous modulus at arbitrary collision rates.],
 [#link(<cubic-inverse>)[297]], [Recover the cubic family in three variables at arbitrary rates.],
 [#link(<odd-cubic>)[329]], [Use only two sign tests for the odd cubic inverse.],
 [#link(<given-form>)[344]], [Distinguish the three real flexes using the central form.],
 [#link(<binary-search>)[352]], [Count every test in the exceptional height boxes.],
 [#link(<matrix-models>)[357]], [Use symmetric covariance matrices in optimal order of growth.],
 [#link(<routes>)[374]], [Index of all topics and the symmetric recovery theorem.])

The likelihood convention throughout is minimization of the negative log likelihood. The assertions about germs and Morse indices are local.

#pagebreak()
#set heading(offset: 1)
// A nonbreaking space keeps references to the companion outside this rule.
// The title page has one level-two entry. Each subsequent page has one too.
#show regex("[Pp]ages? [0-9]+(–[0-9]+)?"): it => context {
 let n = int(it.text.split(" ").last().split("–").first())
 let dest = query(heading.where(level: 2)).at(n - 1).location()
 link(dest, it)
}
#show heading.where(level: 2): set text(size: 21pt, fill: ink)
#show heading.where(level: 3): set text(size: 14pt, fill: teal)
#let part(title, running) = {
 show heading.where(level: 1): it => tag(running)
 heading(level: 1, title)
}

#part[I   /   Evaluation and real recovery][02   /   THE GENERAL COMPARISON]
= The lattice behind an action <readings>
Let $O$ be a discrete valuation ring with uniformizer $tau$, $v(tau)=1$, and fraction field $K$. Split a finite generically étale algebra over $K$ and label its sheets by $E$. Choose an order in $O^E$ of full rank. Evaluate generators as the rows of $V$ and denote its columns by $v_i$. For $S subset.eq E$ let $M_S$ be the projected row module. Then
$ delta(S) = "length"_O (O^S slash M_S) = min_(abs(I)=abs(S)) v(det V_(I,S)). $
The second equality follows by Smith reduction. These are the lattice entropy coordinates of El Maazouz, equation (5), up to transposition. Changing generators or the uniformizer preserves them. Replacing the order by its normalization can erase all of them.

== The placement and its inverse
Put $C_S = sum_(i in S) v_i ⊗ e_i ⊗ e_i$ at sites $0, 1/2, 1$. Write $Z(S)$ for its exponential placed value at scale $s>0$, using the local collinear rules of the comparison preprint cited on page 16. We use the forward formula of *Arithmetic tensor geometry on a line*, pages~99–102, as the tensor input. For $m=abs(S)>0$, $r=exp(-2s)$ and a positive probability vector $b$ on $S$, set
$ G_j = max_(A subset.eq S, abs(A)=j) r^(delta(A)) product_(i in S without A) b_i,
quad Z(S)^2 = inf_b sum_(j=1)^m G_j/G_(j-1). $
Here $delta(emptyset)=0$. All denominators are positive in this full rank case. Once the proper subsets are known, set $U=sum_(j=1)^(m-1) G_j/G_(j-1)$ and $B=G_(m-1)$. Then
#band[$ r^(delta(S)) = sup_b B (Z(S)^2 - U). $]
Indeed the last term of the infimum is $r^(delta(S))/B$. Each trial gives a lower bound in the inverse, and a trial within $epsilon$ of the infimum loses at most $B epsilon <= epsilon$. Induction gives equivalence at every size cutoff when all smaller labelled restrictions are available.

== The classical alternative
The sum of the first $j$ Smith orders on $S$ is $min_(A subset.eq S, abs(A)=j) delta(A)$ by the determinantal ideal formula. Thus the restricted Smith lists carry the same information. A pooled list on $E$ can lose the assignment to subsets. With variable scale the colength also equals the negative first derivative at zero. The odd case uses an explicit inverse at a fixed scale.

#pagebreak()
#tag[03   /   THE STATISTICAL MODEL]
= A collision of real critical points
Partition the coordinates into $I,J$ of sizes $p,q$. Take $p>=3$, $q>=1$, and sample entries $a_i=1$ on $I$, $a_j=T/q$ on $J$. Minimize
$ f(y)=sum_i (log y_i + a_i/y_i), quad y_i>0, quad sum_(i in I)y_i=sum_(j in J)y_j. $
Let $n=p+q$, $T_0=2p+p^2/q$ and $tau=T-T_0$. Study only the germ at $y_I=2$, $y_J=2p/q$, where subscripts denote common values. Put $d_I=1$, $d_J=-1$. With multiplier $lambda$ the equations are $a_i=y_i-lambda d_i y_i^2$. Write $t=4lambda$ and $z_i=1-2lambda d_i y_i$. At the center $t=1$. The constraint gives $sum_i z_i=n$. Near the point the positive square root on $J$ is forced. Thus
$ z_i^2 = 1-t quad (i in I), quad sum_(i in I) z_i + q sqrt(1+T t/q)=n. $

== The order is the local ring of a cone
Eliminate $t=1-z_1^2$ with $1 in I$ and solve
$ T = ((n-sum_(i in I) z_i)^2 - q^2)/(q (1-z_1^2)). $
This retains the chosen square root since its value is positive at the center. The completed germ over $RR$ is the union of lines $z_I=h sigma$ with $sigma in {plus.minus 1}^p$ modulo reversal. Indeed the equations $z_i^2=z_1^2$ give a free module over $RR[[z_1]]$ with squarefree basis on the other variables, split and reduced after inverting $z_1$. It has no torsion, hence no hidden nilpotents. The original coordinates follow from $y_i=2(1-z_i)/(t d_i)$.

On each line, with $M=sum_i sigma_i$ over $I$, one has $tau= -2n M h/q + O(h^2)$. Assume now that $p$ is odd through page 5. Then $M != 0$. Each of the $2^(p-1)$ lines contributes one real analytic branch on both sides. The all-positive class $o$ is symmetric.

== From the cone to Smith orders
For any set $S$ of lines let $H_S (j)$ be the rank of degree-$j$ homogeneous evaluation on their directions. Modulo $tau^b$ in the product of normalizations we can truncate in each separate $h$ at degree $b$. Homogeneous pieces contribute independently, so the image dimension is $sum_(j=0)^(b-1) H_S (j)$. Smith reduction gives the same dimension as $sum_i max(b-alpha_i,0)$. Taking differences yields
$ H_S (j) = abs({i : alpha_i <= j}), quad delta(S)=sum_(j>=0)(abs(S)-H_S (j)). $

#pagebreak()
#tag[04   /   AN EXPLICIT MEASUREMENT]
= Four branches through a mark
Choose representatives with last sign positive. Changing the other signs to bits identifies the directions with the affine cube of dimension $p-1$. Homogeneous forms of degree $j$ restrict to polynomials of degree at most $j$ by using the last coordinate to homogenize. Every three distinct vertices are affinely independent since a line through two cube vertices contains no third.

== Two possible readings
Four affinely dependent vertices form a rectangle. Flip coordinates to send one vertex to zero. Two others have independent bit vectors $x,y$. The nonzero coordinate patterns $(1,0),(0,1),(1,1)$ on this pair must include at least two types. If all three occur then $a x + b y$ can be a bit vector only for $(a,b)=(0,0),(1,0),(0,1)$. Otherwise the plane has two independent bit coordinates and its four vertices form a rectangle with disjoint varying coordinate blocks. The product of the two coordinates completes interpolation in degree two.

#band[On four distinct labels the Smith lists are $(0,1,1,2)$ for a rectangle and $(0,1,1,1)$ otherwise. On one, two or three labels the list is a zero followed by ones.]

For each such four-set $S$, $delta(A)$ depends only on $abs(A)$ for $A subset.eq S$. Sort the probabilities as $b_1 <= dots <= b_4$. The maximum in $G_j$ keeps the largest $4-j$ probabilities, so the objective is $sum_j r^(alpha_j)/b_j$. Both sequences are decreasing. The rearrangement inequality and $sum_j 1/b_j >=16$ give the minimum at equal probabilities. Thus
$ Z(S)^2 = cases(4(1+2r+r^2) & "rectangle", 4(1+3r) & "otherwise".) $
The gap $4r(1-r)$ is maximal at $r=1/2$, giving 9 and 10. An absolute error below $1/2$ on the squared value preserves the test.

== Recovering distance
For a pair at ordinary Hamming distance $a$ in this chart, a rectangle may use the pair as a diagonal or an edge. Split the $a$ changed coordinates into two unordered nonempty blocks for a diagonal. For an edge choose a nonempty second block outside them. The number is
$ R(a) = 2^(a-1) + 2^(p-1-a) - 2. $
It is invariant under $a arrow.r p-a$ and strictly decreases on integers from 1 to $(p-1)/2$ by successive subtraction. Counting only rectangles through $o$ and a label $x$ therefore recovers $d(x)=min(a,p-a)$.

#pagebreak()
#tag[05   /   THE INVERSE AND ITS LIMITS]
= From distances to Morse indices
Choose the representative with $d=d(x)$ minus signs, so $M=p-2d>0$. The Hessian of $f$ at the critical point is diagonal before restriction, with entries $z_i/y_i^2$. All entries on $J$ are positive. On $I$ their signs are those of $h sigma_i$. For $tau != 0$ sufficiently small, the squared value of the normal for this bilinear form is
$ B = sum_i y_i^2/z_i = 4M/h + O(1). $
The normal has components $d_i y_i^2/z_i$ and is nonisotropic. Restriction removes exactly one negative direction when $B<0$. On the lower side $h>0$ there are $d$ negative entries and $B>0$. On the upper side $h<0$ there are $p-d$ and $B<0$. This proves the formula, including $d(o)=0$.

#band[$ ("index"_(T<T_0)(x), "index"_(T>T_0)(x)) = (d(x), p-1-d(x)). $
The indices refer to the objective being minimized and only to the branches passing through the collision.]

== Reconstructing all restrictions from the same tests
Assume $p>=5$. The labels with $d=1$ are the $p$ single-coordinate flips relative to $o$. Assign them coordinate names in any order. For each such label $u$ and each $x$ distinct from $o,u$ there is exactly one fourth vertex completing a rectangle with $o,u,x$. In a chart omitting a coordinate different from the flip, $u$ is a unit bit. Its support is either contained in or disjoint from that of $x$. Toggling this bit in $x$ supplies the rectangle in either case. Uniqueness follows because a rectangle has bitwise sum zero modulo two.

Pair $o$ with $u$ as well. This recovers each coordinate flip as a permutation of all labels. Their products starting at $o$ recover every sign class up to coordinate permutation and reversal of representatives. Both preserve every homogeneous evaluation rank. Page 3 now gives every restricted Smith list, and page 2 every action reading.

== Sharpness and the missing real data
With $o$ marked, tests through size three allow swapping labels at distances 1 and 2. Their indices differ, proving sharpness. Without a mark, translation by any bit vector preserves every Hilbert function by a diagonal sign change. These translations act transitively, so no label can be recognized as symmetric by the full hierarchy. Reversing the real parameter preserves valuations but interchanges the sides.

#pagebreak()
#tag[06   /   THE RAMIFIED CASE]
= When the mark becomes visible
Take $p=2k>=4$ and $q>=1$. The change of coordinates on page 3 still identifies the total curve with the sign lines. Write $D=p-1$, $R=2^D$ and $B=binom(p,k)/2$. Among the $R$ projective sign classes, $B$ are balanced, meaning $M=sum_i sigma_i=0$. For them the local equation is
$ T=T_0/(1-h^2). $
Use the splitting parameter $w$ with $w^2=1-T_0/T$. Each balanced line gives two sheets $z_I=plus.minus w sigma$. Every other line gives one unramified sheet with $z_I=C w^2 sigma/M+O(w^4)$, where $C=-q T_0/(2n)$ is common and nonzero. Thus there are $N=R+B$ sheets. Denote the unramified ones by $U$.

#band[*Even recovery theorem.* With no sheet marked, the labelled measurements on all subsets of at most four sheets determine the real sheets and their Morse indices on each specified side. They also determine the Smith list on every labelled restriction. Size four is necessary for the indices. In the proof we use colengths, available either by page 2 at a fixed scale or by first variations.]

== Distinguish sheets from directions
For pages 6–9 measure colengths in units $v(w)=1$, twice their values for $v(tau)=1$. A pair has colength two exactly when both sheets are unramified. In all other cases its colength is one. This follows by taking the smallest order of a coordinate difference. There are at least two unramified sheets, so the pairs identify $U$.

Take any one member of $U$ and two ramified sheets. The triple has colength two for distinct balanced directions and three for opposite lifts of one direction. In the first case the two leading vectors are independent. In the second case subtract the unramified column and add the two differences. The first order cancels and the second-order linear part is a nonzero multiple of the unramified direction, independent of the first. No function can avoid the first-order cancellation, by its linear Taylor term.

This identifies the two lifts of each balanced class. Keep either lift for the next step. Directions are still anonymous and the symmetric sheet $o$ is unknown.

#pagebreak()
#tag[07   /   THE UNMARKED INVERSE]
= Four directions at two speeds
Choose four distinct projective directions including $u>=1$ unramified ones. Define a test using their chosen sheet representatives.
#band[$ "The directions form a rectangle" quad ⇔ quad delta(S)>u+2. $]

*Proof.* Subtract the column of an unramified direction $sigma_0$ from each of the other three. Divide the other unramified differences by $w^2$ and the ramified ones by $w$. The total order removed is $2(u-1)+(4-u)=u+2$. The leading differences for the linear rows are, up to nonzero factors,
$ sigma_i/M_i - sigma_0/M_0 quad "and" quad sigma_j $
for the other unramified and balanced directions, respectively. The higher degree monomials have zero leading differences after this division. All three vectors have coordinate sum zero. Together with $sigma_0$ they span precisely the four original directions. A constant row supplies the first pivot. Consequently equality in the lower bound holds exactly for four linearly independent directions. In a sign chart, dependence is the rectangle condition of page 4. #h(1fr) □

== Locate the symmetric sheet
For any unramified $x$ and any different direction $y$, count the rectangles containing both. Every required test includes an unramified direction. The count on page 4 recovers the folded distance since $R(a)$ there is strictly decreasing for $1<=a<=k$ as well. The letter $R$ without an argument denotes the number of directions.

The symmetric sheet is the unique member of $U$ at distance $k$ from every balanced direction. Indeed its representative has no minus signs. For any other member choose its smaller set of minus signs, of size $0<d<k$. Extend that set to a $k$-set. The balanced direction so obtained is at distance $k-d<k$.

The distances from the recovered $o$ now identify the single flips. The rectangle completion argument of page 5 works also for $p=4$. It uses only rectangles through $o$. This recovers every projective sign class up to one coordinate permutation. The unramified indices are $(d,p-1-d)$ as on page 5.

*Observation count.* For $p=6$ there are 32 directions, ten balanced. After pairing the lifts, the first-variation decoder uses $binom(32,4)-binom(10,4)=35750$ four-sets, in addition to pairs and the triples on page 6. A fixed-scale inverse can also use smaller subsets of the queried sets.

#pagebreak()
#tag[08   /   REAL INDICES]
= The additional critical points
A balanced direction contributes no real points just below $T_0$ and two just above. Both are feasible by continuity. On either real lift the $I$-part of the diagonal Hessian has exactly $k$ negative entries. Its normal correction from page 5 is governed by
$ sum_(i in I) y_i^2/z_i = 4/(1-h^2)^2 ((1+h^2)M/h - 2p). $
For $M=0$ the contribution from $J$ tends to $4p^2/n$. The total tends to $-4p(p+2q)/n<0$, so restriction removes one negative direction. Both lifts have index $k-1$. This completes index recovery.

== Why triples cannot suffice
Permute the unramified labels arbitrarily and fix all ramified labels. Every colength through size three is unchanged. The pairs and the triples with just one unramified label were computed on page 6. Three unramified labels have colength four. Two unramified labels and one ramified label have colength three. Indeed the leading normalized differences in the argument of page 7 are independent since any three different projective sign directions are independent. The other triples were fixed.

Swapping $o$ with a single flip changes the index on the lower side. By the comparison on page 2 the ambiguity holds for the entire table of readings through triples at any scales. This proves sharpness without a mark.

== The local Morse polynomials
For either parity let $L=floor((p-1)/2)$, and set $B=0$ for odd $p$. Counting only real critical points approaching this collision gives
#band[$ M_- (u)=sum_(j=0)^L binom(p,j) u^j, $
$ M_+ (u)=sum_(j=0)^L binom(p,j) u^(p-1-j) + cases(0 & "odd" p, 2B u^(p/2-1) & "even" p.) $]
The common alternating count is $(-1)^L binom(p-1,L)$ by Pascal's identity. In the even case the unramified contribution changes sign and the additional sheets restore the same sum. These are local counts. The full model may have other critical points away from the collision.

#pagebreak()
#tag[09   /   THE CHOICE OF LIFTS]
= Recovering all restrictions
For indices the two lifts of a balanced direction are interchangeable. For the full hierarchy we must still compare choices on different directions.

== At least six coordinates
Use four distinct balanced directions which are linearly dependent. In the common sign chart their unique relation has coefficients $c_i in {plus.minus 1}$ since they form a rectangle. Assign provisional plus and minus labels in each pair. Let $epsilon_i$ denote the unknown sign of the provisional plus relative to that chart.

For a choice $s_i in {plus.minus 1}$ of the four lifts, the colength exceeds three precisely when their leading vectors are affinely dependent, by dividing the three differences by $w$. The test is therefore
$ sum_(i=1)^4 c_i epsilon_i s_i=0. $
Of the sixteen choices exactly six pass. For a pair $i,j$ the two signs $s_i,s_j$ agree in two passing choices if $c_i epsilon_i=c_j epsilon_j$, and in four otherwise. Thus the relation determines all relative signs on the four directions.

These comparisons connect all balanced classes when $p>=6$. The graph of $k$-subsets joined by one exchange is connected. Each such exchange extends to a rectangle by making a second disjoint exchange, possible since $k>=3$. No two of its vertices are complementary since at most four bits change. Projecting to classes proves the claim. The only ambiguity is simultaneous reversal, the base change $w arrow.r -w$, which preserves all orders.

== A truncation formula, also for four coordinates
Write a function after splitting as $F(z)+w G(z)$ with homogeneous parts $F_j,G_j$. On any selected sheets truncate modulo $w^l$. For each $j>=0$ take the rank of the map on the pair of forms $F_j,G_(j-1)$, omitting the second for $j=0$. Its outputs are
+ on each selected unramified direction, $F_j$ if $2j<l$, and separately $G_(j-1)$ if $0<2j-1<l$,
+ on each selected signed balanced lift $sigma$, $F_j (sigma)+G_(j-1) (sigma)$ if $j<l$.

Evaluate unramified forms on their sign representatives. These ranks add to the image dimension. Indeed even and odd powers on each unramified sheet separate, and replacing the even parameter by its line coordinate is invertible. The balanced expansion is already homogeneous. Differences in $l$ give all Smith multiplicities as on page 3.

#pagebreak()
#tag[10   /   FOUR COORDINATES]
= Three independent balanced directions
For $p=4$ the three balanced directions are linearly independent. The four-direction rule of page 9 cannot relate their lifts. Nevertheless independent flips preserve every truncation rank.

In the formula on page 9, first impose zero on the unramified outputs. Their rank is independent of the balanced signs. It remains to take the rank on the balanced lifts from this kernel. On each direction the two forms contribute with opposite parities. Changing a lift just changes their relative sign, up to a row sign. If one form is forced to vanish, or its values on all balanced directions are free, these changes cannot affect rank. In the free case change that form's values independently to absorb the relative signs.

+ Degree zero uses constants only.
+ In degree one, if there is an unramified constraint on $G_0$ it kills the constant. Otherwise $F_1$ is unrestricted on the unramified sheets and gives arbitrary values on the three independent directions.
+ In degree two, $F_2$ has rank seven on the eight directions and is onto on every proper subset. Indeed the missing character in the three-bit chart is the product of all bits in sign coordinates, nonzero at every vertex. Thus even after imposing unramified constraints the three balanced values are free unless all five unramified directions are constrained. In this last case $G_1$ vanishes, since those five directions span the four-dimensional space by single flips.
+ From degree three on, $F_j$ interpolates every direction independently.

This finishes the even recovery theorem, including every labelled restriction. The four-coordinate ambiguity concerns the chosen identification of lifts. It disappears at the level of the Smith lists.

#band[*Example.* For $p=4$ there are five unramified sheets and three balanced pairs. The lower side has polynomial $1+4u$. The upper side has $6u+4u^2+u^3$. The alternating count on both sides is $-3$. The script checks all $2^(11)=2048$ restrictions for invariance under independent flips.]

The remaining pages compare these real counts with the geometry of the entire critical curve. We return to the normalization $v(tau)=1$.
#pagebreak()
#tag[11   /   THE CRITICAL CURVE]
= The discriminant and the two Milnor numbers
For either parity put $D=p-1$, $R=2^D$, and $N=R+B$, with $B$ as on page 8. Use $v(tau)=1$ throughout the remaining pages. The total curve is the cone on the $R$ sign directions. The coordinate transformation on page 3 preserves the germ and the multiplier is determined by any one nonzero variance in the score equation. Every line maps finitely onto the base. The curve ring is finite over the parameter ring since its normalization is finite, and free since it is torsion-free. Its generic rank $N$ is the sum of the line degrees.

== Intrinsic invariants of the curve
In homogeneous degree $j$, the image in the normalization has dimension $sum_(i=0)^(min(j,D)) binom(D,i)$ by the sign characters. Thus the normalization defect is
$ Delta=sum_(j=0)^D j binom(D,j)=D R/2. $
The conductor exponent is $D$ on every line. Indeed the least degree at which a function can be supported on just one direction is $D$, since a point indicator has nonzero coefficient on the product of all $D$ signs. Higher degrees separate all points.

#band[*Two Milnor numbers.* The total curve has $mu_C=2 Delta-R+1=(D-1)R+1$. The central objective, with a local holomorphic logarithm, has an isolated critical point of Milnor number $N$, the length of its Jacobian algebra. For the full unweighted action,
$ -2 Z'_0 = v("disc" A)=D R+B=mu_C+N-1. $]

== An independent Hessian calculation
In a tangent basis obtained by solving for one coordinate, the restricted Hessian determinant equals
$ (product_i z_i/y_i^2) (sum_i y_i^2/z_i) $
by the determinant lemma, since all constraint coefficients have square one. For unramified sheets each of the $p$ vanishing entries has order one, and the normal correction on page 5 has a simple pole. The result has order $D$. For a balanced lift the entries have order $1/2$ and the correction tends to a nonzero constant by page 8. Its determinant has order $p/2$. Summing over $R-B$ and $2B$ sheets gives the displayed discriminant valuation again.

#pagebreak()
#tag[12   /   THE CENTERED SMITH LIST]
= A binomial distribution and extra zeros
Write $Y_s$ for the action after lowering each sheet's valuation by half its Hessian determinant order, as in Theorem H of *Arithmetic tensor geometry on a line*. The critical equations are a complete intersection in the smooth model coordinates. Indeed they cut out a finite flat germ with as many equations as model coordinates, so they have the expected codimension.

#band[*Centered list.* For $0<=j<=D$, take $j-D/2$ with multiplicity $binom(D,j)$, then add $B$ further zeros. This is the entire centered Smith list for either parity.]

In the odd case this follows immediately by the common shift in the binomial list. Suppose $p=2k$. For $x>=0$, page~115 of the foundation paper asks for the multibranch Hilbert function with branch precisions
$ l_U=ceil(k-1/2-x), quad l_B=ceil(k-2x). $
Negative precisions are zero. We have $l_U>=l_B$ after truncation and $l_U<=k$. This follows by comparing the arguments when $x>=1/2$, and checking the ceilings below $1/2$.

== The unramified directions suffice in low degrees
In the chart with last sign positive, the balanced directions are the $k$-subsets of the other $D=2k-1$ coordinates. On this layer polynomials of degree $k-1$ interpolate. For any one point, multiply indicators for its $k-1$ positive coordinates. This has value one only at the target on that layer.

Let $P$ be the degree at most $k-1$ space on the full sign cube. Its orthogonal complement for ordinary summation is $chi P$ where $chi$ is the product of all signs. This follows by complementing character supports. A vector in $P$ supported only on the balanced layer is orthogonal to $chi P$, whose projection there is onto. It must vanish. Thus restriction to the unramified directions is injective on $P$.

At every radial degree below $l_U$, unramified outputs already give the full rank of that degree. The Hilbert function at these precisions is therefore exactly the one with $l_U$ on every line. The counting identity on page~115 gives the same strictly negative orders as in the unramified binomial calculation. Self-duality supplies the positives. The remaining $B$ entries are zero. #h(1fr) □

#pagebreak()
#tag[13   /   FROM VARIATION TO INERTIA]
= When the real bound is attained
For every $p>=3$ the full centered germ satisfies, for sufficiently small $s>0$ and every fixed $0<a<1$,
#band[$ Y_s=N^(1-a) ((2 cosh(s/(2a)))^D + B)^a, $
$ Y''_0=(D R)/(4a)=Delta/(2a). $]
In particular the second variation recovers the normalization defect in this family. In combination with the first variation it gives the number of balanced directions $B=-2Z'_0 - 4a Y''_0$. The equality with the normalization defect is specific to the binomial calculation.

== Connectivity for the centered germ
By Theorem I it suffices to check that the exchange graph of the residue flag is connected. In the odd case the first nonzero residue level contains just the constant row on all sheets. Any two labels can be exchanged by scanning them first. In the even case that row is supported on all unramified labels, so these are connected. We use column shifts constant on each type of sheet, without unit factors.

At centered order $-1/2$, a homogeneous form of degree $k-1$ in the sign coordinates has leading values on both types. The valuations are $(k-1)-D/2=-1/2$ on the unramified sheets and $(k-1)/2-k/2=-1/2$ on balanced ones. These rows span the residue space through this level. Indeed their restrictions to unramified labels have rank $R/2$ by the injectivity on page 12, up to nonzero column factors, and the centered list gives this same dimension for the space.

Thus there is a basis of unramified columns. Each balanced column is nonzero here, so it can replace some member of that basis. Scan the common basis elements first, then these two alternative columns in either order. Their selections differ at this level, giving the required edge.

== Saturation of the signature bound
The centered zero multiplicity is $binom(p-1,floor((p-1)/2))$ for both parities. By page 8 this is the absolute alternating Morse count. Hence Theorem J is sharp for every group size in this family. This identifies a numerical invariant of the whole collision. Pages 4–10 address the finer problem of assigning an index to each individual sheet.


#pagebreak()
#tag[14   /   A FIXED COVARIANCE MODEL]
= Two sample paths with identical readings
Take the product of two copies of the same four-variance model $y_1+y_2+y_3=y_4$ with all entries positive. The objective is the sum over the two blocks. Write $s(T)=(1,1,1,T)$. The following are two local experiments on that fixed model. Every sheet in both experiments is real and positive on both sides of the parameter.

#band[*Separation theorem.* Both experiments have four local sheets, with the same unweighted and Hessian-centered action readings on every labelled restriction, at every interior site and positive scale. The absolute alternating Morse counts are two and zero. The integral action tensors distinguish the two orders.]

== Path A. A symmetric collision
Use samples $s(15+tau)$ and $s(14)$. Restrict to the collision on the first block and the symmetric minimum on the second. The latter has $y_I=23/12$ and $y_4=23/4$, with positive diagonal Hessian. The first block is page 3 with $p=3$, $q=1$. Its four directions have the rank table of an affine square, with any three independent. The Morse polynomials below and above are $1+3u$ and $3u+u^2$. Both have value $-2$ at $u=-1$.

== Path B. Two simultaneous folds
For $x>1$ take
$ y=(1+x,1+1/x,1+1/x,3+x+2/x), quad T(x)=7+2x+6/x. $
These solve the scores with $lambda=x/(1+x)^2$. Conversely, near the point at $x=sqrt(3)$ these formulas parametrize the block's score curve. The two distinct roots of the $I$-quadratic are simple there. The chosen large entry fixes $x$, and the constraint fixes the last entry. The sample equation then solves uniquely for $T$. Moreover
$ T(x)-T(sqrt(3))=2(x-sqrt(3))^2/x. $
Set $x=sqrt(3)+tau$ and use samples $s(T(x))$ and $(1+tau)s(T(x))$. Scaling all variances in the second block by the same positive factor only adds a constant to its objective and makes the sample path immersed. In each block take the fold with the first entry large. In unscaled coordinates its two analytic lifts have ratios $x$ and $3/x$. The difference has a simple zero at $tau=0$.

#pagebreak()
#tag[15   /   INFORMATION LOST BY MEASUREMENT]
= Why the tensors still distinguish them
For the block on path B, eliminating the fourth coordinate gives Hessian determinant
$ (2x^4 (x-1)^2 (x^2-3))/((x+1)^8 (x+2)^2). $
Indeed for the diagonal entries $a,b,b,c$ before restriction the determinant is $a b^2+c(b^2+2a b)$. Only the first diagonal entry can be negative. Hence the two ratios give one minimum and one index-one point. Each block determinant has order one. The product gives $(1+u)^2$ on both sides, with alternating sum zero.

== The common scalar data
Each fold order consists of the pairs congruent modulo $tau$, by the simple difference of the roots. The product order has a basis given by the constant row, $tau$ times each of two sign coordinates, and $tau^2$ times their product. Thus its Smith list is $(0,1,1,2)$, with the initial segments on smaller sets. Path A has these same lists by page 3. Both Hessian determinants on the product model have order two on every sheet, so centering shifts every order by minus one. The comparison theorem proves equality of the two scalar hierarchies. Both centered lists have two zeros. The bound on page 13 is attained only on path A.

== A real invariant of the integral tensor
In each order the possible coefficients of $tau$ in evaluation vectors form a three-dimensional subspace of $RR^4$. For path A it is spanned by the constant and the coordinate evaluations on the four points $sigma/M$ from page 3. The symmetric point is the centroid of the other three. For path B the points are a square. The respective unique relations, up to scaling and permutation, are
$ (-3,1,1,1) quad "and" quad (1,-1,-1,1). $
They cannot agree. An isomorphism over the parameter ring must permute sheets, so the integral tensors are inequivalent by Theorem A of the foundation paper.

The signs have a direct meaning. Write $J_i=j_i tau^2+O(tau^3)$ for the Hessian determinants. Subtract the common constant term of any evaluation vector. Integrality of its trace after division by $J$ forces its first coefficients to annihilate $(1/j_i)_i$, by the coefficient of $tau^(-1)$. The relation therefore determines the four index parities up to common reversal. Its sign imbalance gives the absolute alternating count.


#pagebreak()
#tag[16   /   RELATION TO OTHER RESULTS]
= Which arguments need placement?
The following distinctions concern logical dependence. A proof using established methods does not establish that its conclusion was previously known.

== Real critical points
*Separated samples.* In *Polar degrees from real covariance critical points*, the real branches are produced by flags of flats, arrangement critical points and deformation. A combinatorial identity identifies the polar coefficients with $2^j m_j$, where $m_j$ counts negative index $j$. The placement enters separately in the inverse from a specially encoded scalar. Knowing the generic complex degree alone gives no such index distribution.

*Varying a positive sample.* In *The real spectrum of a diagonal covariance model*, a finite cover and simple branching give steps of two between real counts for a general model. The local identity for an order $A$ in its normalization $B$,
$ v("disc" A) = v("disc" B) + 2 "length"(B slash A), $
follows from change of basis in the trace pairing. Evaluation on the full splitting set gives half each discriminant valuation with the base normalization. This separates projection coincidences from ramification once both orders are specified.

*Modes.* In *Modes on a variance hyperplane*, the bounds use holomorphic root counting, constrained inertia and a global comparison. Pages 3–10 here infer the local inertia for the symmetric collision. In the even case the order-two map on balanced directions provides the information needed to recover the mark.

== Sources and verification
#text(size: 10.6pt)[
The tensor input is the local placement convention of #link("https://github.com/openai/math/tree/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026")[OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry*], together with the forward formula of the accompanying restriction paper. The classical comparison uses #link("https://arxiv.org/abs/2101.00767")[El Maazouz, *The Gaussian entropy map in valued fields*]. For the generic count see #link("https://arxiv.org/abs/2011.14182")[Eur, Fife, Samper and Seynnaeve]. For context on local optima see #link("https://arxiv.org/abs/1909.00566")[Sturmfels, Timme and Zwiernik].

Run #raw("anchored_indices.py") and #raw("centered_collision.py") in #raw("invariants/lab"). They test permuted labels for $p=3,4,5,6,7$, compare with exact restricted Hessians and check the centered list against local score series. At $p=6$ the test combines series checks on a sample with exact leading ranks. The optional #raw("--extended") run includes 163 sheets. The script #raw("morse_separation.py") checks the fold determinant, the relations and all sixteen projected colengths on pages 14–15. #raw("CubeRecovery.lean") treats the projective sign inverse with all four-set defects. The marked and ramified variants and the analytic results are written proofs.
]

#pagebreak()
#part[II   /   Realization by positive samples][17   /   LOCAL REALIZATION]
= How general are critical collisions? <realization>
The hyperplane model has strong symmetries. To decide how far to generalize its inverse, we need to know which critical point configurations are possible in a linear covariance model. Here we allow more diagonal entries, keeping the dimension of the model fixed.

#band[*Local realization theorem.* Fix $k,M>=1$. There exists a single rational linear subspace of diagonal covariances, of dimension $k+1$ and containing the identity, with the following property.

Let $f(x,u)$ be any real analytic germ, with $x in RR^k$ and any finite number of parameters $u$. Suppose $f(x,0)$ has a critical point at zero of finite complex Milnor number at most $M$. For a suitable analytic family of strictly positive diagonal samples, the Gaussian negative log likelihood on this model is locally equivalent to
$ C(u)+lambda f(x,u)+z^2, quad lambda>0. $
The coordinate change is real analytic, preserves $u$, and sends the central origin to the identity covariance. The extra variable is the scale of the covariance.]

Here equivalence allows an additive function of the parameters and a positive constant factor. We may take the sample sum equal to the number of diagonal entries. The model is chosen before knowing $f$. No rationality of the analytic coordinate change is required. Page 368 gives optimal growth for the matrix size, using the coordinate theorem on page~442 of the foundation.

== Consequences for finite fibers
The critical equations in the extra variable set $z=0$. By the chain rule the other equations generate the same ideal after the coordinate change and complexification. In particular every one-parameter finite critical algebra in this class is realized over the same base parameter. Splitting and evaluation give the same integral action up to relabelling and basis choices. Hessian determinants on the critical locus change by a unit, and real Morse indices at simple solutions are preserved.

The conclusion is local. It asserts neither exhaustion of the global score fiber nor that the local minima in the germ are global likelihood maxima. It concerns critical algebras of functions. Arbitrary finite algebras are outside the assertion.

== Proof strategy
First realize an open neighborhood of zero in a space of jets by positive data. Next remove the higher terms at the central parameter by a change of variables. Finally vary the data analytically to realize the entire unfolding. Only this last step has to handle arbitrarily many parameters.

#pagebreak()
#tag[18   /   PROFILING THE SCALE]
= A linear moment problem
Choose rational points $v_i in RR^k$, $1<=i<=n$, affinely spanning the ambient space. Write $l_i=v_i · x$. The diagonal entries $y_i=r(1+l_i)$ give local coordinates near the identity of a linear model, since the actual linear parameters are $r$ and $r x$. Take data $s_i=n w_i$ with $w_i>0$ and $sum_i w_i=1$.

Up to a positive factor the negative log likelihood is
$ log r + 1/n sum_i log(1+l_i) + frac(S_w (x),r),
quad S_w (x)=sum_i w_i/(1+l_i). $
It is minimized in $r$ at $r=S_w (x)$. Put
$ B(x)=product_i (1+l_i)^(-1/n), quad F_w (x)=log(frac(S_w (x), B(x))). $
The exact objective is $1+F_w (x)+z^2$ in analytic coordinates. Indeed $log h+1/h-1$ with $h=frac(r,S_w (x))$ has a double zero and positive quadratic coefficient at one. Factor off $(h-1)^2$ and take the positive analytic square root of the remaining unit.

#band[*Jet criterion.* Fix $d>=1$. Suppose the matrix of evaluations of monomials through degree $d$ on the $v_i$ has full row rank and some strictly positive weights $w^0$ give $S_(w^0)=B$ through degree $d$. Then all sufficiently small degree-$d$ jets with zero constant term occur as jets of $F_w$. The weights can be chosen polynomially in the jet coefficients, with rational coefficients if the baseline weights are rational.]

*Proof.* For a requested polynomial $P$, solve the coefficient equations
$ S_w = B exp(P) quad "through degree" d. $
The coefficient of $x^alpha$ on the left is the moment $sum_i w_i v_i^alpha$ times the nonzero signed multinomial coefficient of $(1+l_i)^(-1)$. Thus full rank provides a linear right inverse. Apply it to the change from $B$ and add $w^0$. The constant term preserves total mass and positivity persists near the baseline. The truncated exponential is polynomial in the coefficients. #h(1fr) □

The rank requirement costs at least $binom(k+d,d)$ entries. It is also necessary for this open jet property in these coordinates because truncated logarithm is invertible on jets with constant term one.

#pagebreak()
#tag[19   /   POSITIVE SAMPLES]
= Why a sufficiently fine grid works
Take the full uniform grid on $[-1,1]^k$ with $m$ equal divisions on each axis, $n=(m+1)^k$. It suffices to find strictly positive weights representing the required moments on this very grid. The target changes with the grid, so a cubature theorem for a fixed measure alone would leave a gap.

== A probability law for the target
Take Dirichlet weights $W$ of parameters $(1/n,dots,1/n)$ and put $X=sum_i W_i v_i$. Then
$ B(x)=𝔼 (1+X · x)^(-1). $
This is the finite Markov–Krein identity [A]. For clarity, in the term of degree $j$ the expectation of $product_i W_i^(a_i)$ for $sum a_i=j$ is $product_i (1/n)_(a_i)/j!$ by the Dirichlet integral, using rising factorials. The multinomial expansion cancels the factorials exactly as in the product defining $B$.

== Uniform mass near every point
Let $A=k d^2$, $rho=1/(4A)$ and $eta=(rho/8)^k rho/4$. Choose an integer $m$ with $m>max(16/rho,2A/eta)$. The grid has full row rank by interpolation in each variable. For any point of the cube at least a fraction $(rho/8)^k$ of grid nodes lie within sup distance $rho/2$. In each coordinate the interval inside the cube has length at least $rho/2$, so contains at least $floor(m rho/4)$ nodes, and in fact at least $m rho/4-1$.

Draw a label $I$ conditionally with probabilities $W_i$. It is uniform before conditioning. Given $I=i$, the distribution of $W_i$ is beta with parameters $1+1/n,1-1/n$ by multiplying its density by the coordinate and renormalizing. Its density is increasing, so its upper tail of length $rho/4$ has probability at least $rho/4$. On that event $X$ is within $rho/2$ of $v_i$. Every sup ball of radius $rho$ around a cube point therefore has probability at least $eta$.

#band[We will test the target moment vector by polynomials nonnegative on the grid. The lower bound is uniform in the grid size and depends only on $k,d$.]

#pagebreak()
#tag[20   /   THE CENTRAL GERM]
= From moments to exact equivalence
Normalize a nonzero polynomial $P$ of degree at most $d$, nonnegative on the grid, to have sup norm one on the cube. By the classical Markov inequality [B] on each coordinate it is $A$-Lipschitz in sup distance. A nearest grid point gives $P>=-A/m$ on the cube. Hence $P$ attains positive one, and it is at least $3/4$ within distance $rho$ of a maximizer. Thus $𝔼 P(X)>=3 eta/4-A/m>0$.

By separation in the affine hyperplane of constant moment one, the target is in the relative interior of the convex hull of grid evaluations. It admits a representation with all weights positive. Indeed subtract a sufficiently small fraction of the uniform barycenter and renormalize inside the hull, then restore that fraction. All prescribed moments are rational by the expansion on page 19. The rational solutions of a consistent rational linear system are dense in its real solution space by Gaussian elimination. We may choose positive rational weights.

== Central fiber
Take $d=M+1$ once and for all. Subtract $f(0,0)$ and choose $lambda>0$ small enough that the jet of $g(x)=lambda(f(x,0)-f(0,0))$ is attained by some $F_(w^*)$. Write $R=F_(w^*)-g$. In the real analytic local ring with maximal ideal $frak(m)$ we have
$ frak(m)^M subset.eq J(g), quad R in frak(m)^(M+2) subset.eq frak(m)^2 J(g), $
where $J(g)$ is the ideal of the first derivatives. The first inclusion follows from length at most $M$ of the complexified quotient, then restriction to real coefficients. Equivalently the powers of the maximal ideal strictly decrease in the finite quotient until zero.

Write $R=b · nabla g$ with $b$ vanishing to order two and $nabla R=C nabla g$ with $C$ vanishing at zero. Along $g_v=g+v R$, $0<=v<=1$, $I+v C$ is invertible on a common neighborhood of the origin. The vector field
$ -(I+v C)^(-"T") b $
cancels $partial_v g_v$ along its flow. Its time-one map is an analytic coordinate change fixing zero that pulls $F_(w^*)$ back to $g$. This is the finite determinacy step. Matching a finite jet alone would not prove the parameterized conclusion.

#pagebreak()
#tag[21   /   THE UNFOLDING]
= Preserving the base parameters
After the fixed central change of coordinates, write $G(x,p)$ for the profile with nearby weights, using independent coordinates $p$ in the mass-one hyperplane and $p=0$ at $w^*$. Thus $G(x,0)=g(x)$. The derivatives $partial_(p_i) G(x,0)$ together with one span the Jacobian quotient of $g$. Indeed page 18 gives surjectivity on zero-constant jets at every positive weight by differentiating the invertible jet logarithm. Composition with the central coordinate change preserves surjectivity. Jets through degree $M-1$ already generate the quotient.

Write $lambda(f(x,u)-f(x,0))=sum_i u_i h_i (x,u)$ by analytic division by the parameter ideal. Introduce independent auxiliaries $v_i$ and set
$ H(x,p,u,v)=G(x,p)+sum_i v_i h_i (x,u). $
The analytic algebra modulo $nabla_x H$ is finite over the parameter ring in $(p,u,v)$ by the local finiteness theorem [C], since its central fiber has finite length. One can apply the complex analytic statement and take real parts for the resulting decompositions. Nakayama's lemma lifts the above generators. Thus
#band[$ h_i = c_i + sum_j b_(i j) partial_(p_j) G + X_i · nabla_x H, $]
with $c_i,b_(i j)$ analytic in the parameters alone and $X_i$ also depending on $x$.

Travel from $v=u$ to $v=0$ on $v=(1-r)u$, $0<=r<=1$, starting with $p=0$. Solve
$ p'_j=sum_i u_i b_(i j), quad x'=sum_i u_i X_i . $
Along this path the derivative of $H$ is $-sum_i u_i c_i$, independent of the initial point $x$. All velocities vanish for $u=0$. On shrinking the germs, analytic flow exists for the whole interval. The endpoint $p(u)$ is independent of $x$ and the map in $x$ is a parameter-dependent local diffeomorphism. This realizes the requested family up to an additive parameter function. Restoring the scale variable proves the theorem on page 17. #h(1fr) □

The argument applies to analytic parameter spaces presented in smooth coordinates, by restriction from an ambient unfolding. The positive samples produced by the flow need not be rational or polynomial functions of the parameters.
#pagebreak()
#tag[22   /   A RATIONAL MODEL]
= Ten variances suffice for cubic jets
Take $k=2$. Instead of a fine grid, use the ten integer points $(i,j)$ with $i,j>=0$ and $i+j<=3$. Evaluation through degree three is invertible, as seen in the triangular basis $binom(x,i) binom(y,j)$. The following positive baseline is indexed by the sorted triple $(i,j,3-i-j)$.

#table(columns: (37%, 26%, 37%), stroke: none, inset: 6pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Sorted triple], [Number], [Mass at each node],
 [$(0,0,3)$], [3], [$1/30$],
 [$(0,1,2)$], [6], [$3/40$],
 [$(1,1,1)$], [1], [$9/20$])

For a direct check let $m_j$ be the uniform average of $(i x+l y)^j$ on the nodes $(i,l)$. The first three weighted moments of the same linear forms must equal
$ m_1, quad (m_2+m_1^2)/2, quad m_3/3+m_1 m_2/2 + m_1^3/6. $
These identities follow from expanding $B$ and hold by substitution in the table. Here $m_1=x+y$. Thus the model has the smallest possible number of entries for full cubic jet control in these coordinates.

== An explicit family over two sign chambers
Let $0<c<2$, $c != 1$, $lambda=c(1-c)$, $epsilon=1/1000$, and take
$ P=x^3/3+lambda x y^2-t(x^2/2+lambda c y^2). $
Use the unique weights $w=w^0+epsilon h$ from page 18 for the jet $epsilon P$. The correction $h$ is obtained by matching the coefficients of $(1-x-y)P$ through degree three with $sum h_(i j)/(1+i x+j y)$. This is exact since $P^2$ starts in degree four in the state variables.

Each $h_(i j)$ is a rational polynomial in $c,t$. The coefficient test below gives $abs(h_(i j))<=265/12$ on $0<=c<=2$, $abs(t)<=1$, so all weights are positive.
#band[For each node, sum the absolute coefficients of $c^a t^b$ multiplied by $2^a$ after solving the ten constant linear equations. The largest sum occurs at $(0,1)$, whose correction is $-(20c^3 t-20c^2 t-4c^2+4c+t)/12$.]

#pagebreak()
#tag[23   /   THE FOUR SHEETS]
= An orientation change in a fixed model
The profile on page 22 is $epsilon P$ modulo terms of degree at least four in $(x,y)$, analytically in $t$. Put $(x,y)=t(X,Y)$ and divide the scores by $epsilon t^2$. At $t=0$ the equations become
$ X^2 + lambda Y^2-X=0, quad 2lambda Y(X-c)=0. $
Their four solutions and the determinants of their Jacobians are
#table(columns: (31%, 34%, 35%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Direction], [Determinant], [Relation coefficient],
 [$(0,0)$], [$2lambda c$], [$-2(1-c)$],
 [$(1,0)$], [$2lambda(1-c)$], [$-2c$],
 [$(c,1)$], [$-4lambda^2$], [$1$],
 [$(c,-1)$], [$-4lambda^2$], [$1$])

All determinants are nonzero, so the four analytic lifts are real. They exhaust the germ. Indeed the two initial quadratics of the central scores have no common projective zero. Their local intersection multiplicity is four by the tangent-cone criterion, or by reducing modulo the regular sequence of leading forms. The total score algebra is finite flat near zero since it is a one-dimensional complete intersection finite over the base. The scale adds a positive square.

#band[*Two different real answers.* On $0<c<1$ the alternating count is zero. On $1<c<2$ it is minus two. Both sides of the small nonzero $t$-axis give the same alternating count. The two positive chambers of samples lie on a single rational family in the same fixed linear model.]

== What remains unchanged
Any three directions are affinely independent. Products of linear forms interpolate all four points. The evaluation rows of degree zero, two independent linear rows and a suitable quadratic row therefore have independent leading vectors, with orders $0,1,1,2$. They span the order. Indeed their span contains $t^2 O^4$, and modulo this lattice every analytic function reduces to its constant and linear terms. The same argument on subsets gives the initial segments. All sheet Hessian orders are two.

Consequently every ordinary and centered restriction value agrees throughout the two chambers. The last column of the table gives the unique affine dependence up to scale. Multiplying it entrywise by the determinant column yields a constant, as predicted on page 15.

#pagebreak()
#tag[24   /   WHAT A SCALAR PROCEDURE CAN DECIDE]
= A limit on rational preprocessing
One could try to distinguish the two chambers by selecting more elaborate evaluation matrices. We make the rules precise. The input parameter $c$ is hidden. A query may use a finite matrix over $RR(c)((t))$, allowing any real constants fixed at the current node. The answer can include valuations of entries and minors, Smith orders, and all collinear evaluation-action readings based on those orders. Arbitrary subsets, repeated columns, placements as on page 2 and scales are allowed. A deterministic procedure may choose its next matrix from previous answers.

#band[*Obstruction.* No such procedure terminating on every allowed real $c$ can recover the absolute alternating count on page 23. This remains true with any fixed countable collection of such observations supplied first.]

*Proof.* For each nonzero formal Laurent series with coefficients rational in $c$, the leading coefficient has only finitely many zeros and poles. Exclude these, and also the poles of all higher coefficients, a countable set. Then the order is constant. Apply this to all minors of a query. Identically zero series remain zero. The formulas on pages~101–102 of the foundation paper determine the entire answer from these valuations.

Follow the path of generic answers. Each stage discards at most countably many real numbers. If the procedure never halts on that path, every input outside their countable union follows it forever, a contradiction. At termination both open parameter intervals still contain inputs with that transcript. Their correct answers differ. #h(1fr) □

The actual sample functions and each labelled section on page 23 admit power series with coefficients rational in $c$. This follows by expansion of the rational score equations and recursive solution with the invertible leading Jacobian. Thus the rule includes rational operations on the model and its sections when the result is a well-defined series of this kind.

== Scope
This argument does not apply to sign comparisons, to real feasibility tests, or to a procedure given the numerical sample coordinates as directly readable real numbers. The positive row test in the foundation paper uses an existential quantifier over a real cone. It is strictly more information than any finite sequence of the scalar queries considered here. The conclusion concerns evaluation actions and the stated placements. No classification of all tensor functionals is assumed.

#pagebreak()
#tag[25   /   NOTES ON REALIZATION]
= Sources and checks for the second part
[A] The Dirichlet transform on page 19 is the finite version of the #link("https://www.pdmi.ras.ru/~natalia/papers/mk.pdf#page=5")[Markov–Krein identity]. The short multinomial argument fixes the normalization. The standard positive cubature question is discussed by #link("https://arxiv.org/abs/math/0502473")[Bayer and Teichmann]. Here the prescribed nodes enter the definition of the target law as well.

[B] The univariate #link("https://arxiv.org/pdf/1402.5288#page=1")[Markov inequality] bounds the derivative on $[-1,1]$ by the squared degree times the sup norm. Fixing all but one coordinate gives the bound used on page 20.

[C] Greuel, Lossen and Shustin, #link("https://webhomes.maths.ed.ac.uk/~v1ranick/papers/greuel.pdf#page=82")[*Introduction to singularities and deformations*], I, Theorem 1.66 and Proposition 1.70, for local analytic finiteness. Pages 20–21 give the required finite determinacy and unfolding arguments. Complexification is used for the isolated critical point and finiteness hypotheses. The flows and the samples are real.

== What is specific to this model?
The moment calculation gives positive diagonal data in a fixed linear covariance model. The analytic change of coordinates uses classical finite determinacy and versality. No placement axiom is needed for the realization theorem. The connection to arithmetic tensor geometry is through the resulting isomorphism of critical algebras and the preservation of the Jacobian weights. The obstruction on page 24 then identifies one limitation of valuation data, even after rational transformations of the input.

== Reproduction
Run #raw("python3 -B invariants/lab/covariance_jets.py") at the repository root. It solves the moment equations over the rationals, verifies the cubic independently by expanding the profiled likelihood, and checks the two chambers. The same script finds positive simplex weights for two variables through degrees four and five and three variables through degree three. The degree-two simplex grid in three variables has a negative weight. Full interpolation rank by itself cannot certify positivity.

The Lean module #raw("CovarianceJets.lean") proves the homogeneous identities through degree three, positivity, the four leading directions and their determinant signs. The general existence and obstruction arguments are written proofs. Finite examples do not address priority, and the fine grid bound is only sufficient.

#pagebreak()
#tag[26   /   OPTIMAL JET DESIGNS]
= How many variances are needed?
Here we ask for full local control of degree-$d$ jets of the profiled objective in the fixed coordinates of page 18, with constant term zero. This is a stronger requirement than realizing one specified singularity up to a change of coordinates.

#band[*Sharp size in low degrees.* For all $k>=1$ and $1<=d<=6$ the least possible number of variances is $n=binom(k+d,d)$. Rational directions and positive rational baseline samples suffice. The same conclusion holds for $k=1$ in every degree.]

The lower bound was proved on page 18. Pages 44–46, pages 140–145 and pages 184–191 treat degrees four through six. Affinely independent nodes handle degree one. For mean-zero nodes write $m_j$ for the uniform average of $(v_i · x)^j$. Comparing coefficients as on page 22, the required weighted moments through degree three are $0,m_2/2,m_3/3$.

== Quadratic jets
Include the origin, the $2k$ points $e_i,-k e_i$ and all the $e_i+e_j$ with $i<j$. Their sum is zero. Put half the probability on the origin and distribute the other half uniformly among all nodes, including the origin. This gives the required moments. Evaluation is invertible since vanishing at the axis points and the origin removes the pure terms and evaluation on the pairs then removes the mixed terms.

== Cubic jets in at least two variables
Build a set $S$ with zero coordinate sums and diagonal second moment.
+ On every triple of axes use the point with those three entries equal to one and the rest zero.
+ On every pair $i<j$ use the three points with entries $(1,1),(2,1),(k+1,-1)$ on that pair and zeros elsewhere.
+ For each $i$ include $z_i e_i$, where $z_i$ cancels the current sum on that coordinate.

Every $z_i$ is negative, since each pair contributes a positive sum on each of its coordinates. For any pair the sum of cross products is $(k-2)+1+2-(k+1)=0$. Let $C_i=sum_(v in S) v_i^2$ and $R_i=C_i+1$. Add the origin and the $2k$ points $plus.minus R_i e_i$. The number of nodes is
$ 1+3k+3 binom(k,2)+binom(k,3)=binom(k+3,3). $

#pagebreak()
#tag[27   /   POSITIVITY AT MINIMAL SIZE]
= The correction on the axes
Give every node mass $1/(3n)$. On each of the two new nodes $plus.minus R_i e_i$ add
$ (2+C_i/R_i^2)/(12n). $
Put the remaining mass at the origin. It is positive since $C_i/R_i^2<1$ and $k<n$. The added pairs preserve all odd moments. Their second moment on coordinate $i$ is $(2R_i^2+C_i)/(6n)$, precisely one sixth of the empirical sum after dividing that sum by $n$. Thus the second moment is now $m_2/2$ and the third is still $m_3/3$.

If a cubic vanishes at the nodes, restriction to each axis gives four distinct zeros because $R_i>abs(z_i)$. Only terms involving at least two variables remain. On each pair of axes divide by the product of the two nonzero coordinates. The resulting affine linear function vanishes at three noncollinear points, hence is zero. The remaining squarefree triples vanish separately. This proves invertibility.

== One state variable in every degree
Put $n=d+1$. Use the roots $v_i=cos((2i-1)pi/(2n))$ of $T_n$, the Chebyshev polynomial of the first kind. Choose $w_i=2(1-v_i^2)/n$. They are positive and sum to one. Write $D(X)=product_i (X-v_i)$ and $C(X)=D(X) sum_i w_i/(X-v_i)$. Then $D=2^(1-n)T_n$ and $C=2^(2-n) T_(n-1)$ by evaluating the residues. The identity
$ (n-1) T'_n T_(n-1) - n T_n T'_(n-1)=n(n-1) $
follows by substituting $X=cos theta$.

Consequently the derivative of $(1-1/n)log D-log C$ is a constant divided by $D C$. At infinity it is of order $X^(-(2n-1))$. Substituting $X=-1/x$ gives the negative of the profiled objective up to a constant. Hence its jet vanishes through degree $2n-3>=d$. Nearby distinct rational nodes still work for degree $d$, since the square Vandermonde system has a continuous solution and all weights are strictly positive. The weights for rational nodes are rational.

The script #raw("optimal_jets.py") checks exact moment systems, including a sparse cubic calculation in 32 variables. The one-variable Chebyshev identity is also checked by #raw("pencil_inverse.py").

#pagebreak()
#part[III   /   Pencils with moving slopes][28   /   A GLOBAL INVERSE IN DIMENSION TWO]
= Prescribing the whole critical fiber <moving>
In a two-dimensional covariance model one can go beyond a local realization. Here the pencil and sample are both allowed to vary. We specify the normalizations carefully because uniqueness depends on them.

Fix $m>=2$ distinct diagonal groups of multiplicities $n_i>0$, total $n$ and $gamma_i=n_i/n$. Use variances $r(1-x_i v)$ in group $i$ with
$ -1=x_1 < x_2 < dots < x_m=1, quad -1<v<1, quad r>0. $
The positive sample has sum $n$. Only its group sums $n w_i$ matter, with $w_i>0$ and $sum w_i=1$. We call the ordered slopes and the group masses the normalized data. These coordinates are also obtained from a positive definite matrix pencil by congruence, simultaneous diagonalization and an affine change of slopes. No uniqueness of the original matrix representation is claimed.

#band[*Location theorem.* Put $d=2m-3$. Given any multiset of $d$ points in $(-1,1)$, there are unique normalized data for which these are exactly the profiled critical directions with multiplicities. All complex solutions are accounted for. The inverse is real analytic in the coefficients of the monic polynomial with those roots, even at coincident roots.]

== The profile
Put $D(X)=product_i (X-x_i)$ and $C(X)=D(X) sum_i w_i/(X-x_i)$. The monic polynomial $C$ has one root $y_i$ strictly between $x_i$ and $x_(i+1)$ by the signs at the endpoints. Conversely any such interlacing list gives positive $w_i=frac(C(x_i),D'(x_i))$ summing to one by partial fractions.

After optimizing the scale as on page 18, the profile, up to a constant, is
$ F(v)=-sum_(j=1)^(d+2) lambda_j log(1-z_j v), $
where the ordered nodes alternate $x_1,y_1,x_2,dots,y_(m-1),x_m$. The coefficients on the $x_i$ are $1-gamma_i$, on the $y_i$ they are $-1$. Their sum is zero. Every proper prefix has nonzero sum, positive at odd lengths and negative at even lengths.

#pagebreak()
#tag[29   /   AN INTERPOLATION PROBLEM]
= From the score to a numerator
Put $P(X)=product_j (X-z_j)$ and $Q_z (X)=P(X)sum_j lambda_j/(X-z_j)$. Since the residues sum to zero its degree is at most $d$. Direct substitution gives
$ F'(v)=frac(v^d Q_z (1/v), product_j (1-z_j v)). $
The numerator is interpreted as a polynomial at zero. In homogeneous direction coordinates this is a binary form of degree $d$. Equivalently differentiate the logarithms of the linear factors in any projective chart. The vanishing sum of the residues cancels the change of trivialization. No node is a zero of $Q_z$. The profile equation is equivalent to the original scores away from the nodes since the scale equation solves for a nonzero scale there. Singular covariances are inadmissible, and a zero of the scale numerator gives no solution.

For target directions $v_1,dots,v_d$, set $Q(X)=product_i (1-v_i X)$. More generally take any polynomial
$ Q(X)=sum_(j=0)^d q_j (1+X)^j (1-X)^(d-j), quad q_j>0. $
Products for the target qualify since every factor has positive coefficients in the two endpoint forms.

#band[*Inverse numerator theorem.* For every such $Q$ and the residues on page 28 there is exactly one ordered configuration with $Q_z$ proportional to $Q$. The proportionality factor is positive.]

The equation is equivalent to
$ sum_i lambda_i frac(A(z_i),Q(z_i)) =0 quad (deg A<=d). $
Indeed the evaluation matrix of degree at most $d$ on $d+2$ nodes has a one-dimensional kernel on the weight side, spanned by $frac(1,P'(z_i))$ by Lagrange interpolation. Thus the equations say exactly that $lambda_i$ is proportional to $frac(Q(z_i),P'(z_i))$. The first node fixes the positive sign.

There are $d$ independent tests modulo the identity $A=Q$. We prove nonsingularity and properness for these equations, then count solutions by continuation from a single symmetric configuration.

#pagebreak()
#tag[30   /   PROOF OF THE LOCATION THEOREM]
= A real analytic inverse through collisions
At an interior tuple, the Jacobian with respect to the $d$ moving nodes evaluates derivatives of functions $A/Q$ at those nodes, with nonzero column weights $lambda_i$. We show that a nonconstant member of this space has at most $d-1$ distinct stationary points in the interval.

Transform by $u=(1+X)/(1-X)$ to $(0,infinity)$. The rational space becomes polynomials of degree at most $d$ divided by $B(u)=sum q_j u^j$. A basis begins with one, followed by $1/B,u/B,dots,u^(d-1)/B$. For the derivatives of the first $j$ functions after the constant, the Wronskian is
$ W(1,1/B,dots,u^(j-1)/B)=frac(W(B,1,u,dots,u^(j-1)),B^(j+1)). $
The numerator is a nonzero constant times the $j$th derivative of $B$, which is positive on the half-line. These initial Wronskians imply the stationary point bound. Indeed divide by the first nonvanishing function of the derivative system and differentiate. The shorter system again has nonvanishing initial Wronskians by the same determinant identity. Induct using Rolle's theorem. This proves nonsingularity.

== Continuation
Allow arbitrary positive $gamma_i$ summing to one. Along any compact path of these masses and positive coefficients $q_j$, no solution can approach the boundary. Otherwise merge coincident nodes in the limiting equations on page 29. At most $d+1$ distinct nodes remain, so interpolation forces the total residue of each cluster to vanish. The first cluster is a proper prefix since the endpoints stay distinct. This is impossible.

For $Q=1$ let the normalized residues themselves vary over the convex set with alternating strict prefix signs as on page 28, total zero and positive entries summing to one. Every ordered node tuple maps into this set by normalizing $frac(1,P'(z_i))$. The sum over the first $k$ nodes before normalization is the divided difference of $frac(1,product_(i>k) (X-z_i))$ on that prefix, with sign $(-1)^(d+2-k)$ by differentiation. This agrees with the required signs.

#pagebreak()
#tag[31   /   UNIQUENESS AND EXAMPLES]
= A unique polynomial for each direction list
For $Q=1$ the residue map just constructed is a proper local diffeomorphism by page 30. Its domain is the connected open simplex of the moving nodes. The range space is convex of dimension $d$, so the map is onto and one-to-one. Here and below we use the fact that a proper local diffeomorphism onto a connected, simply connected domain is a disjoint union of copies of that domain. Onto follows from the image being both open and closed.

Return to the residues on page 28, dividing by the sum of their positive entries. Join $Q=1$ to the target by interpolation of the positive coefficients, using the expansion of one by the binomial formula. The number of solutions is constant along the path by compactness and the implicit function theorem. Thus it is one. This also gives analytic dependence on the coefficients locally, proving both the inverse numerator theorem and the location theorem. #h(1fr) □

== Two checks
When $m=n$ and every prescribed direction is zero, the Chebyshev construction of page 27 after affine normalization of its extreme roots is the unique normalized solution. All $2m-3$ critical points coalesce. The interlacing roots are the normalized roots of $T_(m-1)$.

For $m=n=3$ prescribe $-h,0,h$, with $0<=h<1$. Take the slopes $-1,0,1$ and middle mass $b=2/(3-h^2)$, sharing the remaining mass equally. Then
$ D=X^3-X, quad C=X^2-b, quad 2D'C-3C'D=frac(4(1-h^2 X^2),3-h^2). $
At $h=0$ the middle mass is $2/3$. The same example will distinguish descent of a sample path from descent of its three ordered roots.

== A family over a parameter
If a monic analytic polynomial of degree $d$ has all its central roots in the open feasible interval, its reciprocal polynomial has strictly positive endpoint coefficients there. They remain positive on both real sides near the center even if roots cease to be real. The normalized inverse is analytic. The local score algebras are those of the prescribed polynomial because the remaining denominator and the scale elimination are units. This realizes the entire finite algebra of the directions, including multiplicities, by a moving pencil.

#pagebreak()
#tag[32   /   A SECOND GLOBAL INVERSE]
= Prescribing the critical values
Use $u=op("arctanh") v$ and let $f(u)=F(tanh u)$. Write $theta_j=op("arctanh") z_j$ for the interior nodes and $theta_1=-infinity$, $theta_(d+2)=infinity$. Then
$ f'(u)=-sum_j lambda_j tanh(u-theta_j), $
using the endpoint limits. Translating every finite $theta_j$ translates the profile up to an additive constant. Fix this freedom by requiring the sum of the $d$ critical coordinates $u_i$, counted with multiplicities, to be zero. We restrict to the locus where all are real and finite. The location theorem identifies this locus with the ordered tuples $u_1<=dots<=u_d$ of sum zero.

#band[*Height theorem.* For fixed ordered multiplicity proportions $gamma_i$, the consecutive gaps
$ g_i=abs(f(u_(i+1))-f(u_i)), quad 1<=i<d, $
give a homeomorphism from this normalized locus onto the closed nonnegative orthant of dimension $d-1$. On each face, with the zero gaps specified, this is a real analytic diffeomorphism. A zero gap is exactly a repeated critical point.]

Thus arbitrary positive gaps prescribe all alternating extremal heights up to a common constant. The signed differences are $(-1)^(i+1)g_i$, since the derivative is negative on the far left and changes according to multiplicity. When all gaps are positive there are $m-1$ minima and $m-2$ intervening maxima of the profile. Equalizing the minima gives $m-1$ global likelihood maxima, since $f$ tends to infinity at either end.

== A uniform bound on the spread
Replace each hyperbolic tangent in $f'$ by its sign. The resulting step function has absolute value bounded below by twice the smallest absolute proper prefix sum, a constant $c>0$. The total integral of the absolute error on the real line is at most $2 log 2 sum_(j=2)^(d+1) abs(lambda_j)$, denoted by $C$. Hence
$ sum_i g_i=integral_(u_1)^(u_d) abs(f'(u)) thin d u >= c(u_d-u_1)-C. $
Bounded gaps therefore keep all normalized critical points bounded.

#pagebreak()
#tag[33   /   THE HEIGHT MAP ON A FACE]
= A multiplicity argument
Fix the partition into distinct critical coordinates $b_1<dots<b_l$ with multiplicities $m_1,dots,m_l$, summing to $d$. The normalized tuples form a connected open orthant of dimension $l-1$ in the distances between consecutive distinct coordinates. Analyticity in these coordinates follows from the location theorem. Even with repetitions the map into the finite $theta$ coordinates is an immersion. The differential of the monic root polynomial divided by that polynomial has simple fractions with numerators $-m_j$ times the variations of its distinct roots.

Suppose an infinitesimal motion fixes all gaps. Write $h(u)$ for the variation of $f$ at a fixed argument. The critical values vary by a common constant $A$ because $f'$ vanishes there. Since $f'$ retains the prescribed multiplicities, its variation $h'$ vanishes to order at least $m_j-1$ at $b_j$. Thus $h-A$ vanishes there to order at least $m_j$.

== A rational function with no spare zeros
Put $X=exp(2u)$. Modulo constants $h$ is the linear combination of the functions $tanh(u-theta_j)$ for the $d$ interior nodes, with coefficients $lambda_j dot(theta)_j$, where the dot denotes variation. They have distinct simple poles at $-exp(2theta_j)$, so variations inject into this function space modulo constants. Over the common denominator the numerator of $h-A$ has degree at most $d$. So does that of $f'$, which is nonzero. The prescribed zeros exhaust the degree. It follows that $h-A$ is a constant multiple of $f'$.

This direction is precisely translation of the nodes. Indeed simultaneous translation produces variation $-f'$ modulo constants. The normalization excludes nonzero translation. This proves local invertibility on every face, including the single point when $l=1$.

== From local to global
The spread bound gives properness on the closed orthant. Within a face, a compact set of positive gaps also prevents any further mergers by the uniform bound $abs(f')<=sum abs(lambda_j)$. Thus the map is proper on each open face. The same covering argument as on page 31 proves bijectivity there. The global map is continuous, proper and bijective, hence a homeomorphism. #h(1fr) □

#pagebreak()
#tag[34   /   HEIGHTS AS VALUATION DATA]
= Recovering the contact tree
Consider a family with $d$ distinct feasible critical directions for small $t>0$, all staying away from the two endpoints. Use increasing order as the labels. Assume convergent real Puiseux series in $t$ and write $nu(t)=1$. Let
$ c_i=nu(u_(i+1)-u_i), quad h_i=nu(g_i), quad 1<=i<d. $
The use of $u$ instead of $v$ preserves these orders. Differences between nonconsecutive coordinates have order the minimum of the intervening $c_i$, because all leading coefficients of consecutive differences are positive.

#band[*Contact theorem.* The ordered gap valuations, the consecutive contact orders and the labelled evaluation hierarchy determine each other in this family. In particular
$ h_i=c_i+sum_(j=1)^d min_(min(i,j)<=l<=max(i,j-1)) c_l . $]

Indeed the location theorem gives
$ f'(u)=U(u) product_(j=1)^d (u-u_j) $
with $U$ a positive analytic unit on the relevant real interval, depending analytically on the tuple. This follows from the formula on page 29, using positive divided differences of $tanh$. In the integral over gap $i$ substitute $u=u_i+v(u_(i+1)-u_i)$. The Jacobian contributes $c_i$. Each distance factor contributes the indicated minimum. After taking out these powers the limiting integrand has fixed sign and is nonzero on $0<v<1$. This is the all-real case of the area valuation formula [F].

== The inverse recursion
Let $c$ be the smallest contact order. The smallest height order is $(d+1)c$, attained exactly at the edges where $c_i=c$. Cut there. Inside each resulting cluster subtract the smallest height order from all its remaining height orders. The same formula now holds on that cluster with relative contacts $c_i-c$, since the outside distances have all contributed $c$. Recurse and add back the parent depth.

The order is generated by the single direction coordinate since the denominators for scale elimination are units on the entire finite germ. Vandermonde determinants give $delta(S)=sum_(i<j, i,j in S) nu(u_j-u_i)$. Theorem B of the foundation paper gives the equivalence. Only pair readings are needed in this inverse direction.

#pagebreak()
#tag[35   /   ANALYTIC LIFTING OF GAPS]
= Exactly how much ramification is needed?
Prescribe any positive real analytic gaps $g_i (t)$ for small $t>0$, analytic also at zero, allowing zeros there. Compute the rational numbers $c_i$ by page 34 and let $L$ be the least common multiple of their denominators, taking $L=1$ for the empty list.

#band[*Lifting theorem.* The unique centered ordered critical coordinates and the resulting normalized data are analytic in $s=t^(1/L)$ near zero from the right. The least possible ramification for the ordered coordinates is exactly $L$.]

Use variables $a_i>0$ in the ansatz $u_(i+1)-u_i=s^(L c_i) a_i$, centering by the mean. Express each signed height difference by integration as on page 34. Divide out $s^(L h_i)$ using the known sign for positive $s$. The resulting map extends analytically in $s$ and $a$ near any positive $a$ at $s=0$. Indeed each distance in the integrand is a sum of gaps with coefficients depending affinely on the integration variable. Factoring the minimum power requires no division by a varying coefficient.

== The leading equations are triangular
At depth zero, keep the nonvanishing gaps of the critical coordinates. Their limiting height equations are exactly the face map of page 33, with multiplicities the cluster sizes. If there is only one limiting point this first step is empty.

At a positive cluster depth $c$, take the children obtained by cutting the internal edges of order $c$. Their successive separations at that order are the corresponding $a_i$. Write their relative positions as $z_1<dots<z_l$, starting at zero, and their sizes as $m_j$. For every gap at the split the limiting equation is a positive common factor times
$ integral_(z_i)^(z_(i+1)) product_j abs(v-z_j)^(m_j) thin d v. $
The common factor is the unit at the limiting point times the product of the leading absolute distances to the outside points. Each such distance is fixed by a split at a smaller depth. The finer separations disappear in the limit. Thus one solves the equations from shallow to deep, with disjoint clusters independent at a given depth.

#pagebreak()
#tag[36   /   DESCENT]
= When do the data stay analytic in t?
The polynomial gap map at each split is an analytic diffeomorphism on the open orthant. For completeness let $P'=product_j (v-z_j)^(m_j)$. A variation fixing all gap integrals makes the variation of $P$ minus a constant divisible by $P'$, by the same multiplicity argument as on page 33. Degree forces a translation, removed by $z_1=0$. Properness follows since the sum of absolute integrals grows as the span to the power $1+sum m_j$ times a positive continuous factor on the compact set of ordered positions of span one. A merger forces its gap integral to vanish. This is the polynomial critical-value argument of Douady and Sentenac [E].

Thus the leading equations have a unique positive solution and invertible block triangular Jacobian. The analytic implicit function theorem gives the lifts. Uniqueness on $s>0$ identifies them with the height inverse. The contact orders force the claimed minimal denominator for the ordered roots. #h(1fr) □

== A descent test for the pencil and sample
If $L=1$, the normalized data are analytic in $t$. If $L>2$, they cannot be. Otherwise rotation of $s$ by a primitive $L$th root would send the critical tuple into the same real root set. Each rotated consecutive difference would have real leading coefficient, forcing $2 c_i$ integral for every $i$.

For $L=2$, write $H_1=0$, $H_(i+1)=H_i+(-1)^(i+1) g_i$. Compute the list $sigma$ of labels in increasing order after $s arrow.r -s$. At each split reverse the order of children if twice its depth is odd, retaining the order otherwise. Apply this within every child as well. This rule follows from the sign of the first nonzero coefficient of each difference.

#band[*Exact test.* The normalized data descend to analytic functions of $t$ if and only if $H_(sigma(i))=H_i$ as germs for every $i$.]
If the data descend then the reordered tuple and values agree on both sides in $s$, up to an additive constant on heights which sums to zero under a permutation. Conversely, analytic continuation preserves the labelled signed differences because they are functions of $s^2$. The stated equality gives identical gaps after sorting, hence identical centered positions and data by uniqueness. The data are therefore even and descend.

#pagebreak()
#tag[37   /   CROSSING A REAL WALL]
= From heights to the opposite real side
When $L=2$ and descent holds, let $tau$ be the permutation taking an original label to the label of its analytic continuation through $s arrow.r -s$. It is the inverse of the sorting permutation on page 36 and an involution. At $t<0$ substitute imaginary $s$. Conjugation is precisely $tau$. Thus the number of real critical points on this side is the number of fixed labels. Every real direction remains feasible by continuity. The same description with the identity permutation holds when $L=1$.

The relative order of fixed labels on the negative side is also determined. A difference of two fixed coordinates is an even series in $s$, of integral order $c$ in $t$. Retain its sign if $c$ is even and reverse it if $c$ is odd. In increasing real order the points alternate between minima and saddles, starting with a minimum. Indeed the profile derivative is negative on the far left, has simple real zeros and the scale direction is positive. Distinctness on a small punctured neighborhood follows from the analytic differences.

== Three critical directions
#table(columns: (30%, 19%, 51%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eef6f4")},
 [Height gaps], [Contacts], [Outcome],
 [$(t^2,t^2)$], [$(1/2,1/2)$], [Reflection preserves the heights. The middle point alone stays real across zero.],
 [$(t^2,2t^2)$], [$(1/2,1/2)$], [Reflection fails the height test. A square root is needed even for the data.],
 [$(t,t)$], [$(1/4,1/4)$], [The ordered roots require a fourth root. The data cannot descend to the original parameter.],
 [$(t^4,2t^4)$], [$(1,1)$], [The data descend and all three points stay real.])

#band[The first two rows have identical contact orders and thus identical valuation hierarchies on the positive side. Descent requires an equality of entire height germs. The contact tree alone cannot decide it.]

The claim concerns the normalized inverse with zero mean in the hyperbolic coordinate. Changing the parameterization of the pencil by a moving projective transformation changes the normalization problem.

#pagebreak()
#tag[38   /   SCOPE OF THE PENCIL RESULTS]
= What is fixed in each inverse?
The inverse on pages 28–31 fixes the ordered slope multiplicities, the two endpoint slopes and the total sample mass. Given the complete feasible critical divisor it recovers the other slopes and the group masses. The height inverse further fixes the translation of the hyperbolic coordinate and replaces the critical divisor by its consecutive absolute height gaps. These are different experiments from varying only the sample on a fixed pencil.

For example, the archived study *How many Gaussian score solutions are real?* constructs one rational pencil realizing every admissible pair of real and feasible counts. It separately prescribes the heights of the likelihood maxima with a rational pencil chosen for that purpose. Here simultaneous prescription of all heights, including the intervening saddles, uses real slopes. Rational outputs are not asserted.

== Related results
[D] #link("https://arxiv.org/abs/1909.04553")[Coons, Marigliano and Ruddy] give the generic degree of a two-dimensional linear covariance model. The profile reduction here works with coincident slopes grouped before forming the numerator. When the target numerator is constant, the moment equations are related to the classical residue problem for differentials with one zero. See #link("https://arxiv.org/abs/2007.14872")[Gendron and Tahar] on isoresidual fibrations. The proof here uses one ordered real locus and allows a varying numerator with strictly positive endpoint coefficients.

[E] #link("https://arxiv.org/pdf/math/9809096#page=49")[Douady and Sentenac, Appendix A to Milnor and Tresser], give the polynomial critical-value argument used at cluster splits. For the covariance profile the derivative is rational in an exponential coordinate, and the spread bound on page 32 replaces the homogeneity of polynomials.

[F] #link("https://arxiv.org/pdf/2306.04601#page=13")[Bodin, García Barroso, Popescu-Pampu and Sorea, Proposition 5.1], compute valuations of area series from the contact tree. We use its real case, invert it for ordered contacts and combine it with the pencil height map and analytic descent.

== Evidence
Run #raw("python3 -B invariants/lab/pencil_inverse.py") to check the Chebyshev and three-direction formulas, barycentric equations, polynomial leading integrals and inversion on 819 contact patterns. These calculations supplement written proofs. They provide no evidence of priority.

#pagebreak()
#tag[39   /   SENSITIVITY]
= Both inverses are strictly totally positive
Assume the critical directions are simple and feasible. Use increasing log coordinates $u_i$ as on page 32. In this section renumber the finite node coordinates $theta_j$ by $1<=j<=d$ and their residues by $lambda_j$, so $lambda_j$ has sign $(-1)^j$. Write $l_j=theta_(j+1)-theta_j$ for the node spacings.

#band[*Sensitivity theorem.* Every minor of each of the following square Jacobians, with row and column labels in increasing order, is positive:
$ (frac(partial theta_j,partial u_i))_(j i),
quad (frac(partial l_j,partial g_i))_(j i). $
The first matrix is doubly stochastic. In particular, increasing a single critical location increases every finite node coordinate. Increasing a single height gap, keeping the others fixed, increases every node spacing.]

== The kernel calculation
Let $K(u,theta)=1/cosh(u-theta)^2$. Its minors at strictly increasing arguments are positive. With $x=exp(2u)$ and $y=exp(2theta)$ this kernel is $4x y/(x+y)^2$. Remove the positive row and column factors. The Wronskian for any increasing list of functions $(x+y_j)^(-2)$ is positive. Its row of derivative order $r$ has entries $(-1)^r (r+1)! (x+y_j)^(-2-r)$. Factoring reduces to the Vandermonde determinant on decreasing reciprocals, whose sign cancels the row signs. The zero bound on page 30 now gives nonvanishing and bringing the arguments together gives positive sign.

Differentiate $f'(u_i)=0$. The matrix with entries $K(u_i,theta_j)$ times the diagonal of the finite residues sends the node motion to $-f''(u_i)$ times the critical coordinate motion. The signs of $f''(u_i)$ are $(-1)^(i+1)$. The complementary minor formula for the inverse of the kernel matrix has checkerboard signs, exactly canceled by these two diagonal factors.

Translation gives row sums one. Also
$ f'(u)=C frac(product_i sinh(u-u_i),product_j cosh(u-theta_j)) $
by factorization in $exp(2u)$, with $C>0$. Taking the ratio of the absolute limits at the two ends shows $sum theta_j-sum u_i$ is constant for fixed multiplicities. This gives column sums one.

#pagebreak()
#tag[40   /   SPACING AND STABILITY]
= Why larger gaps spread every pair
Write $L_(i j)=integral_(u_i)^(u_(i+1)) K(u,theta_j) thin d u$. Every minor of this rectangular matrix is positive by integrating the corresponding determinant over ordered intervals. Differentiating the absolute height gaps gives
$ frac(partial g_i,partial theta_j)=(-1)^(i+1+j) abs(lambda_j) L_(i j). $
Endpoint terms vanish by stationarity. Fix a finite node $theta_b$ to remove translation. Delete column $b$ to obtain a square derivative. The complementary minor formula shows that the inverse restricted to the rows $j>b$ has all minors positive. Indeed the new column number before inversion is $j-1$ to the right of the deletion, so the sign pattern there cancels the checkerboard of the inverse.

Take consecutive spacing rows $b,dots,b+h-1$ and any $h$ gap columns. Their determinant equals the corresponding determinant for the motions of nodes $b+1,dots,b+h$, since taking differences from the fixed node is unit lower triangular. Hence every minor with consecutive rows is positive. The initial-minor criterion, #link("https://arxiv.org/pdf/math/9912128#page=5")[Fomin and Zelevinsky, Theorem 9], proves the assertion for all minors. #h(1fr) □

== Global consequences
Between two ordered critical tuples, integration on the segment gives an average of doubly stochastic matrices. Thus $norm(Delta theta)_infinity <= norm(Delta u)_infinity$, with strict inequality for simple tuples unless the change is a common translation. The weak bound extends to merged tuples by continuity. Also every node spacing is bounded below by its value at zero gaps, by the height inverse and continuity. In the equal multiplicity case this reference configuration is the interlacing Chebyshev pair.

== Numerical reconstruction
The script #raw("pencil_solver.py") implements both inverses by continuation and damped Newton iteration. It checks the output from the original positive masses, independently of the equations used during continuation. For four equal groups and height gaps $(0.1,0.1,0.2,0.2)$ it gives slopes approximately $(-1,-0.806895,0.772924,1)$ and masses $(0.009906,0.431856,0.551341,0.006897)$. All three minima have equal height. This rounded example illustrates the theorem. Numerical residuals provide no interval certificate.

#pagebreak()
#part[IV   /   Positive designs and quartic jets][41   /   APPENDIX TO THE REALIZATION THEOREM]
= An asymptotically sharp bound <designs>
Let $N_k (d)$ be the smallest number of diagonal entries for the open jet property of page 18, with rational directions and positive rational baseline weights. The explicit grid on page 19 is much larger than the dimension lower bound.

#band[*Size theorem.* For every fixed $k>=1$ there is a constant $C_k$ independent of $d$ such that
$ binom(k+d,d)<=N_k (d)<=C_k d^k quad (d>=1). $
Consequently one can use $O_k ((M+1)^k)$ diagonal entries in the local realization theorem. The lower bound concerns control of all jets in the given coordinates. Page 368 uses this jet result at a smaller degree to obtain linear growth in the Milnor bound.]

For $k=1$ see page 27. Let $k>=2$. Denote uniform probability on the unit sphere $S^k subset RR^(k+1)$ by $sigma$, and projection onto the first $k$ coordinates by $p$. The proof needs equal weights on the sphere to fix the logarithmic moments and different, strictly positive weights on the same nodes to fit the reciprocal moments.

== A continuous target independent of the nodes
Let $Y$ be the sum of independent uniform sphere points with successive random weights $U_1,(1-U_1)U_2,dots$, where the $U_i$ are independent uniforms on $[0,1]$, independent also of the points. They sum to one almost surely because the expected remainder is $2^(-j)$ after $j$ steps. Equivalently, in distribution,
$ Y=U Omega+(1-U)Y', $
with independent uniform $U$, sphere point $Omega$ and copy $Y'$ of $Y$.

Fix $x in RR^k$ and write $m_j=𝔼 (p(Y) · x)^j$, $b_j=𝔼 (p(Omega) · x)^j$. Expanding and integrating $U$ gives
$ (j+1)m_j=sum_(l=0)^j b_l m_(j-l). $
Therefore $sum_(j>=0) m_j z^j = exp(sum_(j>=1)b_j z^j/j)$ as formal series. If sphere nodes integrate all polynomials through degree $d$ with equal weights, their projections have exactly the target moments of page 18 through that degree under the law of $p(Y)$. We next control this law uniformly all the way to the boundary.

#pagebreak()
#tag[42   /   THE RADIAL DENSITY]
= A comparison with surface measure
Write $R=norm(Y)$. Its distribution has a density $f$ satisfying
$ f(t)<=C t^k quad (0<t<1), quad f(t)>=c quad (1/2<t<1) $
almost everywhere, for positive constants depending only on $k$.

*Proof.* Given $norm(Y')=r>0$ the cosine $z$ of the angle in the recursion has density proportional to $(1-z^2)^((k-2)/2)$ by surface area in polar coordinates. At $U=u$ we have
$ t^2=u^2+(1-u)^2r^2+2u(1-u)r z. $
The conditional density $K(t,r)$ after integration in $u$ is bounded by a constant times the integral of $t/(r u(1-u))$ over $abs(u-(1-u)r)<=t<=u+(1-u)r$. The upper limit is $(r+t)/(1+r)$, the lower is $(t-r)/(1-r)$ for $t>=r$, or $(r-t)/(1+r)$ otherwise, ignoring endpoints of measure zero. Integrating gives
$ K(t,r)<= C t/r log(frac(t+r,abs(t-r))). $
For $r=0$ the density is one. The bound is constant off $1/2<t/r<2$. In that strip it has at worst a logarithmic singularity in the ratio, so its squared integrals in either variable are uniformly bounded by scaling. Averaging first gives $f in L^2$, then $f(t)=integral K(t,r)f(r) thin d r$ gives boundedness by Cauchy–Schwarz.

For $r>=2t$, the integration interval satisfies $u>=r/4$, $1-u>=1/4$. Thus $1+z<=8(t/r)^2$ by the displayed identity. Restoring the angular density gives $K<=C(t/r)^k$. For $r<2t$ the integral of $K$ in $r$ is at most $C t$. If $f(r)<=C r^b$ then for small $t$,
$ f(t)<=C' (t^(b+1)+ t^k integral_(2t)^1 r^(b-k) thin d r). $
Starting from $b=0$ this increases the exponent by one until $b=k-1$. The resulting $O(t^k log(1/t))$ bound implies $O(t^(k-1/2))$. One more step gives $O(t^k)$.

Finally $r<=1/2$ has positive probability by taking the first two random weights near one half and the two points nearly opposite. For such $r$ the map $u arrow.r t$ is $3/2$-Lipschitz and covers $[1/2,1]$, so its pushforward dominates two thirds of Lebesgue measure there. #h(1fr) □

#pagebreak()
#tag[43   /   PLACING THE NODES]
= Positive weights on the same design
By rotation invariance, given radius $t$ the direction is uniform. At projected radius $r$ the density of $p(Y)$ relative to volume is thus a positive constant times
$ integral_r^1 frac(f(t),t^(k-1) sqrt(t^2-r^2)) thin d t. $
The upper bound on page 42 gives at most $C sqrt(1-r^2)$. The lower bound, integrating from $max(r,1/2)$, gives at least $c sqrt(1-r^2)$ after adjusting the constant. The projection of $omega_(k+1)^2 d sigma(omega)$ has density proportional to this same square root, by writing the sphere as two graphs. Therefore the target measure is between two positive constant multiples $c,C$ of that projection.

== Two properties of one spherical design
Take a spherical design of strength $D>=d+2$ and $O_k (D^k)$ nodes, one point in each cell of a convex equal-area partition of diameter at most $eta r_k /D$. Here $eta>0$ is a fixed sufficiently small constant. Such designs follow from the construction of #link("https://arxiv.org/pdf/1303.5991#page=17")[Bondarenko, Radchenko and Viazovska], Theorem 1, formula (21) and its proof. Increase the constant in the node count for the desired diameter, and take $D$ above the fixed threshold of their #link("https://arxiv.org/pdf/1303.5991#page=12")[Theorem C]. For any polynomial of degree at most $D$, Theorem C bounds the node average of its absolute value from below by $1-eta$ times the integral of its absolute value.

Let $P$ be any nonzero degree at most $d$ polynomial nonnegative on the projected nodes. Apply both properties to $Q(omega)=omega_(k+1)^2 P(p(omega))$. Its node average equals its integral by exactness and equals the node average of $abs(Q)$ by the sign condition. Thus
$ integral Q_- thin d sigma <= eta/2 integral abs(Q) thin d sigma . $
It follows that $𝔼 P(p(Y)) >= (c-(c+C)eta/2) integral abs(Q) thin d sigma>0$ for small enough $eta$. This proves strict interior and full rank exactly as on page 20. The projected directions need not be rational initially. Under a small perturbation both the full-rank moment matrix and the target vary continuously. Correct the resulting residual using a fixed invertible column minor. Positivity persists. Perturb to rational nodes and choose rational positive weights as before. #h(1fr) □

#pagebreak()
#tag[44   /   EXACT SIZE FOR QUARTICS]
= Fourth moments need a correction
We now attain the dimension lower bound in degree four. The construction on pages 26–27 matched cubic moments by correcting an empirical distribution on the axes. A quartic jet introduces an extra term, the square of the second moment. Axis corrections alone cannot supply the mixed terms.

#band[*Quartic theorem.* For every $k>=1$, $N_k (4)=binom(k+4,4)$. Rational directions and strictly positive rational baseline weights suffice.]

The one-variable result is on page 27. Take $k>=2$, $n=binom(k+4,4)$, and write $m_j$ for the empirical mean of $(v · x)^j$ over the nodes. We arrange $m_1=0$ and $m_2=sum_i A_i x_i^2$. By expansion of the target on page 18 the required weighted moments are
$ 0, quad m_2/2, quad m_3/3, quad m_4/4+m_2^2/8. $
Start with mass $1/(4n)$ at every node. Denote corrections to the masses by $a_v$, which can have either sign. The correction moments, beginning in degree zero, must be
$ 3/4, quad 0, quad m_2/4, quad m_3/12, quad m_2^2/8. $
Thus on the monomial $v_i^2 v_j^2$ for $i != j$ the required correction is $A_i A_j/24$ after dividing by the multinomial coefficient six.

== Organize by nonzero coordinates
On each set of $s<=4$ coordinates place $binom(4,s)$ nodes with exactly that support. This gives $n$ nodes by Vandermonde's identity. Determine the corrections in decreasing order of support size. A monomial with support $S$ sees only nodes whose support contains $S$. Once larger supports are processed, divide the columns on $S$ by the product of their nonzero coordinates. The square diagonal block becomes evaluation through degree $4-s$ in $s$ variables.

We construct nonsingular blocks and control the unique solution by two successive limits. The smaller parameter $h$ tends to zero first with $epsilon>0$ held fixed. Then $epsilon$ tends to zero. Only sufficiently small positive choices at each step are required.

#pagebreak()
#tag[45   /   SUPPORT BLOCKS]
= A sparse set of directions
Put $r=k/2$, $R=n/2-(2k-1)r$. Coordinates outside each indicated support vanish. The construction uses the following nodes.

+ On each quadruple place $h^2 (1,1,1,1)$.
+ On each triple place $h$ times the four vectors $(1,1,1),(-1,1,1),(1,-1,1),(1,-1,-1)$. These are affinely independent and their coordinate products sum to zero.
+ On each pair use the four corners $(plus.minus sqrt(r),plus.minus sqrt(r))$, together with $epsilon(1,1)$ and $epsilon(2,-1/2)$. If the larger supports contribute a sum $b$ of cross products on this pair, subtract $b/sqrt(r)$ from the first entry of its positive corner.
+ On each axis take $plus.minus sqrt(r)$ and $plus.minus sqrt(R)$. Subtract the current sum of that coordinate from the positive outer node. Finally include the origin.

The extra pair points have cross products summing to zero. Thus the changes make the second moment diagonal and the first moment zero. As the two parameters tend to zero each $A_i$ tends to $(2R+2r+4(k-1)r)/n=1$.

== Invertibility and high supports
At $h=0$ the quadratic polynomials vanishing on the four corners are spanned by $X^2-r$ and $Y^2-r$. On the two extra points the determinant of these two functions is $(epsilon^2-r)(-15epsilon^2/4)$, nonzero for small positive $epsilon$. So the pair blocks remain invertible for small $h$. The axis blocks are Vandermonde matrices with four distinct nonzero points, since $R>r$ as checked on page 46. The higher blocks are invertible by construction after removing the common factors.

Quadruple corrections vanish since $m_2^2$ uses at most two coordinates. For a triple the right sides in degree four vanish as well. The degree-three right side is $O(h^6)$ because the triple products sum to zero and only quadruples remain in the empirical moment. Divide the rows by $h^3$ or $h^4$ according to degree. The resulting constant invertible matrix gives corrections $O(h^3)$, so these masses remain positive.

#pagebreak()
#tag[46   /   LIMITING WEIGHTS]
= Checking the signs in every dimension
Fix $epsilon$ and let $h$ tend to zero. In a pair block the correction moments on $X Y$, $X^3 Y$ and $X Y^3$ now vanish. Testing $X Y(X^2-r)$ and $X Y(Y^2-r)$ isolates the two extra points by the determinant on page 45. Their limiting corrections are zero.

Next let $epsilon$ tend to zero. The mixed cubic corrections tend to zero by sign symmetry of the limiting empirical points. On the four corners the values of $X Y,X^2 Y,X Y^2,X^2 Y^2$ are independent as functions. Consequently the limiting correction at each corner is $1/(96r^2)$, giving the required $1/24$ for the last monomial.

== Axes and origin
The odd moments still required on each axis vanish in the limit, so opposite nodes receive equal corrections. Write $a,b$ for the total corrections of the outer and inner pairs on one axis. The remaining second and fourth moments give
$ R a+r b &= A=1/4-(k-1)/(24r), \
  R^2 a+r^2 b &= B=1/8-(k-1)/24. $
Thus $a=-(k-1)/(8R(R-r))$ and $b=(A-R a)/r>0$.

For $k>=2$ we have $n>10(k-1)$ and $R-r=n/2-k^2>n/5$. Both follow by expanding in $k-2$ with positive constant and nonnegative higher coefficients. Hence $n abs(a)<25(k-1)/(8n)<1/2$. Even the outer pair masses $1/(4n)+a/2$ are strictly positive. The correction at the origin is
$ 3/4-k(a+b)-frac(k(k-1),48r^2)=3/4-2A-frac(k-1,4R)-frac(k-1,12k)>0, $
since $2A<=5/12$ and $(k-1)/(4R)<1/8$.

All limiting masses are positive. First choose $epsilon$ small and then $h$ small. Full rank and positivity persist on perturbing the directions to rational points and solving the original moment system again. This proves the theorem. #h(1fr) □

The script #raw("quartic_design.py") checks the polynomial inequalities and solves exact rational systems in dimensions two through eight. The limiting proof allows the scale separation to depend on dimension.

#pagebreak()
#part[V   /   The real inverse for four critical heights][47   /   MATCHING THE CRITICAL VALUES]
= Identical critical values in two chambers <ambiguity>
Can the actual critical values supply the real information missing on page 23? Keep the same ten variances and the same normalization of the samples. Put
$ c_- = 9/14, quad c_+ = 9/7, quad b=-81/686, quad
 q=(0,-1/6,b+t,b-t). $
#band[*Separation theorem.* Two positive algebraic analytic sample paths in this fixed rational model have four simple real critical points near the identity for each sufficiently small $t != 0$. Their four labelled values of the normalized negative log likelihood agree exactly and are distinct. On both paths the values are
$ 1+1/10 log(1+10 epsilon t^3 q_i), quad epsilon=1/1000. $
Every ordinary and Hessian-centered restriction reading agrees. For $t<0$ the lowest of these critical points is a strict local minimum on the first path and a saddle on the second.]

*Proof.* For either $c$ put $lambda=c(1-c)$ and use page 18 to prescribe the cubic jet in the state variables
$ epsilon(x^3/3+lambda x y^2-t(x^2/2+lambda c y^2)
+ t(A x^2+B x y+C y^2)). $
The weights are polynomials in $t,A,B,C$ over $QQ$ with sum one. They are strictly positive near the origin by page 22 and continuity. The first critical point remains exactly at $(x,y)=(0,0)$ with profiled value zero.

== A rational objective
Write $R=exp(10 F_w)=S_w^10 product_i (1+l_i)$. Set
$ Q(X,Y)=frac(R(t X,t Y)-1,10 epsilon t^3). $
This is regular near $t=0$ for bounded $X,Y$. The numerator has a factor $t^3$ after clearing denominators, by the jet prescription. At zero the quotient equals
$ D=X^3/3+lambda X Y^2-X^2/2-lambda c Y^2 + A X^2+B X Y+C Y^2. $
For zero controls the four critical points of $D$ on page 23 have values $0,-1/6,c^3/3-c^2/2,c^3/3-c^2/2$. The last expression equals $b$ for both choices of $c$. We next make the entire analytic functions agree.

#pagebreak()
#tag[48   /   THE REAL DIFFERENCE]
= The lowest stationary point can be a saddle
For the last three points solve for their six coordinates $(X_i,Y_i)$ and the three controls $A,B,C$ by imposing $nabla Q=0$ and $Q=q_i$ at each. At $t=0$ the value equations have zero derivative in the point coordinates. In the controls the derivative is
$ mat(1,0,0; c^2,c,1; c^2,-c,1), quad det=2c. $
The derivative of the six score equations in the point coordinates is block diagonal with the three invertible Hessians from page 23. The analytic implicit function theorem gives solutions with zero initial controls. They are algebraic over $QQ(t)$ since the equations become polynomial after clearing unit denominators and the square Jacobian is invertible. Equivalently the solution lies on a component of dimension one with nonconstant $t$. All Taylor coefficients are rational by recursion.

The four simple lifts exhaust the local critical points by the same multiplicity-four argument as on page 23. Their leading directions are unchanged. Hence the restricted Smith lists are the corresponding prefixes of $(0,1,1,2)$ and each Hessian determinant order is two. The positive scale square contributes no negative direction. The shape Hessian at a point is a positive multiple of $t$ times the Hessian of $Q$.

#table(columns: (20%, 18%, 29%, 33%), stroke: none, inset: 6pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Path], [Side], [Indices in label order], [Alternating count],
 [$c_-$], [$t>0$], [$(2,0,1,1)$], [0],
 [$c_+$], [$t>0$], [$(1,0,1,1)$], [$-2$],
 [$c_-$], [$t<0$], [$(0,2,1,1)$], [0],
 [$c_+$], [$t<0$], [$(1,2,1,1)$], [$-2$])

The table follows by direct substitution in the Hessian of $D$. For $t<0$ the first value is strictly lowest, proving the claim. The assertion is local. It makes no claim about minimization outside the germ. #h(1fr) □

== Why four is the first such size
At a single collision of two or three simple sheets, all real on the chosen side, the Hessian determinant tends to zero on each sheet. The signs cannot be unanimous. The sum of the reciprocals stays bounded by trace duality, as on page 15. Thus the absolute alternating count is forced to be zero for two and one for three. A single point gives one. This minimality concerns the absolute count with all sheets real.

#pagebreak()
#tag[49   /   JOINT MEASUREMENT]
= Which comparison separates the paths?
Let $O=RR\{t\}$ denote convergent series, and use the common height labels. With $X=(0,1,c,c)$, $Y=(0,0,1,-1)$ the evaluation lattice is exactly
$ L_c= "span"_O {bold(1), t X,t Y,t^2 Y^2}. $
Indeed its generators differ from the lifted functions by terms absorbed in $t^2 O^4$, as seen on page 23. Modulo $t^2$ the linear terms fill the hyperplane orthogonal to $(-2(1-c),-2c,1,1)$. The two hyperplanes are different. Their sum fills the full first-order space. Hence
#band[$ delta(L_-)=delta(L_+)=4, quad delta(L_-+L_+)=3. $
The distance on page~284 of the foundation paper is two. One joint reading distinguishes the orders even though every separate restriction agrees.]

== A second failure of separate comparisons
Use the moment differential on page~286 of the foundation paper, with centered heights $h_i$. Write $z_i=h_i/t^3$ and label its four columns by the powers $j=0,1,2,3$ of $h$. For a nonempty column set $J$ the projected colength of either trace lattice is
$ 3 sum_(j in J) j + cases(1 & quad J={1}, 0 & quad abs(J)=1 " otherwise", 1 & quad abs(J)=2, 3 & quad abs(J)=3, 5 & quad abs(J)=4.) $

Here is a direct check. Remove $t^(3j)$ from column $j$. At zero the $z_i$ equal $(alpha,beta,gamma,gamma)$ obtained by subtracting the mean from $epsilon(0,-1/6,b,b)$. The first row is $U_j=alpha^j+beta^j+2gamma^j$ at zero. Only $U_1$ vanishes. The second row divided by $t$ gives $V_j=beta^j+2c gamma^j$. Substitution gives $V_1 != 0$ and $U_i V_j-U_j V_i != 0$ for every $i<j$ and both $c$. The third row has order at least two since the last two limiting heights coincide. The first, second and fourth rows attain order three on every triple, since every three powers give an invertible evaluation matrix on $alpha,beta,gamma$ by substitution.

The full Vandermonde adds one order after column scaling. Before scaling its order is $19$. Thus each trace lattice has colength $23$ and their sum has colength $22$. The exact script #text(font: "DejaVu Sans Mono", size: 9pt)[marked_critical.py] checks the minors and the sample lift through degree eleven.

== Choosing a scale
At the midpoint put $r=exp(-2s)$. The ordinary orders and their sum have colengths depending only on subset size. The sum has Smith list $(0,1,1,1)$. Thus the distance on page~287 of the foundation paper equals $4(sqrt(1+3r)-1-r)$ by the uniform optimizer. It reaches $1/3$ at $r=5/12$ by differentiation. A threshold of $1/6$ distinguishes this pair from equality if each of the three readings has absolute error below $1/24$.

#pagebreak()
#tag[50   /   THE FOUR-VALUE INVERSE]
= Three answers to one inverse problem
The example on page 47 is part of a classification. Fix four real analytic height germs $h_1<=h_2<=h_3<=h_4$, ordered for small $t>0$, with common value at zero. Require a single central critical point of complex Milnor number four and Hessian corank two, and four simple real points for $t>0$. Remove the nonsingular quadratic part, remembering its inertia. This is the $D_4$ case. Identify families by analytic changes of state coordinates over the parameter. We fix the additive parameter term by prescribing the actual values.

#band[*Four-value inverse.* For distinct height germs there are exactly three real classes after allowing finite ramification. The three index lists, in increasing height order on the positive side, are
$ (0,1,1,1), quad (1,1,1,2), quad (0,1,1,2). $
With permanent ties retain exactly the lists in which each extremum has a unique value. The rules on pages 56–59 determine the least ramification separately for each class and recover every labelled restriction reading.]

More precisely, for $t=tau^L$ with any prescribed positive integer $L$, keep the classes whose required index of ramification divides $L$. They are pairwise inequivalent already over the positive parameter side. Taking $L=12$ suffices for all the classes and for the individual sheets. Page 60 transfers the classification to positive data in one fixed ten-variance model.

== The origin of the ambiguity
At one simple fiber, the four points of a plane cubic have an affine dependence $rho$. Except for a parallelogram the four values have the form
$ h_i=eta+K/rho_i^2. $
The squares obscure the signs that determine which points are saddles. Inverting this formula gives an equation of degree nine over $CC$ with three real solutions for distinct real heights, counting a possible root at infinity. It also gives a constructive choice of the point configuration.

For the classical real $D_4$ Morse counts see Vassiliev [G]. Page 192 treats higher ranks. Here we prescribe the entire functions of the parameter and compare the resulting integral orders. The count by itself cannot decide analytic descent, nor which of the classes a scalar hierarchy will distinguish.

#pagebreak()
#tag[51   /   NORMAL FORM]
= From an analytic family to a cubic
In minimal coordinates the central function starts in degree three after subtracting its constant. Its two quadratic leading derivatives are independent and have no common projective zero. Indeed the special algebra of length four has Hilbert function $(1,2,1)$, since there are at most two quadratic relations. If the quadratics shared a factor, their four linear multiples would span at most three cubic monomials in dimension four. Independence of the quadratics precludes additional cubic relations by cancellation at degree two. This would contradict the length.

Write $D$ for the central homogeneous cubic. It has three distinct projective roots. Over $RR$ it is linearly equivalent to either
$ (x^3+y^3)/3 quad "or" quad x^3/3-x y^2, $
according to whether it has one or three real roots. Indeed a projective map matching the triples compatibly with conjugation is real, and real scalars have cube roots. One may remove all higher central terms by the flow argument of page 20. Explicitly, if they form $R$, then $R in (x,y)^2 (nabla D)$ since the quadratics generate all cubics. Also $nabla R$ is a matrix vanishing at zero times $nabla D$. The segment $D+s R$ therefore admits a trivializing vector field vanishing to second order.

== Keeping the parameters
A basis of the central critical algebra is $1,x,y,Q$, with $Q=x y$ in the first normal form and $Q=x^2+y^2$ in the second. Apply the finite-generation and flow argument on page~285 of the foundation paper. Every family is equivalent over the base to
$ D+a(t)Q+b(t)x+c(t)y+d(t), $
with $a,b,c$ zero at the origin. On complexification both cases have coordinates in which the cubic part is $(X^3+Y^3)/3$ and the quadratic part a multiple of $X Y$. In the second case use constant multiples of $x plus.minus i y$.

The two quadratic derivatives have no common zero at infinity, so the critical scheme has length four on every fiber. In complex coordinates the equations reduce $X^2$ and $Y^2$ to lower degrees, with independent standard monomials $1,X,Y,X Y$. These basis elements also justify the real basis above. They remain a basis over the parameter ring, even at multiple points.

#pagebreak()
#tag[52   /   THE AFFINE RELATION]
= Recovering a cubic from four points
Consider a cubic with four distinct simple critical points. No three are collinear, since two quadratics vanishing at three points on a line vanish along the line. Take the points to
$ (0,0), (1,0), (0,1), (a,b), quad
 rho=(a+b-1,-a,-b,1). $
Here $a b(a+b-1) != 0$. The affine relation $rho$ determines the labelled configuration up to affine equivalence. A parallel pair of opposite edges corresponds to a pair of relation coefficients summing to zero.

Up to addition of a constant, stationarity at the first three points forces
$ F=A(x^3/3-x^2/2)+B(y^3/3-y^2/2)+C x y (x+y-1). $
The fourth point requires
$ A a(a-1)=-C b(2a+b-1), quad
 B b(b-1)=-C a(a+2b-1). $
With no parallel pair take $C=1$ initially. Then $a,b != 1$, $a+b != 0$, and the first Hessian determinant is
$ A B-1=frac(2(a+b)(a+b-1),(a-1)(b-1)). $
Thus the two partials are independent quadratics through the four points. They have no common component, since a common line would contain at least three points or the quadratics would be proportional. They already meet in four distinct points, so all are simple and there is no intersection at infinity.

#band[Direct substitution, with $J_i$ the Hessian determinants, gives
$ rho_i J_i=rho_1 J_1, quad
 F_i-F_1=frac(a b(a+b-1)^2,6(a-1)(b-1))
 (rho_i^(-2)-rho_1^(-2)). $
Restoring the scale and constant gives the formula on page 50.]

If a parallel pair exists, relabel so $a=1$. Unless $b=plus.minus 1$, the equations force $C=B=0$, which is impossible. For $b=plus.minus 1$ the points form a parallelogram. Use the unit square and $C=0$. Then $A B != 0$ and the values are additive across the square, with equal sums on opposite diagonals. The two opposite pairs have opposite determinant signs.

#pagebreak()
#tag[53   /   REAL INVERSION]
= Solving for the missing scalar
First take four distinct real heights. In the nonparallel case the offset $eta$ lies outside their interval. Suppose $eta<h_1$ and put $r_i=(h_i-eta)^(-1/2)$, in decreasing order. Up to simultaneous reversal, the relation must be one of
$ r_1=r_2+r_3+r_4, quad r_1-r_2=r_3-r_4. $
In the first equation divide by $r_1$. The right side decreases strictly from three to zero as $eta$ increases from $-infinity$ to $h_1$. There is exactly one solution.

For the second equation the ratio of the two differences increases strictly from $(h_2-h_1)/(h_4-h_3)$ to infinity. Indeed each difference is half the integral of $(x-eta)^(-3/2)$ on its interval. The logarithmic derivative is a weighted average of $3/(2(x-eta))$, larger on the left. Thus this solution exists precisely when the first gap is smaller than the last. Reverse the heights and negate to treat $eta>h_4$.

If the two outer gaps are equal the missing solution is the parallelogram, with labels one and four opposite. No other parallelogram can give these values. All solutions obtained this way are realizable by page 52, since the scale and constant there are free and no two unequal magnitudes cancel.

== Assigning the indices
A cubic restricted to a line segment between stationary points has derivative of degree at most two vanishing at both ends. If one end is a nondegenerate extremum the restriction is strictly monotone between them. Therefore a minimum is uniquely lowest and a maximum uniquely highest. In particular there cannot be three extrema. The determinant relation on page 52 then makes the singleton in the first equation the only extremum. The two-against-two case has both extrema.

The same arguments allow ties. A singleton extremum requires a strict gap at its end. The second equation requires both outer gaps positive, and permits $h_2=h_3$. In that case the two equal magnitudes have the same sign. The square is possible precisely for equal positive outer gaps. A square with an extra equality of adjacent vertices would force $A B=0$. This proves the list on page 50, including impossibility when both extreme values repeat.

#pagebreak()
#tag[54   /   THE DEGREE-NINE EQUATION]
= A projective inverse over the complex field
Assume four distinct complex values and subtract their mean. Write
$ P(z)=product_i (z-h_i)=z^4+p z^2+q z+r. $
#band[The affine chart of the equation for the centered offset is
$ (2 P P''-(P')^2)^2-64 P^3=0. $
It has nine simple projective solutions when counted as a binary form of degree nine. Each gives exactly one affine class of cubics with the specified values.]

*Proof.* For finite $z$ outside the four roots choose square roots $u_i$ of $1/(z-h_i)$. There is a signed sum equal to zero exactly when
$ ((sum_i u_i^2)^2-4sum_(i<j) u_i^2 u_j^2)^2=64 product_i u_i^2. $
Indeed subtract the two squared pair sums and square again, or expand the product of all eight signed sums with the first sign fixed. Substitute the logarithmic derivative of $P$ and clear denominators. No root of $P$ solves the resulting equation.

At a solution the sign pattern is unique up to reversal. Two different ones would give a vanishing proper subsum and hence a pair of equal heights. The derivative of the vanishing signed sum is proportional to the sum of the cubes of its signed entries. For four numbers of sum zero this is minus three times the product of the three pair sums among the first three, hence nonzero. Thus every finite root is simple.

The leading terms are $64q z^9+48(4r-p^2)z^8$. If $q=0$, the heights are opposite pairs and $4r != p^2$. The one root at infinity accounts for the square of page 52. Finite solutions give the relation $rho$ and then the unique scale and additive constant. For real data a conjugation-invariant relation can be rescaled to a real vector by uniqueness. Its inverse squares force the finite offset outside the interval. Page 53 counts all real solutions. #h(1fr) □

In the complex normal form each class gives $18$ coefficient choices. The homogeneous cubic admits six projective permutations of its roots and three scalar lifts of each. Translation removes the two pure quadratic terms uniquely. The action on a fiber with distinct values is free, since a symmetry fixes all four points. Thus $9 dot 18=162$, in agreement with the classical Lyashko–Looijenga degree [H].

#pagebreak()
#tag[55   /   NORMALIZING THE SCALE]
= Why the cubic extends across the origin
Return to the analytic height germs of page 50. Up to finite ramification the real constructions on pages 52–53 give cubics over the field of convergent real Puiseux series. Indeed the sign equations are algebraic and determine isolated choices. The square requires no inversion. For algebraic branches one can remove repeated factors over the meromorphic field, avoid the discriminant on a punctured disk, and kill the finite monodromy by a power substitution. The monic root bound gives at most poles. Choose the branches real on the positive side. The same argument applies when normalizing the leading cubic by its three roots and a scalar cube root.

In the complex coordinates of page 51 write
$ F=(X^3+Y^3)/3+a X Y+b X+c Y+d. $
The homogeneous part is fixed. Let $w=min(v(a),v(b)/2,v(c)/2)$ in units of $t$ and substitute $(X,Y)=t^w (U,V)$. Divide $F-d$ by $t^(3w)$. The new coefficients are integral and at least one is a unit. All critical coordinates of the scaled family are integral by finiteness.

#band[*Scale lemma.* Put $r=min_(i<j) v(h_i-h_j)$, taking $v(0)=+infinity$. Then $w=r/3$. In particular the constructed normalized cubic is analytic after a finite power substitution and has the required central singularity.]

*Proof.* It suffices to show that the limiting scaled cubic has at least two distinct critical values. Use $a,b,c$ temporarily for its coefficients. If $a=0$, independent square roots in $X^2=-b$, $Y^2=-c$ give the assertion. If $a != 0$, eliminate $Y=-(X^2+b)/a$. The remaining equation is
$ W(X)=(X^2+b)^2+a^2 (a X+c)=0. $
The derivative of the substituted function is divisible by $W$. Thus at each root of multiplicity $m$ its difference from the value there vanishes through order $m$. If all values agreed the function would be constant modulo $W$. Yet its class in the critical algebra is $(a X Y+2b X+2c Y)/3$ up to a constant, contradicting the basis on page 51. This proves the lemma since the four points specialize with multiplicity. The original constant term also extends by evaluating at one critical point. #h(1fr) □

#pagebreak()
#tag[56   /   DESCENT RULE]
= Computing the required ramification
Fix one admissible list from page 50. All numbers below are orders in units of $t$. Put
$ g_j=v(h_(j+1)-h_j), quad r=min_j g_j, quad d=r/3. $
Break the labels into consecutive groups by cutting wherever $g_j=r$. These are the equal-value groups of the scaled limit. Start with extra contacts $c_(i j)=0$ for every pair and a list of required exponents containing $d$.

== Only groups containing an extremum can collide
Ignore singleton groups and groups containing only saddles. For a remaining group read from its extremum inward, reversing the labels at the upper end.

+ *Pair.* For a first gap of order $A$, set its extra contact to $(A-r)/3$. Require this exponent.
+ *Triple.* Let the gap orders in this order be $A,B$. Put
  $ u=min(A,B), quad e=(u-r)/4, quad f=e+(A-u)/3. $
  Set all three extra contacts to $e$ and change that of the first pair to $f$. Require $e,f$ for separate analytic sheets. For an analytic potential alone the same rule applies except when $B=+infinity$, in which case require only $2e$ from this group.

#band[The least ramification is the least common multiple of the denominators of the required exponents. In particular both answers divide twelve. The contact of points $i,j$ is $d+c_(i j)$.]

The denominator for the potential can be twelve already for gap orders $(2,2,1)$ and the first list on page 50. The base depth is $1/3$, and an additional depth $1/4$ is needed. For $(5,+infinity,3)$ and the same list the potential is analytic over the original base while its sheets need a square root. The two saddle heights in the triple are identical as analytic functions.

We prove the rule on pages 57–58. If a potential exists after $t=tau^L$, the scale lemma gives $L d$ integral. Indeed in analytic normal form $L w$ is half-integral, whereas $3L w=L r$ is integral. Thus we may carry out the scaling over the very base on which we are testing existence.

#pagebreak()
#tag[57   /   WHICH POINTS MEET]
= The local collision types
Work in the scaled cubic of page 55. Distinct limiting points give independent local critical algebras. Every limiting point is real, being a limit of real points, and the local multiplicity equals the number approaching it. This follows by the finite free decomposition near disjoint points, or by conservation of local intersection multiplicity.

Two points approaching the same point must have the same limiting value. A group of saddles cannot contain a collision. At any such limiting critical point all colliding determinants would be negative and tend to zero. The sum of their reciprocals in that neighborhood stays bounded by the local residue pairing, a contradiction.

== A group containing an extremum
Let $p$ be the limit of its extremum. The Hessian there is semidefinite. If a different point $q$ had the same limiting critical value, the cubic along $p q$ would be constant. Indeed its derivative has both endpoints as roots and zero integral. Thus $q-p$ is a kernel direction by semidefiniteness.

The Hessian cannot have rank zero. The Taylor expansion would then be a homogeneous cubic plus a constant, with no second critical point. In rank one use coordinates $(x,y)$ with the line as $y=0$. After subtracting the constant the function has the form
$ lambda y^2/2 + a x^2 y+b x y^2+c y^3. $
Here $a != 0$, since otherwise the line would be critical. On the line the $y$-partial is $a x^2$. It cannot vanish at a second point. This proves that the entire group meets at $p$.

A proper collision is therefore of size two or three and has Hessian corank one. Remove the nonsingular square and use the univariate normal form with derivative monic up to sign, of degree equal to the local length, with the next-to-leading coefficient zero. This follows by rescaling the leading univariate term by an analytic root of a unit and applying the flow argument on page~285 of the foundation paper to the classes $1,x,dots,x^(m-1)$ at length $m$. On a real split fiber the critical points in a triple alternate in index, with the extremum in the middle. The two outer points are the two saddles.

#pagebreak()
#tag[58   /   PROOF OF DESCENT]
= Lifting the separate collisions together
For a pair of univariate roots at distance $l$ the absolute height gap is $l^3/6$. For a triple let $l<=m$ be the adjacent distances, one on each side of the middle extremum. Integrating the monic cubic derivative gives the two absolute differences from the middle height
$ l^3 (l+2m)/12, quad m^3 (m+2l)/12. $
They have scaled orders $A-r$ and $u-r$ on page 56. This proves the asserted contacts. A coordinate change with invertible state derivative preserves the order of a point difference, since both it and its inverse preserve coordinate congruences.

== Necessity and sufficiency locally
Distinct critical heights label the points inside a cluster. If the potential is analytic, each uniquely labelled point is analytic by trivial monodromy and boundedness. Conversely the ratio of the two displayed gaps is $z^3 (z+2)/(1+2z)$, $z=l/m$. It has positive derivative for $z>0$ and is a cube times a positive unit at zero. Invert it, then extract the fourth root for $m$. These operations give analytic distances when the specified orders are integral, by taking analytic roots of the remaining positive units. Center the roots to sum zero, integrate the derivative with the required sign and prescribe the additive term. The pair case is immediate.

For a permanent tie of the two outer heights the distances agree. The centered roots are $-m,0,m$. The derivative is $plus.minus x(x^2-m^2)$, so the potential needs exactly $m^2$ analytic. Individual roots need $m$ analytic. This gives the two different tests.

== A single cubic realizes the local lifts
Vary the four coefficients of $1,x,y,Q$ near the scaled limiting real cubic. The map to all local normal-form parameters, including constants, is analytic by the same flow argument. Its derivative is restriction of these four functions to the direct sum of the local critical algebras, expressed in the chosen bases. Differentiation kills the infinitesimal coordinate changes there. This derivative is invertible by page 51 and the Chinese remainder theorem. Apply local analytic inversion, choosing the original side and order of the Puiseux lifts. Undoing the scaling preserves analyticity since the cubic part is fixed and lower terms gain nonnegative powers. This proves the rule.

#pagebreak()
#tag[59   /   THE EVALUATION TABLE]
= Which classes can the scalars tell apart?
Two solutions of the same class are analytically equivalent over any common base of existence. Normalize both by page 51. Their affine match on a Puiseux extension follows from pages 52–53, with equal saddle labels permuted if necessary. Its linear part matches fixed homogeneous cubics. There are only finitely many such maps, so it is constant. Its translation extends analytically on the original common base, since it matches the means of the critical coordinates, which are traces divided by four. This proves uniqueness over the base.

#band[For $S$ among the four labels, $m=abs(S)$, let $b=(0,0,1,2,4)$ indexed from zero. Then
$ delta(S)=b_m d+sum_(i<j, i comma j in S) c_(i j). $
The Hessian order at $i$ is $2d+sum_(j!=i)c_(i j)$. Thus every ordinary and centered restriction reading follows from the descent rule.]

*Proof.* In scaled coordinates split the limiting groups into local factors. The local orders of the colliding factors are univariate, so the Vandermonde formula gives the sum of extra contacts, and differentiation gives the incident sum at a point. Undoing the scaling multiplies the four evaluation rows of the basis on page 51 by powers with exponents $0,d,d,2d$. It adds $4d$ to the full colength and $2d$ to each Hessian determinant order. Pairs use the order of the coordinate difference. Triples follow by deleting the complementary point and subtracting its Hessian order, by the conductor formula on page~114 of the foundation paper. #h(1fr) □

For distinct germs, after a common splitting the number of different scalar tables is one plus the number of outer gap orders strictly greater than $r$. Indeed an extra contact at an end occurs exactly when that end is an extremum and its gap has higher order. If only one end has higher order, only that choice is detected. If both do, the two groups are disjoint and the three possibilities separate.

On the negative side of a split analytic base, reverse the determinant sign exactly at the sheets with odd integral Hessian order in that base. The positive determinants indicate extrema. The ordering of actual heights distinguishes minimum from maximum by the segment argument. Restore the known extra quadratic inertia last.

#pagebreak()
#tag[60   /   STATISTICAL REALIZATION]
= All three classes in the same model
The inverse just proved is intrinsic to a critical point with two residual variables and Milnor number four. It has an exact statistical realization in the ten-variance model on page 22.

#band[Every admissible class for the given parameter disk occurs in that fixed model with strictly positive analytic samples, up to the additional positive scale square and a common additive parameter function. With sample normalization released one may match all four numerical values exactly, including the common term.]

*Proof.* Take the normal cubic on page 51. First make its coefficients small by a fixed linear contraction of the state coordinates. This preserves all values. Use the ten-node jet criterion to give the profile this very cubic as its central jet. The higher terms can be removed analytically by page 51. Weight derivatives on the mass-one hyperplane span the nonconstant jets through degree three by page 18. Together with one they therefore span the central critical algebra, which has no terms beyond degree two in its maximal-ideal filtration.

Apply the unfolding argument on page 21 to the given family, using this central coordinate change. There is no need to rescale the objective because we contracted the state coordinates at the start. This gives strictly positive weights and the desired family up to an additive term and the scale square. Multiplying every sample by $exp(b(t))$ adds $b(t)$ to the profiled negative log likelihood on page 18, so one can choose the missing common term. #h(1fr) □

== What has been classified
The three classes refer to right equivalence of local shape potentials over a fixed base. Different sample paths can realize the same class. The construction uses no external placement rules. The integral order and the restrictions on page 59 describe the corresponding observations. A given sample path still has to satisfy the hypotheses on page 50 for this inverse to apply.

[G] V. A. Vassiliev, #link("https://journalofsing.org/volume27/vassiliev.pdf#page=5")[*Complements of caustics of real function singularities*], §§2.2–2.3 for the real Morse counts of the two even $D$ types.

[H] C. Hertling, #link("https://indico.sissa.it/event/41/contributions/712/attachments/295/385/Hertling-Dubrovin-2021.pdf#page=19")[*The universal unfolding is an atlas of Stokes data for the simple and the simple elliptic singularities*], slide 19, for the classical covering degree. The calculation on page 54 is an explicit inverse in affine classes.

#pagebreak()
#tag[61   /   THE SAME STATIONARY ORDER]
= Three orders, one space of heights
Assume the four heights differ first in degree three. Write them up to a common term as $t^3 q_i+O(t^4)$ with $q_1<q_2<q_3<q_4$. Suppose $q_2-q_1 != q_4-q_3$. These conditions hold, for example, for $q=(0,1,3,7)$. The three answers are already analytic without ramification. Let $O$ be the real analytic base ring.

#band[*A common differential kernel.* The three distinct labelled critical orders in $O^4$ share the same stationary height order of Theorem O,
$ P=O bold(1)+t^3 O q+t^4 O^4. $
Their absolute alternating counts are two, two and zero. Thus even the entire algebra $P$ and the marked height vector, together with the ordinary and centered scalar hierarchies of the critical order, do not suffice.]

*Proof.* After scaling, the limiting points are all distinct. Page 53 gives three nonparallel configurations whose relations $rho$ are different even up to scaling. In each case write $H=rho^⊥$. The original order is exactly $O bold(1)+t H+t^2 O^4$ as on page 23, using $H$ over the residue field. It is therefore the same order as the one obtained by keeping the directions fixed. The stationary order is intrinsic, so compute it on these four straight lines.

Take Taylor terms in total degree in the two state variables and $t$. On inserting the four fixed directions multiplied by $t$, each homogeneous term gives a polynomial on the directions stationary at all four, of degree at most that total degree. Up through degree two such a polynomial is constant, since its affine derivatives vanish at four points spanning the plane. In degree three the only possibilities modulo constants are multiples of the cubic on page 52. Conversely that cubic lifts by homogenization. All orders at least four are available by the bound on page~295 of the foundation paper, since the ordinary conductors are two and the largest Jacobian Smith exponent is one. This proves the claim. #h(1fr) □

In fact the higher orders $P_s$ for $s>=2$ also agree, by page~394 of the foundation paper. To apply its proof directly here, the three affine Hessian entries are independent for either cubic normal form on page 51 when the mixed parameter $a$ is nonzero. It is nonzero outside the parallelogram. The three pairwise distances are equal at every placement and scale, since any two distinct hyperplanes span the entire first-order space. The midpoint formula and the noise tolerance on page 49 apply to every pair.

#pagebreak()
#tag[62   /   READING THE INVERSE]
= Four worked patterns
Write a class by its set of extremum labels, $1$ for the minimum, $4$ for the maximum and $14$ for both. In the table, $L$ is the least ramification for the potential, $L'$ that for the individual points, and $delta$ uses the original units. A dash in the gaps denotes an identical pair of height germs.

#table(columns: (24%, 15%, 16%, 14%, 31%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Gap orders], [Class], [$(L,L')$], [$delta$], [Extra contacts],
 [$(3,3,3)$], [all], [$(1,1)$], [4], [none],
 [$(6,3,6)$], [1], [$(1,1)$], [5], [$c_(12)=1$],
 [$(6,3,6)$], [4], [$(1,1)$], [5], [$c_(34)=1$],
 [$(6,3,6)$], [14], [$(1,1)$], [6], [both of these],
 [$(2,2,1)$], [1, 14], [$(12,12)$], [$25/12$], [$1/4$ within $123$],
 [$(2,2,1)$], [4], [$(3,3)$], [$4/3$], [none],
 [$(5,"–",3)$], [1, 14], [$(1,2)$], [$11/2$], [$1/2$ within $123$],
 [$(5,"–",3)$], [4], [$(1,1)$], [4], [none])

In the second pattern the first two classes have the same full colength, yet pairs distinguish them. In the last pattern the two equal saddle heights cannot label the points individually. An analytic potential with those values can have nonreal points on the opposite side. The separate sheet test records this distinction.

== Reproducible checks
The script #text(font: "DejaVu Sans Mono", size: 9pt)[four_heights.py] evaluates the rules, returns every projected colength and forms the inverse polynomial. Its companion #text(font: "DejaVu Sans Mono", size: 9pt)[check_four_heights.py] checks the affine cubic identities symbolically and counts roots by exact arithmetic for $125$ height quadruples. It also checks parameter reversal on $3000$ classes from ordered gap exponents between one and ten.

For a separate test the script constructs $204$ rational families from the slopes of the three other critical points seen from a fourth. It computes the gradient, Jacobian and the entire colength table from coordinates. These checks use no numerical tolerance. The existence and classification for general analytic germs use the proofs on pages 51–59.

#pagebreak()
#part[VI   /   Sharp model sizes and simple types][63   /   MINIMUM MODEL SIZE]
= How many variances does a singularity need? <sizes>
Ten entries on page 22 control the entire cubic jet. The inverse problem of page 50 only needs control up to analytic changes of coordinates. That distinction changes the minimum. We allow linear spaces of diagonal covariance matrices, strictly positive samples and an interior critical point. Count the number $n$ of diagonal entries. Remove nonsingular squares and allow positive rescaling and an additive parameter function, as on page 17.

#band[*Size theorem.* In the table, $D_m^sigma$ denotes the real residual form $x y^2+sigma x^(m-1)$ with $sigma=plus.minus 1$. The numbers are sharp for a local realization and also for realizing arbitrary analytic unfoldings of the indicated forms.]

#table(columns: (57%, 14%, 29%), stroke: none, inset: 6pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Required forms], [Least $n$], [Central location],
 [$D_4^-$], [4], [fixed],
 [$D_4^+$], [5], [fixed],
 [Both $D_4$ forms in one model], [5], [may change],
 [Both $D_4$ forms in one model], [6], [same point],
 [$D_5^+$], [5], [fixed],
 [$D_5^-$], [6], [fixed],
 [Either $D_6$ form or both in one model], [6], [may change])

For a single form, a fixed center can always be taken at the identity by diagonal division, with real coefficients permitted. The joint constructions below use rational models. In fact *one* rational model of size six realizes all six forms, at different centers as needed. All constructions add just the positive scale square.

The small lower bounds use the geometry of the sample moments. The last two use a sharp quartic inequality with an exact finite computation in its proof. Pages 68–72 give the reduction, certificate and exceptional cases. Page 73 gives two gradient families with the same integral order and the same ordered determinant signs for which the minimum sizes are five and six.

#pagebreak()
#tag[64   /   MOMENTS AT A CENTER]
= A quadrature identity forced by corank
Divide variances and samples componentwise by the variances at the critical point. This changes the objective by a constant. The transformed linear space contains the all-ones vector. Split off this scale as on page 18, choosing the shape columns to have sum zero. Their rows $v_i$ span the shape space affinely. Write $l_i=v_i dot x$, $M$ for averaging over the nodes with their multiplicities, and $w_i$ for normalized weights, so the transformed samples equal $n w_i$ at the central scale one.

Consider a three-dimensional model with two shape coordinates and zero shape Hessian. Put $lambda_i=2w_i-1/n$ and $L(p)=sum_i lambda_i p(v_i)$. Expansion of the profile at a critical point gives
#band[$ L(p)=p(0) quad (deg p<=2), quad lambda_i> -1/n. $
Conversely this identity and the strict bound give such a positive critical sample. With $l$ the column of linear forms, the cubic and quartic parts of the profile are
$ F_3=-(M(l^3)+3L(l^3))/6, quad
 F_4=M(l^4)/4+L(l^4)/2-M(l^2)^2/8. $]
Here $M$ and $L$ act in the node argument. Indeed the linear moment vanishes, the weighted second moment equals half the uniform one, and the logarithm subtracts half the square of the quadratic term at degree four.

== Why this covers the lower bounds
For $n<=5$, a model of dimension greater than three is either the full space with nonsingular Hessian or a hyperplane. At a hyperplane center the Hessian before restriction is diagonal with entries $2s_i-1$ for the transformed samples $s_i$. A normal is proportional to $bold(1)-s$ unless this vanishes, which gives a positive Hessian. If the diagonal matrix is invertible, restriction has nullity at most one.

Otherwise each zero position has the same nonzero normal component. A kernel vector of the restriction must therefore lie in the diagonal kernel and sum to zero there. Corank two forces exactly three zero entries. On this two-plane the cubic is a nonzero multiple of the sum of three cubes with sum of arguments zero, hence splits into three distinct real lines. Only $D_4^-$ from the table is possible. Dimension below three cannot give two residual variables after the scale square.

#pagebreak()
#tag[65   /   QUADRATIC INTERPOLATION]
= Why a fixed center costs more
Combine equal nodes, retaining their multiplicities for $M$ and aggregating the weights of $L$. At most five distinct nodes are under consideration. No four are collinear. Otherwise a linear function vanishing on their line and equal to one on the fifth has uniform mean $1/5$, hence that value at zero. It agrees with its square on all nodes but not at zero, contradicting page 64.

Each remaining node can be separated from the others by a polynomial of degree at most two. Pair the other points into at most two groups whose joining lines miss the chosen node. This is possible since at most two of the others are on any line through that node. For singletons choose a line missing the node. Multiply the line equations. Hence $L$ is unique at a fixed center, and so is the cubic.

== At most four entries
If zero were absent from the support, the same separation would work for zero and the at most four nodes, contradicting the evaluation identity. Indeed three nodes on a line through zero force the last one onto it by the zero mean. A centered spanning triangle cannot have a vertex at zero. Thus when $n=4$ the nodes must be zero and a triangle with sum zero. The weights of $L$ are concentrated at zero. The cubic is a nonzero multiple of the product of the three nonzero linear forms, all distinct up to scale. For $n<=3$ no such configuration exists.

This proves the lower bounds for $D_4$. The cubic type is invariant under analytic changes of coordinates, since the Hessian vanishes in the residual variables. For a fixed center with at most five entries, varying positive samples cannot switch between the two types.

== Attaining four
Use zero and the nodes $(1,0),(0,1),(-1,-1)$ with $L$ concentrated at zero. Set $w_i=(lambda_i+1/4)/2$. The weight directions give both linear forms and the sum of the three squared forms in the central critical algebra. Indeed the direction increasing all three triangle weights equally against the zero node has vanishing linear term. The quadratic is independent of the derivatives of $x y(x+y)$, as coefficient comparison shows. Thus weight directions and constants span the algebra. The lifting argument on page 21 realizes every analytic unfolding of $D_4^-$.

#pagebreak()
#tag[66   /   TWO FAMILIES OF MODELS]
= A line of nodes and a reflected pair
Use $n-2$ line nodes $(a_i,0)$ and a pair $(c,plus.minus 1)$, where $2c=-sum a_i$. The five-entry model uses $(-1,0,2)$ on the line and the six-entry model uses $(-2,-1,1,3)$. Vary the central variances as $1+u a_i$ and $1+u c$ on the pair. After the division on page 64, replace each first coordinate $z$ by $z/(1+u z)$ and subtract the mean of the resulting list. Denote the new line coordinates by $b_i$ and the repeated first coordinate by $p$. Rescale the second column to restore $plus.minus 1$.

Use $L$ supported on the line, determined by
$ sum_i lambda_i b_i^j=cases(1 & quad j=0, 0 & quad j=1,2,
 -M(z^3)/3 & quad j=3 " for six entries only".) $
Here $M(z^j)$ averages the new first coordinates. These are square Vandermonde systems. Set $w_i=(1/n+lambda_i)/2$, taking $lambda=0$ off the line. The original data are $n w_i$ times the chosen central variances.

The profile is even in $y$. Its cubic is $A x^3+B x y^2$, where
$ A=-M(z^3)/6-L(z^3)/2, quad B=-p/n. $
The fourth and fifth coefficients along $y=0$ when $A=0$ are
$ C=M(z^4)/4+L(z^4)/2-M(z^2)^2/8,  E=-3M(z^5)/10-L(z^5)/2+M(z^2)M(z^3)/6. $

== Identifying the higher types
Write the profile as $f(x,z)$ with $z=y^2$. When $B != 0$ and the axis order is $d>=3$, $f$ has nondegenerate quadratic part $B x z+gamma z^2$. Its zero set has a branch $x=phi(z)$ by the analytic Morse lemma. In $X=x-phi(z)$ it factors as
$ X(f(X,0)/X+z V(X,z)), quad V(0,0)=B. $
A univariate change normalizes the first term of the product to a signed $d$th power. A real unit rescaling of $y$ then normalizes the mixed term, reflecting $X$ if needed. This gives $D_(d+1)$ with the sign of $C$ for $d=4$ and the sign of $B E$ for $d=5$.

#pagebreak()
#tag[67   /   EXACT CENTRAL SAMPLES]
= A single six-entry realization
All signs and simple zeros in this table can be checked by clearing the rational functions on page 66 and counting roots of the numerators and denominators by Sturm sequences. The script #text(font: "DejaVu Sans Mono", size: 9pt)[minimal_models.py] does this over $QQ$, including strict positivity of every variance and weight. Throughout these intervals $B>0$.

#table(columns: (15%, 30%, 55%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [$n$], [Interval of $u$], [Coefficient tests],
 [5], [$[0,1/3]$], [$A(0)<0<A(1/3)$. One simple zero in $(1/8,1/6)$, with $C>0$ there.],
 [6], [$[-1/36,0]$], [$A=0$. One simple zero of $C$ with $E<0$. At the endpoints $C$ is positive then negative.],
 [6], [$[7/36,21/100]$], [$A=0$. One simple zero of $C$ with $E>0$.])

For $n=5$, at $u=0$ take $lambda=(0,1,0,0,0)$ and at $u=1/3$ take $(1/9,1,-1/9,0,0)$. These realize both cubic types in one model. For $n=6$ at the identity the four line coefficients are
$ (-47/360,119/192,169/288,-73/960), quad C=-259/1152. $
Changing the third moment of $L$ by $plus.minus 1/100$ while preserving the first three equations keeps every sample positive and gives both cubic types at the same center.

== Why these samples lift all unfoldings
For axis order $d$ the central critical algebra has basis $1,x,dots,x^(d-1),y$. Indeed the first derivative gives $y^2$ equal to a unit times $x^(d-1)$, and the second then gives $x y=0$, hence $x^d=0$. The normal form verifies the length.

Line-weight directions supply the powers through $x^(n-3)$ up to the available degree by the Vandermonde matrix, using the reciprocal series on page 18. The common denominator $S_w$ is a unit and the off-line difference supplies $y$. For $d=n-1$ one final power is needed. Vary $u$ along the displayed samples. The derivative of the profile modulo the gradient and constants is a nonzero multiple of $x^(d-1)$ by the simple zero of $A$ or $C$. All mixed terms vanish in this quotient. Motion of the coordinate chart contributes only derivatives, so this class is supplied by the sample directions. Apply page 21.

#pagebreak()
#tag[68   /   THE QUARTIC OBSTRUCTION]
= A sign imposed by five variances
Use the two-dimensional shape chart on page 64 with $n=5$. For a nonzero shape direction let $Z$ be the vector of the five corresponding linear evaluations. Assume it is a singular direction of the homogeneous cubic $F_3$. This means $(M+3L)(Z^2 W)=0$ for every linear evaluation $W$.

#band[*Quartic inequality.* At such a direction the fourth coefficient satisfies
$ F_4 (Z) >= M(Z^2)^2/64>0. $
The constant is sharp. This includes repeated nodes and singular conics. The proof for a smooth conic uses the exact calculation on page 70.]

Here $F_4 (Z)$ abbreviates evaluation on the specified direction. The sign at a singular cubic direction is invariant under analytic changes in minimal coordinates. A quadratic change can only add the derivative of the cubic applied to its quadratic correction, which vanishes in that direction. Therefore neither the negative fourth power of $D_5^-$ nor the vanishing fourth power of $D_6$ is possible. Together with pages 64–67 this proves the size theorem once the inequality is established.

== Reduction to a conic
If a node is zero, $L$ is evaluation at that node by uniqueness on page 65. The inequality follows from $M(Z^4)>=M(Z^2)^2$. If zero is absent, at least five distinct nodes are needed. Indeed with at most four distinct nodes the separation argument for zero works unless a line through zero contains three distinct nodes. That would leave only one distinct node off the line, impossible by centering even with repetitions.

The five independent quadratic evaluations leave a unique conic through the five nodes. It also passes through zero by the identity for $L$. Its quadratic part is indefinite since its uniform mean is zero and the nodes span the plane. After a real linear change its equation is $X Y+a X+b Y=0$. For $a b != 0$, scale coordinates to give $X Y=-X-Y$. Otherwise there are two lines, treated on page 72.

In the smooth case write the five points as $(X_i,Y_i)=(x_i-1,1/x_i-1)$, so $sum x_i=sum 1/x_i=5$. They are distinct, with no $x_i=0$ or $1$.

#pagebreak()
#tag[69   /   THE SMOOTH CONIC]
= Elimination to two real parameters
Write $s=M(X^2)$, $t=M(Y^2)$ and $r=product_i x_i$. In this calculation $t$ denotes a moment. The monic polynomial of the five numbers is
$ P(x)=x^5-5x^4+(10-5s/2)x^3-r(10-5t/2)x^2+5r x-r. $
Let a prime on a moment exchange $s,t$ and replace $r$ by $1/r$. Newton identities give
$ T=M(X^3)=-3(r t-4r-3s+4)/2,  U=M(X^4)=-(8r t-24r-5s^2-12s+24)/2. $
Compute the signed functional on a Laurent polynomial $f(x)$ by reducing $x^2 f$ modulo $P$ and evaluating at one, using the inverse of $x$ modulo $P$ for negative powers. Indeed dividing the remainder by $x^2$ gives powers from $-2$ through two, covered by page 64. In particular $J=L(X^3)=-P(1)$ and $L(X^4)=2J$.

Since $X Y=-X-Y$, neither axis is a singular direction. Set $Z=X+l Y$, $l != 0$. The two cubic derivative equations are
$ T+3J-2l s-l^2 t=0, quad
 l^2 (T'+3J')-s-2l t=0. $
These are linear in $s,t$. Define
$ Delta=3l^4+8l^3 r-22l^2 r+8l r+3r^2,  S=-8l(r-1)(l^3-3l r+2r), quad
 V=8(r-1)(2l^3-3l^2+r). $
Then $Delta s=S$, $Delta t=V$. Page 71 treats $Delta=0$.

== The fourth-order test
Put $m=M(Z^4)$, $b=L(Z^4)$ and $w=M(Z^2)=s+l^2 t$. The conic equation gives
$ m=U+4l(s-T)+6l^2 (s+t)+4l^3 (t-T')+l^4 U',  b=2(1-2l)J+2l^3 (l-2)J'. $
By page 64 the required assertion is $16m+32b-9w^2>=0$. The remaining restriction is that $P$ have five distinct real roots. No sample positivity is needed in this step.

#pagebreak()
#tag[70   /   EXACT SIGN CERTIFICATE]
= Ruling out a negative coefficient
Substitute $s=S/Delta$, $t=V/Delta$. Define the polynomials
$ Q=2Delta P, quad N=r Delta^2 (16m+32b-9w^2). $
Where $r Delta != 0$ a counterexample requires $N/r<0$ and five distinct real roots of $Q$ in $x$. These are open conditions in $(l,r)$. We give a computer-assisted proof with exact rational arithmetic. The complete calculation is #text(font: "DejaVu Sans Mono", size: 9pt)[quartic_obstruction.py].

== Projection
Factor $r(r-1)Delta N "disc"_x Q$ over the rationals, removing multiplicities. The degrees in $(r,l)$ of the six factors are
$ (1,0), (1,0), (2,4), (2,4), (5,12), (10,20). $
Project to the $l$-axis by taking the leading coefficients, discriminants and pairwise resultants in $r$. Include $l(l-1)(l+1)$. The distinct irreducible univariate factors have degrees one seven times, two five times, four once, twelve twice and twenty-two once. There are twenty-five distinct real roots.

Over each complementary interval the real roots in $r$ of the six factors are simple, continuous and disjoint, with fixed order. Leading coefficients do not vanish. Thus the open strips between these graphs are connected. The sign of $N/r$ and the real root count of $Q$ are constant on each strip. A strict counterexample must meet one of the strips since the omitted algebraic sets have empty interior.

#band[*Exact calculation.* Take a rational point between consecutive isolating intervals, also sampling the two unbounded ends. Repeat in $r$ over each chosen $l$. Among $352$ resulting points, $74$ have five real roots and $100$ have negative target. The intersection is empty.]

The script checks the disjoint root enclosures by sign changes and independent Sturm counts on the projection and its fibers. The specialized quintic is tested by exact root counting. This proves the smooth-chart assertion for $Delta != 0$. The projection argument is the open-cell form of cylindrical algebraic decomposition. See [I] for background.

#pagebreak()
#tag[71   /   THE SINGULAR CHART AND EQUALITY]
= Completing the smooth-conic argument
Suppose $Delta=0$. Since $S=V=0$ and $l r != 0$, the case $r != 1$ would force
$ r=3l^2-2l^3, quad 0=l^3-3l r+2r=6l^2 (l-1)^2, $
which is impossible. With $r=1$ the denominator factors as
$ Delta=(l-1)^2 (3l^2+14l+3). $
At $l=1$ the equations give $s=t$, hence $P(1)=0$, already treated. At either other root keep $t>0$ fixed. The equation $t Delta=V$ can be solved for $l$ analytically near $r=1$ because $partial_l Delta != 0$ and $partial_l V=0$ there. On this path $V != 0$ for nearby $r != 1$, since $2l^3-3l^2+1=(l-1)^2 (2l+1) != 0$ at the chosen root.

Recover $s$ from the first cubic equation, whose coefficient of $s$ is $12-2l != 0$. It tends to the original value. For $r != 1$ this is the unique solution on page 69. Having five distinct real roots persists along this small deformation. The inequality therefore extends by continuity.

== Positive data attaining the constant
Take $l=r=-1$ and $s=t=24/11$. The nodes in hyperbola coordinates are $-1$ and the two reciprocal pairs with sums
$ a=3-sqrt(5/11), quad b=3+sqrt(5/11). $
Both sums exceed two. The polynomial is $(x+1)(x^2-a x+1)(x^2-b x+1)$. Give the point $-1$ coefficient $1/45$ in $L$. Give each node of the first pair coefficient $(11+2sqrt(55))/45$ and each of the other pair $(11-2sqrt(55))/45$. All coefficients exceed $-1/5$, and the identities of page 64 follow by substitution and reciprocal symmetry.

The direction $X-Y$ is singular for the cubic. Substitution on page 69 gives $16m+32b-9w^2=0$ with $b$ here denoting the fourth signed moment. Thus the constant is attained with positive samples. The cubic in this example has a triple linear factor. Sharpness concerns the inequality for singular directions.

#pagebreak()
#tag[72   /   TWO LINES]
= The reducible conic
If both lines pass through zero, centering gives two opposite nodes on one axis and three on the other. The two opposite signed coefficients vanish by the first two moments on that axis. On the other axis write $q$ for the product of its three coordinates. Their sum is zero and interpolation gives signed third moment $q$, so the cubic is a nonzero pure cube. Its singular direction is the first axis. There $L(Z^4)=0$ and the assertion follows from the uniform moment inequality.

Otherwise take the lines to be $Y=0$ and $X=1$. There are two or three off-axis points, by centering and page 65. With two, their second coordinates can be scaled to $plus.minus 1$, and their signed coefficients vanish. The three axis coordinates sum to $-2$. Write $z$ for their product and $p$ for their pair sum. Their signed moments are interpolation at zero. The mixed term of the cubic is nonzero and proportional to $x y^2$, with no $x^2 y$ or $y^3$. A singular direction forces its pure $x^3$ term to vanish, giving $p=1-3z$. On that axis
$ F_4=(18z^2+4z+3)/25, quad M(X^2)=(4+6z)/5. $
In fact $8F_4>M(X^2)^2$ since $108z^2-16z+8>0$.

== Three off the axis
The two axis coordinates sum to $-3$, with product $p$. The total signed coefficient off the axis is $h=p/(4+p)$ by interpolation on the three first coordinates. Write $q$ for the product of the three second coordinates and $t=M(Y^2)$. Up to the factor $-1/6$ the cubic is
$ 24(p-1)x^3/5+3t x y^2+(3/5+3h)q y^3. $
For $p=1$ the singular direction gives $8F_4/M(X^2)^2=2$. Otherwise rescale $Y$ to make the singular direction $Z=X+Y$. Then $t=24(1-p)/5$ and $(3/5+3h)q=-2t$. Distinct second coordinates require
$ 4(5t/2)^3-27q^2=frac(-1728p(p-1)^2 (36p^2+13p-24),(3p+2)^2)>0. $
Under this condition and $p<1$, the expression
$ 8F_4/M(Z^2)^2 - 1/8 =
 frac(3(4279p^3-5682p^2-348p+2376),8(3p+2)(13p-18)^2) $
is positive by the univariate sign check in the same script. This exhausts the conics. #h(1fr) □

#pagebreak()
#tag[73   /   WHAT THE ORDER CANNOT DECIDE]
= Identical actions, different minimum sizes
Choose a polynomial $U_t$ with $U_t (0)=0$ and
$ U'_t (x)=4(x-t^2)(x-2t^2)(x-4t^2). $
Consider the two residual families
$ plus.minus F, quad F=x y^2+U_t (x)+t^6 y. $
They have exactly the same gradient ideal and the same Hessian determinants on it. The central forms are $D_5^+$ and $D_5^-$, since one can reflect $x$ in the second. Pages 63–72 show that their minimum numbers of variances are five and six, respectively.

== Real sheets and values
Substitute $(x,y)=(t^2 X,t^3 Y)$ and divide $F$ by $t^8$. The result is $X Y^2+U_1 (X)+t Y$. At zero the critical directions and Hessian determinants of this scaled function are

#table(columns: (36%, 33%, 31%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Direction], [Determinant], [Value],
 [$(1,0)$], [24], [$-37/3$],
 [$(2,0)$], [$-32$], [$-32/3$],
 [$(4,0)$], [192], [$-64/3$],
 [$(0,plus.minus 4sqrt(2))$], [$-128$], [0])

All points lift analytically and exhaust the local algebra of length five. The last two values separate to first order in the scaled function, with derivatives $plus.minus 4sqrt(2)$. For $t>0$ the first and third points are minima for $F$ and maxima for $-F$. The other three are saddles for both. All five original Hessian orders are six. The evaluation basis $1,x,y,x^2,x^3$ has independent leading rows with orders $0,2,3,4,6$. This gives full colength fifteen.

#band[Even the full integral action and all the determinant signs miss this statistical distinction. The signed height mark distinguishes the potentials. The minimum-size obstruction uses the quartic term of the likelihood and the sample moment equations.]

[I] C. W. Brown, #link("https://www.algebra.uni-linz.ac.at/people/mkauers/risc-stuff/issac2013usb/papers/p133-brownA.pdf#page=1")[*Constructing a single open cell in a cylindrical algebraic decomposition*]. The two-variable projection test on page 70 is included in full in the accompanying script.

#pagebreak()
#tag[74   /   THE ENTIRE D SERIES]
= Optimal size for all higher D types
The preceding small models suggest a uniform problem. How many entries does a fixed rational model need to realize both signs of a prescribed $D$ singularity and all small analytic deformations? Now the pencil inverse on page 28 supplies the starting point of a construction in three model dimensions.

#band[*Optimal unfolding theorem.* For every $n>=6$ there exists one rational linear diagonal covariance model with exactly $n$ entries realizing both
$ D_n^plus.minus : quad x y^2 plus.minus x^(n-1) $
and arbitrary analytic unfoldings of either, near positive center points in the model, using strictly positive samples. Allow a change of state coordinates, a common additive parameter term and the positive scale square. No smaller model realizes arbitrary unfoldings of even one of the two forms.]

The same model includes both signs of every $D_j$ with $4<=j<n$. To see this add an arbitrarily small nonzero multiple of $x^(j-1)$ to the normal form. This gives the lower type, by taking a univariate root of the remaining unit and rescaling $y$. A versal unfolding of the lower type occurs by using the corresponding lower monomials as further parameters in the original unfolding.

== Lower bound
The critical algebra has basis $1,x,dots,x^(n-2),y$. Include all the nonconstant basis elements as independent infinitesimal perturbations. Their classes must come from sample variations modulo constants. Coordinate changes contribute state derivatives. Even an allowed overall rescaling contributes no additional direction since the central form belongs to its gradient ideal by the weighted Euler identity.

With $N$ variances the sample has only $N-1$ effective parameters. The diagonal of the observed covariance is sufficient and common scaling changes the profile only by a constant. Consequently $N>=n$. This bound is for unfolding control. Pages 63–73 additionally rule out some individual germs at small sizes.

== The construction
The case $n=6$ was proved on page 67. For $n>=7$ we use $d=n-2$ distinct first coordinates. One is shared by a line node and the two off-axis nodes. We will arrange two different centers in the same model by splitting a double zero of a coefficient of the univariate profile.

#pagebreak()
#tag[75   /   CENTERED PENCIL COEFFICIENTS]
= A single equation for the central point
For distinct first coordinates $a_i$ with positive relative multiplicities $gamma_i$ summing to one, and positive group masses $W_i$ of sum one, use
$ S(z)=sum_i W_i/(1+a_i z), quad
 B(z)=product_i (1+a_i z)^(-gamma_i), quad F=log(S/B). $
These are the one-dimensional functions of page 18. With $d$ distinct coordinates put
$ P(u)=product_i (1+a_i u)^(1-gamma_i), quad
 C_j (u)=frac(P^((j))(u),j! P(u)), $
where the superscript in parentheses denotes differentiation. At center $u$ all $1+a_i u$ must be positive. The new coordinates are $s_i=a_i/(1+a_i u)$.

The numerator of the sum of fractions multiplied by $product_i (1+s_i z)$ is an arbitrary polynomial through degree $d-1$ with constant one if signed masses are allowed. This follows by the Vandermonde matrix, or by evaluating at the poles. With $P(u+z)/P(u)$ in the denominator, the requirement that the profile vanish through degree $d-1$ therefore fixes the numerator to $sum_(j<d) C_j (u) z^j$ and determines the masses as
$ W_i=frac(sum_(j=0)^(d-1)(-1)^j C_j (u) s_i^(d-1-j),product_(l!=i)(s_i-s_l)). $
This formula includes zero coordinates by continuity.

#band[Vanishing through degree $d$ requires exactly $C_d (u)=0$. At such a point the next profile coefficient is $-C_(d+1)(u)$. A simple zero therefore gives axis order $d+1=n-1$, and opposite crossings give opposite signs.]

Centering the first coordinates by their uniform mean with multiplicities changes $z$ by a fractional linear substitution tangent to the identity, since the common factor cancels between $S$ and $B$. Thus it preserves the order and first nonzero coefficient. As in page 66, the off-axis pair can be rescaled in the second coordinate to have slopes $plus.minus 1$.

#pagebreak()
#tag[76   /   RESERVING POSITIVE MASS]
= A symmetric starting pencil
Let $m=2p+1$ be the largest odd integer at most $d$. Thus $m>=5$. Use $m$ groups with multiplicities one except at the middle group, whose multiplicity is $n-2p$, either three or four. Prescribe $2m-3$ critical directions at zero by the pencil theorem on page 28. The solution is symmetric by reflection and uniqueness. Its slopes are zero and $plus.minus a_i$, $0<a_1<dots<a_p=1$. Changing the sign convention on the direction has no effect here. The profile vanishes through degree $2m-3$ with the next coefficient nonzero.

#band[*Central mass.* The mass $W_0$ at zero satisfies $W_0>=1/(2p)>1/n$.]

*Proof.* By the jet matching $S=B$ through degree $2m-3$, the moments of the squared slope with the prescribed sample masses, through degree $2p-1$, have generating series
$ product_(i=1)^p (1-a_i^2 z)^(-1/n). $
Represent these moments by $U V$ with $0<=V<=1$ independent of the arcsine variable $U=sin^2 theta$ for uniform angle $theta$. Indeed take $V$ to be a Dirichlet mean of the numbers $a_i^2$ and zero with parameters $1/n$ and $1/2-p/n$ at zero. Their total is $1/2$. The proof on page 19 with that total gives
$ 𝔼 (1-z V)^(-1/2)=product_i (1-a_i^2 z)^(-1/n). $
The conditional average of $1/(1-z U V)$ is the left integrand, by the binomial series for the even sine moments.

Use the polynomial $R(x)=(1-x) product_(i<p)(1-x/a_i^2)^2$. It has degree $2p-1$, equals one at zero, vanishes at all other squared slopes and is nonnegative on the unit interval. Thus $W_0=𝔼 R(U V)$. For fixed $V$, replace the angle average by the $2p$ angles $pi j/(2p)$ with $0<=j<2p$. This is exact since the frequencies in $2theta$ have magnitude less than $2p$. The term at zero contributes $1/(2p)$ and every other term is nonnegative. #h(1fr) □

#pagebreak()
#tag[77   /   MOVING THE GROUPS]
= Why the moment equations have full rank
For arbitrary positive multiplicity fractions let $mu_k$ be the coefficient of $z^k$ in $B(-z)$. Put
$ E_k=sum_i W_i a_i^k-mu_k, quad k>=1. $
Vanishing through degree $j$ means $E_1=dots=E_j=0$. This also describes a pencil with coincident groups.

#band[*Rank lemma.* At a matching solution with $m$ distinct coordinates, variations of masses and positions of the merged groups give independent differentials of $E_1,dots,E_j$ whenever $j<=2m-3$ and these equations hold.]

*Proof.* A dependence determines a polynomial $f$ of degree at most $j$ by combining the monomials of the corresponding degrees. Mass variations of sum zero force $f$ constant on the nodes. Subtract that constant. To differentiate the target moments, note that $partial_(a_i) B(-z)=gamma_i z B(-z)/(1-a_i z)$. Hence the derivative of the combination in position $a_i$ is
$ W_i f'(a_i)-gamma_i sum_l W_l frac(f(a_i)-f(a_l),a_i-a_l), $
where a repeated argument gives the derivative. This uses moment matching through degree $j-1$. As $f$ vanishes at the nodes the result reduces to
$ (W_i-gamma_i W(a_i)) f'(a_i), $
where $W(a_i)$ denotes the total mass there. For a merged group the coefficient is strictly positive. The polynomial must have a double zero at every distinct node, so it is zero. #h(1fr) □

== Splitting the middle group when needed
The goal is exactly $d$ line coordinates, with one distinguished group of multiplicity three and all other multiplicities one. For $d=m$ the groups on page 76 already have that pattern. If $d=m+1$, split the middle group of four into groups of multiplicities three and one still at zero. Allocate more than $1/n$ but less than $W_0$ to the distinguished group, which is possible by page 76.

In either case $d+1<=2m-3$. The equations through $d+1$ define a smooth local solution manifold by the rank lemma, even before separating the two middle positions. We now choose a point on this manifold with the required strict properties.

#pagebreak()
#tag[78   /   A DOUBLE ZERO]
= Choosing a nonsymmetric solution
Denote the distinguished coordinate by $a_*$ and put $b=a_*-sum_i gamma_i a_i$. On the manifold of page 77 we require all $d$ coordinates distinct, $b != 0$, and $E_(d+2) != 0$. The distinguished mass must stay above $1/n$ and every other mass positive.

For the last moment condition, if $d+2<=2m-3$, its differential is nonzero on the tangent space by the rank lemma. In the remaining case $n=8$, $d+2=2m-2$ and the moment is already nonzero by the exact multiplicity on page 76. In the split case the difference of the two coincident coordinates has nonzero differential on the tangent space. Indeed one may move just one of them and correct the equations using merged variations, which preserve that difference.

== Moving away from the mean
Suppose $d b$ were a linear combination of the constraint differentials. As on page 77 this would give a polynomial $f$ vanishing at the nodes. The coefficient of a common movement of the middle groups forces $f'(0)=1/W_0$. In the split case the movement of the single extra group alone would require
$ (W_"extra"-gamma_"extra" W_0) f'(0)=-gamma_"extra", $
contradicting its strictly positive mass.

In the unsplit case each outer derivative $f'(a_i)$ must be negative. Yet $f$ is a product of the monic node polynomial and a polynomial of degree at most one since $d=m$. At the nodes the derivative of the monic polynomial alternates in sign. On either side with at least three nodes, this would require two sign changes of the linear factor. When $p=2$, the required signs of that factor in order are $-,+,+,+,-$, again impossible.

There is thus a tangent vector avoiding the finitely many proper hyperplanes for the required variations. Follow a small analytic curve tangent to it, preserving the strict mass conditions. We now have $d$ distinct slopes and $b != 0$. Since the profile vanishes through $d+1$ and has a nonzero coefficient of degree $d+2$, the function $C_d (u)$ on page 75 has a double zero at $u=0$ and $C_(d+2)(0) != 0$.

#pagebreak()
#tag[79   /   TWO SIGNS IN ONE MODEL]
= Splitting the zero and lifting the samples
Move any one slope $a_i$ of the configuration on page 78. The derivative of $C_d (0)$ is the coefficient of degree $d-1$ of
$ (1-gamma_i)P(z)/(1+a_i z). $
Replace $P$ through this degree by the numerator on page 75. Using the displayed mass formula there gives
$ (1-gamma_i)(-1)^(d-1) W_i product_(j!=i)(a_i-a_j) != 0. $
Hence for one sign of a small slope change the double zero of $C_d$ splits into two simple real zeros, by solving for the slope as a function of $u$ at a nondegenerate extremum. The conditions persist on an open set of slopes. Choose rational slopes there.

At each zero take the masses on page 75. The sign of the distinguished displacement from the mean is unchanged, the center is positive, and the distinguished group still has mass greater than $1/n$. Realize its three entries by a line node at that first coordinate and a pair there with second slopes $plus.minus 1$. Give each off-axis node mass $1/(2n)$ and leave the balance to the line node. All other nodes are on the line. The resulting cubic has mixed coefficient $-b/n$ in centered coordinates, recalculating $b$ at the new center. The axis coefficients of degree $d+1$ have opposite signs. Thus page 66 gives both real forms of $D_n$.

== Unfolding control at either center
The critical basis is $1,x,dots,x^d,y$. Directional sample derivatives together with constants span the reciprocal functions of the nodes divided by the same unit $S_w$. The $d$ line nodes span independent jets through $x^(d-1)$ by Vandermonde. Subtract the two off-axis reciprocals to get $y$ up to a unit. Their sum minus twice the reciprocal at the distinguished line node gives $y^2$ up to a unit, which supplies the missing $x^d$. Here $x y=0$ and $y^2$ is a nonzero constant multiple of $x^d$ in the critical algebra. Thus the span is full. Apply page 21. This finishes the proof of the optimal unfolding theorem. #h(1fr) □

#pagebreak()
#tag[80   /   A RATIONAL EXAMPLE]
= Seven entries and two opposite signs
Here is an explicit model for page 74. Use five line slopes obtained by dividing the integers
$ -1000949449239, quad -586626929364, quad 500000000,  586626929364, quad 999043587998 $
by $10^12$. At the third slope add the two entries with second coordinates $plus.minus 1$. The centers are the variances $1+u a_i$ with the corresponding multiplicities.

#band[There is one simple zero of $C_5$ in each of
$ 10^(-7)[-11640,-11638], quad 10^(-7)[9117,9119]. $
The first gives $D_7^-$, the second $D_7^+$. The positive sample at each zero is given by the group formula on page 75 and the split on page 79.]

== Exact interval verification
For each rational interval compute $s_i=a_i/(1+u a_i)$ with positive denominator and multiply the series
$ product_i (1+s_i z)^(1-gamma_i) $
through degree $d+1$. The coefficients are $C_j (u)$. Check opposite signs of $C_d$ at the endpoints and a strict sign for $C_(d+1)$ throughout. The identity
$ C'_d=(d+1) C_(d+1)-C_1 C_d $
makes every zero simple with the same crossing orientation, hence unique in the interval. Bound the masses from page 75 on the whole interval. Subtract $1/n$ from the distinguished mass before checking positivity. Finally check the centered displacement and the sign of the axis coefficient after the required reflection.

The script #text(font: "DejaVu Sans Mono", size: 9pt)[d_models.py] verifies both intervals directly, and can also construct further examples. Its search uses high-precision arithmetic to propose rational slopes and brackets. Its verifier recomputes the signs from these inputs alone, with outward-rounded integer interval operations. The search was successful for every size from seven through twenty-four. The general existence argument is independent of the search precision.

== A distinction about the center
Within a given model the central sample and critical covariance can change between the two signs. The normalized weights specify the sample after diagonal division. To obtain the original diagonal data multiply each such weight by $n$ and its center variance.

#pagebreak()
#tag[81   /   THE A SERIES]
= The same method in one variable
Let $A_m$ mean a residual critical point of order $m+1$ in a single state variable. For even $m$ the two signs are equivalent by reflection. For odd $m$ the sign of the first nonconstant term matters. Retain the convention about positive scaling and an additive parameter term.

#band[*Pencil corollary.* For $m>=4$ a single rational pencil with $m$ variances realizes every real form of $A_m$ and its analytic unfoldings. This is the minimum number for unfolding control, even allowing larger linear diagonal models.]

*Proof.* Use $m$ distinct slopes of multiplicity one. By page 28 choose a pencil with a critical point of multiplicity exactly $m+1$ at zero, possible since $m+1<=2m-3$. Prescribe any remaining critical directions away from zero. The profile has first nonzero term of degree $m+2$ and all masses are positive.

Use page 75 with $d=m$. The coefficient $C_m (u)$ has a double zero. The nonzero slope derivative on page 79 gives nearby rational slopes with two simple real zeros, opposite leading signs and positive masses. Now all $m$ slopes are distinct and the Vandermonde matrix gives all jets through degree $m-1$, which suffice for the critical quotient. Apply the flow argument of page 21. The lower bound is the same parameter count as on page 74. #h(1fr) □

== Small residual orders
For $A_2$ three entries suffice. Take slopes $(-4/3,-1/3,5/3)$ and masses $(2/27,13/18,11/54)$. The first nonzero term is $-40 x^3/81$. For the positive $A_3$ use slopes $(-1,0,1)$ and masses $(1/6,2/3,1/6)$, giving $x^4/9$ first. Both span the required quotient. A two-entry pencil has at most one simple critical direction by page 29.

The negative $A_3$ needs four entries. With three, a singular model must be a pencil. A triple critical direction would exhaust the numerator degree, so would be the only stationary direction. The profile tends to positive infinity at either positive-domain endpoint since the pole of the positive sample sum has order one and the geometric mean has smaller pole order. Thus this is a minimum. For sufficiency use the $A_4$ unfolding above and add a small negative quartic term with its two lower nonconstant parameters.

#pagebreak()
#tag[82   /   EXCEPTIONAL TYPES AND A UNIFORM MODEL]
= Six variances for a whole class of germs
Write $mu$ for the local dimension of the complex critical algebra of the central function. The additional positive square comes from the optimized scale throughout.

#band[*Uniform theorem.* Consider the rational linear diagonal model with rows $(1,a_i,b_i)$ where the six pairs $(a_i,b_i)$ are
$ (0,2), (7,2), (6,4), (-1,-2), (-5,4), (0,-7). $
At positive samples near suitable positive centers, this one model realizes every real analytic germ in two state variables with an isolated complex critical point of $mu<=6$, together with all its analytic unfoldings. The equivalence is analytic over the parameter base up to an additive parameter function and the scale square. Six entries are necessary for the stated unfolding control.]

The center and the sample may depend on the germ. This is a sharper instance of page 17, where we used a full jet space. Here it suffices to obtain the right classes and to span their critical algebras. The proof includes a finite interval calculation on pages 86–88. Page 219 gives the corresponding inverse for exceptional types.

== Exceptional forms at the minimum size
The following cases complete the size results for the simple plane singularities in the usual real list [G]. Each form with $mu=6,7,8$ is realized with $mu$ entries, which is minimal for arbitrary unfoldings.
#table(columns: (17%, 34%, 49%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Type], [Form], [Witness],
 [$E_6$], [$x^3 plus.minus y^4$], [Both signs in the displayed model],
 [$E_7$], [$x^3+x y^3$], [Seven entries on pages 84–86],
 [$E_8$], [$x^3+y^5$], [Eight entries on pages 84–86])

There are two routes to the exceptional forms. First we give exact algebraic nodes at the identity with checks entirely over the rationals after pairing conjugates. We then certify explicit rational models at nearby centers and verify the additional types needed for the uniform theorem. The lower bound follows from the sample derivative argument on page 74 and the weighted Euler identity.

#pagebreak()
#tag[83   /   THE LOCAL TEST]
= Which terms of the likelihood suffice?
The exceptional forms are weighted homogeneous. The table gives the state weights, degree, and a list of monomials for the central critical algebra.
#table(columns: (14%, 17%, 13%, 56%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Type], [Weights], [Degree], [Basis],
 [$E_6$], [$(4,3)$], [12], [$1,y,y^2,x,x y,x y^2$],
 [$E_7$], [$(3,2)$], [9], [$1,y,y^2,y^3,y^4,x,x y$],
 [$E_8$], [$(5,3)$], [15], [$1,y,y^2,y^3,x,x y,x y^2,x y^3$])

The two pure-power rows follow immediately by differentiation. For $E_7$ use $3x^2=-y^3$, $x y^2=0$, hence $y^5=0$. Reduction is unique since the overlap of $x^2$ and $x y^2$ reduces to $y^5$, and all overlaps with the last relation reduce to zero.

== Higher weights
In each row the largest weight in the basis is strictly less than the degree $d$. Suppose the leading form $f$ has the indicated type after constant scalings. Any analytic terms $H$ of weight above $d$ can be removed. Here are details to make the finite test precise.

Write $I_j$ for the monomial ideal of weights at least $j$. For any $q>d$, its weight-$q$ part is in the gradient ideal of $f$ by the table. Thus for $F_s=f+s H$ we have
$ I_q subset.eq sum_i I_(q-d+w_i) partial_i F_s + I_(q+1), $
where $w_i$ are the weights. Iterate from $q=d+1$ until the last ideal lies in $(x,y) I_(d+1)$. Nakayama gives an exact expression for $H$ with coefficients vanishing at the origin, analytic near each time $s$. Flow as on page 20 over finitely many time intervals.

The fifth power of the maximal ideal is zero in each displayed quotient. The same holds for $D_6$. Consequently one can test unfolding control in the fifteen-dimensional ring modulo $(x,y)^5$ by adjoining sample derivatives to the state gradient ideal. The profile through degree five suffices. Multiplying all sample derivatives and the constant direction by the unit $S_w$ replaces their span by the reciprocals of the linear factors, since their weighted sum is $S_w$.

#pagebreak()
#tag[84   /   EXACT EXCEPTIONAL SAMPLES]
= Algebraic witnesses at the identity
Use the notation of page 64. A row $(a,b,l)$ gives the node $(a,b)$ and its coefficient $lambda=l$. The weight is $(1/n+l)/2$. A paired sign in this table contributes two nodes with the same displayed coefficient.
#table(columns: (16%, 42%, 42%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Type], [Two pairs], [Two line nodes],
 [$E_6^+$], [$(1,plus.minus 1,0)$, $(-1/4,plus.minus 2,0)$], [$(-3/2,0,0)$, $(0,0,1)$],
 [$E_6^-$], [$(1,plus.minus 1,21/64)$, $(17/7,plus.minus 7/4,-3/28)$], [$(-237/35,0,115/8736)$, $(-3/35,0,85/156)$])

For the higher types take a group at first coordinate one with second coordinates $(1,2,-3)$ and a group at first coordinate $b$ with second coordinates $Z$. Their signed masses are $L,R$, their first signed moments in the second coordinate zero, and their second signed moments $U,-U$.

#table(columns: (13%, 18%, 15%, 18%, 36%), stroke: none, inset: 4pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Type], [$Z$], [$b$], [$U$], [$(L,R)$],
 [$E_7$], [$(1,-1)$], [$45/157$], [$-143/147$], [$(-1/7,143/147)$],
 [$E_8$], [$(2,3,-5)$], [$763/347$], [$217/64$], [$(1665/3328,-4161/16640)$])

On a triple with total signed mass $a$ and second signed moment $u$, the coefficient at $v$ is $(u+a(v^2-H))/(3v^2-H)$ with $H$ half the sum of the three squares. On the pair use equal coefficients.

== The two remaining line nodes
Their first coordinates $c,d$ have sum $s=-3-abs(Z)b$ where $abs(Z)$ denotes the length of the list. Put
$ K=1-L-R, quad J=-L-b R, quad T=-L-b^2 R. $
Take $c<d$ the roots of $z^2-s z+(s J-T)/K=0$, and assign coefficients $(J-d K)/(c-d)$ and the balance to $K$. These formulas enforce centering and the first two signed moments on the first axis. These two roots are real and distinct and all weights are positive by substitution. Page 85 gives the rest of the check.

#pagebreak()
#tag[85   /   FINITE RANK COMPUTATION]
= Verifying four exceptional witnesses
For a vector of linear forms $l$ write $W_j=sum_i w_i l_i^j$, $M_j=M(l^j)$. Direct substitution from page 84 gives $W_0=1$, $W_1=M_1=0$ and $2W_2=M_2$. The next terms of the profile are
$ F_3=M_3/3-W_3, quad F_4=W_4-W_2^2/2-M_4/4,  F_5=M_5/5-W_5+W_2 W_3. $
Each cubic is a positive multiple of $x^3$. With the weights on page 83, the only other term up to the indicated degree is as follows.

#table(columns: (17%, 34%, 26%, 23%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Type], [Other term], [Gradient rank], [Joint rank],
 [$E_6^+$], [$77 y^4/72$], [9], [15],
 [$E_6^-$], [$-757 y^4/18432$], [9], [15],
 [$E_7$], [$-6 x y^3/7$], [8], [15],
 [$E_8$], [$-1101 y^5/832$], [7], [15])

== Reproducing the columns
Use monomials through degree four in increasing degree, breaking ties by increasing $y$-exponent. First use the $x$-derivative times the six monomials through degree two, then do the same for the $y$-derivative. Truncate each column. Append the $n$ reciprocal columns $sum_(j=0)^4 (-l_i)^j$. Replace the last two columns by their sum and their difference divided by $c-d$, using the corresponding line coordinates also for $E_6$.

These operations give a rational matrix in all four cases. Counting from one, take the first seven gradient columns, also the eighth and ninth for $E_6$ or just the ninth for $E_7$. Together with all appended columns the determinant is nonzero in each case. The script #text(font: "DejaVu Sans Mono", size: 9pt)[exceptional_models.py] verifies these four specific minors as well as the leading forms and positivity. This proves unfolding control by pages 21 and 83.

The two higher witnesses have algebraic nodes. One may also perturb the directions to rationals while adjusting the samples by the same analytic flow, treating the perturbation as an extra parameter. The following direct certificates specify such rational models.

#pagebreak()
#tag[86   /   RATIONAL MODELS]
= A square system for the moving center
For the six-entry model use the integers on page 82. For the higher two examples round each coordinate on page 84 down to a multiple of $10^(-18)$. This specifies three rational linear models. We certify the actual centers and sample masses, allowing them to be algebraic. The script #text(font: "DejaVu Sans Mono", size: 9pt)[exceptional_centers.py] contains the rational seeds and all tests.

Write $p_i=(1,a_i,b_i)$ for the original rows. At center $d_i=1+u a_i+v b_i$ put $m=M(p_i/d_i)$. Use the second and third components of $p_i/d_i-m$ as the columns $X,Y_0$ and put $Y=Y_0+l X$. The variables for the profiled germ are now $x,y$ with node forms $X_i x+Y_i y$. Let $V(z)$ list the six quadratic monomials on a three-vector, using each mixed monomial once. Solve
#band[$ sum_i eta_i V(p_i)=V(m)+rho V(v l-u,1,-l), quad
 lambda_i=eta_i d_i^2. $]
Use the first six independent columns as pivots. The remaining $eta_i$ are free parameters. Use $rho=0$ except in the corank-one test below. Restriction to the affine plane with normal $(1,u,v)$ now gives $L(1)=1$, $L(X)=L(Y)=0$, $L(X^2)=rho$, $L(X Y)=L(Y^2)=0$. Indeed the second vector on the right is tangent to that plane and projects to $(1,0)$ in the shape coordinates. Thus the profile has Hessian $"diag"(rho,0)$.

The original sample entries are $n d_i (1/n+lambda_i)/2$. The interval checks verify positivity of every $d_i$ and every $1/n+lambda_i$. The square systems use the three unknowns $(u,v,l)$ and one unknown for each free column. For $A_6$ include $rho$ as a fourth unknown.

== Why changing the center matters
At a prescribed center with six independent columns and $rho=0$ the equations uniquely determine the masses. Here we vary the positive center in the same linear space. Neither the model dimension nor its defining coefficients change.

#pagebreak()
#tag[87   /   EQUATIONS TO CERTIFY]
= Tests after the quadratic terms vanish
Let $F_(i j)$ denote the coefficient of $x^i y^j$ in the profile. All expansions use the exact logarithm through the degree required. We give the systems before reporting the enclosures.

== Exceptional types
For $E_6$ set $F_(2 1), F_(1 2), F_(0 3)$ to zero. Check that $F_(3 0)$ is nonzero and $F_(0 4)$ has the desired sign. For $E_7$ additionally set $F_(0 4)=0$ and require $F_(1 3) != 0$. For $E_8$ further set $F_(1 3)=0$ and require $F_(0 5) != 0$. The weight test on page 83 applies, with the real signs in the last two cases normalized by reflection.

== The two D forms
For $D_6$ set $F_(1 2),F_(0 3),F_(0 4)$ to zero. Put $b=F_(2 1)$, $c=F_(1 3)$ and $d=F_(0 5)$. The terms through weight five for weights $(2,1)$ are
$ b x^2 y+c x y^3+d y^5. $
Check $b != 0$. Completing the square gives a pure coefficient $d-c^2/(4b)$. The sign of $b d-c^2/4$ distinguishes the two real forms. The higher terms can be removed by page 83 since the critical basis has maximum weight four.

== The two transverse signs of A
For $A_6$ check $rho != 0$. Solve $partial_x F=0$ formally for $x=g(y)$ of order at least two. Each coefficient is obtained by dividing the negative known term by $rho$. Solve through degree five. Set the coefficients of $y^3$ through $y^6$ of $F(g(y),y)$ to zero and check a nonzero seventh coefficient. A change to $g$ of order six affects the stationary value only in order at least twelve by Taylor expansion at the exact critical graph.

The parameter splitting lemma gives a seventh power and one square of sign $"sign"(rho)$. The critical algebra is the univariate quotient modulo $y^6$. Test unfolding control by the six reciprocal columns $1/(1+X_i g(y)+Y_i y)$ in that quotient. For the other types use the joint rank test on page 83.

#pagebreak()
#tag[88   /   INTERVAL PROOF]
= Eight certificates of existence
The table reports the approximate positive center parameters. The signs for $A_6$ refer to the transverse square. At the two higher exceptional types the centers lie within $10^(-17)$ of the origin of the parameter chart.

#table(columns: (17%, 29%, 29%, 25%), stroke: none, inset: 4pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Target], [$u$], [$v$], [Critical rank],
 [$A_6^+$], [0.087304111], [−0.051526934], [6],
 [$A_6^-$], [0.096197265], [−0.031858976], [6],
 [$D_6^+$], [0.080835131], [−0.055854499], [6],
 [$D_6^-$], [0.095186092], [−0.033673304], [6],
 [$E_6^+$], [0.149135183], [0.036908992], [6],
 [$E_6^-$], [0.102815503], [−0.023063851], [6],
 [$E_7$], [near zero], [near zero], [7],
 [$E_8$], [near zero], [near zero], [8])

For the square system $H$ on page 87 the script takes seven rational Newton updates, rounding the point to 77 decimal places. These merely select a box. With $z$ the resulting center and $B$ the closed maximum-norm box of radius $10^(-36)$ about it, let $C$ be the rational inverse of the midpoint of the derivative enclosure at $z$. In every case outward interval operations give
#band[$ norm(C H(z))_infinity < 10^(-61), quad
 sup_(w in B) norm(1-C D H(w))_infinity < 10^(-26). $]
Thus $w mapsto w-C H(w)$ maps $B$ strictly into itself and is a contraction. Its fixed point is an actual solution, with invertible derivative of the equations. Since the system is rational it is an isolated algebraic point. The displayed approximate coordinates are not inputs to the proof.

The program checks the strict signs on the whole box, including $1/n+lambda_i>1/100$, and certifies the full rank by elimination using only pivots whose intervals exclude zero. Interval endpoints are integers in units of $10^(-100)$, with integer floor and ceiling for products and quotients. This completes the existence and unfolding claims for the eight entries of the table.

#pagebreak()
#tag[89   /   EXHAUSTION THROUGH LENGTH SIX]
= Why the six-entry list suffices
We finish page 82 by checking exhaustion in two variables. The Morse case and corank one reduce by splitting to signed squares and, in corank one, a univariate power of degree $mu+1$. Both transverse signs are available at $A_6$. Adding a small nonzero lower power of either sign supplies all lower orders, including the remaining quadratic signatures. Include the lower basis monomials as independent unfolding parameters.

== Corank two
If the cubic vanishes, the two gradient equations have order at least three. Through degree three the quotient therefore has dimension at least eight. Otherwise classify the roots of the homogeneous cubic.

+ *Three distinct roots.* This is page 51, hence one of the two $D_4$ forms.
+ *One double root.* Use the cubic $x^2 y$. A nonzero pure fourth coefficient in $y$ gives $D_5$ by weights $(3,2)$ and the argument on page 83. If it vanishes, use the completion of the square on page 87. A nonzero remaining fifth coefficient gives $D_6$.
+ *One triple root.* Use $x^3$. A nonzero pure fourth coefficient in $y$ gives $E_6$. If it vanishes, the quotient has dimension at least seven. Indeed through degree four the $x$-partial has at most six multiples and the $y$-partial at most three. Multiplying the latter by $x$ gives a quartic divisible by $x^2$, already spanned by the former. This leaves at least $15-8$ dimensions.

In the double-root case, if the fifth coefficient also vanishes, the transformed function is $x^2 y$ plus terms of weight at least six for weights $(2,1)$. Through weight five the leading gradient monomials are $x y$ and $x^2$. Their first common multiple has weight five, and cancellation of that multiple introduces only terms of higher weight. Thus $1,y,dots,y^5,x$ survive independently. This again excludes length at most six.

The two $D_6$ forms supply both lower $D$ types with both signs by the deformation on page 74. The two $E_6$ forms occur separately. All arguments preserve the base and the nonsingular quadratic data. The lower bound is page 74 applied to any one of the length-six cases. This proves the uniform theorem. #h(1fr) □

#pagebreak()
#part[VII   /   Uniform models through Milnor number nine][90   /   A SHARP UNIFORM COUNT]
= One model for every germ up to a bound <uniform>
Fix $M>=1$. Let $N(M)$ be the least number of diagonal entries in one rational three-dimensional linear covariance model that realizes *all* two-variable real analytic germs of complex Milnor number at most $M$ with all their analytic unfoldings. We require a single isolated central critical point locally. As on page 82 use strictly positive data, allow the center to vary, and keep both original state variables with their quadratic signs. The statistical model adds one positive scale square.

#band[*Uniform size theorem.* The exact initial values are
#table(columns: (22%, 1fr, 1fr, 1fr, 1fr, 1fr, 1fr, 1fr, 1fr),
 stroke: none, inset: 5pt,
 [$M$], [1], [2], [3], [4], [5], [6], [7], [8],
 [*$N(M)$*], [*4*], [*4*], [*5*], [*5*], [*6*], [*6*], [*7*], [*8*])
For $M=6,7,8$, the upper bounds use computer-assisted proofs by rational interval arithmetic. The lower bound at five uses the exact sign certificate on pages 68–72.]

== What is uniform
Only the linear model is fixed. Different centers can have different normalized node sets after diagonal division. The theorem controls actual unfoldings rather than just a list of critical algebras. In particular, the two transverse quadratic signs of a corank-one germ must both be available. Removing these signs changes the question.

By the sample parameter count on page 74 one always has $N(M)>=M$. Three variances in dimension three give the full model, with only positive nonsingular Hessians at critical points. This rules out $N(1)=3$. The rank-five sign obstruction gives $N(5)>=6$. Page 82 supplies the matching upper bound for five and six. The remaining small lower bound is page 91.

== How to use the witnesses
Take the four-entry hyperplane on page 91 for bounds one and two, the five-entry model on page 92 for three and four, and the six-entry model on page 82 for five and six. Two further rational spaces on page 93 handle seven and eight. The extra sign tests and the exhaustion argument occupy pages 94–95.

#pagebreak()
#tag[91   /   THE FIRST JUMP]
= Four entries miss a real form of $A_3$
Normalize at the critical point as on page 64. A three-dimensional model on four entries is a hyperplane. Write $beta_i=2s_i-1$, so $sum beta_i=4$ and $beta_i> -1$. Its normal can be taken to be $d_i=1-s_i$ in the singular case. We show that a negative transverse square together with a negative fourth power, a real form of $A_3$, is impossible.

== Invertible ambient Hessian
A null direction of the restriction is proportional to $(d_i/beta_i)$. Setting $r_i=1/beta_i$, the constraint $sum d_i^2/beta_i=0$ gives $sum r_i=4$. The cubic term along that direction vanishes only if $sum r_i^3=4$, by expanding $sum (1+3beta_i)(r_i-1)^3$.

The ambient form has two negative directions if the transverse square is negative. Indeed a null vector of the restriction and a partner span a hyperbolic plane, and the remaining directions have the signs of the transverse square and the positive scale. Write the two negative $r_i$ as $-p,-q$, with $p,q>1$, and the two positive ones as $a<=b$. Then $1/a+1/b>4$, so $a<1/2$ and $b>p+q+7/2$. Their cubic sum cannot be four.

== Singular ambient Hessian
By page 64 exactly two $beta_i$ vanish. Write the other two as $B,C$ with $B+C=4$. Use deviations $(z+h,z-h,u,v)$ with $z=-d_3 u-d_4 v$. The transverse condition implies $B C<0$. Solving out $u,v$ gives fourth coefficient in $h$ equal to
$ 1/2-1/2 (d_3^2/B+d_4^2/C)=1/2 (1-1/(B C))>0. $
Indeed the terms needed are the quadratic form $(B u^2+C v^2)/2$, the mixed term $-z h^2$ and $h^4/2$. This proves $N(3)>=5$.

For the upper bound at two take the hyperplane with normal $(5,4,3,-12)$ and samples $1-t d_i$ using this fixed normal. The restricted determinant is proportional to $5760t^2-1512t+97$. Its roots lie in $(1/10,1/8)$ and $(1/8,1/6)$, giving opposite transverse signs. The cubic is nonzero at both by the coprimality test on page 92.

#pagebreak()
#tag[92   /   THE SMALL WITNESSES]
= Keeping both transverse signs
At the two roots on page 91 the ambient entries are $beta_i=1-2t d_i$. Substitute $r_i=1/beta_i$ in $sum_i r_i^3-4$. The numerator is coprime to the determinant polynomial. Thus both germs are $A_2$. A sample variation supplies the linear class in the null variable, since at least one reciprocal coordinate has nonzero derivative along it. Their unfoldings give all nonsingular quadratic signatures by adding a small quadratic term of either sign.

== Five entries for all germs through four
Use the line construction on page 66 with line coordinates $(-3,-1,1)$ and off-axis pair $(3/2,plus.minus 1)$. The following two centers in this one model suffice.

*First center.* With the weights of page 66 the cubic coefficient $A$ has a simple zero in $(1/9,1/8)$, the mixed coefficient is negative and the pure fourth coefficient is positive there. Both the center and sample are strictly positive throughout this interval. The same unfolding test as on page 67 gives $D_5^+$ with all its unfoldings, hence both $D_4$ forms.

This also supplies the fifth power with a positive transverse square. To see it start from $x y^2+x^4$. For small $e>0$ use
$ (x+e)y^2+2e^(5/2)y + sum_(j=0)^4 (-1)^j e^(4-j)x^j. $
Completing the square in $y$ leaves the difference between the fourth Taylor polynomial of $e^5/(x+e)$ and that function. This has order five. The new point $(0,-e^(3/2))$ tends to the original one. Include the first three nonconstant powers of $x$ to unfold the fifth power. One can use $sqrt(e)$ as the analytic parameter.

*Second center.* Use page 75 with the four distinct first coordinates and group fractions $(1,1,1,2)/5$. The function $C_4 (u)$ has a simple zero in $(-1/60,-1/65)$. The four masses are positive and the last is less than $1/5$. Divide it equally on the pair. The axis is stationary in $y$ by reflection and the transverse square is negative. The profile on the axis has order five, with all lower classes available from the four distinct slopes. This covers the other transverse sign and proves the small upper bounds. The script #text(font: "DejaVu Sans Mono", size: 9pt)[small_universal.py] checks the interval and coprimality assertions by exact polynomials.

#pagebreak()
#tag[93   /   TWO LARGER MODELS]
= Seven and eight variances
Use rows $(1,a_i,b_i)$ as on page 86. The two rational models below are specified by their pairs $(8a_i,8b_i)$, in the order used by the verifier.
#band[*Seven entries* $ (-6,2),(1,1),(-5,-7),(8,2),(1,8),(-8,-3),(1,6). $
*Eight entries* $ (-1,-1),(7,3),(6,-7),(1,6),(-7,-5),(8,-2),(3,6),(3,-4). $]

The centers below are approximate. The signs on $A_7$ give the transverse square first and the residual eighth power second. On $A_8$ only the transverse sign is needed. All signs on $D$ use the convention of page 63.

#table(columns: (17%, 24%, 23%, 36%), stroke: none, inset: 4pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Type], [$u$], [$v$], [Rank check],
 [$A_7^(- -)$], [−0.168938], [−0.171389], [7 in the quotient],
 [$A_7^(+ -)$], [0.249054], [−0.235597], [7 in the quotient],
 [$A_7^(- +)$], [−0.202660], [−0.535558], [7 in the quotient],
 [$A_7^(+ +)$], [0.369479], [−0.423013], [7 in the quotient],
 [$D_7^-$], [−0.172641], [−0.169044], [21 through degree five],
 [$D_7^+$], [−0.114947], [−0.559960], [21 through degree five],
 [$E_7$], [−0.259766], [−0.046242], [15 through degree four],
 [$A_8^-$], [0.316860], [0.450943], [8 in the quotient],
 [$A_8^+$], [0.075656], [0.146347], [8 in the quotient],
 [$D_8^-$], [0.224173], [0.162724], [28 through degree six],
 [$D_8^+$], [0.359596], [0.051695], [28 through degree six],
 [$E_8$], [0.401774], [−0.033402], [15 through degree four])

These are joint ranks, including the gradient columns for the two-variable tests. Each row is certified by #text(font: "DejaVu Sans Mono", size: 9pt)[exceptional_centers.py] with the rational chart on page 86, using the free signed coefficients as additional unknowns. The twelve boxes have the same radius as on page 88, with derivative bound $10^(-22)$ and displacement below $10^(-70)$. All positive signs for the center coordinates and the sample inequalities are checked on the boxes. The command-line option #raw("--samples") prints outward intervals for the original variances and the observed diagonal entries.

#pagebreak()
#tag[94   /   HIGHER-DERIVATIVE CERTIFICATES]
= Two one-variable eliminations
For the table on page 93, take $n=7$ or $8$. The exceptional tests are exactly those of page 87. For the other types use the following finite equations. All transformations involve convergent germs.

== Corank one
Take $rho != 0$. Compute the critical graph in the first variable through degree $n-1$ as on page 87. Require $F(g(y),y)$ to vanish in degrees three through $n$ and check a nonzero coefficient at $n+1$, with prescribed sign for even degree. Corrections to the graph in order $n$ cannot affect these coefficients. For unfolding control use the reciprocals restricted to this graph modulo $y^n$.

== A double line in the cubic
Here $rho=0$. Impose $F_(0 3)=F_(1 2)=0$, $b=F_(2 1) != 0$. The cubic then has a double tangent. Substitute $x=y^2 z$ in $partial_x F$ and divide by $y^3$. At zero the result is $2b z+F_(1 3)$. Thus a unique analytic graph $x=g(y)=O(y^2)$ makes the first partial vanish. The equations of the verifier for the other coefficients use the two imposed zero coefficients as exact identities.

Write $H(y)=F(g(y),y)$, after removing the constant. The form at $x=g(y)+X$ is
$ H(y)+X^2 (b y+a X+O((X,y)^2)). $
If $H$ starts with $c y^d$, $d>=4$, weights $(d-1,2)$ on $(X,y)$ give precisely $b X^2 y+c y^d$ at weight $2d$. Higher terms can be removed by page 83 since the quotient has basis $1,y,dots,y^(d-1),X$ of maximum weight $2d-2$. Thus this is $D_(d+1)$ with sign $"sign"(c b^d)$.

Impose vanishing in degrees four through $n-2$ of $H$ and test the sign at $d=n-1$. Computing $g$ through degree $n-3$ suffices, since its coefficients are solved by dividing by $2b$ one degree later. For the unfolding test the ideal contains the $(n-1)$st power of the maximal ideal, by the displayed basis and relations $X y=0$, $X^2$ proportional to $y^(d-1)$ in normal form. This justifies the two degree cutoffs for $D$ on page 93.

#pagebreak()
#tag[95   /   THROUGH THE SIMPLE TYPES]
= Exhaustion through length eight
The argument on page 89 extends as follows. After splitting, a germ in two variables has at most a univariate problem unless the Hessian is zero. In corank two, a vanishing cubic leaves length at least nine. Through degree four the two partials then supply at most six multiples in a space of dimension fifteen.

If the cubic has distinct lines we obtain $D_4$. For a double line, page 94 applies. A zero function $H$ would give a curve of critical points. For a finite critical point the length fixes the order of the first term of $H$ and gives the indicated $D$ form.

== The triple line
Write the cubic as $x^3$ after a linear change. A pure fourth power of $y$ with nonzero coefficient gives $E_6$. In its absence a nonzero $x y^3$ coefficient gives $E_7$. With both absent a nonzero $y^5$ coefficient gives $E_8$. These implications follow from the weights on page 83.

If all three coefficients vanish, the partials have weights at least ten and thirteen for weights $(5,3)$. There are thirteen monomials of weight through fifteen. The first partial has at most three multiples there, from $1,y,x$. The other has at most one. Hence the length is at least nine.

== Realizing the lower types
The $A$ and $D$ entries at each length cover the corresponding lower series by adding small powers, as on pages 74 and 89. For $E_7$ add either sign of a small $y^4$ term to obtain both $E_6$ forms. From $E_8$ one can also add a small $x y^3$ term to obtain $E_7$. To include an arbitrary unfolding of a lower germ, insert its basis parameters in the higher family before applying the lifting argument. The required bases can be taken from the displayed normal forms by the weight filtration and Nakayama.

Together with the center certificates this proves both large upper bounds and completes the uniform size theorem. #h(1fr) □

The next case requires another argument. At length nine an isolated binary quartic can have four distinct tangent lines. Their projective configuration already has a continuous parameter, so a finite list of normal forms of the kind used on pages 89 and 95 can no longer give an exhaustion.

#pagebreak()
#tag[96   /   THE FIRST CONTINUOUS FAMILY]
= Nine variances still suffice <nine>
Length nine introduces a real modulus. The new central forms are the homogeneous binary quartics with four distinct complex projective roots, called $X_9$. We give a rational one-parameter path of positive samples in a single model covering their entire real classification. The same model will realize the isolated types required at length nine.

#band[*Uniform theorem at nine.* In the sense of page 90, $N(9)=9$. Take the following nine rows $(1,a_i,b_i)$, specified by $(1000 a_i,1000 b_i)$,
$ (827,0), (-346,0), (-526,plus.minus 747), (310,plus.minus 249),  (302,0), (-214,plus.minus 299). $
Each paired sign lists the positive entry first. This one linear space realizes all the germs in the theorem with all their analytic unfoldings.]

== Why quartics enter at this length
In addition to $A_9,D_9$ consider a corank-two germ with nonzero cubic. A double line is treated on page 94. For a triple line after the three exceptional tests fail, use weights $(2,1)$ on $(x,y)$. The function then has weight at least six, since $y^4,x y^3,y^5$ are absent and the cubic is $x^3$. Of the sixteen monomials through weight six, the two gradient equations can eliminate at most four and two respectively. This gives length at least ten.

If the cubic vanishes and the quartic has a multiple projective root, the two leading cubic derivatives have a common factor. Their multiples through degree five give at most eleven independent relations among twenty-one monomials. Indeed there are twelve proposed columns, and cancellation at degree five by quadratic multipliers follows by dividing out a common factor and homogenizing the resulting relation to degree five. If either derivative vanishes the same bound is immediate.

For four distinct roots the cubic derivatives form a regular sequence. Their quotient has Hilbert function $(1,2,3,2,1)$ by the complete intersection formula. Higher terms can be removed by the argument on page 83 since the quotient has nothing above degree four. Thus an entire continuous family must be included at this length.

#pagebreak()
#tag[97   /   ALL REAL QUARTIC CLASSES]
= Three real charts for a binary quartic
For a real homogeneous quartic with simple complex projective roots, it suffices to realize the following forms, with $z$ varying over the indicated intervals. These are covering charts. We need no uniqueness statement about representatives.
#table(columns: (25%, 51%, 24%), stroke: none, inset: 6pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Real lines], [Form], [Parameter],
 [None], [$plus.minus(x^4+2z x^2 y^2+y^4)$], [$z>1$],
 [Two], [$x^4+2z x^2 y^2-y^4$], [all real $z$],
 [Four], [$-(x^4+2z x^2 y^2+y^4)$], [$z< -1$])

For no real lines, factor up to sign into two positive definite quadratics. Make the first Euclidean and diagonalize the second. Rescale the variables to balance the outer coefficients. The mixed coefficient has the asserted strict bound by the arithmetic–geometric mean inequality, since equality would give a square. For two real lines do the same with a definite and an indefinite quadratic. Order the coordinates with the positive fourth coefficient first.

For four real lines, any four points of the real projective line can be placed at $-a,-1,1,a$ for some $a>1$. The ordered cross ratio in the convention using the two outer gaps divided by the two two-step gaps is $((a-1)/(a+1))^2$, ranging over $(0,1)$. Thus after balancing, the quartic is a signed multiple of $x^4+2z x^2 y^2+y^4$ with $z< -1$. If the outer coefficient is positive use $(x+y,x-y)$ instead. The outer coefficient changes sign and $z$ goes to $(3-z)/(1+z)< -1$. In all cases a common positive scalar is absorbed by scaling both variables.

== The inverse we will use
A path of even quartics $A x^4+B x^2 y^2+C y^4$ can therefore cover every real class. For $A C>0$ use $z="sign"(A)B/(2sqrt(A C))$. For $A>0>C$ use $z=B/(2sqrt(-A C))$. The next pages construct such a path with sample derivatives spanning the entire quotient.

[J] Böhm, Marais and Steenpaß, #link("https://arxiv.org/pdf/1512.09028#page=21")[*The classification of real singularities using Singular*, Part III], for the classical real $X_9$ normal-form problem.

#pagebreak()
#tag[98   /   A PATH OF POSITIVE DATA]
= A six-by-six linear system
In the model on page 96 take the central variances $d_i=1+u a_i$. Use the interval
$ I=[-1/2, 2/25]. $
By reflection the nine nodes group into three singletons and three pairs. For this calculation index the six groups with the singletons first. Use mass $gamma_i=1/9$ at a singleton and $2/9$ at a pair. Let $M$ denote the corresponding average. Define
$ X_i=a_i/d_i-M(a/d), quad Z_i=(b_i/d_i)^2. $
Thus the normalized shape directions at a pair are $(X_i,plus.minus sqrt(Z_i))$. Select the signed group masses $lambda_i$ from the six equations below, with $L$ denoting summation against them.
#band[$ L(1)=1, quad L(X)=L(X^2)=L(Z)=0,  3 L(X^3)=-M(X^3), quad 3 L(X Z)=-M(X Z). $]
Use group weights $W_i=(gamma_i+lambda_i)/2$, divided equally within each pair. The original observed entry is the individual weight times $9 d_i$. This prescription is rational in $u$ and strictly positive throughout $I$ by page 99.

By page 64 the profile has no terms of degrees one through three. The remaining odd powers of the second variable vanish by reflection. With $H=M+2L$, $s=M(X^2)$ and $t=M(Z)$ the quartic coefficients are
$ A=H(X^4)/4-s^2/8, quad C=H(Z^2)/4-t^2/8,  B=3H(X^2 Z)/2-s t/4. $

== Two expressions needed for unfolding control
Form the second divided difference $P$ of the three values $Z_i$ on their corresponding $X_i$ at the paired nodes. These $X_i$ are distinct. Differentiate in $u$ and set
$ T=2 A C B'-B(A C)', quad J=6C-B P. $
The first measures motion of the normalized quartic parameter. The second tests whether the odd sample variations span all odd classes. Both must be controlled on open intervals rather than at a finite menu of target quartics.

#pagebreak()
#tag[99   /   A CONTINUOUS CERTIFICATE]
= Exact signs on the whole path
The following univariate polynomial checks are implemented in #text(font: "DejaVu Sans Mono", size: 9pt)[quartic_family.py]. The model is positive, the matrix on page 98 is invertible, all six $W_i>0$, $T>0$ and $J<0$ on $I$. At the left endpoint $A,B,C>0$ and $B^2<4A C$. There are exactly three simple zeros in total of $A$ and $C$ in $I$.
#table(columns: (20%, 24%, 33%, 23%), stroke: none, inset: 6pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Name], [Vanishes], [Isolating interval], [Sign of $B$],
 [$alpha$], [$C$], [$(-0.49,-0.48)$], [positive],
 [$beta$], [$A$], [$(-0.20,-0.19)$], [negative],
 [$gamma$], [$C$], [$(0.07,0.08)$], [positive])

== A direct way to repeat the checks
Compute in $QQ(u)$. The reduced numerator degrees of $A,B,C,T,J$ are $16,12,14,43,14$. For each rational interval $[a,b]$ and each polynomial $f$ of degree $k$ under test, count variations of nonzero coefficients of
$ (1+v)^k f((a+b v)/(1+v)). $
The endpoints are checked separately. Zero or one variation gives the exact number of interior roots by Descartes' rule. Otherwise bisect. The script checks all relevant numerators and denominators, including the mass conditions. In particular it proves the signs of $B$ throughout the three isolating intervals.

#band[*Coverage.* On the first interval, up to $alpha$, the positive definite parameter increases from below one to $+infinity$. Between $alpha$ and $beta$ the two-real-line parameter decreases from $+infinity$ to $-infinity$. Between $beta$ and $gamma$, both outer coefficients are negative and the signed parameter decreases from $+infinity$ to $-infinity$.]

Indeed the derivative of $B/(2sqrt(abs(A C)))$ is $"sign"(A C)T/(4abs(A C)^(3/2))$. The stated limits follow from the signs at the crossings. Take only the ranges in the table on page 97. No singular quartic is needed for the coverage.

#pagebreak()
#tag[100   /   THE MISSING QUARTIC CLASS]
= Why the path unfolds every member
Fix a selected nonsingular quartic $Q$. Work in the critical algebra of the profile. It has the Hilbert function on page 96 and its fifth maximal-ideal power vanishes. Its associated graded algebra is the quotient by $Q_x,Q_y$, since the leading derivatives form a regular sequence. Reflection $y mapsto -y$ splits the quotient into even and odd parts.

== Even functions
Through degree three the six even reciprocal columns correspond, up to fixed factors and signs, to the six rows on page 98. They span the six monomials $1,x,x^2,y^2,x^3,x y^2$ before imposing the gradient. Dividing by $S_w$ preserves this statement since it is an even unit. Modulo the gradient, the even part through degree three has dimension five, with one cubic relation.

The fourth graded piece is one-dimensional and even. In that degree the even relations are exactly $x Q_x$ and $y Q_y$. The velocity $Q'$ is independent of them because
$ det mat(4A,2B,0;0,2B,4C;A',B',C')=-8T != 0. $
Differentiating the actual path of profiles gives this class, as all lower terms vanish identically on the path. Variation of the state chart contributes gradient terms, and variation of the normalization contributes a constant. Thus the last even class comes from sample directions modulo constants.

== Odd functions
The three antisymmetric pair differences, after removing the common unit and nonzero scalar factors, give the terms
$ y-2X_i x y+3X_i^2 x^2 y+Z_i y^3. $
In degree three the relation $2B x^2 y+4C y^3=0$ leaves a last coefficient $3X_i^2-B Z_i/(2C)$. Its second divided difference on the three paired first coordinates is $J/(2C)$, nonzero throughout the chosen range. This proves independence in the three-dimensional odd part. There are no odd classes left in degree four.

All nine classes are thus supplied by samples and the constant term. The analytic flow on page 21 proves the claim for arbitrary unfoldings of every covered $X_9$ germ. Both the continuum of values and the rank condition are essential to this conclusion.

#pagebreak()
#tag[101   /   CLOSING THE NINTH CASE]
= The remaining isolated forms
The same model on page 96 has the following additional certified positive centers. The signs for $A_9$ specify the transverse square and then the tenth power. In the last row the ninth entry is still present, although only eight dimensions are required in the quotient.

#table(columns: (18%, 29%, 29%, 24%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Type], [$u$], [$v$], [Joint rank],
 [$A_9^(- -)$], [−0.30145677], [−0.33878996], [9 in one variable],
 [$A_9^(+ -)$], [0.09770397], [−0.37177476], [9 in one variable],
 [$A_9^(- +)$], [0.00538867], [−0.06922337], [9 in one variable],
 [$A_9^(+ +)$], [0.34900001], [0.30956861], [9 in one variable],
 [$D_9^-$], [−0.30357979], [−0.33562867], [36 to degree 7],
 [$D_9^+$], [−0.20506901], [0.28954876], [36 to degree 7],
 [$E_8$], [−0.25018601], [−0.47538131], [15 to degree 4])

Use the same equations as pages 86–88 and 94 with $n=9$. For $E_8$ fix the last free $eta$ to $2/25$ so the system remains square. The additional seven contractions in #text(font: "DejaVu Sans Mono", size: 9pt)[exceptional_centers.py] have derivative norm below $10^(-20)$ and displacement below $10^(-66)$ on boxes of radius $10^(-36)$. Sign and rank tests are again over the entire boxes. Rounded centers alone need not give exact degeneracies.

The lower $A,D,E$ types are included by the deformations on page 95. Pages 96–100 give all nonsingular quartics. The sample lower bound applies in particular to $D_9$. This proves $N(9)=9$. Page 164 continues the sequence with $N(10)=10$. #h(1fr) □

== Reconstructing an example
Choose the chart and parameter on page 97. The command #raw("python3 -B invariants/lab/quartic_family.py four -4") selects the quartic $-(x^4-8 x^2 y^2+y^4)$. The program first verifies the path and then isolates the required center by rational bisection. At each comparison the sign is known before squaring. It prints the bracket and outward intervals for the nine center variances and the corresponding original sample entries.

#pagebreak()
#part[VIII   /   Ambiguity of the separate scalar tables][102   /   UNBOUNDED AMBIGUITY]
= What all separate readings can miss <product>
The one-model theorem at nine lets us return to the inverse problem of the opening pages. Fix the exact critical values, including their labels. Keep the ordinary and centered scalar hierarchies and all the analogous hierarchies of stationary values of any jet order, as defined on page~293 of the foundation paper. Can we at least count the local minima?

#band[*Product theorem.* For each $r>=1$, one fixed rational model of $9r$ diagonal entries has positive analytic sample paths with $9^r$ simple real critical points near their respective centers. The following data can be made identical along all these paths.
+ The entire list of labelled analytic critical heights, pairwise distinct for small positive parameter.
+ The ordinary and Hessian-centered evaluation readings on every labelled subset, at every collinear interior placement and positive scale.
+ The corresponding ordinary restriction tables of every stationary height order $P_m$, $m>=1$.

Yet for each $0<=j<=r$ one of the paths has exactly $2^(r-j)$ local minima and absolute alternating Morse count $3^j$.]

For an inverse at one fixed sample see page 192. Here the model is the direct product of $r$ copies of page 96. The real answer is local at a single collision for each sample path. We always use the positive parameter side and known positive extra scale directions. The theorem separates measurements of the individual orders. A comparison that stacks generators from two orders, as in Theorem M of the foundation paper, uses additional data.

== The two ingredients
First we need real quartics in two different chambers with a common open set of critical-value vectors. We construct them by letting one critical point go to infinity. A separate exact example uses the same nine rational heights on both sides.

Second, Cartesian products introduce restrictions that need not be products of subsets. Agreement of the original tables alone would not prove the result. We use the monodromy of the nine critical points to make every needed rank generic in both chambers simultaneously. This also handles all orders of stationary interpolation.

#pagebreak()
#tag[103   /   A LIMITING QUARTIC]
= Eight finite critical points
We seek two open sets of quartics with the same attainable heights and different indices. The following limiting polynomial has a double direction at infinity. Choose $a$ between $0.7712$ and $0.7713$ with
$ 2a^3 (a+2)=1+2a, quad k=(1+2a)/6. $
The endpoints bracket a root. Set
$ g(x)=-x^4+4(1-a)x^3/3+2a x^2-k, quad
 q(x)=x^2+s x+1/10. $
Then $g'=-4x(x+a)(x-1)$ and the critical values at $-a,0,1$ are $0,-k,k$.

Put $f=g+q^2=c x^3+b x^2+d x+e$, so $c=2s+4(1-a)/3$, $b=s^2+2a+1/5$, $d=s/5$ and $e=1/100-k$. Choose $0.36<s<0.38$ so that
$ f(-b/(3c))=e-(b d)/(3c)+(2b^3)/(27c^2)=0. $
Indeed substituting the bounds on $a$ gives positive sign at $0.36$ and negative at $0.38$. Throughout, $q>0$, $c>0$ and $b^2>3c d$. The two critical values of $f$ are therefore opposite, by reflection in its inflection point.

#band[The quartic
$ F_0 (x,y)=g(x)+(y^2-q(x))^2=f(x)-2q(x)y^2+y^4 $
has eight finite simple real points. Their multiset of critical values is invariant under negation.]

At $y=0$ we get the two points of $f$. The second derivative in $y$ is $-4q$, so these are a maximum and a saddle. At $y=plus.minus sqrt(q)$ we get the three critical points of $g$ twice. The transverse second derivative is $8q$, giving two minima and four saddles. Thus the index counts in orders zero, one and two are $(2,5,1)$ for the eight points. Equality of some heights at this stage poses no problem because the points are all simple.

#pagebreak()
#tag[104   /   THE NINTH POINT]
= Matching an open set of exact heights
Add $epsilon x^4$ to $F_0$ and vary independently the eight coefficients of
$ 1,x, y^2,x y^2,x^2 y^2, y,x y,x^2 y. $
Write $F$ for this family. On the eight points of page 103 the evaluations are invertible. The first two handle the axis points. The three terms divisible by $y^2$ interpolate the symmetric remainders at three distinct first coordinates, and the last three interpolate the antisymmetric part. This is the differential of the eight critical values.

== One escaping critical point
At $epsilon=0$ the two homogenized cubic derivatives meet at infinity at $[1:0:0]$. In coordinates $v=y/x$, $w=1/x$ the two linear terms at the original polynomial are $3c w$ and $-4v$. The intersection is simple. The eight varying coefficients preserve this point at $epsilon=0$, and leave the linear system invertible nearby. The implicit functions satisfy
$ w=-4epsilon/(3c)+O(epsilon^2), quad v=O(epsilon). $
Indeed no added term contributes a linear $v$ or $w$ to the first homogenized equation. In particular $y$ stays bounded. The ninth height is
$ H=-frac(27c^4,256 epsilon^3)+O(epsilon^(-2)). $
For $F$ the two principal Hessian entries at this point have respective leading signs $"sign"(epsilon)$ and negative, with orders $-1,-2$ in $epsilon$. The mixed entry has order at least $-1$. The point is a saddle for $epsilon>0$ and a maximum for $epsilon<0$.

For either $F$ or $-F$, replace its escaping height $h$ by $(-1/h)^(1/3)$ with the real cube root. This extends analytically across zero with nonzero derivative, of opposite signs in the two families. Together with the eight finite heights it gives local coordinates in both cases by the block derivative above. Label the finite points to match their limiting values. Take the new ninth coordinate small and positive. Thus $F$ with positive $epsilon$ and $-F$ with negative $epsilon$ realize a common open set of height lists and have counts $(2,6,1)$ and $(2,5,2)$. The respective leading quartics have four and two real lines and no multiple complex line. We may take all nine heights distinct.

#pagebreak()
#tag[105   /   AN EXACT PAIR]
= A verifiable nine-point example
One can check the separation without taking a limit. Write
$ H=e x^4+c x^3+b x^2+v x+w + (p x^2+q x+r)y^2+(l x^2+m x+z)y+y^4 $
with $c=1.032622535$ and $b=1.874808635$, both exact rationals. Use the nine remaining coefficients and the eighteen state coordinates as unknowns. Match the following list for $H$ in the first system and $-H$ in the second.
#band[$ -10^11, -0.424, -0.4234, -0.4144, -0.0001,  0.0002, 0.41435, 0.4235, 0.4241. $]
All decimals in the targets are exact. Include the two first derivatives at each point for a square system of size 27. The script #text(font: "DejaVu Sans Mono", size: 9pt)[matched_quartics.py] contains the two rational seed lists and certifies solutions by the contraction argument on page 88.

#table(columns: (24%, 46%, 30%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [System], [Indices in the order above], [Leading term],
 [$H$], [$(1,0,0,1,1,1,2,1,1)$], [$e>0$],
 [$-H$], [$(0,1,1,0,1,1,1,2,2)$], [$e<0$])

The program takes two rational updates with a numerically proposed inverse rounded to a rational matrix. Acceptance uses interval arithmetic alone. The cube radius is $10^(-42)$, with contraction factor below $10^(-36)$ and displacement below $10^(-69)$. The bound on $1-C D H$ for the system implies that the proposed left multiplier $C$ is invertible. The checks also give $p<0$, $p^2>4e$, nonzero Hessian determinants with the stated indices, and absolute affine determinants greater than $1/100$ for every triple.

The nine points exhaust each gradient system by the leading quartic and Bézout. The explicit example is for the single-factor calculation on page 106. The simultaneous statements for arbitrary products and jet orders use generic choices in the open sets on page 104.

#pagebreak()
#tag[106   /   NINE EVALUATION ROWS]
= Why the basic hierarchies agree
Let $F$ be a real quartic with simple leading lines, nine real simple critical points $p_i$ and no three of the points collinear. The expression
$ f(x,y,t)=t^4 F(x/t,y/t) $
is polynomial. Its critical points are $t p_i$, values $t^4 F(p_i)$ and Hessian determinants $t^4 J_i$, where $J_i=det "Hess" F(p_i)$. All points belong to the one central germ, of length nine. Page 96 therefore gives a positive statistical realization in the same rational model for both choices of page 105. One can match the common additive term by rescaling each sample as on page 60.

#band[The ordinary Smith list on any nonempty subset is the corresponding prefix of
$ (0,1,1,2,2,2,3,3,4). $
The centered list subtracts two from every entry. The absolute alternating counts are three and one.]

*Proof.* On the directions the ranks of evaluation by degree at most $j$ on all nine points are $1,3,6,8,9$ through degree four. Indeed the leading gradient cubics are a regular sequence. Reduction by them gives the filtered dimensions of the quotient by the actual derivatives, since the nine distinct points already give dimension nine.

The residue relation is $sum_i P(p_i)/J_i=0$ through degree three. For each homogeneous term this follows by applying the relative trace dual identity to the corresponding function on the scaled family. The order of the trace would be negative if the sum did not vanish. Thus the unique relation at degree three has full support and every eight columns are independent.

Any three points are affinely independent. Any five are independent on quadratics by separating each point with two lines through the others. If a conic vanished on six, multiply it by all affine forms and apply the residue relation. Independence on the three remaining points forces vanishing on those too, a contradiction. Thus every restriction has the ranks obtained by truncating the full ranks at the subset size. Substituting $t p_i$ and comparing image dimensions modulo powers of $t$ gives the lists as on page 3. #h(1fr) □

#pagebreak()
#tag[107   /   LABELLED QUARTICS]
= Full monodromy of the critical points
Let $U$ be the open set of complex polynomials of degree four in two variables with squarefree leading form and nine simple critical points. It is a nonempty Zariski open set in affine space of dimension fifteen. The critical points form a finite étale cover of degree nine. Indeed they stay away from infinity by the leading condition, and the two cubic equations meet transversely.

#band[The cover obtained by ordering all nine points is irreducible. In particular any nonempty real open chart of fully labelled quartics with all points real is Zariski dense in this cover.]

*Proof.* Over two distinct ordered positions the two gradient equations at each give four independent linear equations on the coefficients. Send the positions to $(0,0),(1,0)$ by an affine change. The terms $x,y,x^2,x y$ suffice. Thus the incidence is a vector bundle over an irreducible base before the restriction to $U$. Its nonempty restriction remains irreducible. Monodromy on points is doubly transitive.

For a transposition, fix a sufficiently small $a>0$ and take
$ x^4/4-x^3/3+y^4/4-y^2/2+a x y^2. $
The axis has a double critical point at zero and a simple one at one. Off the axis,
$ y^2=1-2a x, quad x^2 (x-1)+a(1-2a x)=0. $
There are six simple points. Two roots of the cubic are asymptotic to $plus.minus sqrt(a)$ and the third tends to one. Adding $-u x$ and circling $u=0$ interchanges just the two near the origin. Double transitivity now gives every transposition.

The action on orderings is transitive, so that cover is connected. It is smooth, hence irreducible. On a real chart, analytic continuation in the fifteen coefficient variables proves the density assertion. #h(1fr) □

[K] F. Sottile and T. Yahl, #link("https://arxiv.org/pdf/2108.07905#page=8")[*Galois Groups in Enumerative Geometry and Applications*], for this general method of computing monodromy. The incidence and the simple branch above concern the gradient system itself.

#pagebreak()
#tag[108   /   MATCHING GENERIC RANKS]
= Generic choices under an exact constraint
The nine heights are submersion coordinates on each of two full real charts near a matched pair on page 104. This follows already from the nine-parameter inverse there. Alternatively, their differential is evaluation through degree four, of rank nine by the two leading cubics. Keep all fifteen coefficients. By shrinking, each chart has coordinates consisting of the same open ball of height lists and six free real variables.

For each of $r$ independent blocks, choose the two quartics with common heights and independent free variables. The matching space is locally a product of open balls. Choosing either quartic in each block gives one of $2^r$ projections. Every projection is open into the product of $r$ real labelled charts.

#band[Fix any countable collection of matrices of polynomials in the $r$ quartics and their labelled critical coordinates. There exist matched choices for which each matrix has the same rank under *all* $2^r$ projections.]

*Proof.* The complex product of the ordered covers is irreducible by page 107. For each matrix the locus of maximal rank is nonempty Zariski open, by the minors. It is dense on every real open chart by the same continuation argument as before. Its inverse image under each open projection is open dense on the matching space. Apply the Baire category theorem to the countable intersection.

We can require all $9^r$ sums of heights, with one summand from each block, to be distinct. Each forbidden coincidence is a proper linear equation in the independent height lists. #h(1fr) □

== Scope
Each rank test is applied to one chosen tuple at a time. The argument includes all tests specified in advance with rational polynomial entries. Applied to one-row matrices of coefficients, it even gives equality of valuations of any fixed countable collection of rational expressions in these data and $t$, wherever defined. Take coefficients in $t$ in their numerators and denominators. Signs and comparisons involving the two tuples together are outside this argument.

#pagebreak()
#tag[109   /   STATIONARY INTERPOLATION]
= Passing to every jet order
For any selection of factors write $p_i$ for the product points indexed by words of length $r$. Use the scaled polynomials of page 106 and negate both choices in each block. Take the average of the $r$ summands. All $9^r$ critical points $t p_i$ are simple for $t!=0$, with determinant orders $4r$. Their heights are $-t^4$ times the matched averages.

Let $D_(m,d)$ evaluate all state derivatives of orders one through $m$ at *all* $p_i$ on polynomials of degree at most $d$. Let $V_(S,d)$ evaluate values on a subset $S$ in that same basis. Put
$ a_(m,d)(S)="rank" binom(D_(m,d),V_(S,d))-"rank" D_(m,d), $
where the first matrix stacks rows. Use no derivative rows for $m=0$. These are countably many polynomial rank tests on page 108.

#band[The image of the projection of $P_m$ on $S$ modulo $t^k$ has real dimension $sum_(0<=d<k) a_(m,d)(S)$.]
Indeed, collect a convergent series in $(x,t)$ by total degree $d$. A piece is $t^d Q_d (x/t)$ with $deg Q_d<=d$. A derivative of order $l<=d$ on the sheets is $t^(d-l)$ times the derivative on the directions. Higher orders vanish. Thus each degree independently requires $Q_d in ker D_(m,d)$. Every finite set of compatible pieces is realized by their sum. Evaluation on that kernel has the displayed rank difference.

These dimensions for every $k$ determine every projected Smith list by successive differences. The centered ordinary lists shift by $-2r$. The foundation comparison gives the asserted scalar readings.

Finally page 96 realizes each factor in the same rational model. Invertible analytic state changes preserve all $P_m$ by composition. A scale square also preserves them by restriction to zero and extension independent of that variable. Rescale positive samples as on page 60 to match constants exactly. The Morse polynomial of the full model, including the positive scale directions, is
$ (1+6z+2z^2)^j (2+5z+2z^2)^(r-j). $
Evaluation at zero and minus one proves the product theorem. #h(1fr) □

#pagebreak()
#part[IX   /   Fixed pencils and sample restrictions][110   /   A FIXED COVARIANCE PENCIL]
= How many critical points can stay real? <fixed>
In the two global inverses on pages 28–37 the slopes move. Now fix all $m$ distinct slopes and their multiplicities. Vary only the positive group masses of sum one. Suppose the central profile has a critical point of multiplicity $mu>=2$ in the feasible interval. Work locally there with coordinate $x=v-v_0$. In particular $mu<=2m-3$. Put
$ r=min(mu,m-1), quad nu=mu-r, quad
 k=r+(nu mod 2), quad e=mu-k. $

#band[*Fixed pencil theorem.* Near the collision the possible numbers of real points in a simple local fiber are exactly the nonnegative integers at most $k$ of the same parity as $mu$. They are attained by analytic sample paths. The indices alternate in increasing order between zero and one. The first index is zero exactly when the leading score coefficient has sign $(-1)^(mu-1)$.]

For a full collision $mu=2m-3$ the maximum is $m$ for odd $m$ and $m-1$ for even $m$. The center exists by page 31. For instance at seven slopes only seven of eleven points can stay real locally in a simple fiber of this fixed pencil. With moving slopes all eleven can stay real.

== The inverse at this maximum
When $r=m-1$ we recover the normalized sample. If $r<m-1$, fix the remaining parameters by taking a transverse $r$-dimensional affine slice as on page 111. For $k$ ordered real critical points, the following are local coordinates with zero gaps allowed on the boundary.

+ If $k=r+1$, use just the $k-1$ consecutive absolute height gaps.
+ If $k=r$, use those gaps and the mean of the $k$ critical positions.

All sufficiently small such lists occur uniquely, with the all-zero list denoting the original collision. On analytic arcs with positive gaps the orders of these data determine the entire evaluation hierarchy, including the $e$ nonreal points. Pages 111–117 prove these assertions. The seven-slope example on page 119 shows what can happen with fewer real points.

#pagebreak()
#tag[111   /   THE SAMPLE DIRECTIONS]
= Low jets in a fixed family
Put $D(v)=product_i (1-x_i v)$ and
$ C(v)=sum_i w_i product_(j!=i)(1-x_j v). $
Thus $C(0)=1$ and the profile on page 28 is
$ F=log C-sum_i (1-gamma_i) log(1-x_i v). $
The group polynomials form a basis through degree $m-1$, by taking reciprocals and evaluating at the slopes. Unnormalized changes of $C$ therefore give all these polynomials. At the base point the parameter derivatives of $F$ are the quotients $dot(C)/C_0$. Normalizing omits just the constant direction, so the first $m-1$ nonconstant Taylor coefficients vary independently.

Choose $r$ sample directions giving independent coefficients through degree $r$. The score times $C$ equals
$ C'+C sum_i (1-gamma_i)x_i/(1-x_i v), $
linear in the sample. The term from varying the multiplier $C$ vanishes through degree $r-1$ at the center because the central score vanishes to order $mu$. Thus in linear sample coordinates $u=(u_0,dots,u_(r-1))$ we can write
#band[$ F_x=V(x,u) N(x,u), quad
 N=A(x)+sum_(j=0)^(r-1)u_j Q_j (x), $
$ V(0,0)!=0, quad A=x^mu+O(x^(mu+1)), quad Q_j=x^j+O(x^r). $]
The sign of $V$ is fixed. Only its absolute value matters in the height gaps.

== Interpolation at any $r$ real positions
Let $p_1,dots,p_r$ be small, possibly repeated. Impose zeros of $N$ at these points with multiplicities. The divided differences on the consecutive prefixes of lengths one through $r$ give an analytic linear system even at coincidences. At zero the coefficient matrix is the identity. Thus the sample is unique and analytic, still positive. If $R=max abs(p_i)$ then
$ u_j=O(R^(mu-j)). $
Indeed substitute $p_i=R z_i$ and $u_j=R^(mu-j) b_j$, divide the score numerator at $R z$ by $R^mu$ and use the same interpolation system in $z$. At $R=0$ its determinant is one uniformly on the compact set of the normalized positions.

#pagebreak()
#tag[112   /   TRANSLATION AND PARITY]
= When is there one more real point?
For an ordered list $p$ of length $r+1$, fit the first $r$ points by page 111. The extra divided difference of order $r$ of the fitted numerator must vanish. It is an analytic function
$ B(p)=h_nu (p)+O(norm(p)^(nu+1)), $
where $h_j$ is the complete homogeneous symmetric polynomial of degree $j$. Indeed the divided difference of $x^mu$ is $h_nu$. Lower powers in the $Q_j$ drop out, and the coefficient estimate on page 111 controls the rest. The expansion is a Taylor expansion, so one can also differentiate the remainder.

For $l$ arguments use the simplex identity
$ h_d (p)=binom(d+l-1,d) 𝔼 (sum_i theta_i p_i)^d $
with $theta$ uniform on the probability simplex. It follows by integrating monomials.

#band[For even $nu$, $B$ is positive on sufficiently small nonzero real configurations. For odd $nu$, each partial derivative of $B$ is positive there.]

For even degrees the moment is positive on the unit sphere of positions. For odd degrees each differentiated moment is positive there by the same argument with positive factor $theta_i$. Compactness and homogeneity control the errors.

Thus for even $nu$ a noncentral sample has at most $r$ real zeros, counting multiplicities. For odd $nu$ the last position with the first $r$ fixed is unique when it exists, and is simple as a root of the divided difference. This excludes $r+2$ real zeros even with repetitions. In fact the divided difference in the last argument is the quotient by the first $r$ linear factors. The only fitted sample with all $r$ prescribed zeros at zero is the center.

For odd $nu$ prescribe any small nonnegative spacings between $r+1$ positions, at least one positive. Translate from the configuration ending at zero to the one starting at zero. The signs of $B$ at the endpoints are negative and positive by the moment formula, uniformly after scaling by the span. There is exactly one translation, analytic off the collapse. The positions straddle zero. For even $nu$ the $r$ positions can already be prescribed freely.

#pagebreak()
#tag[113   /   THE HIDDEN ROOTS]
= Every remaining leading root is simple
Write $p=(p_1,dots,p_k)$ for a nonzero maximal real configuration, with multiplicities. Divide the analytic score numerator by $product_j (x-p_j)$ on the fitted sample. The quotient is the divided difference of order $k$ at the positions and the variable $x$. It has expansion
$ W(x,p)=h_e (x,p)+O((abs(x)+norm(p))^(e+1)). $
This follows as on page 112 using the bound for $u_j$. Since $e$ is even the quotient is positive for small real arguments and comparable to $(abs(x)+norm(p))^e$, with the constant interpretation for $e=0$.

#band[Scale by $R=max_j abs(p_j)$ and take any limiting normalized tuple $z$. The $e$ remaining roots have distinct nonreal leading positions, the simple roots of $h_e (X,z)$.]

*Proof.* The scaled monic limit is
$ P(X)=X^mu+sum_(j=0)^(r-1) b_j X^j
 = h_e (X,z) product_j (X-z_j). $
The coefficients on the left follow by interpolation and those on the right by the quotient formula. The power sums of all roots vanish in degrees $1,dots,e$ by Newton identities. If there were a repeated nonreal root, take $T$ to be the product of the distinct nonreal linear factors. It is strictly positive on the real line and of degree at most $e-2$ by conjugation. The sum of $X^2 T(X)$ over all roots with multiplicities must be zero. Yet it is positive because the real tuple contains a nonzero entry. This contradiction proves simplicity. The scaled auxiliary roots persist by the implicit function theorem. #h(1fr) □

The preceding argument applies up to all real merging faces away from the origin. On a family with $k$ distinct real points the nonreal points are therefore also simple near the collision. The profile second derivative has alternating signs at the ordered real points, starting with $"sign"(V) (-1)^(k-1)$. The scale square is positive. This gives the indices on page 110.

#pagebreak()
#tag[114   /   ATTAINABLE COUNTS]
= Filling the smaller real counts
Every nonreal point has a conjugate. Pages 111–113 give the maximum in the theorem. For its lower counts use the same scaled numerator with $u_j=t^(mu-j)b_j$. As $t$ tends to zero, $N(t X,u)/t^mu$ tends to
$ P(X)=X^mu+sum_(j=0)^(r-1)b_j X^j. $
Any choice of this polynomial with simple roots gives the same number of real roots for all sufficiently small positive $t$, by analytic continuation. These are all $mu$ roots near the collision.

#band[Take $d=mu-r+1$. For any monic real polynomial $Q$ of degree $r-1$ with simple nonzero roots, set
$ P(X)=X^mu plus.minus epsilon^(r-1) Q(X/epsilon). $
At small fixed $epsilon>0$ it has $r-1$ inner roots asymptotic to $epsilon$ times the roots of $Q$, and $d$ outer roots tending to the roots of $X^d plus.minus 1$.]

This follows by scaling near zero and by the nonzero roots of the limiting polynomial. All are simple. The inner group admits every count of the appropriate parity. An even $d$ gives either zero or two real outer roots. An odd $d$ gives exactly one. Thus all required positive counts occur, and when $mu$ is even the count zero also follows by taking $X^mu+1$. This completes the root count proof. #h(1fr) □

== Meaning of the local restriction
The center and the slopes stay fixed during the construction. Positivity of the sample is open. If $r<m-1$, all counts already occur on the chosen transverse slice, and no fiber off that slice can exceed $mu=k$. For larger collisions the slice is the entire normalized sample space.

For the full collision with equal group multiplicities the slopes may be taken as the Chebyshev nodes of page 31 before endpoint normalization. The profiled central score then has positive leading coefficient. The maximum number of local likelihood maxima is $(k+1)/2$ since $mu=2m-3$ is odd.

#pagebreak()
#tag[115   /   THE FIXED PENCIL INVERSE]
= From positions to absolute gaps
Use all $k$ real positions with repetitions. The source coordinates are their spacings and, for $k=r$, their mean $b$. For $k=r+1$ use the unique translation on page 112. Send the spacings to the corresponding absolute gaps of $F$ and retain $b$ when present. Merged positions give zero gaps. Between two consecutive distinct positions the score has constant nonzero sign by page 113.

#band[On each fixed merging face away from total collapse at the center the differential is invertible in the face coordinates.]

*Proof.* Write $z_i$ for the distinct positions and $m_i$ for their multiplicities. A variation fixing the gaps has $H=dot(F)$ constant at all these points, since state derivatives vanish. Preserving the multiplicities gives
$ H^((l))(z_i)=0 quad (1<=l<m_i), quad
 H^((m_i))(z_i)=-dot(z)_i F^((m_i+1))(z_i). $
Subtract the constant. The resulting function has at least $k$ zeros counted with multiplicities. The parameter derivatives together with one are independent through degree $r$ by page 111. Every nonzero linear combination has at most $r$ zeros sufficiently near zero, uniformly in the sample. Indeed normalized coefficients have compact limits, and the order of any limiting combination is at most $r$. Use a small complex circle and continuity of the zero count.

For $k=r+1$ the combination must vanish identically. For $k=r$ a nonzero combination must have precisely the specified zeros. After division by the common real-root polynomial the two functions $H-"constant"$ and $F_x$ therefore have quotients of constant nonzero sign. The displayed formula forces all $dot(z)_i$ to have the same strict sign, contrary to fixed mean. In both cases independence gives zero sample variation, and then zero position variations. #h(1fr) □

The same proof holds for the limiting polynomial family with derivative $X^mu+sum_(j<r)b_j X^j$. Its parameter derivatives as a potential span the powers one through $r$. In that family there is no smallness restriction.

#pagebreak()
#tag[116   /   SURJECTIVITY AND UNIQUENESS]
= The entire small cone of gap lists
Use radial coordinates $lambda>0$ on the source, normalizing the sum of spacings plus $abs(b)$ to one, with $b$ omitted when absent. The normalized directions form a compact set. Positions divided by $lambda$ extend analytically in that radial parameter locally in each direction. For odd $nu$ divide the translation equation of page 112 by $lambda^nu$ and use the strictly positive derivative of the limiting equation. Its normalized span is one, even at a merger.

Write $g_j$ for the absolute height gaps. Set
$ T=sum_j g_j + abs(b)^(mu+1) $
again omitting the mean term when absent. Integration of the scaled numerator on page 113 gives
#band[$ T=lambda^(mu+1) B(lambda,"direction"), quad B(0,"direction")>0. $]
The coefficient and its radial derivative are continuous and uniformly bounded near the normalized compact set. The limiting coefficient uses the scaled polynomial and the fixed absolute value of $V(0,0)$. A nonzero span supplies a strictly positive integral. At zero span the mean is nonzero. Thus $T$ increases strictly on every sufficiently short radial segment, uniformly.

== Properness on each face
Restrict to $T<epsilon$ for a sufficiently small positive $epsilon$. On each nonzero face with prescribed positive gaps the source is connected by the radial description. When all gaps vanish and a mean is used, the position list is already fixed by that mean. A compact set in any open target face has compact inverse image there. Indeed a sequence has a convergent subsequence in the closed small neighborhood. A positive gap cannot have a limiting zero spacing or conversely, and the outer radial boundary has been excluded.

Page 115 now gives a proper local diffeomorphism onto the corresponding connected target face, which is convex. Hence it is a diffeomorphism. Including the smaller faces gives a continuous inverse by the same compactness argument and uniqueness on each face. The zero data correspond to the center. This proves the local inverse of page 110. For the homogeneous limiting map the identical proof works globally by scaling. #h(1fr) □

#pagebreak()
#tag[117   /   REAL DATA FOR THE WHOLE ALGEBRA]
= Recovering the nonreal contacts
Take a positive parameter with convergent real Puiseux data tending to the collision and $k$ distinct real points. Write $c_i$ for the orders of real spacings and $h_i$ for the orders of the corresponding height gaps. Use $B$ for the order of the mean displacement when supplied, infinity for zero or absent mean. Put $lambda=min(B,min_i c_i)$. This is the order of the largest absolute real position since the positions straddle zero in the case without a mean.

#band[Every contact involving a nonreal sheet has order $lambda$. The remaining contacts are the interval minima of the $c_i$. For real gaps,
$ h_i=e lambda+c_i+sum_(j=1)^k min_(min(i,j)<=l<=max(i,j-1)) c_l, quad
 lambda=min(B,frac(min_i h_i,mu+1)). $]

The first assertion follows by the distinct nonreal limits on page 113. Their distances supply the first term of the gap formula. The other factors integrate exactly as on page 34. Thus the smallest height order is $e lambda+(k+1) min c_i$, giving the second formula. Subtract $e lambda$ from every height order and use page 34 to recover the real contacts. Vandermonde and the unit scale elimination give all projected colengths. The Hessian determinant order at a simple point is the sum of its contacts with the other points, giving the centered data too.

== Analytic lifting
For analytic positive gaps vanishing at zero and analytic mean when required, let $L$ clear the contact denominators minimally. The inverse positions and sample are analytic in $s=t^(1/L)$ from the right. To see this, write each spacing as $s^(L c_i) a_i$, with unknown positive $a_i$. At scale $lambda$ use the translated limit and the limiting gap map of page 116 for the first split. If every spacing is smaller than this scale, the scaled positions all tend to the given nonzero leading mean. In that case no equation is needed at this level.

At deeper splits the nonreal factor is a fixed positive unit after division by $s^(L e lambda)$, by page 113. Thus the divided equations are analytic and have exactly the invertible triangular blocks on pages 35–36. The implicit function theorem gives the lifts, including the nonreal roots by simplicity after scaling. The real spacings force the stated denominator for ordered positions.

#pagebreak()
#tag[118   /   JACOBIAN AND INFORMATION LOSS]
= What changes off the maximal real locus?
Suppose $r=m-1$ and the $k$ real points are simple. Let $D_R=sum_(i<j<=k) v(p_i-p_j)$ along a Puiseux arc and let $J$ be the Jacobian from independent normalized group masses to the measurements on page 110.

#band[$ v(det J)=cases(D_R & "if " k=r+1, D_R-e lambda & "if " k=r). $]

Indeed the vector $B(x)$ consisting of one and all independent mass derivatives of $F$ is a basis of polynomials of degree at most $r$ divided by $C$, with change of basis a unit. At $r+1$ positions the row determinant is a Vandermonde times a unit. Subtract consecutive rows and expand in the constant column to get the first result. Absolute gaps only change signs.

For $r$ positions append the mean derivative row
$ -frac(1,k) sum_i B'(p_i) / F''(p_i). $
The first slot is zero. For term $i$ the extra confluent evaluation multiplies the Vandermonde expression by $product_(j!=i)(p_i-p_j)/C(p_i)$, by differentiating one more row. By page 113 the denominator $F''(p_i)$ is that same product times $V(p_i,u)W(p_i,p)$. The remaining terms have one sign and order $-e lambda$. This proves the second formula.

== A different inverse with fewer real points
If both the positions and the heights up to translation are known for $l$ distinct real points, two samples in the same pencil have proportional $C$-values there by page 111. Stationarity makes their derivatives proportional with the very same factor. Thus a linear combination of the two numerator polynomials has $l$ double roots.

If $2l>m-1$, degree forces proportionality everywhere. Normalization makes the samples equal. Conversely if $2l<=m-1$, adding a small multiple of the squared real-root polynomial preserves all these observations after normalization. For a simple fiber this can be done without changing the real count. The next example shows that even the colength of the full order can vary at this threshold.

#pagebreak()
#tag[119   /   THREE VISIBLE POINTS]
= The same real solutions at two colengths
Take seven equal-size groups at the roots of the Chebyshev polynomial $T_7$ before endpoint normalization. Use $x$ for the state variable and set $D_j=x^j T_j (1/x)/2^(j-1)$. The central sample has $C_0=D_6$ and $D=D_7$, as on page 31. Put
$ N(C)=7 D C'-6D' C, quad N(C_0)=c x^11, quad c>0. $
The score is $N(C)/(7 D C)$. Write $phi_1=N(x^2/14)$ and $phi_3=N(x^4/28)$, with leading terms $x$ and $x^3$. For a small positive parameter set
$ a=t^6, quad gamma=-frac(a^11+t^16 phi_3 (a),phi_1 (a)), $
$ C_A=C_0+c(t^16 x^4/28+gamma x^2/14), quad
 C_B=C_A+frac(c t^6,42)x^2 (x^2-a^2)^2. $
Both are analytic with positive masses near zero. The denominator of $gamma$ cancels after taking out $a$. The three real positions $-a,0,a$ have identical values and scale coordinates. Their indices are $0,1,0$.

#band[The projected orders on all real labels coincide. Each real Hessian determinant has order 28 in both families. Yet the full colengths are 122 and 98.]

*Proof.* Substitute $x=t^s X$ in the two numerators and divide by the leading scalar. The successive limiting polynomials at the nonzero root scales are
#table(columns: (18%, 20%, 62%), stroke: none, inset: 4pt,
 [$A$], [$2,6$], [$X^11+X^3$, $X^3-X$],
 [$B$], [$1,5,6$], [$X^11+X^5$, $X^5+X^3$, $X^3-X$])
Each nonzero root is simple. The origin is the remaining real root. Thus the pair orders in $A$ are two on 52 pairs and six on three. In $B$ they are one on 45 pairs, five on seven and six on three. Summation proves the claims by Vandermonde, including the sums at each real label. #h(1fr) □

The program #raw("invariants/lab/fixed_pencil.py") checks the limits exactly and verifies positivity and the real counts also at $t=1/4$.

#pagebreak()
#tag[120   /   ARBITRARY ODD REAL COUNTS]
= A sharp threshold with fixed real positions
For each odd $l>=3$ and $m>=2l+1$ take the same Chebyshev construction with $m$ groups. Put $n=2m-3$, $d=n-l$, $b=n-2l+1$ and $q=(n-1)/(l-1)$. The residual counts $d,b,l-1$ are even and $1<2<q$. Fix an integer $L>q$ and any $l$ distinct real numbers $z_i$, including zero. Put $p_i=t^L z_i$.

#band[Two analytic positive sample paths have precisely these real solutions with identical heights, scale coordinates, indices and real restriction tables, ordinary and centered. The difference of their full colengths is $d b/2$.]

Normalize the linear numerator $m D C'-(m-1)D' C$ by its positive central leading coefficient to get $x^n$ at the center. Take the basis $Q_j$ of changes on page 111. Define the first sample by fitting $p_i$ with
$ x^n+t^(2d) Q_l (x)+sum_(j<l) u_j Q_j (x). $
Interpolation gives $u_j=O(t^(2d+L(l-j)))$ by scaling at $L$ as on page 111. The scaled limits at orders two and $L$ are $X^n+X^l$ and $product_i (X-z_i)$.

Add to $C$ a positive multiple of $t^b product_i (x-p_i)^2$, chosen so the added normalized numerator starts with $t^b x^(2l-1)$ on scales below $L$. This is allowed by degree, and normalization is unchanged since one $p_i$ is zero. The inner limit is unchanged because $b+L(l-1)>2d$. The new outer limits at orders one and $q$ are $X^n+X^(2l-1)$ and $X^(2l-1)+X^l$, respectively, since $b+q(l-1)=2d$.

All nonzero outer roots are simple and nonreal. The real contacts are $L$ and their extra contributions from the nonreal points are $2d=b+q(l-1)$ in both samples. The two full colengths are
$ 2 binom(n,2)+(L-2) binom(l,2), $
$ binom(n,2)+(q-1) binom(2l-1,2)+(L-q) binom(l,2). $
Their difference gives the claim. #h(1fr) □

#pagebreak()
#tag[121   /   BIFURCATIONS IN SAMPLE SPACE]
= The four multiplicities at fixed slopes <bifurcations>
Keep the pencil fixed as on page 110. Complexify the sample germ at the positive center. Consider the four reduced loci from pages~306, 312 and 314 of the foundation paper for the local critical points alone. They record degeneracy, equal values of two Morse points, one value midway between two others, and equality of two disjoint pair sums. The last three loci are closed from the simple locus. Write $C,M,U,W$ for their ordinary complex multiplicities.

#band[*Fixed pencil multiplicities.* At every local collision of multiplicity $mu>=2$, the normalized sample space has the four versal multiplicities of $A_mu$. Explicitly
$ C=mu-1, quad M=binom(mu-1,2), quad
 U=(mu+1)(mu-1)(mu-2)/2, $
$ W=frac(mu-2,8)((mu+1)(mu-1)(mu-3)+epsilon), $
where $epsilon=1$ for even $mu$ and zero otherwise.]

The formulas in the versal base are classical [15 in the foundation paper]. The issue here is restriction to a family with only $m-1$ effective sample directions. The theorem concerns complex multiplicities of reduced germs. The numbers of real critical points are governed by page 110.

== The deficit can grow
At a full collision with $mu=2m-3$, a versal family modulo constants would need at least $mu-1=2m-4$ effective directions by the critical quotient. The shortfall $m-3$ is unbounded. Nevertheless all four multiplicities agree. For seven slopes and eleven merging points they are $10,45,540,1080$. At most seven points can become real in a simple nearby fiber.

The proof has two parts. For large samples only short quotient algebras are needed. The small remaining cases use exact polynomial computations on slices of the versal univariate deformation. All seven checks are independent of the numerical slopes and multiplicities of the groups.

#pagebreak()
#tag[122   /   SMALL QUOTIENTS]
= A test on the normalized nodes
In the coordinates on page 18 consider any diagonal model with an isolated complex critical point at a positive sample. Center it at the identity by diagonal division and use the resulting normalized nodes $v_i in RR^k$. Suppose evaluation at the nodes has full column rank on the space of polynomials through total degree $q-1$.

#band[For $q=4$ the reduced caustic and Maxwell multiplicities in sample space agree with those of a versal family. At $q=6$ this also holds for the mixed Stokes locus, and at $q=8$ for the pure Stokes locus as well.]

*Proof.* Before normalization the profile derivatives in the sample coordinates are proportional to
$ 1/((1+v_i dot x) S_w (x)). $
The common factor $1/S_w$ is a unit. The geometric series of the remaining functions span all jets through degree $q-1$ by the evaluation rank. The scaling variation is constant, so normalization and adjoining one give the same space. These jets therefore span every algebra quotient of the critical algebra of length at most $q$. Apply the small quotient criterion on pages~337–338 of the foundation paper. The omitted scale square changes none of the loci. #h(1fr) □

== Specialization to one shape variable
For the fixed pencil, page 111 supplies all jets through degree $m-1$. Thus $m>=8$ suffices. If $mu<=m$ the family is already versal up to constants because the univariate critical quotient has basis through degree $mu-1$. This leaves $4<=m<=7$ and
$ m<mu<=2m-3. $
Consequently $5<=mu<=11$ and the sample directions independently control at least the first $r=floor((mu+2)/2)$ nonconstant jets.

The actual multiplicities for this list come from the same four measurements on page~325 of the foundation paper as in a versal family. We verify that restriction adds no repetition of the defining divisors, then check their orders on a generic sample line.

#pagebreak()
#tag[123   /   WEIGHTED INITIAL EQUATIONS]
= Reducing the small cases to seven lines
Work over $CC$ and change the central state coordinate so the function is $X^(mu+1)/(mu+1)$ up to a constant. Take the versal family
$ F=X^(mu+1)/(mu+1)+sum_(j=1)^(mu-1) u_j X^j. $
Use weight one on $X$ and $mu+1-j$ on $u_j$. The map from the actual sample family to this unfolding exists by the flow on page~285 of the foundation paper. Its first $r$ coefficients are submersive by page 111 and reduction in the central algebra. Use these as coordinates on a transverse sample slice. The remaining coefficients vanish at the origin, so their substituted weights are strictly higher than their assigned weights.

The four reduced versal equations can be taken as weighted homogeneous polynomials. The caustic equation is the discriminant of $F'$. For the Maxwell equation multiply
$ (F(X_i)-F(X_j))/(X_i-X_j)^3 $
over unordered pairs of critical points. Each quotient is polynomial in the labelled roots by integrating the monic derivative between them. The product is symmetric and its square is the value discriminant divided by the cube of the caustic equation. For the other two products use page~314 of the foundation paper. Thus the weights of the four equations are
$ mu(mu-1), quad mu(mu-1)(mu-2)/2, quad
3(mu+1)binom(mu,3), quad 3(mu+1)binom(mu,4). $

#band[It suffices to check that the product restricted to $u_j=0$ for $j>r$ is nonzero and squarefree.]

Indeed it is then the weighted initial form of the actual pullback on the chosen slice. A repeated analytic factor would give a repeated factor of that initial form. A repetition on the entire sample base would also persist on the slice. Since the product remains reduced, its different factors share no component. Taking closures away from the caustic therefore gives exactly the claimed reduced loci.

#pagebreak()
#tag[124   /   A FINITE CERTIFICATE]
= Counting distinct zeros by one discriminant
Keep $u_1,dots,u_r$ and let $Q$ be monic with roots all sums of two critical values including doubled labels. Multiply heights by $mu+1$ to clear denominators. If $P$ is the monic value polynomial in this convention, then
#band[$ "disc"(Q)="unit" dot "disc"(P)^(mu+1) U^2 W^2, $
where $U,W$ here denote the mixed and pure equations.]
Overlapping pairs account for $mu-2$ copies of the ordinary discriminant. Two doubled labels contribute one, and comparisons of a double and a pair sharing that label contribute two more.

Vary $u_1$ for odd $mu$, $u_2$ for even $mu$. Fix the remaining coordinates to the entries in their own positions in $(2,3,5,7,11,13)$, truncated to length $r$. Write $w$ for the weight of the varied coordinate. Its axis has a simple configuration away from zero with all pair sums distinct. Indeed the heights up to scaling are either the $mu$-th roots of unity or zero together with the $(mu-1)$-st roots. In both cases the group has odd order. Use the chord argument on page~321 of the foundation paper. An equality $0+z_i=z_j+z_k$ among distinct unit roots would also require a primitive sixth root as a ratio.

Thus every weighted equation has its entire degree in the varying coordinate, with constant leading coefficient. For $R=binom(mu+1,2)$ the discriminant degree is $R(R-1)(mu+1)/w$. The maximum possible number of distinct zeros is the sum of the four weights on page 123 divided by $w$.

#table(columns: (15%, 1fr, 1fr, 1fr, 1fr, 1fr, 1fr, 1fr), stroke: none, inset: 4pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [$mu$], [5], [6], [7], [8], [9], [10], [11],
 [$r$], [3], [4], [4], [5], [5], [6], [6],
 [Degree], [252], [588], [864], [1620], [2200], [3630], [4680],
 [Distinct], [64], [165], [261], [518], [736], [1260], [1675])

All seven attain the maximum already modulo 10009. This gives squarefreeness of the product on the slice. A repeated nonconstant factor would still have positive degree on this line since every weighted factor is nonzero on the axis.

#pagebreak()
#tag[125   /   MULTIPLICITY IN THE ORIGINAL SAMPLE]
= From the certificate to a generic perturbation
The program #raw("invariants/lab/pencil_divisors.py") checks page 124 with integer arithmetic. It evaluates the resultant of $Q$ and $Q'$ at consecutive residues starting at zero, using one more point than its degree. Newton sums of the derivative roots, multiplication by the scaled height modulo $F'$ and the symmetric-square trace identity on page~330 of the foundation paper supply $Q$. The program interpolates the resultant by forward differences. Its nonzero leading coefficient and the degree of its greatest common divisor with its derivative give the two rows of the table.

All degrees are below the prime. The number of distinct zeros cannot increase on this reduction with degree preserved, by the rank of the Sylvester matrix with the derivative. Equality with the characteristic-zero upper bound follows. This finishes the reducedness test.

== Order along a generic sample line
For the remaining short families on page 122, take $u_j=t b_j+O(t^2)$ along a generic line. In particular $b_1 b_2!=0$. The roots have leading positions $z_i t^(1/mu)$ with $z_i^mu=-b_1$. Their heights, up to a common additive function, are
$ frac(mu b_1, mu+1) z_i t^(1+1/mu)+ b_2 z_i^2 t^(1+2/mu)+O(t^(1+3/mu)). $
The first motion of the scaled state contributes nothing to the second term by stationarity.

All pair differences and mixed relations have order $1+1/mu$. For pure relations the only increase is $1/mu$ on two antipodal pairs when $mu$ is even. This happens $binom(mu/2,2)$ times, since the corresponding second moments differ. The caustic order is $mu-1$ from the root differences. Taking the products of page 123 gives the displayed formulas on page 121. Since the pullbacks are reduced, these are the required multiplicities. #h(1fr) □

Thus the loss of real critical points in a fixed pencil is compatible with equality of all four complex multiplicities. The restriction on real counts depends on the number of independently adjustable low jets.

#pagebreak()
#part[X   /   Uniform growth and quintic designs][126   /   UNIFORM SIZE IN HIGH DEGREE]
= Almost linear growth in the Milnor bound <sparse>
Controlling every Taylor coefficient of degree at most $M+1$ costs order $M^k$ diagonal entries in a model with $k$ shape variables. The unfolding question of page 17 allows a change of state coordinates. Its cost has a different growth rate.

#band[*Uniform size theorem in fixed dimension.* For every fixed $k$ there is a constant $C_k$ such that the local realization theorem on page 17 holds with at most
$ C_k M log^k (2M) $
variances. One rational linear model works for all the germs at that bound. The center can always be the identity. The general lower bound is $M$ variances.]

Here $log^k (2M)$ denotes the $k$-th power of the logarithm. The lower bound follows by requiring a versal unfolding of a single length-$M$ critical point. Modulo constants this requires $M-1$ parameters, whereas normalized data give at most $n-1$. Such a germ exists in each dimension by adjoining squares to a univariate power. Page 173 gives a single logarithm by varying the weights with the quotient. The optimal linear bound on page 368 uses different local coordinates. The cross construction here gives more control in the original variables.

== Two reductions
First we replace the whole jet by a quotient of length linear in $M$. A diagonal change of variables degenerates this quotient to a monomial basis inside a single hyperbolic cross. The required sample must work before the particular ideal is known.

Second we construct a positive moment rule on that cross. There are two different measures to control. The uniform law on the chosen nodes fixes the logarithmic part of the objective. Its Dirichlet mean law fixes the reciprocal moments needed of the sample weights. A cubature theorem for a prescribed measure alone would leave the second requirement unresolved.

The proof uses independent random nodes to obtain existence, followed by rational perturbation. It does not specify optimal constants or a minimal model for each $M$. The exact small minima on pages 90–101 and page 164 use different arguments.

#pagebreak()
#tag[127   /   A SMALLER QUOTIENT]
= Which coefficients need to match?
Let $f$ be the central real analytic potential after subtracting its constant, $J$ its gradient ideal, $frak(m)$ the maximal ideal in the local ring $R$, and $mu<=M$ the length of $R slash J$. Complex isolation gives the same length over the reals. Use
$ I=frak(m) J^2, quad N=(k+1)M+binom(k+1,2). $

#band[*Finite matching.* The quotient $R slash I$ has length at most $N$. Any analytic potential congruent to $f$ modulo $I$ has the same gradient ideal and is analytically right equivalent to $f$, preserving the center.]

The length of $J slash J^2$ is at most $k mu$ by the generating list. The dimension of $J^2 slash frak(m)J^2$ is at most the number of pair products. This proves the length bound. For a difference $H in I$ we have
$ H in frak(m)^2 J, quad nabla H in frak(m) J $
by $J subset.eq frak(m)$ and the product rule. Thus $nabla H=B nabla f$ with $B(0)=0$. The invertibility and flow argument on page 20 applies directly.

== A single list for all ideals
Use the hyperbolic cross of nonnegative multi-indices
$ cal(H)_N={alpha: product_(i=1)^k (1+alpha_i)<=N}. $
It is closed under coordinatewise decrease. Every downward closed set of at most $N$ monomials is contained in it, by counting the divisors of each monomial. Its size is comparable to $N log^(k-1)(2N)$ for fixed $k$. Indeed for $k=1$ the size is $N$. For the upper bound sum over the first coordinate and apply induction with the harmonic sum. For the lower bound restrict that summation to $1+alpha_1<=sqrt(N)$.

Our positive rule will use at most one further logarithmic factor above this dimension. Moment control on the entire cross is a sufficient condition. The lower bound on page 126 does not require that condition.

#pagebreak()
#tag[128   /   SCALING THE IDEAL]
= One model before the germ is known
Assume a rational node set $v_i$ has full evaluation rank on $cal(H)_N$ and a strictly positive baseline sample $w^0$ gives $S_(w^0)=B$ in all coefficients of this cross, in the notation of page 18. We show that it realizes the required germs.

The ideal $I$ of page 127 contains $frak(m)^N$ by length. Compute in the quotient by that power. Give the variables positive integer weights $b_i$ separating the finitely many monomials, for instance successive powers of $N+1$. Row reduce $I$ with columns in increasing weight. The pivot monomials are closed under multiplication within the truncation, since multiplication preserves the ordering whenever the initial monomial survives. The remaining monomials $Lambda$ are downward closed and belong to $cal(H)_N$.

#band[Apply the state substitution $x_i arrow.r epsilon^(b_i)x_i$ with small $epsilon>0$. After dividing each pivot row by its pivot power of $epsilon$, its tail tends to zero. The quotient projection onto $Lambda$ extends analytically to $epsilon=0$, where it just reads the coefficients in $Lambda$.]

Write $f_epsilon,I_epsilon$ for the transformed objects. At the limit the projected equation
$ S_w = B exp(f_epsilon) mod I_epsilon $
holds at $w=w^0$ since $f_epsilon$ tends to zero. Its matrix in $w$ has full row rank by the assumed evaluation rank and the nonzero multinomial coefficients on page 18. Keep a nonsingular minor and solve for its columns for small $epsilon>0$. The resulting weights stay positive and the constant equation gives total mass one.

The jet logarithm is valid in this finite local quotient. Page 127 applies since $I_epsilon=frak(m)J(f_epsilon)^2$. The sample derivatives and one span the same quotient, as multiplication by $1/S_w$ is invertible and the removed scaling direction gives one. In particular they span the critical quotient. Undo the state changes and apply the unfolding argument on page 21. This proves the realization once the assumed node set is supplied.

#pagebreak()
#tag[129   /   A POSITIVE RULE ON THE CROSS]
= Two laws on the same nodes
For a probability $P$ on the cube $[-1,1]^k$, write $D(P)$ for the law of
$ Y=sum_(j>=1) W_j X_j, quad W_j=U_j product_(l<j)(1-U_l), $
where the $U_j$ are independent uniform variables on $(0,1)$ and the $X_j$ are independent draws from $P$, independent of the weights. The recursion of page 41 gives the formal identity
$ 𝔼 (1+Y dot x)^(-1)=exp(-𝔼 log(1+X_1 dot x)). $
In particular for the empirical law $P_n$ of the nodes the right side is the actual $B$ of the model.

#band[*Positive cross rule.* For $n$ at most $C_k N log^k (2N)$ there exist nodes such that every nonzero real polynomial $f$ supported on $cal(H)_N$ and nonnegative on the nodes satisfies
$ integral f dif D(P_n)>0. $]

This criterion excludes a vanishing polynomial on the nodes by also testing its negative. It implies by finite-dimensional separation that the moments of $D(P_n)$ are in the interior of the convex hull of the node evaluations in the affine space of constant moment one. Thus all weights can be strictly positive by page 20. The criterion and the transform identity give exactly the two hypotheses on page 128.

== Proof plan
Take $P$ to be product arcsine measure, the image of uniform measure on the $k$-torus by coordinatewise cosine. We shall find one empirical measure $P_n$ such that, writing $Q=D(P)$ and $Q_n=D(P_n)$,
+ nonnegativity on its nodes implies $integral f dif Q >= (1/2) integral abs(f) dif Q$ on the cross,
+ $abs(integral f dif (Q_n-Q)) <= (1/4) integral abs(f) dif Q$ on the same space.

The second comparison is signed. In its proof we control the effect of each random weight $W_j$ on the active degrees of the polynomial. Constants in the estimates may depend on $k$.

#pagebreak()
#tag[130   /   WEIGHTED DENSITY]
= The law at the edges of the cube
Write $p(z)=1/(pi sqrt(1-z^2))$ for the arcsine density and $w(x)=min_i (1-x_i^2)$. For $tau>0$ put $Z=sum_j W_j^tau$. We need a comparison also under a change in the distribution of the weights.

#band[*Density lemma.* For any fixed $A>=0$ the following inequalities hold for measures on the cube, with positive constants depending only on $k,tau,A$.
$ c w dif P <= dif Q <= 𝔼 [exp(A Z) bold(1)_(Y in dif x)] <= C w dif P. $]

For the lower bound let $delta=min_i (1-abs(x_i))$, comparable to $w(x)$. Condition on $1-U_1<=delta/4$ and on the remaining normalized sum. The inverse image of $x$ under the first affine step lies in the cube and its coordinate distances to the boundary are comparable with the original ones. Its conditional density is at least a fixed multiple of the product density. The event has probability $delta/4$.

== Three elementary facts
First $Z$ has every positive exponential moment. For $s>=1$ the triangle inequality in $L^s$ and the geometric sum of the norms of the residual masses to power $tau$ give
$ norm(Z)_(L^s)<=1/(1-(1+tau s)^(-1/s))=O_tau (s/log(2+s)). $
Expansion of the exponential proves the assertion.

Second, the one-dimensional marginal of $Y$ is semicircle on $[-1,1]$. In the transform on page 129 the uniform angle gives the moments $binom(2j,j)/4^j$ in even degrees and zero in odd degrees. The exponential is $2/(1+sqrt(1-z^2))$ by logarithmic differentiation. This is the generating function of the moments of $2 sqrt(1-x^2)/pi$ by beta integration. In particular $1/(1-Y_1)$ belongs to $L^s$ for $s<3/2$.

Third, conditional on all weights, the coordinates are independent with a common scalar density $g_W$. We quantify this statement next.

#pagebreak()
#tag[131   /   CONDITIONAL DENSITIES]
= Keeping one coordinate for the boundary
Write $alpha>=beta>=gamma$ for the three largest weights. The characteristic function of one arcsine variable at frequency $z$ is bounded by $C(1+abs(z))^(-1/2)$. In the angle integral for $abs(z)>1$, remove intervals of length $abs(z)^(-1/2)$ at the endpoints of $[0,pi]$ and integrate by parts on the rest. The reciprocal sine has total variation of order $abs(z)^(1/2)$ there.

Keep the three factors at $alpha,beta,gamma$ and bound all other factors by one. Fourier inversion, splitting the integral at the three reciprocal weights, gives
$ norm(g_W)_infinity <= C (1+log(beta/gamma))/sqrt(alpha beta). $
If $1-abs(z)>=4(1-alpha)$, condition instead on everything except the largest term. The arcsine density on that term bounds $g_W (z)$ by $C p(z)$. Combining gives
#band[$ g_W (z)/p(z) <= K(W)= C(1+sqrt((1-alpha)/(alpha beta))(1+log(beta/gamma))). $]

Here $K(W)$ and $1/alpha$ have all finite moments. For an integer $l>=3$, except on a set of probability exponentially small in $l$, the first three weights exceed $exp(-l/4)$ and the remaining mass after the first $l$ terms is smaller than that threshold. Use the finite products of uniforms for the first assertion and Markov's inequality with mean $2^(-l)$ for the second. Thus $(1-alpha)/beta<=l+1$, $1/alpha<=l+2$ and $log(1/gamma)<=l/4$ on this event.

Choose a coordinate nearest the boundary and reflect it to $z=1-delta$. By the conditional product law it suffices to show
$ 𝔼 [exp(A Z) K(W)^(k-1) g_W (z)/p(z)] <= C delta. $
On $alpha<delta$ this follows from the moment bounds, since $bold(1)_(alpha<delta)<=delta/alpha$. The next argument treats the remaining event without any logarithmic loss near a corner.

#pagebreak()
#tag[132   /   SIZE-BIASED SAMPLING]
= A uniform bound under tilting
Sample one weight with probability equal to its mass. Its size $u$ is uniform, and the remaining ranked weights divided by $1-u$ have the original ranked law independently of $u$.

For completeness start with $n$ symmetric Dirichlet weights of parameter $1/n$ and sample successively in proportion to the remaining mass. At draw $j<n$ the chosen fraction of the remainder has beta parameters $1+1/n,1-j/n$, by multiplying the marginal density by the fraction and normalizing. The rescaled rest is independent by the Dirichlet density. For fixed $j$ these fractions tend jointly to independent uniforms. The expected remaining mass after $l$ draws is at most $2^(-l)$. Hence the ordered lists converge in law in $ell^1$, also after decreasing rearrangement. A fresh size-biased draw passes to the limit by using an independent uniform in the cumulative sums. This proves the assertion. See [L] for the classical framework.

== The contribution of the largest term
Use the sampled term only when it is the largest and $u>=delta$, dividing by $u$ to undo its selection probability. Denote the remaining normalized weights by $W'$, their first two ranked weights by $a,b$, and their scalar mean by $Y'$. Then $u>=(1-u)a$, so $1/u<=2/a$. Moreover $beta=(1-u)a$, $gamma=(1-u)b$. Thus the selection correction, $exp(A Z)$, $K(W)^(k-1)$ and one further factor $u^(-1/2)$ have product bounded by a function of $W'$ with all finite moments. Use page 131 and $Z<=1+Z'$.

Put $D=1-Y'$. Conditional on the remaining mean, the density of $u X+(1-u)Y'$ at $1-delta$ divided by $p(1-delta)$ is at most
$ C u^(-1/2) sqrt(delta/(delta-(1-u)D)) $
when $(1-u)D<delta$, and zero otherwise. This follows from the arcsine density and $delta<=u$. After removing the bounded factors above, integration in $u$ gives at most $2 delta/D$ for the square root with its indicator. Hölder's inequality and the semicircle marginal on page 130 give the desired bound. #h(1fr) □

#pagebreak()
#tag[133   /   SAMPLING THE CROSS]
= A kernel adapted to the boundary
Pass to uniform angles with $x_i=cos theta_i$. A polynomial supported on $cal(H)_D$ has frequencies $v$ satisfying $product_i (1+abs(v_i))<=D$. Use normalized Haar measure. In the two sampling estimates below take either $b=1$ or $b(theta)=min_i sin^2 theta_i$, corresponding to $w$ on page 130.

To reproduce univariate frequencies through $d>=1$ choose a real even smooth function $psi$ equal to one on $[-1,1]$ and zero outside $[-2,2]$. Use the kernel
$ K_d (theta,eta)=(1-cos(4d eta)) sum_(l in ZZ) psi(l/d) exp(i l(theta-eta)). $
The cosine shifts all tested frequencies outside the multiplier support. The sum is bounded by $C_M d (1+d abs(theta-eta))^(-M)$ for any integer $M$, using circular distance. Indeed apply $M$ finite differences to the coefficients, of total absolute sum $O_M (d^(1-M))$, and use the direct $O(d)$ bound near zero.

Put $A_0=K_1$ and $A_j=K_(2^j)-K_(2^(j-1))$ for $j>=1$. In $k$ variables sum the products of the $A_(j_i)$ over $sum_i j_i<=L$, with $L=ceil(log_2 (2^k D))$. Call the resulting kernel $K$. It reproduces the cross. For a given frequency differences beyond the first sufficient degree in each variable vanish, and the entire remaining box of indices fits in the sum.

#band[For $b=1$ use $R=K$. For the other weight use the $k$ kernels
$ R_i (theta,eta)= b(theta) K(theta,eta)/sin^2 eta_i. $
They are trigonometric polynomials of coordinate degrees $O_k (D)$ in $eta$ by the factor $1-cos(4d eta_i)$. The relevant kernel $b(theta)K(theta,eta)/b(eta)$ agrees, for each $eta$ off the coordinate walls, with one of the $R_i$.]

The vanishing factor was chosen in the integration variable. It permits division by the boundary weight without losing spatial localization.

#pagebreak()
#tag[134   /   THE SAMPLING ESTIMATE]
= Uniform control of the empirical error
For any of the kernels $R$ on page 133, set $B=D log^(k-1)(2D)$. Uniformly in $eta$,
$ norm(R)_infinity<=C B, quad integral abs(R(theta,eta))^2 dif theta<=C B. $
Indeed the summand indexed by $j$ is bounded by
$ C product_i 2^(j_i) (1+2^(j_i) abs(theta_i-eta_i))^(-3). $
For the quotient in coordinate $i$ use $b(theta)<=sin^2 theta_i$ and bound the cutoff by $C min(1,2^(2j_i) sin^2 eta_i)$. This loses at most two powers of localization. Summation gives the first bound. For the second, the integral of two such majorants is at most $C 2^(sum_i min(j_i,l_i))$. Group pairs by their coordinatewise minimum $v$. For that minimum there are at most $(1+L-abs(v))^(2k)$ choices, with $abs(v)=sum v_i$. Summing first by $abs(v)$ proves the claim.

Let $P_n$ be the empirical measure of $n$ independent draws from $P$. Take the supremum of $abs((P_n-P)g)$ over $g=b f$ and $g=b abs(f)$ with $P(b abs(f))<=1$ on the cross. Denote it by $Delta_D (b)$.

#band[$ 𝔼 Delta_D (b) <= C (sqrt(B log(2D)/n) + B log(2D)/n). $]

*Proof.* Symmetrization and the contraction inequality for the absolute value reduce the expectation, up to a constant, to the signed average for $b f$. By reproduction it is bounded by a constant times
$ 𝔼 max_R sup_eta abs(frac(1,n) sum_(j=1)^n epsilon_j R(theta_j,eta)), $
with independent uniform signs $epsilon_j$. Indeed integrate against $b(eta) f(eta)$ and use its norm bound. In $eta$ a fixed net of polynomial size in $2D$ suffices up to a factor two. Each Fourier coefficient is bounded by the sup norm so even the direct sum of the derivative bounds gives such a net. The two estimates above and Bernstein's inequality for bounded independent summands give the displayed expectation by a union bound and tail integration. #h(1fr) □

#pagebreak()
#tag[135   /   SIMULTANEOUS SAMPLING]
= One set of nodes for all smaller crosses
For fixed small $epsilon>0$ we may take $n<=C_(k,epsilon) N log^k (2N)$ and achieve
#band[$ Delta_N (w)<=epsilon, quad
 Delta_D (1)<=epsilon (D/N)^(1/4) quad (1<=D<=N). $]

Indeed use the previous expectation bound at $N$ and all smaller dyadic levels. Increasing the constant in the sample size makes the expectations at most any fixed multiple of $(D/N)^(1/2)$. Markov's inequality and a geometric sum give a positive probability for all the requirements. Adjust the constant for levels between powers of two by nesting.

If $f$ is nonnegative on the nodes, $P_n (w f)=P_n (w abs(f))$. Hence $P(w f_-)<=epsilon P(w abs(f))$ where $f_-$ is the negative part. The two-sided comparison on page 130 gives $Q f>=(1/2) Q abs(f)$ for sufficiently small $epsilon$.

== A useful crude sup norm
For all $f$ in the cross,
$ norm(f)_infinity <= C N^(2k+2) Q abs(f). $
By the univariate Markov bound [B] in each coordinate, $abs(f)$ is at least half its maximum in a box of side comparable with $N^(-2)$ near a maximizer. Take a smaller box at distance at least $c N^(-2)$ from each boundary. The product arcsine density is bounded below and $w>=c N^(-2)$ there. Apply page 130.

== Probability inputs in the estimate
Symmetrization on page 134 follows by introducing an independent copy of the sample, using Jensen and randomly exchanging each pair. For the contraction step first remove the outer absolute value at cost two using symmetry and the zero function. Holding the other signs fixed, the contribution of one sign is the average of two suprema. Combine them as a supremum over two functions. The difference of their absolute values at the remaining point is bounded by the absolute value of their difference. Interchanging the functions realizes either sign in the latter supremum. Repeat over all coordinates.

#pagebreak()
#tag[136   /   A SMALL RANDOM COEFFICIENT]
= How much degree survives a contraction?
The set of nodes on page 135 samples one copy of the product arcsine law. To sample the mean law, we will change one atom of a random convex combination at a time. A uniform error bound at degree $N$ would charge the same cost to every atom. Smaller coefficients permit smaller crosses.

#band[Let $0<u<=1$, $abs(a_i)<=1-u$ and $f$ be supported on $cal(H)_N$. For each fixed $B>0$ the function $x arrow.r f(a+u x)$ can be approximated within $N^(-B) norm(f)_infinity$ on the cube by a polynomial supported on $cal(H)_D$ with
$ D<=min(N, C_(k,B)(N sqrt(u)+N^(1-1/k) log(2N))). $]

*Proof.* Expand in products of Chebyshev polynomials on the same downward closed set. The coefficients are bounded by $2^k norm(f)_infinity$ by cosine orthogonality. In each nonconstant product choose a coordinate of largest degree $d$. On the strip $abs(Im theta)<=1$, $z=a_i+u cos theta$ is at distance at most $C u$ from the interval. Writing $z=(w+w^(-1))/2$ with $abs(w)>=1$ gives
$ abs(w)+abs(w)^(-1)=abs(z-1)+abs(z+1)<=2+C u. $
Thus $log abs(w)<=C sqrt(u)$ and $abs(T_d (z))<=exp(C d sqrt(u))$. Contour translation bounds the tail of its cosine expansion past $l$ by $C exp(C d sqrt(u)-l)$.

Retain at most degree $min(d,ceil(C d sqrt(u)+C_(k,B) log(2N)))$ in this coordinate. Keep the other factors unchanged. Their absolute values are at most one on real inputs. There are at most $N^k$ products, so the stated uniform error follows with an appropriate constant. If the original product of shifted degrees was $H$, the chosen factor had $d+1>=H^(1/k)$. The new product is bounded by $C(H sqrt(u)+H^(1-1/k) log(2N))$ and also by $H$. This proves the claim. #h(1fr) □

#pagebreak()
#tag[137   /   CHANGING THE BASE LAW]
= Replacing the random atoms
We now compare $Q_n=D(P_n)$ with $Q=D(P)$. Fix $B>2k+5$ on page 136 and take $l=ceil(C_k log(2N))$ large enough as specified below. Condition on all weights. Replace the first $l$ draws one by one, leaving every other draw initially under $P$.

At a replacement of weight $u=W_j$, hold the other draws fixed. The test is $g(x)=f(a+u x)$ with $abs(a_i)<=1-u$. Pages 135–136 give
$ abs((P_n-P)g) <= eta_j P abs(g) + b, quad
 P_n abs(g) <= (1+eta_j)P abs(g) + b, $
where $b=3 N^(-B) norm(f)_infinity$ and
$ eta_j = C epsilon (W_j^(1/8)+ N^(-1/(4k)) log^(1/4)(2N)). $
Indeed use the approximating polynomial and the Lipschitz property of absolute value. Take $epsilon$ sufficiently small in these bounds. The errors are uniform in the remaining draws. For $Z=sum_j W_j^(1/8)$ we have
$ R= product_(j<=l) (1+eta_j)<=exp(C' epsilon (1+Z)), $
since $l N^(-1/(4k)) log^(1/4)(2N)$ stays bounded at fixed $k$.

#band[Writing $A_0=𝔼 [abs(f(Y)) bar.v W]$ for the original conditional absolute mean, the change in the signed conditional mean after $l$ steps is bounded by
$ (R-1) A_0 + l R b. $]
In fact the current absolute mean is at most the initial mean plus the accumulated bound on changes. Induction using both inequalities above proves the claim.

The expectation of the first term is at most $C'' epsilon Q abs(f)$ by the tilted estimate on page 130, since $R-1<=C epsilon exp(C(1+Z))$. The second is at most $C l N^(-B) norm(f)_infinity$ by the exponential moment bound. Only the change in the unused tail remains.

#pagebreak()
#tag[138   /   POSITIVITY AND RATIONALITY]
= A single model for all the quotients
Couple the remaining draws arbitrarily, keeping the weights fixed. The sup distance between the two convex combinations is at most twice the remaining mass. Its expectation is bounded by $2^(1-l)$. The coordinatewise Markov inequality bounds the extra change in the signed mean by
$ 2 k N^2 2^(-l) norm(f)_infinity. $
Choose the multiplier of $log(2N)$ in $l$ sufficiently large depending on $k$. By the crude sup bound on page 135, this and the accumulated additive error on page 137 sum to $o(1) Q abs(f)$ as $N$ increases. Choose $epsilon$ small enough for the other error. We obtain
#band[$ abs((Q_n-Q) f)<=1/4 Q abs(f). $
For a nonzero polynomial nonnegative on all sampled nodes this implies $Q_n f>=1/4 Q abs(f)>0$.]

This proves the positive cross rule for large $N$. The remaining finite set of sizes can all use a design for a larger cross, with adjustment of the constant. The rule has full rank and strictly positive weights. The target moments of $Q_n$ depend continuously on the nodes by the identity on page 129. As on page 43, correct a small residual on one fixed column minor. This permits perturbation to rational points and then choice of rational positive baseline weights.

Now apply pages 127–128 with $N=(k+1)M+binom(k+1,2)$. The nodes affinely span since the cross contains the linear monomials. The model is independent of the germ. The scaling argument and analytic flow realize every requested unfolding at the identity with positive samples. This proves the theorem on page 126. #h(1fr) □

== Relation to known methods
[L] J. Pitman and N. M. Tran, #link("https://arxiv.org/pdf/1210.7856#page=2")[*Size-biased permutation of a finite sequence with independent and identically distributed terms*], on the Poisson–Dirichlet and GEM laws.

[M] V. Temlyakov, #link("https://arxiv.org/abs/2005.05967")[*Sampling discretization of integral norms of the hyperbolic cross polynomials*]. Pages 133–135 give the particular boundary-weighted estimate used here. The step from that estimate to the mean law of the empirical measure is on pages 136–138.

#pagebreak()
#tag[139   /   EXACT CROSS EXAMPLES]
= Checking one finite design
The following examples can be reproduced by #raw("invariants/lab/cross_design.py"). For dimension $k$ choose positive rational representatives $v_i$. Include all $2^k$ sign choices with equal weights within an orbit. The program generates the representatives from a radical inverse sequence in bases $2,3,5,7$ and rounds rationally to a grid of denominator 4096. These examples test feasibility. They are not optimized for size.

#table(columns: (16%, 16%, 29%, 39%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [$k$], [$N$], [Cross dimension], [Positive nodes],
 [2], [18], [58], [288],
 [2], [21], [70], [384],
 [3], [18], [131], [1536],
 [4], [15], [169], [8192])

Use the matrix $V$ of even monomials of the cross on the representatives and the diagonal $D$ with entries $(1-max_j v_(i j)^2)^2$. Compute the target moment column $b$ by the Euler derivative of $log B$ on page 18. The solution $D V^("T") (V D V^("T"))^(-1) b$ gives positive total orbit weights in each row. Odd moments vanish by symmetry. The even block has full row rank. Each parity block, after removing its fixed coordinate factors, uses a subset of the even rows. Character separation on the signs proves full rank of the whole rule.

== A scaled critical quotient
For the second design take $f(X,Y)=X^5/5+X(X+Y)^2/2$. Its length is six. In coordinates $X,Z=X+Y$, the ideal on page 127 is generated by
$ X^9, X^6 Z, X^3 Z^2, X^2 Z^3, X Z^4, Z^5. $
Set $epsilon=2^(-24)$, $X=epsilon^2 x$ and $Y=epsilon y$. In coordinates $u=x$, $v=y+epsilon x$ the same monomial box of 21 standard terms applies. The node forms now have coefficients $(a-epsilon b,b)$ for original coefficients $(a,b)$. The program solves all 21 equations of page 128 over the rationals and checks every resulting weight. This includes terms affected by the change of coordinates, while the original model stays fixed.

#pagebreak()
#tag[140   /   EXACT SIZE IN DEGREE FIVE]
= A quintic design in every dimension <quintic>
The size problem for full jets in specified coordinates differs from the realization problem on page 126. Page 184 extends the construction to degree six.

#band[*Quintic theorem.* For every $k>=1$,
$ N_k (5)=binom(k+5,5). $
The directions and the strictly positive baseline weights can be taken rational.]

Use page 27 when $k=1$. Take $k>=2$, $n=binom(k+5,5)$ and place $binom(5,s)$ nodes on each support of size $s<=5$, including the origin. As on page 44 the diagonal block of the moment matrix for that support reduces to evaluation through degree $5-s$ after removal of a nonzero column factor.

== Which empirical moments to cancel
Let $m_j$ denote the empirical mean of $(v dot x)^j$ on the $n$ nodes. Arrange the following conditions.
+ $m_1=m_3=0$, and $m_2=sum_i A_i x_i^2$.
+ No terms of $m_4$ use three or more variables.

Give every node mass $1/(5n)$ and call the additional weights corrections. The desired moments of these corrections are, by expanding page 18,
$ 4/5, quad 0, quad 3m_2/10, quad 0, quad
 m_4/20+m_2^2/8, quad 0. $
In degree four the empirical contribution is the difference $1/4-1/5$. The fifth moment has no correction because its only lower contribution after centering is proportional to $m_2 m_3$.

Thus every correction on support at least three can be zero. On smaller supports there are two singular limits to overcome. Ten centrally symmetric points in a pair of variables cannot interpolate cubics. And the fifth point on each axis will start at zero. We arrange simple determinant zeros and prescribe the first derivatives of the moving nodes to keep the solutions bounded with positive final masses.

#pagebreak()
#tag[141   /   THE SYMMETRIC LIMIT]
= Solving the even equations
Use a small preliminary scale $h>0$. In the first limit put nodes of support at least three at zero. Write
$ r=k/2, quad R=n/2-(2k-1)r-12(k-1)h^2. $
Take $plus.minus sqrt(R),plus.minus sqrt(r),0$ on each axis. On each pair take four corners $(plus.minus sqrt(r),plus.minus sqrt(r))$ and the six points $plus.minus h p_j$ with
$ p_1=(sqrt(3)+1,sqrt(3)-1), quad
 p_2=(sqrt(3)-1,sqrt(3)+1), quad p_3=(-2,2). $
The six form a regular hexagon. Their sums of $X^2,X^4,X^2 Y^2$ are $24h^2,144h^4,48h^4$. Cross sums of $X Y,X^3 Y,X Y^3$ vanish. Thus each $A_i=1$.

#band[At this limit use zero correction on the hexagon and the fifth axis point. Put correction $c$ at each corner and total corrections $a,b$ split equally on the outer and inner axis pairs, where
$ 4r^2 c=(4r^2+48h^4)/(20n)+1/24, $
$ R a+r b=3/10-4(k-1)r c, $
$ R^2 a+r^2 b=frac(2R^2+2r^2+(k-1)(4r^2+144h^4),20n)+1/8-4(k-1)r^2 c. $]

Indeed these are the $X^2 Y^2,X^2,X^4$ equations respectively. All odd equations vanish. Assign the remaining correction to the original origin.

As $h$ tends to zero, $c$ tends to $1/(20n)+1/(96r^2)$. The limits of $a,b$ are the two corrections of page 46 with this larger $n$, each increased by $1/(10n)$. Thus $a+b>0$ and even the outer masses are positive. The origin correction is the one on page 46 increased by $1/20-k(k+1)/(10n)>0$. All inequalities used there remain valid since $n>10(k-1)$, $n/2-k^2>n/5$ and $n>2k(k+1)$ by expansion in $k-2$.

#pagebreak()
#tag[142   /   THE PAIR PERTURBATION]
= Restoring one missing cubic direction
Keep $h$ small and initially keep the higher supports at zero. On each pair move both points over $p_j$ by $delta d_j (1,1)$ with
$ (d_1,d_2,d_3)=(1,1,4). $
Keep the four corners still to first order. The derivatives of the sums of $X Y,X^2 Y,X Y^2$ are zero. Enforce these three sums exactly by changing the first coordinate of the positive corner and the two common shifts for the third antipodal pair. The first equation has derivative $sqrt(r)$ on the corner coordinate and zero on the two shifts. The other two on the shifts have matrix
$ 2h^2 mat(-8,4;4,-8). $
Thus all adjustments are analytic and $O(delta^2)$ by the implicit function theorem. On either axis the derivatives of the sums of the first and third powers from one pair are $12$ and $144h^2$.

#band[The cubic evaluation determinant has a simple zero at $delta=0$ for all sufficiently small fixed $h>0$.]

At zero the six odd monomials through degree three have rank at most five on the five antipodal pairs. The derivative is polynomial in $h$ after scaling the corners to side coordinates $plus.minus 1$. It suffices to certify a single nonzero value. With $r=1,h=1/10$ the derivative is
$ -760430592/30517578125. $
Order monomial rows as $X^i Y^(d-i)$ in increasing $d,i$. Take corner columns in sign order $(+,+),(+,-),(-,+),(-,-)$ followed by the positive then negative vector for each $p_j$. The derivative is the sum of six determinants replacing one moving column at a time by its directional derivative. The exact script on page 145 evaluates this rational number. For general $r$ use the scaled radius $h/sqrt(r)$ and scaled parameter $delta/sqrt(r)$. The column factors $X Y$ in the mixed moment block are nonzero at zero and preserve simplicity of the determinant zero.

#pagebreak()
#tag[143   /   THE AXIS PERTURBATION]
= Choosing the velocity of the fifth point
On each axis the contributions of moving pairs to the first and third power sums have derivatives
$ E=12(k-1), quad H=144h^2 (k-1). $
Choose velocities of common shifts for the outer and inner pairs to be $alpha/2,beta/2$ and the velocity of the fifth point to be $z$, with
$ alpha=-frac(b H,3R(a+b)), quad beta=-frac(a H,3r(a+b)), quad
 z=-E-alpha-beta. $
Since $z$ tends to $-E$ as $h$ tends to zero, the fifth point leaves zero. Set it equal to $delta z$. The identities
$ alpha+beta+z=-E, quad 3R alpha+3r beta=-H $
permit exact cancellation of the first and third sums by adjusting the two common shifts at order $delta^2$. Their Jacobian has rows $(2,2)$ and $(6R,6r)$ and is invertible. All the empirical cancellations on page 140 now hold. Even power sums are unchanged to first order by all the common shifts.

== A linear observation
If an analytic square matrix $M(delta)$ has determinant with a simple zero, $M(0)u_0=b(0)$ and $b'(0)-M'(0)u_0$ belongs to the image of $M(0)$, then its solution tends to $u_0$. Indeed choose $u_1$ canceling the first derivative of the residual. The remaining residual at $u_0+delta u_1$ is $O(delta^2)$ and the inverse has at most a simple pole. The solution extends analytically.

#band[On the pair blocks the correction vectors therefore tend to the corner and hexagon assignments of page 141. Their derivatives at zero are symmetric on antipodal pairs.]

The mixed right sides have zero derivative since they involve only the second and fourth empirical moments. The moving columns have zero limiting correction, so the derivative of the matrix times the limiting vector is also zero. This proves convergence and puts the derivative of the solution in the kernel. The central block has rank nine by page 142. Its four even rows and six odd rows have ranks four and five. Consequently the one-dimensional kernel consists of symmetric weights, giving the assertion.

#pagebreak()
#tag[144   /   AXIS COMPATIBILITY]
= Bounded corrections at the new point
The pair contributions to each odd moment on a single axis have zero derivative. Indeed their weight derivatives are symmetric by page 143, and only points with zero limiting correction move to first order. The remaining axis right sides in odd degrees therefore have zero derivatives.

The axis block evaluates powers one through five at the five points. Its determinant is a Vandermonde times the product of the nodes. Only the fifth node vanishes, with nonzero velocity. The left kernel at zero is spanned by
$ P(X)=X(X^2-R)(X^2-r). $
Applied to the derivative of the matrix times the limiting weight vector, this gives
$ (R-r)(a R alpha-b r beta)=0 $
by our choice of velocities. Thus the linear observation on page 143 also works for this block. The axis corrections tend to the prescribed ones, including zero at the fifth point. The remaining origin weight converges too. Choose a sufficiently small $delta>0$ so that all the resulting masses are positive.

== Restoring the larger supports
Now take a final small parameter $eta>0$, keeping $h$ and $delta$ fixed. On each five-element support put one node with every active entry $eta^3$. On each four-element support use $eta^2$ times
$ (4-(k-4)eta^4,1,1,1), quad bold(1)-2e_i quad (1<=i<=4). $
The fourfold product sum, including contributions from larger supports, is zero. The five points after scaling are affinely independent for small $eta$.

On each triple we shall put $eta$ times ten points and adjust them to cancel the sums of $X Y Z$ and its products with $X,Y,Z$, including the contributions already placed. These contributions vanish in the scaled equations as $eta$ tends to zero. The construction on page 145 proves solvability with a nonsingular quadratic block.

#pagebreak()
#tag[145   /   THE LAST SUPPORT BLOCK]
= Ten points on a triple
Use the following ten rows before multiplication by $eta$.
$ mat(
 1,1,1;
 1,-1,3;
 -1,1,3;
 -1,-1,1;
 -2,-2,-1), quad
 mat(-1,-2,-2;
 -2,1,-1;
 -2,-3,1;
 1,2,1;
 1,-2,-1). $
Direct summation gives
$ sum X Y Z (1,X,Y,Z)=0. $
The determinant of evaluation on $1,X,Y,Z,X^2,X Y,X Z,Y^2,Y Z,Z^2$ is $591552$. The derivative of the four sums in the third entries of the first four points has determinant 32. Thus the higher contributions on page 144 can be canceled by analytic adjustments tending to zero. No entry on the active support vanishes.

== Completion of the construction
Restore the pair sums $X Y,X^2 Y,X Y^2$ by the same three variables as on page 142. Their derivative is still invertible for the fixed sufficiently small $delta$. Next restore the two axis sums as on page 143. These adjustments tend to zero with $eta$. The cancellations are exact on every support.

The full evaluation matrix is now invertible by its support blocks. All correction equations on supports of size at least three have zero right side, so the unique corrections there vanish. On the remaining blocks the solutions vary continuously at the last limit. Their final masses remain positive. A rational perturbation preserves these conclusions about invertibility and positivity by solving the original moment system again. Then its unique solution is rational. This proves the quintic theorem. #h(1fr) □

== Reproducible checks
The program #raw("invariants/lab/quintic_design.py") verifies the local determinants, cancellations, velocities and size inequalities. It also constructs examples in dimensions two through six with $21,56,126,252,462$ nodes respectively. The numerical proposals use $h=1/8$, $delta=10^(-5)$ and $eta=10^(-10)$. After rounding the nodes to rationals, the program recomputes every target moment and solves the full system by exact triangular blocks. It checks the original equations and strict positivity. The proof for arbitrary $k$ uses the successive limits and does not assume these particular scales suffice in every dimension.

#pagebreak()
#part[XI   /   The degree of a general symmetric model][146   /   GENERAL SYMMETRIC MODELS]
= The global degree at size six <adjugate>
Now allow an arbitrary general complex linear subspace $L$ of the symmetric $n$ by $n$ matrices, of dimension $m=s+1$. We count all complex critical points at a general symmetric sample $S$. This changes the question from local realization on a diagonal model to the generic maximum likelihood degree $g_m (n)$ of a linear *covariance* model.

#band[*Degree theorem.* For fixed $m$ the generic degree is polynomial in $n$ of degree exactly $m-1$ throughout $binom(n+1,2)>=m$. In particular
$ g_17 (6)=5289. $
The calculation here uses a smoothing of the trace of the adjugate. It gives a separate check on the proposed correction to [N, Table 1], which reports 5341.]

The two earlier calculations in *Polynomiality of covariance degrees* used a common logarithmic integral on complete quadrics. We bypass that integral and all inverse-map resolutions. The local correction at a covariance matrix uses only two ranks. A positive-scale evaluation action detects both at once on page 147. The proof by ranks alone is classical in its inputs.

== The topological input
Put $K=X^(-1)$. The score equations are $X in L$ and $K S K-K in L^perp$ for the trace pairing. On the projective reciprocal variety the objective after eliminating scale uses $det K/"tr"(S K)^n$. The equation in the radial direction is $"tr"(S K)=n$, giving a unique scale whenever the trace is nonzero. The smooth invertible part is isomorphic by inversion to the invertible part of $PP(L)$. Thus [O] gives
$ (-1)^s g_m (n) = chi_c { [X] in PP(L): det X !=0, F(X)!=0}, quad F(X)="tr"(S "adj"(X)). $
Here $chi_c$ denotes Euler characteristic with compact supports. Write $chi$ for it below. Take $n>=2$, the scalar case being immediate.

[N] B. Sturmfels, S. Timme and P. Zwiernik, #link("https://msp.org/astat/2020/11-1/astat-v11-n1-p03-s.pdf#page=9")[*Estimating linear covariance models with numerical nonlinear algebra*], also #link("https://arxiv.org/pdf/1909.00566#page=9")[preprint].

[O] S. Di Rocco, L. Gustafsson and L. Schaffler, #link("https://arxiv.org/pdf/2208.12560#page=2")[*Gaussian likelihood geometry of projective varieties*], Corollary 1.2 and Theorem 1.3(1).

#pagebreak()
#tag[147   /   TWO RANKS AT THE BOUNDARY]
= The smoothing formula
Stratify the singular matrices in $PP(L)$ by $j=dim ker X$ and $b=dim "rad"(S|_(ker X))$. Denote the strata by $Z_(j,b)$. Put $d=n-1$ and choose a general hypersurface $W$ of degree $d$ in this projective space. For $j>=2$ write $v_(j,b)$ for the Euler characteristic of the local Milnor fiber of $F$ there.

#band[$ (-1)^s g_m (n) = frac(1-(1-d)^(s+1),d) - chi(Z_(1,0))
 + sum_(j>=2,b) (v_(j,b)-1) chi(Z_(j,b) without W). $
The required values are
$ v_(j,0)=(j-1)((-1)^(binom(j+1,2)-1)+bold(1)_(j=3)), $
$ v_(2,1)=1, quad v_(3,2)=2, $
and zero in the remaining cases with $b>0$.]

Indeed $F$ vanishes on every corank at least two. At corank one its nonvanishing is exactly $b=0$. On invertible matrices the hyperplane in inverse coordinates is smooth before restriction and meets a general linear section transversely. At $(1,1)$ the kernel condition is transverse. The remaining strata have codimension at least three. Thus the projective hypersurface is reduced. A general point section with $s=0$ is immediate. The Euler characteristic of the smooth complement is the first term by adjunction. Apply the projective smoothing formula [P] to a Whitney refinement and subtract $chi(Z_(1,0))$. Pages 148–149 justify the local values, which are constant across the refinement.

== A scalar implementation
Over $CC[[t]]$ take the row lattice of the vertical stack of $X+t^n S$ and $t^(n+1) I$. Its Smith orders are zero $n-j$ times, $n$ repeated $j-b$ times, and $n+1$ repeated $b$ times by elimination of the invertible block. Thus the colength $n j+b$ encodes both ranks. As on page~336 of the foundation paper, with interior site $a$ and scale $sigma=a/(4n(n+1)^2)$ round $(n-Z_sigma)/sigma$ to the nearest integer. This supplies the local input before Euler integration.

[P] L. Maxim, #link("https://people.math.wisc.edu/~lmaxim/vanishing.pdf#page=23")[*Notes on vanishing cycles and applications*], Theorem 5.4.

#pagebreak()
#tag[148   /   A NORMAL SLICE]
= Why only the restriction to the kernel enters
Work near $X$ of corank $j$ in a projective chart, choosing its first $n-j$ coordinates to give an invertible block. Use the Schur complement $Y$ as a coordinate,
$ X=mat(B,C;C^T,Y+C^T B^(-1)C), quad
 P=binom(-B^(-1) C,I_j). $
At $Y=0$ the columns of $P$ span the kernel. Set $h="tr"(S_(11) B^(-1))$. Block inversion gives, by polynomial continuation,
$ F(X)=det B dot "tr"((P^T S P+(h/j)Y) "adj"(Y)). $

Reduce the symmetric first factor inside the trace by an analytic congruence near our point, to diagonal blocks $I_(j-b)$ and $Z$, with $Z$ symmetric of size $b$ and zero at the point. Apply the same congruence to $Y$. The mixed determinant changes by a unit, since the trace is the first derivative of the determinant in the indicated matrix direction.

#band[Up to a unit, extra smooth coordinates and an analytic change of variables the local equation is
$ F_(j,b)(Y,Z)="tr"("diag"(I_(j-b),Z) "adj"(Y)). $]

To check the coordinates, vary the kernel in the rank stratum. On its radical the derivative of the restriction of $S$ gives arbitrary symmetric entries. Indeed pairing by the nonsingular $S$ maps the ambient quotient by the kernel onto the dual of that radical. Choose the variation there to produce half the prescribed matrix and use symmetry. Thus $Z$ gives independent transverse entries within $Y=0$. The congruence on $Y$ has invertible differential in the $Y$ directions there. These smooth rank strata meet a general $PP(L)$ transversely, so the transverse coordinates survive restriction. The argument also shows smoothness of the equation at $(1,1)$.

For $j>=2$ the equation is weighted homogeneous with positive weights. Give the first $j-b$ basis vectors weight one and the last $b$ weight two, use their pair sums on $Y$ and weight two on $Z$. Hence its local Milnor fiber has the homotopy type of $F_(j,b)=1$ by [P, Example 2.10]. This remains true for a nonisolated singularity.

#pagebreak()
#tag[149   /   LOCAL EULER NUMBERS]
= Fixed loci on the Milnor fibers
For a diagonal torus action on an invariant affine set the Euler characteristic equals that of the fixed part. Indeed take a generic one-parameter subgroup preserving the same fixed subspace. On each stratum with a specified first nonzero coordinate of nonzero weight one can set it equal to one after a finite covering. A factor $CC^*$ then gives Euler characteristic zero. The same argument works in invariant projective charts.

== Nondegenerate restriction
For $b=0$ projectivize $F_(j,0)=1$ to its nonvanishing set. This is a covering of degree $j-1$. On invertible matrices invert and normalize the trace to one. In a split basis the orthogonal torus fixes matrices with one variable per hyperbolic pair in the paired entries and one additional diagonal variable for odd $j$. This means matrices invariant as forms in the affine trace-one slice. Each variable must be nonzero. The trace equation has nonzero coefficients in all $l=ceil(j/2)$ variables. Its Euler characteristic is $(-1)^(l-1)$ by inclusion and exclusion, the sign on page 147.

The other nonvanishing matrices have corank one and nonisotropic kernel line. For each such line the remaining matrix is a projective invertible symmetric form of size $j-1$. This space has Euler characteristic zero for size at least three, by the diagonal torus on projective forms whose fixed points are single entries of rank at most two. In size two the characteristic is one, by removing a smooth conic from the plane. In size one it is one, but for $j=2$ the base of nonisotropic lines has characteristic zero. For $j=3$ that base has characteristic one. This proves the first formula.

== Degenerate restriction
Write $r=j-b$. For $b>0$ use a different diagonal action. Give the two blocks weights $b$ and $1-r$, using pair sums on $Y$ and weight $-2(j-1)$ on $Z$. It preserves $F_(j,b)$. If $r=1$, only the last symmetric block survives and its determinant is one. In sizes one and two its Euler characteristics are one and two, respectively, and in higher sizes zero by the preceding projective calculation. If $r=b+1$ only the rectangular block $C$ survives, giving $(-1)^b det(C^T C)=1$. A determinant-one column torus gives zero for $b>=2$. For $b=1$ the affine conic has characteristic zero. Otherwise the fixed locus is empty.

#pagebreak()
#tag[150   /   COMPACT INCIDENCES]
= Computing the strata without a resolution
Write $V=CC^n$ and $N=binom(n+1,2)-1$. For $i<=j<=p<n$ form a flag
$ D subset.eq U subset.eq T subset V, quad
 (dim D,dim U,dim T)=(i,j,p). $
Require $S(D,U)=0$ and $T subset.eq ker X$, with $[X] in PP(L)$. Write $Y_(p,j,i)$ for this incidence. Write $E_(p,j,i)(a)$ for its Euler characteristic after removing the pullback of a general hypersurface of degree $a$, with no removal for $a=0$.

#band[For $j=1$ put $a=0$ and for $j>=2$ put $a=n-1$. The stratum characteristic used on page 147 is
$ sum_(p>=j) sum_(i>=b) (-1)^(p-j+i-b) binom(i,b) E_(p,j,i)(a). $]

Indeed summing over $T$ with the sign forces $U=ker X$, by the binomial theorem and the Grassmannian cell decomposition. Then the choices of $D$ have Euler characteristic $binom(l,i)$ for radical dimension $l$. The remaining sum is one if $l=b$ and zero otherwise. Impossible incidences are empty.

== A compact formula for the computation
Over the ordinary flag take the projective bundle of lines in $cal(E)="Sym"^2(V/T)^*$, with hyperplane class $H$. Write $Z$ for this smooth space. The restrictions $S(D,U)$ are a section of the bundle $B$ of symmetric restrictions, of rank $i j-binom(i,2)$. Its roots are the pair sums from $U^*$ with at least one member in $D^*$, allowing doubled entries in that block. This is the quotient of $"Sym"^2 U^*$ by $"Sym"^2(U/D)^*$.

The section and the $c=N-s$ hyperplanes cutting out $L$ are general in generated systems. Successive sections are smooth of expected dimension or empty. The auxiliary hypersurface also pulls back from a generated system. Adjunction and Gauss–Bonnet therefore give
$ E_(p,j,i)(a)=integral_Z c(T Z) frac(c_"top"(B),c(B)) frac(H^c,(1+H)^c (1+a H)). $

#pagebreak()
#tag[151   /   TWO LOCALIZATION CALCULATIONS]
= The same compact numbers by different actions
The program #raw("invariants/lab/adjugate_smoothing.py") evaluates the integral on page 150 using the fixed point formula [Q]. These instructions specify both sums. All arithmetic is rational.

== First sum
Give the basis of $V$ weights $1,2,4,dots,2^(n-1)$. At every coordinate flag take the differences later minus earlier across its four successive blocks. These are the flag tangent weights. Put $h_l$ equal to the pair sums of the complementary block $V/T$, including doubles. For every choice $h=h_l$, append $h-h_j$ for $j!=l$ to the tangent weights. This list $P$ accounts for the entire projective bundle. Write $B'$ for the weights of $B$, the negatives of the indicated pair sums. Put $m=abs(P)-abs(B')-c$. Add
$ frac(h^c product B', product P) [z^m]
 frac(product_(u in P)(1+u z),(1+h z)^c (1+a h z) product_(v in B')(1+v z)). $
Negative coefficient indices give zero. Only the characteristic classes need equivariant lifts.

== Second sum
First impose the isotropy equations. Use weights $plus.minus 3^l$ for $0<=l<floor(n/2)$ with one additional zero for odd $n$, and pair opposite weights by $S$. Keep the flags in which no weight of $D$ has its opposite in $U$. Their tangent list $P$ omits the normal weights $B'$ from the flag tangent list.

Integrate the projective fiber first. The relative Euler sequence gives the factor $product_l (1+H-h_l)$ where the $h_l$ may now repeat. Replace $H^j$ by the complete homogeneous symmetric polynomial of degree $j-f+1$ in those $h_l$, with $f=$ rank of $cal(E)$ and negative degrees zero. This is the projective bundle formula. Take the component of degree $abs(P)$ after including the other factors on page 150 except $B$, and divide by $product P$.

[Q] L. W. Tu, #link("https://arxiv.org/abs/math/0102013")[*Computing characteristic numbers using fixed points*], for localization of characteristic numbers.

#pagebreak()
#tag[152   /   THE DISPUTED ENTRY]
= All contributions at size six
For $n=6,m=17$ the starting term is $(1+4^17)/5=3435973837$. The nonzero contributions are as follows. The characteristic in the first row has no auxiliary cut. The remaining ones remove a general quintic.

#table(columns: (12%, 12%, 37%, 39%), stroke: none, inset: 4pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [$j$], [$b$], [Characteristic], [Contribution],
 [1], [0], [−916], [916],
 [2], [2], [2939272084], [−2939272084],
 [3], [0], [929510540], [−929510540],
 [3], [1], [−479659932], [479659932],
 [3], [2], [−38597080], [−38597080],
 [3], [3], [156008], [−156008],
 [4], [0], [2241358], [−8965432],
 [4], [1], [−849092], [849092],
 [4], [2], [−23360], [23360],
 [5], [0], [−224], [−672],
 [5], [1], [32], [−32])

#band[Adding to the starting term gives $5289$. The two localization methods agree on every compact input to these sums. The same methods agree for every model dimension in sizes two through six. The covariance column of [N] agrees at 49 of its 50 entries.]

== A consequence for a real sample
In the archive, *A direct check of 5289 critical points* gives 5289 distinct simple complex solutions for a particular rational model and positive definite rational sample. The integer checker is #raw("invariants/lab/certify_scores.py"). There is one real positive definite solution. The certificate alone is a lower bound.

Together with the generic count this exhausts that fiber. Indeed over the Grassmannian the incidence has coordinates $(L,X,A)$ with $X in L$ invertible, $A in L^perp$ and $S=X+X A X$. It is smooth and irreducible. The 5289 simple branches persist locally. Any additional point would have a disjoint neighborhood meeting the inverse image of the generic open set, giving a larger generic fiber. Thus there is just one stationary point in the positive definite domain. It is the global likelihood maximum by the boundary estimate in the archived note. The cause of the numerical discrepancy in [N] is not determined here.

#pagebreak()
#tag[153   /   POLYNOMIALITY]
= Keeping the projective dimension fixed
For polynomiality compute the compact inputs to page 150 in the other order. Set $c_p=binom(p+1,2)$. Over $PP^s times "Gr"(p,n)$ the condition $T subset.eq ker X$ cuts out $Y_p$ of dimension $s-c_p$. It is a general section of the bundle with class
$ (n T^* - Λ^2 T^*) ⊗ cal(O)(H) $
by restricting the symmetric form to $T times V$. Here $H$ is pulled back from the projective factor. Only $p$ with $c_p<=s$ enter, so $p<n$ for every allowed size.

Use roots $x_i$ of $T^*$. Dividing the ambient tangent class by the class of the displayed bundle gives
$ c(T Y_p)=(1+H)^(s+1)
product_i (1+H/(1+x_i))^(-n)
product_(i<j) frac(1+x_i+x_j+H,1-(x_i-x_j)^2). $
The still smaller flags $D subset.eq U subset.eq T$ and the restriction bundle $B$ have fixed sizes. Their relative tangent class times $c_"top"(B)/c(B)$ pushes down to a series symmetric in $x$, independent of $n$, by the flag bundle formula. Include $1/(1+a H)$ for the cut on page 150. Here $a$ is zero or $n-1$.

#band[For $H^h P(x)$ of total degree $s-c_p$ with $P$ homogeneous, the multiplying coefficient has degree at most $h$ in $n$. The integral of $H^h P$ over $Y_p$ has degree at most $s-h$.]

The first bound follows by expanding the displayed negative powers and the cut factor. For the second bound multiply by the top class of the section defining $Y_p$. After taking the projective coefficient, set $H=1$ by homogeneity. The Grassmannian coefficient formula gives
$ [x_1^(n-1) dots x_p^(n-p)]
 P(x) product_i (1+x_i)^n product_(i<j) frac(x_i-x_j,1+x_i+x_j). $
Indeed integration of a symmetric top class multiplies by the Vandermonde and takes the indicated coefficient, as one sees on Schur polynomials by the alternant formula. In the ratio for the section one expands in the $x$ after putting $H=1$.

#pagebreak()
#tag[154   /   A BINOMIAL PFAFFIAN]
= An elementary bound on that coefficient
Substitute $x_i=y_i/(1-y_i)$ in the coefficient on page 153, using formal residues. The factors $(1+x_i)^n$ and the Jacobians leave $(1-y_i)^(-i-1)$, with the same coefficient indices $n-i$. The last product becomes
$ product_(i<j) (y_i-y_j)/(1-y_i y_j). $
This is Schur's Pfaffian with the indicated pair entries. For odd $p$ append one last column of ones with the corresponding negative row. To verify the identity in even size clear denominators. The resulting polynomial is alternating of degree at most $p-1$ in each variable, hence a constant times the Vandermonde. Setting $y_1 y_2=1$ gives the constant one by induction, since $(1-y_1 z)(1-y_2 z)=(y_1-z)(y_2-z)$ there. Append $-1$ for odd size.

For each monomial $x^alpha$ in $P$, put $w_i=i+alpha_i$. Expand the Pfaffian by pairings. A singleton supplies $binom(n,w_i)$. A paired entry with $u=w_i,v=w_j$ supplies
#band[$ sum_(l=1)^n (binom(l-1,u) binom(l-1,v-1)-binom(l-1,u-1) binom(l-1,v)). $]
This follows by expanding $1/(1-y_i y_j)$ and using Pascal's identity. Its degree in $n$ is at most $u+v$ by polynomial summation. The binomials vanish at all the required small indices. Summing degrees over a pairing gives at most $sum w_i=c_p+abs(alpha)=s-h$, as claimed. The program #raw("invariants/lab/kernel_polynomial.py") compares 277 instances with ordinary Grassmannian localization.

Thus every correction on page 147 is polynomial of degree at most $s$, and the smooth term is too. Sharpness follows by specialization to a general diagonal model for $n>=m$. By [R] its degree has leading term $2^(m-1)n^(m-1)/(m-1)!$. The simple solutions persist under perturbation as on page 152. This proves the theorem on page 146. #h(1fr) □

[R] C. Eur, T. Fife, J. A. Samper and T. Seynnaeve, #link("https://arxiv.org/pdf/2011.14182#page=2")[*Reciprocal maximum likelihood degrees of diagonal linear concentration models*], Theorem 1.1 for the uniform matroid.

#pagebreak()
#part[XII   /   Uniform realization through length ten][155   /   THREE CONTINUOUS FAMILIES]
= The first nonzero central height class <ten>
There is a qualitative change after page 101. For every plane germ treated there, the value of the function minus its constant term is zero in the central critical algebra, by weighted homogeneity. At length ten the class can carry a nonzero real parameter. We now require its actual value. As in the uniform problem of page 90, we allow a parameter-dependent additive term and the scale square. We use the normalized objective on page 18 throughout, with its factor fixed.

#band[*Uniform theorem at ten.* We have $N(10)=10$ by page 164. First, in one rational model with eleven variances we can realize every real analytic plane germ of complex Milnor number at most ten, with arbitrary analytic unfoldings and positive data. Use rows $(1,a_i,b_i)$ with $(1000 a_i,1000 b_i)$ given by
$ (-892,0), (-42,0), (764,0), (-1000,plus.minus 965), $
$ (-620,plus.minus 566), (469,plus.minus 784), (1000,plus.minus 1000). $]

The proof with eleven entries uses only univariate sign tests and four isolated boxes. The last saving of one entry requires the additional argument on pages 164–170. Both constructions cover all three continuous families, including the following new pair at length ten.

+ *One double line in the quartic.* The normalized forms $c y^4+b x^2 y^2+d x^5$ have two independent signs $b,c$ and $d>0$. In the notation of [J] these are $X_10$. By pages~346–350 of the foundation, the class of the function on the canonical socle generator has coefficient $b/(4 (5/2)^5 d^4)$. Our model realizes the entire punctured real line, for either $c$.
+ *One triple line in the cubic.* The $J_10$ forms are ordinary binary cubics in $x,y^2$ with nonzero first coefficient and distinct complex roots. We cover all real types near one configuration, without a list of parameter intervals.

The remaining continuous family consists of the $X_9$ quartics of page 97. All calculations below use the same eleven rows, including the simple types. The scope of the theorem is local, as on page 17.

#pagebreak()
#tag[156   /   A DOUBLE LINE IN THE QUARTIC]
= How the fifth coefficient enters
Suppose the Taylor expansion starts with a quartic $Q$ having repeated factors. If the greatest common divisor of its two partials has degree $r$, the length is at least $9+r$. Indeed among the twelve derivative multiples used through degree five on page 96, at least $r$ are redundant. Multiply the primitive relation of degree $3-r$ between the two cubics by each monomial of degree $r-1$. If one derivative vanishes we may use the three quadratic multiples of that derivative. If the entire quartic vanishes there are already at least thirteen classes through degree four.

Thus at length ten there is a single double factor, necessarily real. Put it at $y=0$. Completing the square in the remaining quadratic puts
$ Q=C y^4+B x^2 y^2, quad B C !=0. $
The quadratics $Q_x/y,Q_y/y$ are coprime. They generate every degree at least three by the complete intersection formula. Hence the degree-five terms divisible by $y$ can be removed by a quadratic change of variables, leaving just $D x^5$.

== Why this is a complete test
If $D=0$, then $x^6$ supplies an extra class beyond the ten through degree five. Indeed the two leading cubic derivatives are independent with no linear relation. Cancellation at degree five can only use their quadratic relation, which gives zero also in degree six after the fifth-order elimination. The remaining degree-six multiples are divisible by $y$.

If $D!=0$, write $F=Q+D x^5+H$ with $H$ of order at least six. For $F_t=Q+D x^5+t H$ the combination
$ (Q_y/y) (F_t)_x-(Q_x/y) (F_t)_y $
starts in degree six with coefficient $10B D$ on $x^6$. All other monomials of that degree are generated by the leading cubic derivatives. Thus $frak(m)^6 subset.eq frak(m)^2 J(F_t)$ by Nakayama, using the displayed combinations of order six. More explicitly take the submodule generated by that combination and all cubic multiples of the two derivatives. The flow on page 83 removes $H$.

Reflection and scaling give $c="sign"(C), b="sign"(B)$ and
$ d=abs(D) abs(C)^(5/4) slash abs(B)^(5/2). $

#pagebreak()
#tag[157   /   A TRIPLE LINE IN THE CUBIC]
= The other length-ten family
After the exceptional cases on page 95, the weights $(2,1)$ leave the first possible part
$ Phi=a x^3+b x^2 z+c x z^2+d z^3, quad z=y^2, quad a!=0. $
Here letters are local to this calculation. We need exactly the cases where $Phi(x,1)$ has three distinct complex roots.

If there is a repeated root $r$, both weighted leading derivatives of the function in $x,y$ are divisible by $x-r y^2$. Their relation after division has weight seven or less. The count of page 96 through weight six already gives length at least ten. Through weight seven there are four new monomials and at most four new derivative multiples. At least one column among all the proposed multiples through weight seven is redundant, since the relation can be taken at weight seven. If a leading derivative vanishes this follows by multiplying by a monomial of the maximum permitted weight. The length is at least eleven.

For distinct roots the two derivatives have no common zero away from the origin. For $y!=0$ this follows by the weighted Euler identity and simplicity, and for $y=0$ by the coefficient $a$. The Hilbert series of the weighted quotient is
$ frac((1-t^4)(1-t^5),(1-t^2)(1-t))=(1+t^2)(1+t+t^2+t^3+t^4). $
The length is ten and no term of weight above six survives. Page 83 removes all higher terms. Equivalently, the weighted leading derivatives are a regular sequence, so their multiples give the associated graded relations. One can cancel any leading relation by subtracting the corresponding multiple of the exact Koszul relation and proceeding to the next weight.

#band[*Exhaustion.* Besides the two continuous families of length ten one needs $A_10$ and $D_10$. Indeed a nonzero Hessian leads to splitting as on page 95 and a double line in the cubic is treated on page 94. A quartic with distinct roots has length nine.]

This proves also that $X_10$ is precisely the first possibility for a nonzero centered class in a plane Milnor algebra. The leading description uses ordinary right equivalence. The computation of its mark uses the multiplication table in the foundation.

#pagebreak()
#tag[158   /   SEVEN EVEN SAMPLE DIRECTIONS]
= A common linear system
Use $d_i=1+a_i u$ as center variances as on page 98. Group the three singletons and four reflected pairs in the order of page 155. The uniform group masses are $1/11$ and $2/11$ respectively. Use $M$ for their average, $W$ for the unknown group masses and their linear functional. Put
$ X_i=a_i/d_i-M(a/d), quad Z_i=(b_i/d_i)^2, quad s=M(X^2), quad t=M(Z). $
Positive group masses give the original diagonal samples $11 d_i W_i$ divided by the multiplicity. Write $M_(i j)=M(X^i Z^j)$ and similarly for $W$. Impose the following six equations, in order,
$ W_(0 0)=1, quad W_(1 0)=0, quad W_(2 0)=s/2, quad W_(0 1)=t/2, $
$ W_(1 1)=M_(1 1)/3, quad W_(3 0)=M_(3 0)/3. $
These kill the profile through degree three. The quartic $A x^4+B x^2 y^2+C y^4$ and the two coefficients $D=[x^5]F$, $E=[x y^4]F$ are given by
$ A=W_(4 0)-M_(4 0)/4-s^2/8, quad B=6 W_(2 1)-3 M_(2 1)/2-s t/4, $
$ C=W_(0 2)-M_(0 2)/4-t^2/8, quad D=M_(5 0)/5-W_(5 0)+s M_(3 0)/6, $
$ E=M_(1 2)-5 W_(1 2)+t M_(1 1)/2. $
Indeed in $S_w$ of page 18 the coefficient of $x^i y^(2j)$ is $(-1)^i binom(i+2j,i)W_(i j)$. Subtract the corresponding coefficients of the product on that page. Through degree five this gives the logarithm of the ratio because the product has no linear term and the difference starts in degree four.

== Two paths
Use either $A=0$ or $B=0$ as the seventh equation. In determinants take the extra row to be $X^4$ or $X^2 Z$ respectively. For the $J_10$ argument we also test the seventh row $Z^2$. On the four pairs the determinant of the rows $1,X,X^2,Z$ is negative throughout $[-24,406]/1000$. This controls the odd sample directions.

#pagebreak()
#tag[159   /   THE ENTIRE FIFTH-ORDER RANGE]
= Two intervals suffice
On the first path, $A=0$, put
$ V=4 B C D'+5 B C' D-10 B' C D. $
Then $d'/d=V/(4 B C D)$ wherever $B C D!=0$, for the normalized parameter $d$ of page 156.

#table(columns: (22%, 26%, 26%, 26%), stroke: none, inset: 6pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Interval], [First zero], [Middle zero], [Last zero],
 [$[-24,143]$], [$D$, $(-24,-21)$], [$B$, $(67,69)$], [$D$, $(140,143)$],
 [$[267,406]$], [$C$, $(267,270)$], [$B$, $(298,301)$], [$C$, $(403,406)$])
Every endpoint in this table is in units of $1/1000$. In each row the determinant is negative, all masses and center variances are positive and the listed crossings are simple and exhaustive. On the first interval $V>0$ and initially the signs of $(B,C,D)$ are $(-,+,+)$. On the second $V<0$ and initially all three signs are positive.

Consequently on each row the middle zero separates two arcs, each covering $0<d<infinity$ with nonzero derivative. The sign of $C$ on the arcs is positive on the first row and negative on the second. Both signs of $B$ occur on each row.

== Verification and inversion
The exact implementation is #raw("length_ten.py"). Use the determinant conventions on page 158. Solve in $QQ(u)$ and apply the endpoint and Descartes tests on page 99. For $B,C,D,V$ the reduced numerator degrees are $21,23,27,74$. In particular we check the absence of zeros of denominators and the signs of the velocity over the whole intervals.

#band[Given the signs of $C$ and $B$, select the arc. Bisect there using $D^4 abs(C)^5-d^4 B^10$, testing the signs at the cuts first. For example #raw("python3 -B invariants/lab/length_ten.py --eleven pn 3/7") brackets a center and the eleven strictly positive original sample entries for $y^4-x^2 y^2+(3/7)x^5$.]

#pagebreak()
#tag[160   /   RANK ALONG THE TWO ARCS]
= From coefficients to unfoldings
By the multiplication table on page~347 of the foundation, the even part of the critical algebra of $X_10$ has dimension seven, and the odd part dimension three. The changes of variables used on page 156 can be made equivariant for $y mapsto -y$ by projecting each correcting vector field to its invariant part. Alternatively the associated graded quotient gives the same parity counts.

Through degree three the even samples span all six even monomials before taking the quotient, by the invertible system with row $X^4$. After the even gradient relation there are five classes through this degree. In the odd part the reciprocal differences give the four columns from the pairs on page 100. They span all odd monomials through degree three by page 158, hence the entire odd quotient.

== The two last even directions
Vary $A$ at fixed $u$ while keeping the six common equations. This supplies the class with leading term $x^4$ since all other quartics vanish in the fourth graded piece. The final class has degree five. Follow the arc, normalizing the quartic and removing the fifth terms divisible by $y$ as on page 156. These transformations can be chosen analytically locally along the arc. The derivative of the result has fifth term $d' x^5$, nonzero by page 159. It represents the last class. Terms of higher order vanish in this quotient.

The derivative along such paths is a sample variation modulo the gradient ideal and constants. Indeed changes in state coordinates, including translation of the center, contribute state derivatives, while changing the constant of the profile contributes a constant. As on page 83 we may multiply the reciprocal derivatives by a common unit when testing the span.

#band[This is the distinction between exhibiting a singularity and realizing every unfolding. In particular, preserving the signs of the fourth and fifth terms on a small interval would give no proof that the last infinitesimal parameter is available.]

Thus page 21 applies to every member of the four real charts. The argument uses seven independent even sample columns. In a reflection-symmetric space with fewer groups this particular construction could not have full rank.

#pagebreak()
#tag[161   /   NEAR THE FOURTH POWERS]
= Obtaining all the nonsingular quartics
At either middle crossing on page 159 we have $A=B=0$ and $C!=0$. By the sign of $V$ the zero of $B$ is simple there. We can vary $A$ freely while retaining the six common rows, and $B$ varies with $u$ along $A=0$. Thus $(A,B)$ are local coordinates on a surface of positive configurations with $C=C(A,B)$ nonzero.

Given a quartic chart on page 97, choose the crossing with the required sign of the $y^4$ coefficient. Write the target as
$ P=alpha x^4+beta x^2 y^2+C(0,0)y^4 $
by a constant scaling of $y$. Take $A=epsilon^4 alpha$, $B=epsilon^2 v$, and substitute $x/epsilon$ for $x$. At $epsilon=0$ the resulting quartic with $v=beta$ is exactly $P$. For small positive $epsilon$ a further scaling of $y$ by $r$ and variation of $v$ make the match exact. The two coefficients are $r^2 v,r^4 C(epsilon^4 alpha,epsilon^2 v)$. Their derivative in $(v,r)$ is invertible at $(beta,1)$ for $epsilon=0$.

This construction varies analytically with the target quartic coefficients near each selected target, keeping $epsilon$ fixed. Thus all even homogeneous variations of degree four are available modulo the gradient. The lower even classes and all odd classes are supplied as on page 160. Page 96 removes the higher terms and page 21 realizes all unfoldings.

== A different crossing for the cubic problem
On the second path of page 158, $B=0$, use the interval $[234,236]/1000$. The masses are positive and the determinants with seventh rows $X^2 Z$ and $Z^2$ are both negative there. On this interval $C$ has one simple zero, decreasing through zero, and $E<0$. These two rational functions on this path have numerator degrees $19,24$ respectively. The same exact test on page 159 verifies all assertions.

At this configuration the ordinary quartic can have an $x^4$ coefficient. For weights $(2,1)$ this term has weight eight, so it does not interfere with the weighted cubic.

#pagebreak()
#tag[162   /   ONE REAL ROOT SUFFICES]
= Reaching every weighted cubic locally
At the last crossing use the first five common rows on page 158 and impose $C=0$. This kills every term below weight six in the reflection-invariant profile. In particular the pure $y^4$ coefficient still has the formula on page 158 even if $x^3$ is present. The remaining two parameters are the center $u$ and the free even weight. Write the weight-six part as
$ Phi=a x^3+b x^2 z+c(a,b)x z^2+d(a,b)z^3, quad z=y^2. $

Indeed $(a,b)$ are local coordinates here. With the first five rows fixed, $a=M_(3 0)/3-W_(3 0)$, $b=B$. Their coefficients in the two remaining weight directions are invertible by the $X^2 Z$ determinant. At $a=b=0$ the derivative of $C$ along $u$ is nonzero by page 161. Solve for $u$. At the crossing $c_0=c(0,0)=E!=0$.

== A real inverse without a modulus table
For a prescribed cubic $P(X,Z)$ of page 157, choose a real root $t$ of $P(X,1)$. It is simple. Take $r=c_0/P_X (t,1)$. Then $P(r X+t Z,Z)$ has constant coefficient zero as a polynomial in $X$ at $Z=1$, and linear coefficient $c_0$. Denote its cubic and quadratic coefficients by $A_0,B_0$.

Set $a=epsilon^2 A$, $b=epsilon B$. For $epsilon>0$ the weighted cubic $epsilon Phi(X/epsilon,Z)$ equals
$ A X^3+B X^2 Z+c(epsilon^2 A,epsilon B)X Z^2+epsilon d(epsilon^2 A,epsilon B) Z^3. $
Multiplication by $epsilon$ here is achieved by a state dilation of weights $(2,1)$ with factor $epsilon^(1/6)$. At zero this expression with $A_0,B_0$ agrees with the transformed target. The four equations matching it to $P(r X+t Z,Z)$ have invertible derivative in $A,B,t,r$. The last two coefficients of the target are $r P_X (t,1),P(t,1)$ and have invertible derivative in $t,r$.

#band[The implicit function theorem supplies exact matches for all sufficiently small positive $epsilon$. It also gives local analytic dependence on all four target coefficients. This last fact supplies the top even class.]

#pagebreak()
#tag[163   /   THE LAST RANK TESTS]
= Completing the bound
For $J_10$ the Hilbert series on page 157 gives six even classes and four odd classes. Through weight four the six even monomials $1,x,z,x^2,x z,z^2$ are supplied before taking the quotient, by the determinant with last row $Z^2$. One relation is the leading $x$-derivative. The remaining class in weight six is available by differentiating the matching equations of page 162. All changes of coordinates contribute only gradient terms. Higher weights do not survive.

Divide odd expressions by $y$. On the six monomials just listed the antisymmetric reciprocal variations have rows
$ (1,-2 X_i,Z_i,3 X_i^2,-4 X_i Z_i,Z_i^2). $
Add the two homogeneous quadratic relations $Phi_x,Phi_z$ in $x,z$, from $y F_x$ and $F_y$. At the limiting configuration these are $c_0 z^2$ and $2 c_0 x z+3 d(0,0)z^2$. The full determinant is nonzero by the four-pair minor on page 158. It remains so for the selected small $epsilon$. This proves the odd rank, and hence unfolding control. The limiting configuration itself need not have length ten.

== The four remaining centers
#table(columns: (20%, 26%, 26%, 28%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Form], [$u$], [$v$], [Rank],
 [$A_10^-$], [0.16096137], [−0.20111189], [10 univariate],
 [$A_10^+$], [0.24196887], [−0.10383188], [10 univariate],
 [$D_10^-$], [0.13398035], [−0.25058911], [45 to degree 8],
 [$D_10^+$], [−0.12149744], [0.04787915], [45 to degree 8])

Use the equations of page 94 at length ten with eleven sample columns. In the pivot order in #raw("exceptional_centers.py") fix the fifth free signed coefficient to $1/50$ in the first two rows and zero in the others. The four boxes of page 88 have derivative bounds below $10^(-22)$ and displacement below $10^(-70)$. The signs for $A_10$ refer to the transverse square.

For $E_8$ add a small nonzero $y^5$ term to $x^3+x y^4$ from page 162. Use the lower deformations on page 95 and the flow on page 21. This completes the eleven-entry construction of page 155. #h(1fr) □

#pagebreak()
#tag[164   /   THE SHARP SIZE]
= Ten entries are sufficient <sharp-ten>
The reflection argument above has a useful feature. A single interval in a rational parameter already gives each sign and all magnitudes in the double-line problem. It has a cost as well. A symmetric $J_10$ requires four independent odd columns by page 163, while the symmetric $X_10$ construction needs seven even columns. These counts add to eleven.

#band[*Sharp uniform theorem.* In the convention of pages 90 and 155, $N(10)=10$. Take the ten rows $(1,a_i,b_i)$ in the following order, given by $(1000a_i,1000b_i)$,
$ (1000,0),(-1000,0),(13,plus.minus 410),(-936,plus.minus 1000), $
$ (-289,0),(629,0),(-783,plus.minus 545). $
Each pair puts the positive second coordinate first. The normalized objective has its scale fixed. This also proves the same minimum if an overall positive factor is permitted.]

We use four singletons and three pairs. To get the fourth odd direction needed for the weighted cubic, we move the center away from the fixed axis and use data without a reflection constraint. The change of coordinates in the shape plane will be part of the proof of versality. The bound from below is still page 74.

== Isolated cases in these rows
#table(columns: (20%, 26%, 26%, 28%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Form], [$u$], [$v$], [Rank],
 [$A_10^-$], [−0.23177663], [0.04086812], [10 univariate],
 [$A_10^+$], [−0.47994274], [−0.21828050], [10 univariate],
 [$D_10^-$], [−0.10713613], [−0.18224983], [45 to degree 8],
 [$D_10^+$], [−0.41081013], [0.17309229], [45 to degree 8])

The equations on page 94 are now square with no extra constraint. In #raw("exceptional_centers.py") use the four cases with #raw("-ten-") or #raw("-ten+"). The four interval contractions and ranks have the same bounds as on page 163. As before the displayed centers are rounded. The other simple cases follow by deformation once $J_10$ is available.

#pagebreak()
#tag[165   /   THE QUARTIC PATH AT TEN]
= A third odd column suffices here
Group the four singletons in order $-289,1000,-1000,629$, and the pairs in order $13,-783,-936$, using the scaled first coordinates. Repeat page 158 with uniform group masses $1/10$ and $2/10$. Set $A=0$. The formulas for $B,C,D,V$ are unchanged. For the three pairs form the second divided difference $P$ of $Z$ in $X$ as on page 98. Use $J=6C-B P$.

#table(columns: (22%, 26%, 26%, 26%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Interval], [First zero], [Middle zero], [Last zero],
 [$[-515,-414]$], [$C$, $(-515,-511)$], [$B$, $(-452,-449)$], [$D$, $(-416,-414)$],
 [$[92,508]$], [$D$, $(92,95)$], [$B$, $(288,291)$], [$D$, $(505,508)$])

Use units of $1/1000$. On both rows the determinant with last row $X^4$, the seven masses, the variances and $V$ are positive. The initial signs of $(B,C,D)$ are $(-,-,-)$ and $(+,-,+)$ respectively. On the first row $J>0$ and on the second $J<0$. The crossings are simple and exhaustive. The numerator degrees of $B,C,D,V,J$ are $20,22,27,73,16$. All these signs are verified as on page 99 by #raw("length_ten.py --ten").

== Rank and range
On each side of the middle crossing, up to the neighboring zero, the parameter $d$ of page 156 varies strictly between zero and infinity. These four arcs realize the four sign pairs. Page 160 gives the even rank. For the three odd classes use $1,X_i,3 X_i^2-B Z_i/(2C)$ by the calculation on page 100. The last row has second divided difference $J/(2C)$, so these classes are independent.

At the middle crossings $C$ has opposite signs. Repeat the argument on page 161 with the same variation of $A,B$ and the three-column odd test, open near the two crossings. This gives the entire $X_9$ problem as well.

#band[In particular each real $X_10$ and all of its unfoldings occur at the minimum size. The class on the canonical socle generator of the foundation can be prescribed as any nonzero real number.]

#pagebreak()
#tag[166   /   THE WEIGHTED EQUATIONS]
= Breaking reflection in the cubic family
Take center variances $D_i=1+a_i u+b_i v$, reciprocal variables $h_i$ satisfying $D_i h_i=1$, individual masses $w_i$ and a state slope $q$. Write $M$ for the average over ten rows and $W$ for summation against $w$. Choose $(r_i,s_i)=(a_i,b_i)$ or $(b_i,a_i)$ simultaneously. Subtract the uniform means from
$ r_i h_i, quad (s_i+q r_i)h_i $
to obtain $X_i,Y_i$ respectively. Use $M_(i j)=M(X^i Y^j)$ and similarly for $W$. As on page 18 the observed data are $10D_i w_i$. Work in shape coordinates $x,y$ with weights $2,1$.

For $i+j>0$ put $G_(i j)=W_(i j)-M_(i j)/(i+j)$. Impose the twelve equations
$ W_(0 0)=1, quad G_(i j)=0 quad (0<2i+j<6, (i,j) in L), $
where $L$ consists of the positive-degree pairs through ordinary degree three of weight below six. There are eight such pairs. The last three equations are
$ G_(1 3)=s t/8, quad G_(0 4)=s^2/8, quad G_(0 5)=s l/6, $
where $s=M_(0 2), t=M_(1 1), l=M_(0 3)$. Together with the ten reciprocal equations there are twenty-two conditions in twenty-three variables.

== The first free terms
The equations say precisely that $S_w$ agrees with the product on page 18 below weight six. The coefficient with $i+j=e$ in $S_w$ is $(-1)^e binom(e,i) W_(i j)$. For the logarithm of the product use the same factor times $M_(i j)/e$. Exponentiating gives the three corrections above. At weight six the same subtraction gives
$ a=-G_(3 0), quad b=6G_(2 2)-M_(2 0)s/4-t^2/2, $
$ c=-5G_(1 4)+s M_(1 2)/2+t l/3, $
$ d=G_(0 6)-s M_(0 4)/8-l^2/18-s^3/48. $
These are the coefficients of $a x^3+b x^2 y^2+c x y^4+d y^6$. They are polynomial in the extended variables. Only the ten prescribed equations for $h_i$ use the center variances directly.

#pagebreak()
#tag[167   /   THE WEIGHTED CUBIC MODULUS]
= A circle and one derivative
For $a!=0$ put
$ P=3a c-b^2, quad Q=27 a^2 d-9 a b c+2 b^3. $
Translate $x$ by $-b y^2/(3a)$ and scale by the inverse real cube root of $a$. The new coefficients of $x^3,x y^4,y^6$ are $1,P/(3 abs(a)^(4/3)),Q/(27 a^2)$. Scaling $y$ leaves the pair $(P,Q)$ defined up to $(lambda^2 P,lambda^3 Q)$ for $lambda>0$ after absorbing the powers of $a$. Thus matching the ray of
$ (2P sqrt(abs(P)), Q) $
is sufficient for right equivalence. For $P=0$ only the sign of $Q$ is needed. Discard the zero vector and the discriminant directions $4P^3+Q^2=0$.

#band[*Rank criterion.* Suppose a positive path on page 166 has invertible Jacobian in the twenty-two dependent variables, $a!=0$, and
$ V=2P Q'-3 Q P' !=0. $
At every simple cubic on the path, samples and the constant span the critical algebra.]

Indeed the ten reciprocal equations eliminate $h_i$. Independence of the remaining equations means that the variations of the masses, center and slope supply every coefficient through weight five. Multiplication by the common unit in the logarithmic derivative gives an invertible change of these jets. The constant direction may be obtained by allowing changes of total mass. Center and slope variations, at fixed original data, are state variations modulo constants. Thus modulo the gradient the classes through weight five are supplied by samples.

In weight six there are four monomials with three independent gradient relations, from $x Phi_x,y^2 Phi_x,y Phi_y$. These are the velocities of the weighted changes $x mapsto r x+t y^2$, $y mapsto s y$. Such a change multiplies $P,Q$ by $(r s)^4,(r s)^6$ respectively, so every one of these velocities has $V=0$. Differentiation along the given path therefore supplies the last class. The associated graded calculation of page 157 and the lifting argument on page 21 prove the criterion.

#pagebreak()
#tag[168   /   THREE ARCS]
= How the paths cover the circle
Use three coordinate charts. On U and T keep $(r_i,s_i)=(a_i,b_i)$ and on S interchange them. The remaining variables on page 166 are analytic functions of the free coordinate. The table records which part of the circle each path stays in, and the endpoint signs of $P$. All intervals in the second column are divided by $1000$.

#table(columns: (11%, 32%, 34%, 23%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Arc], [Free coordinate], [Throughout], [Signs of $P$],
 [U], [$u in [-795,-688]$], [$P>0$], [$+,+$],
 [T], [$q in [-900,-580]$], [$P<0$ or $Q>0$], [$+,-$],
 [S], [$q in [30,300]$], [$P<0$ or $Q<0$], [$-,+$])

The following bounds hold with $R=Q/(2 abs(P)^(3/2))$ at the endpoints. The coordinate increases left to right, and $V>0$ throughout.
#table(columns: (14%, 43%, 43%), stroke: none, inset: 5pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [Arc], [Left endpoint], [Right endpoint],
 [U], [$R< -3/2$], [$R>4/5$],
 [T], [$0<R<4/5$], [$R<0$],
 [S], [$R>0$], [$-3/2<R<0$])

For $P!=0$ the derivative of the polar angle on page 167 has the sign of $V$. At $P=0$ the curve crosses the vertical with $P'!=0$ and the same orientation. Hence T travels through the upward vertical and the negative horizontal. S travels through the negative horizontal and the downward vertical. Together with U the endpoint inequalities give the whole circle. Discriminant directions can be traversed in checking the inequalities. We only use the rank conclusion at simple cubics.

== What is certified
The script #raw("weighted_cubic.py") proves the sign bounds, positivity of all twenty center and sample entries, and nonsingularity of the indicated Jacobians. It starts from 39 decimal seeds in three groups, each with the ten masses, $u,v,q$. No accuracy of those guesses is assumed. The proof on the next two pages explains the finite checks for an entire continuous path.

#pagebreak()
#tag[169   /   UNIFORM INVERSE BOUNDS]
= From polynomial data to analytic arcs
Use the subdivision in #raw("KNOTS") in the verifier, with $19,10,18$ subintervals on U, T, S respectively. Map $[-4/5,4/5]$ affinely onto each subinterval with positive derivative and denote the new coordinate by $t$. On the full complex disk $abs(t)<=1$, write $F(t,z)$ for the twenty-two equations and $z$ for the dependent variables. Use the maximum norm and induced row-sum matrix norm.

A formal Taylor calculation to order 32 gives a candidate polynomial $p(t)$ for $z$. The free coordinate stays exactly affine. Midpoints in its construction are unrestricted guesses for coefficients of $p$. For validation evaluate the *full* polynomials $F(t,p(t))$ and $J(t)=F_z (t,p(t))$. All the following estimates use real ball arithmetic [S] on coefficients. For complex disk bounds take sums of absolute coefficient bounds.

#band[On each disk the residual norm is below $10^(-36)$. All candidate coordinates, including the free coordinate, have absolute value less than one except the reciprocal variables, bounded by six. On the real segment each candidate weight and reciprocal is above $10^(-9)$, using the constant coefficient minus the sum of absolute bounds of the others.]

== Certifying a matrix inverse
Construct an approximate inverse polynomial $C$ of degree six by formal inversion of the matrix series. Verify
$ sum_(i=0)^6 norm(C_i)<5 dot 10^5, quad norm(I-J C)<1/2 $
on the disk. For the second estimate sum coefficient norms through degree six. For each $C_i$ add its norm times the maximum row sum of absolute coefficient bounds of $J$ of degrees above $6-i$. This includes every remaining product. Thus $norm(J^(-1))<10^6$. The correctness of the formal inversion algorithm is unnecessary for this inequality.

For each consecutive pair of segments the two predicted vectors at their common parameter differ by less than $10^(-27)$. This is tested before any conclusion about exact matching of solutions.

[S] #link("https://python-flint.readthedocs.io/en/latest/arb_poly.html")[Python-FLINT 0.9.0], real ball polynomials, and #link("https://flintlib.org/doc/arb.html")[Arb arithmetic]. We use 214 bits. Truncated series occur only in prediction and derivative cross-checks.

#pagebreak()
#tag[170   /   THE ANALYTIC ERROR BUDGET]
= Why the signs hold between the endpoints
At fixed complex $t$ enlarge each candidate dependent coordinate by a disk of radius one. Then $abs(w_i)<2$, $abs(h_i)<7$, $abs(q)<2$, $abs(X_i)<=14$ and $abs(Y_i)<=42$. Each component of $F$ and each of $a,b,c,d$ is bounded by $10^13$ there. Indeed an unweighted moment of degree $j$ is bounded by $42^j$ and the weighted one by $20 dot 42^j$. The formulas on page 166 have degree at most six in these moment arguments when weighted by their ordinary monomial degrees.

On the smaller ball of radius $10^(-26)$ about $p$, Cauchy estimates bound every second partial by $4 dot 10^13$. The Jacobian therefore has Lipschitz constant at most $10^17$ there, including the two sums over 22 indices. With $J$ fixed at $p$, the map
$ z mapsto z-J^(-1) F(t,z) $
has derivative norm below $10^(-3)$ and displacement at $p$ below $10^(-30)$. It has a unique fixed point in this ball, at distance below $2 dot 10^(-30)$ from $p$. Its Jacobian for the equations remains invertible. Iteration gives holomorphic dependence in the open disk and a real branch on the real segment. The gap bound on page 169 and uniqueness identify the branches at consecutive endpoints. The implicit function theorem matches their analytic germs there.

== The derivative of the modulus
For a coefficient on page 166, restrict to the complex line from the predictor to the exact solution and use the bound on the unit disk. The value error is less than $4 dot 10^(-17)$ by the geometric series. Cauchy in $t$ gives derivative error at most $2 dot 10^(-16)$ on $[-4/5,4/5]$.

The verifier enlarges both predictions by $10^(-15)$, including derivatives, before testing $a!=0$, the sector on page 168 and $V>0$. It bisects to a total of 74 real intervals. This completes the rank and coverage proof at $J_10$. Together with pages 164–165 and the exhaustion on page 157 it proves the sharp uniform theorem. #h(1fr) □

#pagebreak()
#tag[171   /   INDEPENDENT SAMPLE CHECKS]
= Reconstructing the likelihood
The universal statement at ten is a computer-assisted theorem. Besides the continuous certificates, two inverse routines check individual examples against the original likelihood.

== A double line in a quartic
Use #raw("python3 -B invariants/lab/length_ten.py --ten pn 3/7"). The normalized target is $y^4-x^2 y^2+(3/7)x^5$. The center coordinate is approximately $-0.508566815848577$. The routine encloses it by rational bisection on page 165. Starting over with the ungrouped entries, it checks the Taylor coefficients and a full minor through degree five. The default run exercises all sign pairs at three rational parameters for each of the ten- and eleven-entry models.

== A weighted cubic
Use #raw("python3 -B invariants/lab/weighted_cubic.py --target 1 0 0 -1") for $x^3-y^6$. An approximate position on S is
$ (u,v,q)=(0.08971795,0.04659447,0.06698183). $
For a target with invariants $P_0,Q_0$, the direct solver uses the twelve low coefficients from the full Taylor expansion in the state variables. Append
$ P^3 Q_0^2-Q^2 P_0^3=0 $
if both target invariants are nonzero, checking their individual signs as well. If one vanishes, require the corresponding invariant to vanish and check the sign of the other. The thirteen unknowns are the ten weights and the three displayed coordinates. Recompute the root by a rational contraction in a box of radius $10^(-34)$ as on page 88. The degree-six quotient calculation then has joint rank 28, including the state derivatives. This checks both the profile and the unfolding property independently of the disk argument.

#band[The solver uses a floating point angle only to propose a seed. Failure to enclose a very ill-conditioned target at the chosen precision would leave that individual inverse uncertified. The existence proof for all real parameters uses the bounds on pages 168–170.]

Both procedures print enclosures of the center and observed diagonal entries. The realization then transfers the integral action and centered height mark of any given analytic unfolding by the chain rule, as on page 17.

#pagebreak()
#tag[172   /   A NECESSARY LIMIT]
= Why fourth powers occur in the construction
For any fixed three-dimensional diagonal model realizing all the fixed-scale $X_10$ forms, both signs of semidefinite quartics with one double line must admit a limit that is a fourth power or zero. The limiting sample can have zero entries. The center can be kept strictly positive. This explains the role of the two middle crossings on page 165.

== Compactness of the centers
Normalize each positive center vector $D$ by $sum D_i=1$, and normalize the sample weights to sum to one. At a zero Hessian the identities of page 64 give
$ W(T)=M(T), quad W((T-M(T))^2)=M((T-M(T))^2)/2 $
for every $T_i=l_i/D_i$ with $l$ in the linear model. Suppose a sequence tends to the boundary, and let $I$ be the nonempty proper set of zero limiting coordinates. Choose a fixed linear section of the projection of the model to its image on $I$. Lift $D|_I$ by this section to $l$. Then $l$ tends to zero, and $T$ tends to the indicator of $I$. After taking a subsequence of weights, the first identity gives $W(I)=M(I)$ at the limit. The two variances must agree for an indicator and the common variance is positive, contradicting the second identity.

== The normalized fifth coefficient
Take either common sign of $b,c$ on page 155 and let $d$ tend to infinity. Choose a common shape chart near a limiting center by subtracting uniform means as on page 166. Its coefficients through degree five are bounded. Rotate so that the repeated line is $y=0$. Then the quartic is
$ y^2 (B x^2+L x y+A y^2), quad C=A-L^2/(4 B). $
Completing the square preserves the restriction $D x^5$ of the fifth part to that line. As $B,C$ have the same sign, $abs(C)<=abs(A)$. The formula on page 156 forces $B$ to tend to zero, and $L^2<=4abs(A B)$ implies $L$ tends to zero too. The limiting quartic is of the required form.

This is a necessary condition on the closure of the positive sample locus. It does not impose any choice of reflection symmetry or prescribe how the limiting quartic is unfolded.

#pagebreak()
#part[XIII   /   Sampling the individual quotients][173   /   ONE LOGARITHM IN EVERY DIMENSION]
= Fix the model and vary the weights <lower>
The growth proof on page 126 solves one large moment problem before the germ is known. But only the *nodes* of the model have to be fixed. Once the initial ideal is known, its monomial basis tells us which moments have to be matched. Different bases may require different positive weights, even on the same nodes.

#band[*Uniform growth theorem.* In every fixed state dimension $k$, the realization theorem on page 17 holds with at most
$ C_k M log(2M) $
diagonal entries. A single rational linear space suffices at the identity, with strictly positive samples and control of all analytic unfoldings. The exponent of the logarithm is independent of the dimension.]

Use $N$ as on page 127. Call a finite subset of $NN^k$ a lower set if it is closed under coordinatewise decrease, including zero. For every lower set $Lambda$ of size at most $N$ we need full evaluation rank and a strictly positive solution of
$ S_w=B quad "in the coefficients of " Lambda. $
There are only finitely many such sets. One arbitrarily small rational perturbation preserves all the separate strict feasibility conditions, by correction on a minor in each system. Given the germ, apply page 128 with the weights chosen for its particular $Lambda$. The analytic quotient projection and the flow proof are unchanged.

== The sampling question
It suffices to prove the positive rule on page 129 separately for every such $Lambda$, simultaneously on the same nodes. We prove this for independent samples from product arcsine measure with probability tending to one. For the optimal size up to analytic equivalence see page 368. We also show that these independent random nodes need order $N log N$ even for the one-variable moment problem. This last statement does not give a logarithmic lower bound for deterministic models.

[T] Dai, Prymak, Shadrin, Temlyakov and Tikhonov, #link("https://arxiv.org/pdf/2208.02113#page=18")[*On the cardinality of lower sets and universal discretization*], §5, treats simultaneous sampling of the $L^2$ norm. Our argument concerns weighted $L^1$ errors and a target measure depending on the nodes themselves.

#pagebreak()
#tag[174   /   UNIVERSAL SAMPLING]
= A weighted estimate for every lower set
Use normalized Haar measure $P$ on the $k$-torus and $b=1$ or $b(theta)=min_i sin^2 theta_i$. Let $f$ range over real trigonometric polynomials with frequencies $v$ satisfying $(abs(v_i))_i in Lambda$ for some lower set of size at most $N$. Require $P(b abs(f))<=1$. Write $E_N (b)$ for the supremum of $abs((P_n-P)g)$ for $g=b f,b abs(f)$ over this whole class. With $L=log(2N)$,
#band[$ 𝔼 E_N (b) <= C_k (sqrt(N L/n)+N L/n). $]
For small $N$ constants may be enlarged. By symmetrization and contraction as on page 135, it suffices to estimate the expected supremum of $abs(sum_j epsilon_j g(theta_j))/n$ for $g=b f$, using independent uniform signs and independent uniform angles.

== How much of the reproducing kernel is needed?
For a multi-index $alpha$ let $l_i (alpha)=ceil(log_2 (1+alpha_i))$. Use the kernel of page 133, summing products of $A_(j_i)$ over
$ S(Lambda)={j: j_i<=l_i (alpha) " for every " i, " for some " alpha in Lambda}. $
It reproduces $f$. Any superset works as well since for each frequency all additional terms vanish in at least one coordinate.

Give an index $j$ cost $2^(abs(j))$, where $abs(j)=sum_i j_i$. The sum of the costs in $S(Lambda)$ is at most $4^k N$. Assign to coordinate levels $0,1$ the respective singleton sets containing zero and one. To level $r>=2$ assign the integers in $(2^(r-2),2^(r-1)]$. The resulting product boxes are disjoint. Each lies in $Lambda$ by downward closure, and its size is at least $4^(-k)$ times the cost. In particular the kernel majorant on page 134 gives
$ norm(g)_infinity<= C N norm(g)_1<= C N. $

The main difficulty is uniformity over the possible subsets. Counting all lower sets before applying a concentration bound would lose the estimate.

#pagebreak()
#tag[175   /   MOMENTS OF LOCALIZED KERNELS]
= Cut the sum by the cost per term
For any collection $S$ of at most $C N$ total cost, all of whose terms cost at most $D$, let $g_S$ be the sum of the corresponding reproducing terms applied to $f$, multiplied by $b$. Its integral representation in terms of $g=b f$ uses the kernel $b(theta) K_S (theta,eta)/b(eta)$, as on page 133. Its absolute value is thus bounded by the convolution of $abs(g)$ with
$ H_S (z)=C sum_(j in S) product_i 2^(j_i) (1+2^(j_i) abs(z_i))^(-3). $
For each integer $r>=2$ we have
#band[$ integral H_S^r dif P <= C_(k,r) sum_(j in S) 2^((r-1) abs(j))<=C_(k,r) N D^(r-2). $]
Expand the power and choose $j^1$ of largest cost in the tuple. Let $m$ be the coordinatewise maximum of the $r$ indices. In coordinate $i$ integrate the factor at $m_i$ and bound all others by their suprema. The product integral is at most
$ C 2^(sum_l abs(j^l)-abs(m)). $
Relative to the exponent $(r-1) abs(j^1)$ the loss is
$ abs(m)-abs(j^1)+ sum_(l>=2) (abs(j^1)-abs(j^l)). $
It bounds a positive constant times $sum_(l>=2) norm(j^l-j^1)_1$ since each positive part of $j^l-j^1$ is bounded by $m-j^1$. Summing the geometric tails with fixed $j^1$ proves the claim.

== An envelope for each piece
Take $r=8k$, $p=r/(r-1)$, $tau=2/r$. By page 174,
$ norm(g)_p<= C N^(1/r). $
Hölder and the kernel moment inequality now give
$ norm(g_S)_infinity<=C N^(2/r) D^(1-2/r)= C D (N/D)^tau. $
The gain from $N$ down to nearly $D$ will pay for the number of possible choices of $S$. We need the same gain for the variance.

#pagebreak()
#tag[176   /   A VARIANCE ESTIMATE]
= A product fractional integral
Keep $p,r,tau$ as on page 175 and put $alpha=1/p-1/2=1/2-1/r$. Then
#band[$ norm(g_S)_2^2 <= C D (N/D)^tau. $]
Indeed in each summand of $H_S$ we have $2^(alpha abs(j))<=D^alpha$. Take out this common upper bound and sum the remaining products over all nonnegative coordinate levels. In one variable
$ sum_(j>=0) 2^(j(1-alpha))(1+2^j abs(z))^(-3) <= C abs(z)^(alpha-1) $
by splitting at $2^j abs(z)=1$. Therefore $H_S$ is bounded by $C D^alpha$ times the product of these fractional kernels. The product convolution maps $L^p$ to $L^2$ with bounded norm. Applying it to $abs(g)$ proves the assertion since $2 alpha=1-tau$.

== Details of the mapping bound
For one coordinate and a nonnegative function $u$, separate distances below and above $h$. On the near part use dyadic shells and the centered interval maximal function $cal(M)u$. On the far part use Hölder. This gives
$ C h^alpha cal(M)u+C h^(alpha-1/p) norm(u)_p. $
Taking $h=(norm(u)_p slash cal(M)u)^p$ gives the $L^2$ estimate since $2(1-p alpha)=p$. For $h$ greater than the diameter the near estimate alone suffices.

For clarity the maximal estimate follows by covering a compact subset of the set $cal(M)u>t$ by finitely many witnessing intervals. Select disjoint intervals in decreasing order, discarding those meeting an earlier one. Their triples cover the compact set. On each selected interval the integral of $u bold(1)_(u>t/2)$ exceeds $t/2$ times its measure. This gives the weak bound with that truncated function, and integration against $p t^(p-1)$ gives the strong $L^p$ bound.

Iterate the one-coordinate estimate, interchanging a previously obtained outer $L^2$ with the next inner $L^p$ by Minkowski since $p<=2$. Equivalently the next positive kernel bounds the $L^2$ norm in the previous variables by its action on that norm.

#pagebreak()
#tag[177   /   PROBABILITY OF A LARGE ERROR]
= Concentration after choosing the frequencies
Fix a collection $S$ as on page 175. Take the supremum $Z_S$ of $abs(sum_i epsilon_i g_S (theta_i))$ over the class on page 174. We may use countable dense subsets by finite dimensionality and the finite number of supports. Then
$ 𝔼 Z_S<= C(sqrt(n N L)+N L)=:A. $
Indeed each $g_S$ is given by integration against $g$ with $norm(g)_1<=1$. Use the kernels polynomial in the integration variable on page 133. The total cost and the moment bound for $r=2$ give sup norm $C N$ and second moment $C N$ uniformly in that variable. The net and Bernstein argument of page 134 applies, with coordinate degrees at most $C N$.

== Controlling many choices
Suppose we have at most $exp(H)$ such collections with the same upper cost $D$, with $H>=1$. Put $U=C D (N/D)^tau$. Both the absolute bound and variance for one signed summand are at most $U$, by pages 175–176. Bousquet's inequality [U] on the independent pairs $(theta_i,epsilon_i)$ gives, with probability at least $1-exp(-x)$,
$ Z_S <= A+sqrt(2x(n U+2U A))+U x/3. $
This uses the centered class including the signs. The estimate for the absolute supremum follows by adjoining the negatives. Take $x=H+t$, use a union bound and integrate the tail. Absorbing the mixed term by $sqrt(U A x)<= (A+U x)/2$ gives
#band[$ 𝔼 max_S Z_S<= C (A+sqrt(n U H)+U H). $]
Thus all collections in such a group have the desired estimate provided $U H<=C N L$. The use of the two previous pages is essential here. The bound $C N$ on both quantities for all pieces together would give an extra factor from the number of choices.

[U] O. Bousquet, #link("https://www.numdam.org/item/CRMATH_2002__334_6_495_0/")[*A Bennett concentration inequality and its application to suprema of empirical processes*], Theorem 2.3, with the class divided by its envelope.

#pagebreak()
#tag[178   /   THE NUMBER OF POSSIBLE PIECES]
= A bounded number of ranges suffices
Assume $k>=2$ and $N$ large at fixed $k$. Put $D_0=N/L^(k-1)$. Enlarge every $S(Lambda)$ by all indices of cost at most $D_0$. This common part has total cost $O_k (N)$, since the number of indices of cost $2^j$ is $binom(j+k-1,k-1)$. It needs just the fixed-collection estimate on page 177. For $k=1$ we may take all indices through cost $4N$ as the common part.

== Higher costs
Separate the interval from $D_0$ to $4^k N$ into a bounded number of ranges
$ D/L^(1/2)<2^(abs(j))<=D, $
intersected with the original interval. For example take successive upper endpoints $4^k N L^(-l/2)$ until reaching the cutoff, keeping the last partial range. Each selected subset in a range contains at most $C N L^(1/2)/D$ indices. The entire list of candidate indices has size $O_k (L^k)$ since each coordinate is $O_k (L)$.

We can therefore take the logarithmic count $H=C N L^(1/2) log(2L)/D$, by listing the selected indices with repetition or padding. The product needed on page 177 satisfies
$ U H <= C N L^(1/2) (N/D)^tau log(2L) <= C' N L $
since $tau=1/(4k)$ and $N/D<= L^(k-1)$. Sum the bounds over the ranges and divide by $n$. This proves the weighted estimate of page 174. #h(1fr) □

== Simultaneous precision
Take $n>=C_(k,epsilon) N log(2N)$. With probability $1-O_k (N^(-2))$ we have
#band[$ E_N (w)<=epsilon, quad E_D (1)<=epsilon (D/N)^(1/4) quad (1<=D<=N). $]
In fact for each dyadic size $D$ and at $N$, apply [U] directly to the centered observations in the definition of $E_D$. The envelope and variance are $O_k (D)$ by page 174. Taking $x=4 log(2N)$ gives an error at most a constant times $sqrt(D log(2N)/n)+D log(2N)/n$, including the expectation. Use monotonicity between levels.

#pagebreak()
#tag[179   /   THE CARDINALITY AFTER CONTRACTION]
= Smaller random coefficients still save nodes
We verify the step of page 136 with the size of an individual lower set in place of the cross cutoff. Take an ordinary polynomial $f$ with such a support of at most $N$ monomials. Its cosine frequencies also lie there by downward closure.

#band[For $0<u<=1$, $abs(a_i)<=1-u$ and a fixed $B>0$, approximate $f(a+u x)$ to error $N^(-B) norm(f)_infinity$ on the cube by a polynomial supported in a lower set of cardinality
$ D<=min(N,C_(k,B)(N sqrt(u)+N^(1-1/k) log(2N))). $]

Use the Chebyshev expansion of page 136. For each nonconstant product reduce one coordinate of largest degree $d$ to
$ h(d)=min(d,ceil(C d sqrt(u)+C_(k,B)log(2N))). $
The same contour estimate bounds the error. No coordinate degree has increased, so the new indices still belong to the original set.

== Counting the union
For coordinate $i$, project away that coordinate and write $d_i (beta)$ for the largest available $i$-degree over the remaining multi-index $beta$. Only retain projections with $d_i (beta)>=norm(beta)_infinity$, using zero for the empty norm. This is a lower set because $d_i$ increases weakly on moving downward. The heights $h(d_i (beta))$ on it give a lower set as well. Their union over $i$ contains all the retained products and their expansions in ordinary powers.

There are $O_k (N^(1-1/k))$ eligible projections for each $i$. Those with $norm(beta)_infinity<= N^(1/k)$ have this bound by direct counting. The others each consume more than $N^(1/k)$ monomials in their original fiber. Summing $h(d_i (beta))+1$ therefore gives the stated bound, since $sum_beta (d_i (beta)+1)<=N$. A constant polynomial can be kept unchanged.

The decrease in cardinality permits summation over the random weights even though arbitrarily many coefficients occur in the Dirichlet mean.

#pagebreak()
#tag[180   /   POSITIVE RULES ON THE SAME NODES]
= Passing to the actual sample law
Use the event on page 178, draw the nodes in the cube by coordinatewise cosine, and write $P_n$ also for the resulting empirical law. On the one hand, for every test polynomial supported in an allowed lower set, nonnegativity at the nodes implies
$ Q f >= (1/2) Q abs(f), quad Q=D(P), $
by page 135 and the two-sided density estimate of page 130. Here $P$ now denotes product arcsine measure.

On the other hand, keep the random weights fixed and change the law of one draw of weight $u$ in the mean. The argument of page 137 applies with $E_D (1)$ because page 179 supplies an allowed lower set of cardinality $D$. Its relative error costs at most
$ C epsilon (u^(1/8)+N^(-1/(4k))log^(1/4)(2N)). $
The absolute error is at most $3N^(-B) norm(f)_infinity$. The crude bound on page 135 still applies because the entire lower set lies inside $cal(H)_N$. Thus the same telescoping estimate and the tilted density bound, followed by the tail estimate on page 138, give
$ abs((D(P_n)-Q) f)<=1/4 Q abs(f). $

#band[*Conclusion.* With probability $1-O_k (N^(-2))$, for every lower set of size at most $N$ the empirical Dirichlet mean moments admit strictly positive weights on the nodes and evaluation has full row rank there. The number of nodes can be $O_k (N log(2N))$.]

Indeed apply separation as on page 129 to each set. The same realization argument as on page 173 finishes the proof. Finite exceptions may use a larger design with adjustment of the constant. #h(1fr) □

The distinction between a common support and a common positive rule is substantial. When $k>=3$, the number of nodes here is asymptotically smaller than the number of moments in the entire cross. No single full-rank design on the cross could have that size. Even in the plane, separate rules can be strictly more economical, as shown next.

#pagebreak()
#tag[181   /   FINITE UNIVERSAL DESIGNS]
= Different weights can be necessary
Consider nodes with no zero coordinate, closed under all independent sign changes. Each distinct first coordinate occurs at least $2^(k-1)$ times. Full rank for the univariate powers through $N-1$ therefore requires at least $N 2^(k-1)$ nodes.

#band[The following three rational designs attain that lower bound in this symmetry class. Each works on every lower set of size at most $N$. There is no single choice of signed weights solving all these moment problems at once.]

#table(columns: (9%, 10%, 17%, 23%, 23%, 18%), stroke: none, inset: 4pt,
 fill: (x,y) => if calc.even(y) {rgb("#eaf5f2")},
 [$k$], [$N$], [Nodes], [Cross size], [Even tests], [Ranks],
 [2], [12], [24], [35], [8], [6, 7],
 [2], [14], [28], [41], [10], [7, 8],
 [3], [10], [40], [53], [18], [5, 6])

For the first example take the following positive pairs and all their signs, dividing both coordinates by 4096,
$ (535,1567), (1567,535), (2493,3250), (3250,2493), $
$ (3784,4061), (4061,3784). $
The complete lists and all tests are in #raw("lower_sets.py").

== Reducing the number of tests
For an even monomial $x^(2 alpha)$ give $alpha$ cost $2^(abs("supp" alpha))$. A lower set of even half-exponents requires at least the sum of these costs in the original lower set. Indeed group exponents by rounding each coordinate up to the next even value. Zero has one preimage and a positive even value has two. The union of these groups for a lower set is its smallest downward completion.

Enumerate maximal even supports within this budget by adding elements with all predecessors present. For each, use the rational linear solution on page 139 with diagonal entries $4096^2-max_j v_(i j)^2$ on the integer representatives. Each orbit mass exceeds $1/10^4$ and all required rows are independent by sign characters. The last column compares the rank for the entire even cross with its augmented rank. This excludes a common rule since every cross monomial occurs in some allowed set.

#pagebreak()
#tag[182   /   THE COST OF INDEPENDENT SAMPLING]
= Why random nodes need the logarithm
The positive rule on page 180 has a matching sampling obstruction. It concerns the distribution used in the proof, with no restriction on how the weights are selected afterwards.

#band[*Independent sampling theorem.* For some $c>0$, if $n<=c N log N$ nodes are drawn independently from product arcsine measure, the probability that they give full rank and positive weights for every lower set of size $N$ tends to zero.]

We can suppose $n>=N$ by rank. Project to the first variable and call the almost surely distinct coordinates $X_1,dots,X_n$. Their Dirichlet mean law has density on the interval, away from these coordinates,
$ q_n (x)=1/pi sin(pi F_n (x)) exp(1/n sum_i log(1/abs(x-X_i))), $
where $F_n$ is the empirical distribution function. This is the mass-one density formula [V]. Indeed the Cauchy transform is $product_i (z-X_i)^(-1/n)$ by page 19. Take upper boundary values and use Stieltjes inversion off the nodes. There is no residual atom since each singularity has order $1/n<1$.

== An empty interval
Take a large fixed $K$. Put $m=floor((N-1)/2)$ and place disjoint intervals of radius $K/m$ in $[-1/2,1/2]$, in number comparable to $m/K$. Each has arcsine mass at most $C K/m$. For $Z$ the number of empty intervals the expectation grows without bound if $c$ is sufficiently small depending on $K$. More explicitly the expectation is bounded below by
$ (c_1 m/K) exp(-C' K n/m). $
Disjoint intervals have nonpositive covariance of their emptiness indicators since $1-a-b<=(1-a)(1-b)$. Hence with probability tending to one at least $𝔼 Z/2$ are empty.

The next step is essential for a node-dependent law. A gap in the original sample alone gives no estimate of how much mass its Dirichlet mean puts inside that gap.

[V] L. F. James, #link("https://projecteuclid.org/journals/bernoulli/volume-16/issue-2/Dirichlet-mean-identities-and-laws-of-a-class-of-subordinators/10.3150/09-BEJ224.pdf#page=6")[*Dirichlet mean identities and laws of a class of subordinators*], on the Cifarelli–Regazzini formula. Translation handles a law on $[-1,1]$.

#pagebreak()
#tag[183   /   A POLYNOMIAL WITNESS IN A GAP]
= A test the positive weights cannot pass
Condition on one of the intervals of page 182, centered at $a=cos alpha$, being empty. The coordinates are still independent, with the arcsine law restricted to its complement. Write
$ K_m (t)=(sin(m t/2)/(m sin(t/2)))^4, quad
 R_m (cos theta)=K_m (theta-alpha)+K_m (theta+alpha). $
The latter is an ordinary polynomial of degree at most $2m-2$. It is bounded below by a positive constant on $abs(x-a)<=c_0/m$. Also
$ integral_(-1)^1 (x-a)^2 R_m (x) dif x <= C m^(-3), $
by $K_m (t)<=C (1+m abs(t))^(-4)$ in circular distance.

With conditional probability $1-O(1/n)$ both outer quarters of the interval $[-1,1]$ contain positive fixed fractions of the points, by the variance bound for counts. Hence $q_n$ is bounded below by a positive constant in the middle half, using $abs(x-X_i)<=2$. We obtain $integral R_m q_n >= c_2/m$ by the central peak.

== Conditional upper bound
For fixed $x$ let $Y=log(1/abs(x-X_1))$. Uniformly, $Y>=-log 2$ and $Pr(Y>t)<=C exp(-t/2)$ for $t>=0$ by the arcsine law and the bounded cost of conditioning. For $H(x)=exp(sum_i Y_i/n)$ we therefore have $𝔼 H<=C$ and $"Var" H<=C/n$. Indeed $𝔼 exp(j Y/n)=1+j 𝔼 Y/n+O(n^(-2))$ for $j=1,2$, and independence gives the claim by taking $n$th powers.

By Cauchy–Schwarz on the covariances, the integral of $H$ against $(x-a)^2 R_m$ has variance $O(m^(-6)/n)$. Thus except with conditional probability $O(1/n)$,
$ integral ((x-a)^2-K^2/m^2) R_m (x) q_n (x) dif x < 0 $
for sufficiently large fixed $K$, since $q_n<=H/pi$. The polynomial multiplying $q_n$ is nonnegative on the nodes and has degree at most $N-1$. The expected number of failed gap tests among empty intervals is $O(𝔼 Z/n)$. Markov's inequality gives a successful obstruction with probability tending to one. #h(1fr) □

#pagebreak()
#part[XIV   /   Minimal designs for sextic jets][184   /   EXACT SIZE IN DEGREE SIX]
= The first correction on triples <sextic>
Minimize the size $N_k (d)$ on page 41 over rational linear covariance models. Require an open neighborhood of the zero jet in all coefficients of the profiled objective, using the $k$ prescribed local coordinates of page 18.

#band[*Sextic theorem.* For every $k>=1$,
$ N_k (6)=binom(k+6,6). $
The baseline sample and model can both be rational. In particular every small rational jet of degree six admits positive rational data in that model.]

The proof uses polynomial interpolation and the implicit function theorem. The size theorem itself is classical in method. It lets us build finite critical algebras for testing the evaluation action. For instance a small nonzero multiple of $sum_i x_i^6$ as the leading form gives a critical point of multiplicity $5^k$ by the regular sequence of initial derivatives. The model requires only $binom(k+6,6)$ diagonal entries.

== Reducing the moment equations
Page 27 treats $k=1$. Let $k>=2$, $n=binom(k+6,6)$ and $m_j$ be the empirical average of $(v dot x)^j$ over our $n$ points. We shall make $m_1=m_3=0$, with only even exponents in $m_2,m_4$. In $m_5$ we eliminate every term using four or five variables and the permutations of $(3,1,1)$ on any triple.

Start each node at weight $1/(6n)$. For a correction $c_v$ to these weights the required polynomials $sum_v c_v (v dot x)^j$ for $j=0,...,6$ are
$ 5/6, quad 0, quad m_2/3, quad 0, quad m_4/12+m_2^2/8, quad
 m_5/30, quad m_2 m_4/8+m_2^3/48. $
Indeed expand $B(-x)=exp(sum_(j>=1) m_j/j)$ on page 18. Divide an individual coefficient by its multinomial factor to get the correction to that monomial moment.

On each support of size $a$ use $binom(6,a)$ points, including one at the empty support. This gives $n$ by Vandermonde's identity. By page 44 the diagonal interpolation block tests degree at most $6-a$ on the active variables. No correction is needed on supports of size at least four. The triple moment with exponents $(2,2,2)$ is now positive and requires a new block.

#pagebreak()
#tag[185   /   CHOOSING THE RADII]
= A limit with strictly positive weights
The following are *squared* coordinates. Use
$ r=k^2/6, quad t=k/6, quad s=n/(4k), quad R=s sqrt(k+2). $
At each location in the list include every choice of signs on the square roots. Place all still unused nodes at zero for now.
#table(columns: (1.5fr, 2.6fr, 1.8fr, 1.6fr), inset: 5pt, stroke: none,
 fill: (x,y) => if calc.even(y) {rgb("#f1f5f6")},
 [Support], [Squared coordinates], [Active nodes], [Extra zeros],
 [Axis], [$r,s,R$], [6], [0],
 [Pair], [$(r,r),(t,s),(s,t)$], [12], [3],
 [Triple], [$(r,r,r)$], [8], [12])

For distinct coordinates take the empirical moments $A=𝔼 X^2$, $B=𝔼 X^4$ and $D=𝔼 X^2 Y^2$. Here $B$ is a number. Put $i=k-1$, $j=k-2$, $u=i j/2$. Counting the signs gives
$ n A=2(r+s+R)+4i(r+t+s)+8u r, $
$ n B=2(r^2+s^2+R^2)+4i(r^2+t^2+s^2)+8u r^2, $
$ n D=4r^2+8t s+8j r^2. $

== Triangular equations for the corrections
Write $H$ for the total correction per triple. On a pair write $P,Q,Q$ for the totals in the displayed order. Split each total equally among its signs. Page 184 gives the moment targets for $(2,2,2),(2,2),(4,2)$ respectively as
$ G=A D/40+A^3/720, quad T=D/12+A^2/24, $
$ U=A(B+6D)/120+A^3/240. $
The three equations are
$ r^3 H=G, quad r^2 P+2t s Q=T-j G/r, $
$ r^3 P+t s(t+s) Q=U-j G. $
In particular $Q=(U-r T)/(t s(t+s-2r))$. For $k=2$ there are no triples and their contributions vanish. All moments with an odd exponent vanish by symmetry.

#pagebreak()
#tag[186   /   A UNIFORM SIGN CHECK]
= Seven inequalities in one variable
Use total corrections $a,b,c$ on the three axis pairs at squared radii $r,s,R$. For $p=1,2,3$ take the targets
$ (C_1,C_2,C_3)=(A/3, B/12+A^2/8, A B/8+A^3/48). $
After the larger supports the remaining equations are
$ r^p a+s^p b+R^p c=L_p, $
$ L_p=C_p-i(r^p P+(t^p+s^p) Q)-u r^p H. $
Thus $a=(L_3-(s+R)L_2+s R L_1)/(r(r-s)(r-R))$, and similarly by permutation. At the unique node of empty support put the correction
$ o=5/6-k(a+b+c)-binom(k,2)(P+2Q)-binom(k,3)H. $
The extra zeros retain their starting weights.

#band[*Positivity certificate.* Substitute $k=(z+2)^2-2$, $sqrt(k+2)=z+2$ for $z>=0$. The following seven ratios of final weight to starting weight are positive. The degree pairs in the same order are for the reduced numerator and denominator.
$ 1+6n o, quad 1+3n a, quad 1+3n b, quad 1+3n c, $
$ 1+3n P/2, quad 1+3n Q/2, quad 1+3n H/4. $
$ (101,89), quad (99,91), quad (91,89), quad (87,87), $
$ (58,54), quad (52,52), quad (42,42). $]

Here is a finite coefficient check. In $QQ(z)$ form $A,B,D$, then $G,T,U$, then $H,Q,P$, then $a,b,c,o$, in that order. For each ratio divide out the polynomial gcd and choose a positive leading denominator coefficient. In both polynomials all coefficients from the constant to the leading one are strictly positive. The same test works for $s-2r,s-t,R-s$. These expansions are reproduced by #raw("symmetric_limit") in the script on page 191. This also proves the distinctness used above and affine independence of the three squared locations in each pair.

#pagebreak()
#tag[187   /   BREAKING EXCHANGE SYMMETRY]
= Three free corrections on each pair
Allow the three squared locations $(a_l,b_l)$ on each pair to vary independently, retaining the four signs. Also vary the three squared axis radii separately on each axis. Keep the triple corners fixed. The even equations still have a unique solution. On a pair $i,j$, the three totals $C_l$ contribute the columns $a_l b_l (1,a_l,b_l)^t$. The triple totals come first and the axes last. Positivity persists.

== Dependence on the axis data
Let $A_i,B_i$ be the empirical second and fourth moments of coordinate $i$ and $D_(i j)$ the empirical mixed square moment. These $A_i,B_i$ vary independently near the starting values since any two distinct squared radii give a nonsingular derivative. This variation leaves all $D_(i j)$ fixed.

For a triple of distinct indices write
$ G_(i j h)=(A_i D_(j h)+A_j D_(i h)+A_h D_(i j))/120+A_i A_j A_h/720, $
and put $V=sum_(h != i,j) G_(i j h)$ for the given pair. Its moment targets after the triples are
$ D_(i j)/12+A_i A_j/24-V/r, $
$ (A_j B_i+6A_i D_(i j))/120+A_i^2 A_j/240-V $
and the second expression with $i,j$ exchanged.

#band[For a given pair, the three totals and the six squared entries together range over an open set in nine variables, in every sufficiently small neighborhood of the symmetric limit.]

Indeed the last two targets are independent in $B_i,B_j$. The first is nonconstant in the second moments. The coefficient of $A_i A_j$ is $1/24-sum_(h != i,j) A_h/(720r)$, which cannot vanish identically. Thus the derivative has full rank on a dense open set. We need this argument separately for each pair. Finitely many nonzero polynomial conditions on their data then hold simultaneously after arbitrarily small variations, by clearing the nonzero denominators. Fix such a variation for the test on page 188.

== Why an asymmetry is useful
At the original locations the exchange of the coordinates swaps the last two locations and their totals agree. On the nine equations of page 188 the invariant subspace then has dimension six, with two unweighted rows and four weighted rows after symmetrizing. On the nine variables it has dimension five. The fixed location gives two invariant variables, and the exchanged pair gives three. Hence the derivative at that configuration is necessarily singular.

#pagebreak()
#tag[188   /   THE MIXED EQUATIONS]
= A nonsingular nine by nine derivative
Use $X,Y$ for the two coordinates. Enforce the five unweighted sums of
$ X Y, quad X Y^3, quad X^3 Y, quad X Y^2, quad X^2 Y $
to be zero, including all larger supports. Also solve the fifteen correction equations for mixed monomials through degree six. The three extra points on this pair will have zero correction. We have twenty equations and will vary twelve active weights and eight position variables.

For now keep the extra points at zero. Split weight variations on the four signs $sigma,tau$ into the characters $1,sigma,tau,sigma tau$. Each of the first three characters controls three correction equations with matching parity. After nonzero column factors their matrices evaluate $1,X^2,Y^2$ at the three squared locations. All are invertible.

== The six remaining correction equations
These concern $X^(2i+1)Y^(2j+1)$ with $i+j<=2$. Their targets are zero. Include the first three unweighted equations above, for $i+j<=1$. On a location $(a,b)$ with total correction $C$, so the four individual corrections are $C/4$, use variables $v,p,q$ with
$ delta c_(sigma tau)=frac(sigma tau v,4 sqrt(a b)), quad
 (delta X,delta Y)=frac(sigma tau,sqrt(a b))(X p,Y q). $
In the three unweighted rows divided by four, then in the six correction rows, the corresponding columns are
$ a^i b^j (0,2i+1,2j+1), quad
 a^i b^j (1,C(2i+1),C(2j+1)). $

#band[Order each set of rows by increasing $i+j$ and then $i$. For $(a,b,C)$ equal in turn to $(1,2,3),(3,4,2),(1,3,1)$ the determinant is $262656$. Hence by page 187 it can be made nonzero on every pair.]

For the other two position variables translate all four points of the first location horizontally and vertically. They give diagonal derivatives $4b,4a$ in the last two unweighted rows. They contribute zero in the nine rows just tested. The nine variables contribute zero in the last two unweighted rows. This proves the required invertibility by blocks.

#pagebreak()
#tag[189   /   RESTORING INTERPOLATION]
= Why the extra points give full rank
First keep the extra triple and larger points at zero. Treat all pairs together. In the correction targets use page 184 with the even parts of $m_2,m_4$ and the actual $m_5$. Adjust two common shifts on each axis to cancel the sums of first and third powers. The derivative has rows $(2,2),(6a,6b)$ for distinct squared radii $a,b$. Use the triple totals $G_(i j h)/r^3$ from page 187. These operations depend analytically on all the positions.

In the nine rows on each pair the target and triple contributions vanish identically. Thus the dependence of moments across pairs does not affect the block on page 188. In the other correction rows the remaining weight variables have the invertible matrices there. The implicit function theorem solves the simultaneous system.

== A second order interpolation test
On every pair now take the three extra points
$ epsilon (1,1), quad epsilon (2,1), quad epsilon (1,-3). $
Their sum of products is zero. Hence the five unweighted equations change by $O(epsilon^3)$. Changes in the active weights may be larger. The nine equations and the last two unweighted rows still force all active pair positions to change by only $O(epsilon^3)$. Indeed with positions fixed at the limit, sign-symmetric weight changes and changes with a single odd character give zero in all six correction rows with both exponents odd. Their first and second derivatives alone cannot force any position change.

#band[After stripping the column factors $X Y$, the pair block is invertible for sufficiently small $epsilon>0$.]

The twelve original points impose twelve independent conditions on quartics by splitting into sign characters. Their kernel consists of quadratics in $X^2,Y^2$ vanishing at the three squared locations. The value and both first derivatives at zero in these squared variables are independent on this kernel. A homogeneous binary quadratic vanishing on three distinct directions must be zero.

Keep the first extra evaluation and subtract it from each of the other two, dividing the differences by $epsilon^2$. On the kernel the three limiting tests are the stated value and derivatives up to an invertible matrix of determinant 24. For general quartics the subtracted rows can grow as $O(1/epsilon)$. Elimination against the twelve perturbed columns changes the kernel tests by only $O(epsilon^2)$, since their entries on the kernel are $O(epsilon^3)$. This proves invertibility.

#pagebreak()
#tag[190   /   CANCELLATIONS ON LARGE SUPPORTS]
= Restoring the remaining points
Fix the pair parameter sufficiently small and use a second small parameter $eta>0$. On six variables put one point with all entries $eta^4$. On five variables use $eta^3$ times
$ (5-(k-5)eta^5,1,1,1,1), quad bold(1)-2e_i quad (1<=i<=5). $
The sum of the fivefold products including larger supports is zero. At $eta=0$ the unscaled affine determinant is $-96$.

Write $C(p)$ for the three cyclic permutations of the first three entries of a tuple, in order beginning with $p$. On four variables use $eta^2$ times the following fifteen points, subject to small changes.
$ C(-1,1,2,-1), quad C(-2,1,-1,2), $
$ C(-1,1,1,-1), quad C(-1,2,2,1), $
$ (1,1,1,1), quad (1,1,1,-2), quad (-2,-2,-2,1). $
On each triple retain the eight original corners and use $eta$ times the twelve points
$ C(-1,1,2), quad C(-1,2,2), quad C(1,2,2), quad C(-2,1,-1), $
again subject to small changes.

#band[For the two lists respectively, direct summation gives
$ sum X Y Z W (1,X,Y,Z,W)=0, $
$ sum X Y Z (1,X,Y,Z,X^2,Y^2,Z^2)=0. $
The derivative determinants in the first five and first seven entries in row order are $144$ and $15168$.]

Enforce the four-variable conditions first, including all larger contributions. Divide the coordinates by $eta^2$ before computing the sums. The added terms are analytic and vanish at zero, so we can correct those five entries by the implicit function theorem. Now enforce the three-variable conditions in the same way after division by $eta$. The original corners contribute identically zero. This supplies the cancellations of page 184 on all these supports.

The four-variable quadratic evaluation determinant is $1920116016$ at the displayed list. Use increasing degree and lexicographic order of the nondecreasing index tuples. Invertibility persists. The cubic test on the triple requires one more argument.

#pagebreak()
#tag[191   /   THE CUBIC BLOCK AND COMPLETION]
= Separating twelve conditions near zero
The eight triple corners impose independent conditions on cubics by their sign characters. A basis of the kernel consists of
$ (X^2-r,Y^2-r,Z^2-r) times (1,X,Y,Z), $
where all twelve pairwise products are taken. Replace the first factor list by $X^2-r, X^2-Y^2,Y^2-Z^2$. On the extra points divide the last two factors by $eta^2$, the nonconstant linear factors by $eta$, and the first factor by $-r$. The limiting evaluation matrix on the twelve unscaled rows of page 190 has columns
$ (1,X^2-Y^2,Y^2-Z^2) times (1,X,Y,Z). $
Its determinant is $-2902376448$. Thus the cubic block too is invertible.

== Completing the moment equations
Only the permutations of $(2,2,1)$ in degree five and $(2,2,2)$ in degree six can require triple corrections. Use only the original eight corners. The constant sign character gives their required total $G_(i j h)/r^3$. For each fifth degree moment use the sign character of its odd coordinate. Its multiplier is nonzero since the coordinates have magnitude $sqrt(r)$. These four characters contribute zero on every other mixed triple row through degree six. The three new coefficients tend to zero with $eta$.

Use these analytic corrections in the pair equations and restore the axis and pair cancellations by page 189. The derivative remains invertible for the fixed small $epsilon$. Solve the six pure moments on each axis by the six nonzero distinct nodes there and use the origin for the total. At $epsilon=eta=0$ the corrections tend to the perturbed sign-symmetric solution of page 187. First choose $epsilon$, then choose $eta$ with $epsilon$ fixed. The resulting weights stay positive by continuity. Interpolation on the complete set follows by descending supports. Perturb to rational coordinates and solve the original equations on page 18 anew. Invertibility and positivity persist. This proves the sextic theorem. #h(1fr) □

== Exact checks
The program #raw("invariants/lab/sextic_design.py") checks the coefficient signs and all local tests. For the finite examples it replaces $(s,t)$ by $(s,1.02t)$, takes $epsilon=10^(-2)$, $eta=epsilon^2$ and solves for approximate locations. It rounds the entries to multiples of $10^(-70)$, computes $B$ without symmetry assumptions and checks every equation and weight over $QQ$. The table gives rounded minimum weights.
#table(columns: (1.6fr,1fr,1fr,1fr,1fr,1fr), inset: 4pt, stroke: none,
 fill: (x,y) => if calc.even(y) {rgb("#f1f5f6")},
 [$k$], [2], [3], [4], [5], [6],
 [Nodes], [28], [84], [210], [462], [924],
 [$10^6 min w$], [2715.46], [1006.33], [391.25], [109.99], [54.53])

#pagebreak()
#part[XV   /   Many inverses at one positive sample][192   /   EXACT HEIGHTS AT A FIXED CENTER]
= What the scalar tables can hide <dinverse>
Suppose the statistician knows the entire labelled list of critical values, every ordinary and Hessian-centered subset reading and the analogous separate subset readings for *every* stationary jet order. Page 102 varied the central points of a product. Here even the sample and the critical point at the central parameter are fixed. Only two local variables remain after elimination of scale.

#band[*Fixed sample theorem.* Fix $n>=6$ and a sign $sigma in {+1,-1}$. One rational linear diagonal model with $n$ entries admits one positive central sample with a critical point of type $D_n^sigma$. There are analytic sample paths out of this sample with the same observations above, all $n$ nearby critical points real and simple, and every index count
$ ("minima","saddles","maxima")=(floor(q/2), n-floor(q/2)-floor(p/2), floor(p/2)) $
for $p+q=n$, $p,q>=1$, $(-1)^q=sigma$. Here the three entries count indices zero, one and two in the full model.]

One explicit common list of heights, in the normalization of page 18 and with a common central value $C$, is
$ C+t^(2n-2) exp(2^((j-1)/n)), quad 1<=j<=n. $
Take $t>0$ small. The word “maxima” refers to maxima after removing the positive scale square.

For $n=6$, $sigma=-1$, there are *89* analytic right classes in this inverse problem, with *ten* different labelled index lists. They include zero, one and two minima. In the stated family, one additional kind of test on triples recovers the full class. The same tests on pairs cannot even count minima.

== The route from the foundation
The classical real inverse uses a Laurent polynomial with one simple pole. Pages 193–196 give the precise ordered version and equivalence conventions. Page 197 transfers it to statistics. The reciprocal directions of *Arithmetic tensor geometry on a line*, pages~386–396, give the scalar ambiguity and the binary test on pages 198–199. Pages 200–202 count the index lists and give certified roots.

#pagebreak()
#tag[193   /   THE LAURENT POLYNOMIAL]
= A cell for every position of the pole
Use $n>=5$ and fix $sigma$. Consider
$ F(X,Y)=X Y^2-2b Y+P(X), quad
 P(X)=frac(sigma X^(n-1),n-1)+sum_(j=0)^(n-2) a_j X^j. $
At zero parameters the central germ is $D_n^sigma$. The lower powers of $X$ and the $Y$ term give a basis of the critical algebra, including the constant. Thus every real analytic unfolding of this central germ can be written in this form up to state changes over its base, by page 21 with the constant included as a parameter.

Take $b>0$ by reflection in $Y$ when necessary, and put $beta=b^2$. Elimination gives
$ Y=b/X, quad f(X)=P(X)-beta/X, quad H(X)=X^2 f'(X)=X^2 P'(X)+beta. $
Suppose all $n$ roots $u_1<dots<u_n$ of $H$ are real and simple. There must be roots on both sides of the pole since $sum 1/u_i=0$. Write $p$ for the number on the left and $q=n-p$. The constant coefficient forces $sigma=(-1)^q$. Conversely any such roots with reciprocal sum zero determine $H,b$ and $P$ up to its constant.

#band[Write $h_i=f(u_i)$ in *position order*. For every $1<=i<n$,
$ "sign"(h_(i+1)-h_i)=cases(-1 & quad i=p, (-1)^abs (i-p) & quad i!=p.) $]

Away from the pole use the alternating signs of $H$, positive between the two nearest roots. Across the pole, $H$ takes its maximum $beta$ on that interval at zero. Indeed its derivative has one root there by interlacing and $H'(0)=0$. Thus $P'$ is nonpositive there. The jump in $-beta/X$ between the two endpoints is strictly negative, proving the rule.

The two Hessian signs are those of $2u_i$ and $f''(u_i)$ by the Schur complement. The two nearest points are saddles. Moving out from the pole they alternate with maxima on the left and with minima on the right. This gives precisely the counts on page 192.

#pagebreak()
#tag[194   /   THE ORDERED VALUE MAP]
= Every allowed height list occurs once
Fix $p,q$ as on page 193. The parameter set with this distribution of simple real roots and $b>0$ is connected. In reciprocal variables the ordering on each side is reversed. The resulting open convex region in the hyperplane of sum zero is nonempty, and the remaining parameter $P(0)$ is free.

#band[The map to $(h_1,...,h_n)$ is a real analytic diffeomorphism onto the open convex region of page 193. Nonconsecutive equalities are allowed.]

The derivative in $a_0,...,a_(n-2),beta$ is evaluation of $1,X,...,X^(n-2),-1/X$. Position derivatives disappear by stationarity. Multiply row $i$ by $u_i$ and move the last column to the front to obtain a Vandermonde matrix up to a sign. Thus the differential is invertible.

== Properness, including the complex assertion
The coefficient map $L$ to the monic polynomial of critical values with multiplicities is polynomial in $a,b$. The gradient quotient is free with basis $1,X,...,X^(n-2),Y$. The equations reduce mixed powers using $X Y=b$ and $Y^2=-P'$, with $X P'=-b Y$ for the top power. Independence follows on simple fibers and then as a polynomial module. Take the characteristic polynomial of multiplication by $F$.

If all values are zero and $b!=0$, every root of $H$ of multiplicity $l$ is a zero of $X P-beta$ of multiplicity at least $l+1$. This exceeds its degree in total. For $b=0$ all roots of $P'$ have value zero, and $P(0)=0$ by the points over zero. The same multiplicity count makes $P$ a pure power at zero. Thus the zero fiber consists of the origin.

Give $X,Y$ weights $2,n-2$ and choose positive parameter weights making $F$ homogeneous of weight $2n-2$. If parameters escaped with bounded heights, rescaling to unit weighted norm and taking a limit would give a nonzero point of the zero fiber. Thus $L$ is proper and has finite fibers, since compact affine algebraic sets are finite.

On a bounded sequence approaching the boundary of the chosen real cell, a collision away from zero gives equal consecutive heights. If $b$ tends to zero, at least two roots tend to zero, with roots approaching on both sides by the reciprocal sum. Their heights tend to $P(0)$ since $beta/u_i=-u_i P'(u_i)$. This proves properness inside the target, hence the claim by covering theory.

#pagebreak()
#tag[195   /   RIGHT EQUIVALENCE ON AN ARC]
= Why different orders give different germs
Fix the parameter, the actual values and the nonsingular quadratic data. Right equivalence acts by analytic changes of state over the parameter. A normal form arc means analytic coefficients $a,b$ on a disk, all zero at its center.

#band[For $n>=5$ two normal form arcs are real right equivalent exactly when their $P$ agree and their $b$ agree up to a common sign. This also holds after any common ramification.]

It suffices to work in the two residual variables. Cancellation of a common nondegenerate square follows by the parameter splitting lemma, or by Theorem L on page~282 of the foundation paper for generically simple arcs. We give the proof for the residual arcs.

== Extending a given equivalence
Let $U(x,c)$ be the displayed family on page 193, with the state pair denoted by $x$ and the parameters by $c$. Suppose
$ U(phi_t (x),c(t))=U(x,d(t)). $
Introduce independent small $z$ in $c(t)+z$. By the transverse construction on page~285 of the foundation paper the left side with this change is right equivalent to $U(x,G(t,z))$ with $G(t,0)=d(t)$. The new state change is the identity at $z=0$. Indeed one starts at $U(x,d(t))$, uses the full basis including the constant, and flows away the terms divisible by $z$.

Consequently $L(G(t,c-c(t)))=L(c)$ for independent $c,t$. Finiteness on page 194 forces $G(t,c-c(t))=g(c)$ independent of $t$. The derivative of $g$ is the action of $phi_0$ on the central algebra in the chosen basis, by differentiation modulo the state gradient. It is invertible, and the germ $g$ has finite order by permutation of the finite fibers of $L$. More explicitly the generic fiber cardinality is bounded, so its factorial iterate is the identity on a dense open set as germs.

== The real central symmetry
The central cubic forces leading terms $X mapsto a X$, $Y mapsto d Y$ in ordinary degree one. A pure lower weight term in the second coordinate would give an uncanceled term below weight $2n-2$ in $X Y^2$. At weight $n-2$ a possible extra pure power of $X$ in that coordinate is excluded by the mixed term linear in $Y$. Hence $a d^2=a^(n-1)=1$, so $a=1$ and $d=plus.minus 1$. Compose with the corresponding reflection to make the action unipotent on the filtered algebra. A finite order germ with unipotent derivative in characteristic zero is the identity, by looking at its first nonidentity homogeneous term. This proves the claim.

#pagebreak()
#tag[196   /   THE NUMBER OF INVERSES]
= Counting the admissible orders
Fix distinct real $h_1<dots<h_n$ now in *height order*. Consider the height germs $t^(2n-2)h_j$. For every permutation passing the adjacent tests on page 193, solve the constant problem on page 194 and take
$ t^(2n-2) F(x/t^2,y/t^(n-2)). $
This is polynomial in $t$. Every real inverse with these simple real sheets arises this way up to right equivalence. Indeed the order on the real side is fixed for small $t>0$. The normal form must have $b!=0$ there since otherwise the two points over zero have equal value or are multiple. Reflect to make $b>0$. Scaling back and applying uniqueness on page 194 gives exactly the chosen coefficients. Page 195 separates the resulting classes even after ramification. Page 203 allows unequal rates and repeated heights.

#band[To count the classes for fixed $p$, start with the one-entry vector $(1)$. At each edge append the next height to the partial word. Count by its rank in that word. For an ascent use the sums of the old entries strictly before the new rank. For a descent use the sums at or after the new rank. Sum the final vector.]

Indeed deleting the last entry and renumbering its predecessors gives the reverse operation. For $n=6$, the counts for $p=1,2,3,4,5$ are $35,14,19,14,35$. The three odd choices of $p$ give $89$ classes for $D_6^-$. Both sign conventions refer to the coefficient of $X^(n-1)$, as on page 63. The symmetry group at $n=4$ is larger. The corresponding inverse statement there is on page 50.

== Relation to earlier results
Goryunov studied Laurent polynomials and $D_mu$ morsifications in #link("https://pcwww.liv.ac.uk/~goryunov/")[*Subprincipal Springer cones and morsifications of Laurent polynomials and* $D_mu$ *singularities*], Advances in Soviet Mathematics 21 (1994), 163–188, item 40. See also #link("https://doi.org/10.1007/BF01405164")[Looijenga] on the simple singularity covering, and #link("https://journalofsing.org/volume27/vassiliev.pdf#page=5")[Vassiliev, §§2.2–2.3] on the real counts. The Laurent reduction and real morsification counts have classical origins. We give the inverse argument to track the actual labels, fixed base, coefficient normalization and observations used below.

#pagebreak()
#tag[197   /   ONE CENTRAL SAMPLE]
= Matching absolute values in a minimal model
Choose the rational model of page 74 for the given $n>=6$ and choose one of its two centers according to $sigma$. Fix the corresponding positive central sample once. Its profiled objective is equivalent at that point to the normal form on page 193 with zero parameters, up to a constant. Any fixed positive scaling factor can be absorbed by weighted state dilation. The removed variable gives a positive square.

The sample directions span the central algebra modulo constants by the unfolding proof on pages 67 and 74–79. Apply page 21 once to the entire normal form with independent small coefficients. This gives an analytic map from those coefficients to the sample, taking the origin to the chosen central sample, with a parameter-dependent additive term. Multiplication of all diagonal data by one positive scalar adds its logarithm to the profiled objective on page 18. Thus one analytic rescaling, equal to one at the center, replaces that additive term by its central value $C$.

#band[All paths on page 196 now run through the *same* sample in the *same* model, with the same critical point at zero. Every nearby simple sheet is feasible and the numerical heights agree exactly after adding $C$.]

The result concerns the entire local fiber. Other global critical points are outside this count. We allow the sample sum to vary for the absolute values. If the sum is normalized, the same argument preserves all gaps.

== A lower bound using only the observed heights
Even the weaker task of realizing an open set of these $n$ labelled height lists modulo a common shift needs $n$ diagonal entries, when the scale of the objective is fixed. With $N$ entries normalize the sample sum, leaving $N-1$ parameters. Near a sample with simple points the critical values are analytic functions of the sample, for each local labelling. A countable atlas on the incidence of ordered simple points suffices. If $N<n$, the image in the $n-1$ differences has measure zero by the local Lipschitz bound on compact subcharts.

For sample *paths* take a countable sequence of positive $t$ tending to zero. Divide the realized gaps by $t^(2n-2)$ at each such $t$. The countable union still has measure zero, and any claimed germ of paths works for at least one such $t$. Thus the same lower bound holds without requiring uniform radii or analytic dependence on the requested list.

#pagebreak()
#tag[198   /   SAME HEIGHTS AND ALL SEPARATE TABLES]
= An explicit choice of heights
Take $alpha=2^(1/n)$ and $h_j=exp(alpha^(j-1))$. The $n$ exponents are linearly independent over $QQ$ by Eisenstein's criterion. Hence the heights are algebraically independent over $QQ$ by the #link("https://encyclopediaofmath.org/wiki/Lindemann_theorem")[Lindemann–Weierstrass theorem]. Equivalently, a polynomial relation would be a linear relation among exponentials of distinct algebraic numbers.

On each cell of page 193 all the $h_j$ are rational functions over $QQ$ of $u_1,...,u_n$ and $P(0)$. Indeed the roots give $H$ with leading coefficient $sigma$, then $beta$ and $P'$ by coefficient comparison. Since $sum_i 1/u_i=0$, the first $n-1$ reciprocal coordinates must be algebraically independent. Otherwise the transcendence degree of the heights would be less than $n$. This holds for *each* possible assignment of the heights.

#band[Every cell therefore has the generic projected Smith lists of the foundation paper, page~396, for the critical order and for all its stationary orders $P_s$ at once.]

Normalize $H$ by $beta$ and rescale $Y$ by $b$ to apply that statement. The actual sheets of the scaled family are $(t^2 u_i,t^(n-2) b/u_i)$. The constant $b$ is nonzero, so this rescaling preserves the conditions on jets. Analytic changes of state preserve vanishing through each jet order by substitution. Removing a nondegenerate square preserves the value spaces as well, by restriction to its zero coordinate and extension by independence of that coordinate.

All Hessian determinants have order $2(n-2)$, by the weights or by $2u_i f''(u_i)$ before scaling. Thus centering just subtracts $n-2$ from the ordinary exponents. Theorem B of the foundation paper gives agreement of all stated readings. This proves the fixed sample theorem. #h(1fr) □

Only individual scalar tables have been kept. The integral actions in the common labelling are pairwise different by page 195 and Theorem L. A joint measurement as in Theorem M can distinguish them. The next page uses one additional real feasibility test on triples. Page 211 treats unequal rates.

#pagebreak()
#tag[199   /   THE MISSING REAL TEST]
= Three labels recover the full inverse
Assume the scaled family of page 196, with $n>=5$ and distinct given heights. On a triple $i,j,k$ ask whether the ordinary reading at one fixed scale and interior placement stays unchanged on adjoining
$ t^2 (e_i+z e_j) quad "for some real" z>0. $
This is the same open cone test as on page~123 of the foundation paper, now at the first nonconstant layer.

#band[The answer is yes if and only if $k$ does *not* lie between $i$ and $j$ in position order. These binary answers and the heights recover the sign, every labelled index, and the real right class. Three labels are necessary for these extra tests, even given the entire separate scalar data of page 192.]

The equivalence follows on page~395 of the foundation paper. The first two labels set an arbitrary orientation. For each new label test if it precedes the current first label using that label and the second. Otherwise binary search using the first label as an endpoint. This determines the order up to reversal.

== Finding the pole from the heights
In the correct orientation there are consecutive descents and no consecutive ascents. Reversal interchanges these properties. The unique longer descending run consists of the pole edge and its immediate neighbors where present. For three descending edges take the middle one. For two take the edge at the end of the whole list. Page 193 then gives the indices and page 194 gives the coefficients. On a pair the projected order always consists of the two entries congruent modulo $t^2$, so even arbitrary extra membership tests confined to ordinary pairs cannot separate the examples on page 198.

== Cost for full reconstruction
The procedure uses at most $n log_2 n+O(n)$ binary tests. The leading constant is sharp. For a fixed allowed $p$ the comparisons on page 193 give a partial order of height at most four, since the longest monotone run has at most three edges. Group positions by longest increasing chain ending there. Assign successive height ranges to these groups, permuting inside each one. This gives at least $n! slash 4^n$ assignments by the multinomial theorem. On page 198 all other supplied observations agree. Distinguishing their classes costs at least $log_2 (n!)-2n$ binary answers.

#pagebreak()
#tag[200   /   COUNTING LABELLED INDEX LISTS]
= Which extrema can carry which labels?
Now keep only the index list in increasing height order. Several position orders can give it. Write
$ a=floor(q/2), quad b=floor(p/2), quad
 l=ceil(p/2), quad r=ceil(q/2), quad z=l+r. $
Use $M_1<dots<M_a$ for the proposed heights of minima, $X_1<dots<X_b$ for maxima and $S_1<dots<S_z$ for saddles. Let $delta=p mod 2$. Partition the saddles into two increasing lists
$ L=(S_1,...,S_(l-1),S_(l+1)), quad
 R=(S_l,S_(l+2),...,S_z). $

#band[*Exact test.* The assignment occurs if and only if
$ X_i>L_(i+delta) quad (1<=i<=b), quad M_j<R_j quad (1<=j<=a). $]

In any valid position order, the $i$ smallest maxima have at least $i+delta$ neighboring saddles on the left side of the pole, all below $X_i$. Indeed the left alternating list ends at a saddle and starts with one when $delta=1$. On the right the last $a-j+1$ minima need at least $r-j+1$ saddles above $M_j$. These give the two inequalities for the actual sorted lists of saddles on their respective sides.

The left saddle at the pole is higher than the right one. Hence the largest left saddle is at least $S_(l+1)$, and the smallest right one at most $S_l$. Thus the displayed partition is coordinatewise smallest on the left and largest on the right among possible choices. Conversely, interleave $L$ and the increasing maxima, ending in a saddle. Interleave $R$ and the increasing minima, starting in a saddle. The two inequalities ensure every adjacent test, including the crossing at the pole.

== A recursion without permutations
Read the labels from low to high. After $i$ minima, $j$ maxima and $k$ saddles, one may append a further maximum when $k>=j+1+delta+bold(1)_(j+1=b)$ and a further minimum when $k<l+i+1-bold(1)_(i=0)$. A saddle is always allowed within the totals. Sum over these transitions up to $(a,b,z)$. For fixed $n,sigma$ different $p$ have different counts of minima, so their answers add without duplication.

#pagebreak()
#tag[201   /   ASYMPTOTIC AMBIGUITY]
= How many lists remain possible?
Fix the parity of $n$ and the sign. Then $delta=p mod 2$ and $epsilon=q mod 2$ are fixed, as is $z=(n+delta+epsilon)/2$. Let $I$ count the distinct labelled index lists of page 200 over the given heights, with the fixed center on page 192.

#band[As $n$ tends to infinity,
$ I tilde.op c_delta c_epsilon binom(n,z) 2^(n-z), quad c_0=1/2, quad c_1=1/3. $
In particular the number is of order $(2 sqrt(2))^n slash sqrt(n)$.]

Choose a uniform word with $z$ saddles and assign each other position independently to a maximum or minimum with equal probability. The two counts of extrema divided by $n$ converge in probability to $1/4$. With probability tending to one both are positive and they determine $p,q$.

Apart from the extra condition at the last maximum, the first inequality on page 200 requires the excess of saddles over maxima after each maximum to be at least $delta$. Read from the other end for the analogous minimum test with $epsilon$. At the last tested extremum on each side one needs one more unit of excess.

== Why the two ends become independent
Condition on counts close to their limiting proportions. For a prefix of length $j$ let $B_j$ be its excess of saddles over maxima. The expectation of $(sqrt(2))^(-B_j)$ is at most
$ (frac(z/sqrt(2)+b sqrt(2)+a,n))^j <= rho^j $
for some $rho<1$, since the base tends to $1/sqrt(2)+1/4$. The first bound averages products sampled without replacement. Replacing two nonnegative entries by their mean increases the elementary symmetric sum weakly, giving the bound by equalization. Thus the probability of any $B_j<=1$ after a long fixed prefix is bounded by a geometric tail, uniformly. The analogous suffix estimate holds too. This also disposes of the two last-extremum conditions.

Fixed prefixes and suffixes converge jointly to independent words with probabilities $1/2,1/4,1/4$. Ignoring the unused kind of extremum gives a walk with up probability $2/3$. Its probability to stay nonnegative forever is $1/2$. Indeed $2^(-B_j)$ for the walk is a martingale. Stop at $-1$ or $K$ and let $K$ grow. Strict positivity requires an initial up step and survival above zero, giving $1/3$. The tail bounds allow both fixed lengths to tend to infinity, proving the formula.

#pagebreak()
#tag[202   /   CERTIFIED DIRECTIONS]
= Six critical points at the same heights
Use $D_6^-$ and the six constants on page 198. Write each row in order of *position*, labelling heights from 1 to 6 in increasing order. The right column lists indices in order of *height*.
#table(columns: (10%,45%,45%), inset: 5pt, stroke:none,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [$p$], [Order of height labels], [Indices at labels 1 through 6],
 [1], [6, 5, 1, 4, 2, 3], [0, 0, 1, 1, 1, 1],
 [3], [1, 6, 5, 4, 2, 3], [1, 0, 1, 1, 1, 2],
 [5], [1, 5, 2, 6, 4, 3], [1, 1, 1, 1, 2, 2])

Here are the six $u_i$ on each row, rounded to five decimal places.
#table(columns: 6, inset: 4pt, stroke:none,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [−0.02167],[0.02314],[0.56750],[1.73249],[3.06835],[3.87939],
 [−2.19138],[−0.82240],[−0.07516],[0.07561],[0.88563],[1.61092],
 [−4.43620],[−3.20145],[−1.79060],[−0.44155],[−0.01338],[0.01280])

== The certificate
The script #raw("invariants/lab/d_inverse.py") solves for the lower coefficients of $P$, $beta$ and the $u_i$. For the height $v_i$ assigned at position $i$ use both equations
$ u_i (P(u_i)-v_i)-beta=0, quad u_i^2 P'(u_i)+beta=0. $
Numerical continuation proposes the centers. The script then uses rational boxes of radius $10^(-40)$ and encloses the exponential constants by a Taylor sum through degree 140 with a geometric tail. For a rational approximate inverse of the derivative, the residual after multiplication is below $10^(-63)$ in maximum norm. The corresponding fixed point map has derivative norm below $10^(-35)$ throughout each box. This certifies existence, the root ordering, the sign of $beta$ and both Hessian signs.

== Independent counting checks
Through $n=9$ the program enumerates 25,826 admissible orders for the two signs starting at $n=5$, recovering each by the binary tests. It compares the distinct lists with the recursion on page 200.
#table(columns: (1fr,1fr,1fr,1fr,1fr,1fr,1fr), stroke:none, inset:3pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [$n$],[5],[6],[7],[8],[9],[10],
 [$D_n^-$],[5],[10],[35],[64],[277],[466],
 [$D_n^+$],[5],[14],[35],[144],[277],[1306])

#pagebreak()
#part[XVI   /   The full real inverse along a disk][203   /   ARBITRARY HEIGHT GERMS]
= The inverse with unequal rates <darcs>
Keep $n>=5$, the sign convention on page 193 and a family with all $n$ critical points simple and real for small positive parameter. Prescribe their real analytic height germs with common central value, subtracted for convenience. The germs may agree permanently. Choose the heights in a proposed position order, together with $p$ and $q=n-p$ as before.

#band[*Arc inverse.* The adjacent comparisons on page 193 are necessary and sufficient after finite ramification, with one permitted change. The two heights at positions $p,p+1$ may agree identically. In this case set $b=0$. Equalities between nonconsecutive heights are unrestricted.

Each resulting word of height germs with its cut $p$ gives one real right class after common ramification. Identical copies of a height are interchangeable. Pages 204–210 determine the minimal covers, the other real side and every projected Smith list of the ordinary order.]

Indeed with $b!=0$ the ordered inverse applies for each small positive parameter. The complex map on page 194 is finite. Its pullback over the given analytic arc gives convergent Puiseux series by curve parametrization, as do the roots of the gradient equations. Over the positive side the real solutions in the given cell are unique, so a single choice of series works there. The zero fiber calculation ensures convergence to the specified central parameters. Page 195 proves uniqueness up to the stated symmetry.

== When the two points over zero are vertical
For $b=0$ we have $n-2$ simple nonzero roots of $P'$ on the horizontal axis and
$ (0,plus.minus sqrt(-P'(0))), quad P'(0)<0. $
The two are saddles with equal height. For the remaining positions count $p-1$ negatives and $q-1$ positives. Mark zero between them. The map from $P$ to its values on the roots and at zero has invertible evaluation derivative. The ordered roots and $P(0)$ give connected parameters. A merger of adjacent positions, possibly including the mark, forces equal values, so properness follows as on page 194. The same covering argument gives the unique inverse, now for the strict comparisons after collapsing the repeated middle entry. There is no other tie permitted between consecutive positions, by strict monotonicity between simple critical points of $P$ and on the intervals abutting the regular mark.

#pagebreak()
#tag[204   /   THE POLE AND THE INTERVALS]
= From position gaps to height gaps
First assume $b!=0$. Work in the original valuation units $nu(t)=1$. Write $c_i=nu(u_(i+1)-u_i)$, $g_i=nu(h_(i+1)-h_i)$. For any gap $i$ and point $j$ put
$ D_(i j)=min_(min(i,j)<=a<=max(i,j-1)) c_a, quad
 m_i=min_(min(i,p)<=a<=max(i,p)) c_a. $
Thus $D_(i j)$ is the order of the distance to a point in the middle third of gap $i$, and $m_i$ will be its order relative to zero.

#band[*Contact formula with a pole.*
$ g_i=c_i+sum_(j=1)^n D_(i j)-2m_i. $]

Write $w_j=nu(u_j)$. Since $sum 1/u_j=0$, the two nearest magnitudes $-u_p$ and $u_(p+1)$ differ by at most a factor $n$. Thus $w_p=w_(p+1)=c_p$. For a point further out take the minimum of $c_p$ and the orders of the intervening gaps. This gives every $w_j$ and the interpretation of $m_i$, using sums of positive real distances.

== Away from the pole
Integrate $abs(H(X))/X^2$ over a gap on one side. Its middle third gives the asserted order by direct comparison to the product of distances. For an upper bound on the whole gap, if the endpoint magnitudes have the same order then the denominator stays comparable throughout. Each numerator distance is bounded by a constant times its middle-third value.

Otherwise the inner endpoint is smaller in magnitude by a positive order. Both distances to the nearest pair then have order $m_i$ in the middle third. On the entire interval,
$ abs((X-u_p)(X-u_(p+1)))/X^2 <= C_n, $
since both nearest magnitudes are bounded by $n abs(X)$. This proves the required bound also in this case. In a narrow cluster containing only one of the nearest points its distance can have higher order than $m_i$. One must subtract $2m_i$, keeping the two actual numerator distances in the sum.

#pagebreak()
#tag[205   /   RECOVERING THE CONTACT TREE]
= The gap across zero
Write $d=u_(p+1)-u_p$. Across the pole we have
$ h_p-h_(p+1)=P(u_p)-P(u_(p+1))+beta(1/u_(p+1)-1/u_p). $
The first term is nonnegative by page 193. The last is comparable to $beta/d$. On the interval the coefficients of
$ H(d Z)/beta=product_j (1-d Z/u_j) $
are bounded since $d/abs(u_j)<=n+1$. The constant term is one and the linear coefficient zero, so $abs(P'(X))<=C_n beta/d^2$ there. This proves comparability of the whole gap to $beta/d$. Its order is $sum_j w_j-c_p$ as required.

== Inverting the equation
Start with all positions at contact depth zero. In a cluster of $k$ consecutive positions the rates on its remaining edges are measured relative to the previous split. Let $G$ be the least remaining height order there.

#band[Increase the contact depth by
$ frac(G,k+1-2 bold(1)_( "both pole neighbors in the cluster")). $
Cut at precisely the edges realizing $G$. Subtract $G$ from all other height orders in this cluster and recurse on the children.]

In fact raising all contacts by $a$ adds $(k+1)a$ to the local area formula, with subtraction $2a$ exactly while the two neighbors remain together. At the first cut the edges with least contact get exactly this contribution. An edge with higher contact gets strictly more, since its own term increases and each further subtraction is accompanied by the two neighbor terms. Contributions from outside each child are now fixed and disappear after subtraction. This proves the recursion including the split that separates the two neighbors.

== Vertical case
Collapse the two equal entries at the pole into the marked position zero, with its one height. Compute on this shorter list using $g_i=c_i+sum_(j " unmarked") D_(i j)$, by ordinary polynomial integration. In the recursion replace the denominator by one plus the number of unmarked positions in the cluster. Compute the orders of the nonzero coordinates by taking minimum contacts along the path to the mark.

#pagebreak()
#tag[206   /   A DETERMINANT FOR THE LIFT]
= The derivative of the gap map
Let $d_i=u_(i+1)-u_i$, $G_i=abs(h_(i+1)-h_i)$ and $V$ be the absolute Vandermonde product on the positions. First consider the open cell $b!=0$. The position gaps determine a unique translation putting the pole at zero by the strict increase used on page~395 of the foundation paper. The additive constant of $P$ has no effect.

#band[The absolute determinant of the gap map is
$ abs(det frac(partial G,partial d))=
 frac(V^2,(n-2)! beta^2 sum_j u_j^(-2)). $]

The map from ordered roots to all lower coefficients of $H$ has absolute Jacobian $V$ by the elementary symmetric functions. One can also see this by evaluating the variations at the roots. Input translation and gaps have unit Jacobian. Differentiating the linear coefficient in the translation direction gives $-H''(0)=beta sum_j u_j^(-2)$ on the zero level. Taking this constraint out leaves the division by that factor. Passing to the nonconstant lower coefficients of $P$ and to $beta$ further divides by $(n-2)!$. Restore the free constant. The evaluation determinant on page 194 is $V/beta$. Taking successive differences removes the constant with factor one.

== Matching the valuation
Put $lambda_(i j)=nu(u_i-u_j)$ for distinct positions. Then
$ sum_i D_(i j)=sum_(i!=j) lambda_(i j), quad
 sum_i m_i=sum_j w_j-c_p. $
Indeed on either side of a given point, assign each gap to its farther endpoint. For the pole count the middle gap just once. Thus the order of the displayed determinant is exactly $sum_i (g_i-c_i)$.

In the vertical case let $V_0$ include the marked zero and $V_1$ omit it. The corresponding absolute determinant is $V_0 V_1 slash (n-2)!$. The roots of $P'$ supply $V_1$ while evaluation includes the marked value. The position gaps give the nonzero roots with unit Jacobian. The order is again $sum_i (g_i-c_i)$ by summing only the unmarked distance terms. This identity will rule out any further denominator in the lift.

#pagebreak()
#tag[207   /   LEAST RAMIFICATION FOR THE SHEETS]
= Why the gap orders suffice
Let $L_x$ be the least common multiple of the denominators of the contacts $c_i$ from page 205, and put $t=s^(L_x)$. Write the position gaps as
$ d_i=s^(L_x c_i) a_i. $
Their Puiseux solutions on page 203 give finite positive leading coefficients for the $a_i$. We prove that the $a_i$ are analytic in $s$.

== Translation at the pole
In the vertical case the zero mark fixes translation. Otherwise set $u_p=-theta d_p$, $0<theta<1$. The equation $sum_j d_p/u_j=0$ extends analytically in $s,theta,a$ near the limiting solution. Each denominator factors by the known minimum power times a unit with fixed sign. The limiting $theta$ is interior by comparability of the two nearest distances. The derivative in $theta$ is $sum_j (d_p/u_j)^2$, positive also at the limit. Hence $theta$ is analytic.

Now divide each signed height gap by $s^(L_x g_i)$, keeping its prescribed sign. These expressions are meromorphic with only possible poles along $s=0$, since the equations on page 193 use $beta$ and the positions. The orders on pages 204–205 hold for every fixed positive $a$ in a neighborhood. All negative Laurent coefficients therefore vanish identically. By page 206 the scaled gap map has nonsingular derivative in $a$ at the limit, because the powers cancel exactly in the determinant. Analytic inversion proves the claim. Recover $P(0)$ from any one height.

#band[Put $eta=1/2 sum_j w_j$, summing over the nonzero positions. The least cover for all labelled sheets is
$ L'=op("lcm")(L_x,"den"(eta)). $]

Indeed $eta$ is the order of $b$ on the open cell and of $sqrt(-P'(0))$ on the vertical one. Extract the square root of the positive unit. The coordinates in $Y$ are now analytic too, as the points tend to zero. Conversely every position gap and this square root must be analytic for all the sheets to be analytic. In the open case $b=X Y$ on every sheet. Thus both denominators are necessary.

#pagebreak()
#tag[208   /   LEAST RAMIFICATION FOR THE POTENTIAL]
= Descent can save a factor of two
Work with $s=t^(1/L')$ and label positions on the positive side. In the vertical case use the shorter list with one marked zero. The following test uses the full height germs only through equalities among them.

#band[The least potential cover is $L'$ unless $L'$ is even and all three conditions hold. In that event it is $L'/2$.
+ On the open cell $L' eta$ is even and the number of negatives stays $p$ under $s mapsto -s$. Test each position by multiplying its sign by $(-1)^(L' w_i)$. In the vertical case require the zero mark to stay in the same slot.
+ Sort after the substitution. For each pair reverse its order precisely when $L' lambda_(i j)$ is odd. In the vertical case include contacts with the mark.
+ The sorted word of height germs agrees entry by entry with the original word.]

To justify the two possibilities, suppose a cover $t=v^L$ already gives analytic potential coefficients. This test applies to any analytic representative by page 195. Rotation about zero through $L$ turns in the original parameter permutes the real positions. Each position difference must still have real leading coefficient, so $2L c_i$ is integral for every $i$. On the open cell $L eta$ is integral by analyticity of $b$, and on the vertical cell $2L eta$ is integral by $-P'(0)$. Hence $L'$ divides $2L$. Analytic descent of coefficients is a divisibility condition on their Puiseux denominators, and all divide $L'$.

For the half cover, $s mapsto -s$ must give the same parameters. This implies the stated tests since the heights are analytic in $t$. Conversely the sorted lists give identical $P,beta$ by the ordered inverse, including the version with a regular mark. On the open cell the parity test keeps the positive square root on the same branch. All potential coefficients are therefore even. In the vertical case the two sheets over zero are exchanged if $L' eta$ is odd.

In particular distinct height germs preclude a saving. Any nontrivial permutation would identify two heights, and fixing all labels would contradict minimality of $L'$.

#pagebreak()
#tag[209   /   THE OPPOSITE SIDE AND ALL SUBSETS]
= Two more outputs of the recursion
On the negative side of the least potential cover the real points are precisely the fixed labels of the permutation on page 208 if descent occurred. Indeed replace $s$ by a positive imaginary number. Conjugation then acts by that permutation. Without descent the permutation is the identity. For the fixed positions multiply the signs of coordinates and differences by $(-1)^(L w_i)$ and $(-1)^(L lambda_(i j))$ respectively, where $L$ is the potential cover. The exponents here are integral. Treat a real vertical pair separately as two saddles.

For any other real point count negative signs among $2u_i$ and $sigma(-1)^j$, where $j$ counts real positions to its right, omitting the vertical pair. The second sign is that of $H'(u_i)$ or, in the vertical case, $P''(u_i)$. Nonreal conjugate pairs in the derivative product contribute positive factors.

== The scalar observations
For a subset $S$ of labels set $V(S)=sum_(i<j in S) lambda_(i j)$ and $W(S)=sum_(i in S) w_i$ on nonzero positions. Use valuation in original units.

#band[On the open cell
$ delta(S)=V(S)+min(0,eta-W(S)). $
On the vertical cell let $T$ be the nonvertical labels of $S$. For zero, one and two vertical labels respectively, the answers are
$ V(T), quad V(T)+min(W(T),eta), quad V(T)+W(T)+eta. $]

Use the evaluation basis $1,X,...,X^(n-2),Y$. Ordinary powers give a Vandermonde minor, and including $Y=b/X$ replaces its order by $V(S)+eta-W(S)$. Other choices cannot lower either order, by alternating polynomial division after clearing the denominators. For the whole set the reciprocal row is compulsory and gives the smaller order. With one vertical label use the ordinary Vandermonde including zero or expand in $Y$ on that label. With two, subtract the columns first.

On the open cell the Hessian orders are $sum_(j!=i) lambda_(i j)-w_i$. On the vertical cell for axis points sum only over other axis points and add $w_i$. Both vertical orders are $2eta$. Thus ordinary and centered restrictions follow by minors and page 2.

#pagebreak()
#tag[210   /   A DESCENT EXAMPLE]
= Same orders, different covers
Take $n=6,p=1,sigma=-1$. In position order take the height germs
$ t^5 (4,3,1,2,2-t^2,2). $
Alternatively change just the last entry inside the parentheses to $2+t^2$. Both words satisfy page 193. The adjacent gap orders in each case are $5,5,5,7,7$.

#band[The position gaps have orders $1,1,1,3/2,3/2$. All six positions have order one and $eta=3$. Both sheet covers are two. Only the first potential descends to the original parameter.]

Indeed the first split subtracts five from the height orders and adds one to all position contacts. The last three form an ordinary cluster, giving another $2/4$ on its two edges. On the double cover the sign change reverses just this triple. Interchanging the fourth and sixth heights preserves the first word. It changes the second.

The two ordinary tables agree, as do the Hessian orders. Yet on the other side of the first potential four points are real, with indices $1,1,2,1$ in surviving label order. The other two are conjugate. On the other side of the second potential's minimal cover all six points are real, with indices $1,1,0,1,0,1$. The latter comparison is on its own cover, where the original parameter stays positive.

== Exact checks
#raw("invariants/lab/d_contacts.py") accepts the gap orders in position order, the cut $p$ and optional equality labels for the heights. Use #raw("None") for a vertical tie across the cut. The returned data give both minimal covers, the opposite-side permutation and indices, the Hessian orders and every projected colength.

The independent script #raw("check_d_contacts.py") checks the inverse and gap determinant valuation for 28,296 patterns, including the vertical case. It also constructs five arcs over rational function fields. It obtains the gaps from actual critical heights, the Hessian orders by differentiation and all projected colengths by elimination over the valued field. One of the vertical examples has an analytic potential and needs a double cover for just the two points over zero.

#pagebreak()
#tag[211   /   THE SHARP NUMBER OF LABELS]
= A real inverse by signed tropicalization <fourtest>
Give the labelled heights but hide the positions, the cut and all normal form coefficients in the real inverse of page 203. Work on a common splitting disk, without permuting the height labels. Use the signed valuation sets of the ordinary critical order on small subsets, in the sense of *Arithmetic tensor geometry on a line*, page~238.

#band[*Recovery theorem for $n>=5$.* Signed valuations on at most four labels and the heights determine the labelled indices and the real right class. The two vertical labels can be interchanged. Given the central sign $sigma$, three labels suffice for even $n$. For odd $n$ at most *one further binary answer* on four labels is needed after the triple observations. Both cutoffs are sharp.]

In fact the rank information used by the algorithm comes from the ordinary scalar table on pairs and triples. For two edges $i k,j k$ sharing $k$, test
$ delta({i,j,k})>delta({i,k})+delta({j,k}). $
By page~244 of the foundation paper this detects proportionality of their leading differences. Each edge has a nonzero leading difference vector in the plane. Orient it temporarily from $k$ to the other endpoint. When proportional we can tell by one positive test whether these two vectors point the same way.

== The binary query
On a set $S$ write $d_i=delta(S)-delta(S without {i})$. Order is now measured in integer units on the splitting disk with parameter $s$. Ask if for some real $z>0$
$ s^(d_i-1)e_i+z s^(d_j-1)e_j $
belongs to the projected ordinary order. This is an equality test at one fixed positive scale by Theorem C. On a triple with proportional leading differences a positive answer means the same direction. The fourth-label query on page 214 uses this same rule. Its exponents require the ordinary colength of the indicated four-set, obtainable from the scalar table or from the contact formulas for either candidate.

The leading vectors can be studied in the normal form because state changes act on them by the same invertible derivative at the center. Elimination of the positive square gives the same order.

#pagebreak()
#tag[212   /   FINDING THE FIRST DIRECTION]
= At most three exceptional edges
Let $B$ collect the endpoints of the edges whose first-coordinate difference does *not* strictly dominate the second-coordinate difference in the normal form. Domination means strictly smaller order. We show how to find $B$ without the coordinates.

First take $b!=0$. By $Y=b/X$ the difference of the two $Y$ coordinates has order
$ lambda_(i j)+eta-w_i-w_j. $
Thus an edge is exceptional precisely when $w_i+w_j>=eta$. The two largest $w$ are equal, at the two nearest points to zero, by page 204. Order the depths temporarily as
$ D,D,C,w'_4,...,w'_n $
with $C>=w'_4>=...>0$. Then $eta=D+T$ with $2T=C+sum_(j>=4) w'_j$. Since $n>=5$ we have $w'_4<T$.

#band[If $D<T$ there are no exceptional edges. If $D>=T>C$ there is just the edge at the pole. If $C>=T$ there are all three edges of a consecutive triple containing the pole pair.]

In the last case each of the three positions has strictly greater depth than any exterior position. For the vertical case the vertical edge itself is exceptional. An axis point produces two more exceptional edges exactly when its depth is at least $eta$, half the sum of all axis depths. There are at least three axis points, so at most one can qualify. The same conclusions on consecutiveness and strict depth separation hold.

== A graph read from triples
Use the edges of the complete graph as vertices of a second graph. Join two incident edges when the inequality on page 211 holds. All nonexceptional edges have horizontal leading vectors in the normal form. They come from a connected spanning graph since we deleted at most the edges on three vertices. Thus they belong to one connected component of the second graph. The other edges have nonzero vertical component, so cannot join it.

This component is uniquely largest. The complement recovers $B$ as claimed. Keep one representative of $B$ if it is nonempty. On the retained labels all pairs are nonexceptional, so the triple tests on page 199 sort them up to reversal. This orders the exterior positions and locates $B$ as one block.

#pagebreak()
#tag[213   /   THE INNER POSITIONS]
= Resolving the order inside the block
When $B$ is empty, page 199 applies directly. When it has size two, these are the two nearest saddles. Place them in descending height order, allowing the vertical tie. The next exterior position on the left has greater height than both, and the next on the right has smaller height than both. At least one neighbor is present. This fixes the orientation.

Now let $abs(B)=3$. In true position order the three heights decrease, with a possible tie only at the pole. There are two cases. Write $L$ for the extra position when it is left of the two saddles, $R$ when it is on their right.
#table(columns: (1fr,1fr,1fr),inset:5pt,stroke:none,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Position order inside $B$],[Index of the extra point],[Adjacent exterior heights],
 [$L$, saddle, saddle],[2],[Below the whole block],
 [saddle, saddle, $R$],[0],[Above the whole block])

#band[Both exterior neighbors, when present, fall on the same side of the entire height interval of $B$. Thus the extra label and the cut *inside* the block can be found before choosing an exterior orientation.]

Indeed the inner position gaps have strictly higher order than either adjacent exterior gap by page 212. In the contact recursion on page 205 the inner edges therefore split later than either adjacent edge. More explicitly the depth increments inside a child add positive multiples to the height orders, after the exterior edge's value is reached. Thus the inner height differences have higher order than the adjacent exterior ones. This applies with the zero mark too. The signs now follow from page 193, since just outside $B$ one moves down from a maximum or a right saddle in the first case, up from a minimum or a left saddle in the second.

== When the central sign is known
Reversing only the exterior order interchanges the numbers of exterior points on the two sides. The two possible counts of negatives differ in parity exactly when $n-3$ is odd. Thus for even $n$, $sigma=(-1)^q$ fixes the orientation without a fourth label. For odd $n$ we need to decide on which side a single exterior label lies.

#pagebreak()
#tag[214   /   THE LAST BINARY ANSWER]
= Why one exterior label suffices
Take $S$ consisting of $B$ and any exterior label $a$. Write $j$ for the extra label of page 213.

#band[Apply the test of page 211 on $S$ to $a,j$. It succeeds exactly when $a$ lies on the same side as the extra point.]

First let $b!=0$. Every triple in $S$ contains an exceptional pair, so the sum of its depths is strictly greater than $eta$. By page 209 the basis $1,X,Y,X^2$ attains the full colength on $S$. To interpolate the value vector supported at $i$ with value one, multiply by $X$ and interpolate at the four positions by a cubic. The coefficient of $X^2$ in the original basis is
$ C_i=frac(u_i,product_(k in S without {i}) (u_i-u_k)). $
The coefficients of $X$ and $1$ are $C_i$ times elementary symmetric polynomials of positive degree in the other three positions, up to signs. The coefficient of $Y$ is $C_i$ times their product divided by $b$, up to sign. Hence only $C_i$ has order $-d_i$ and all the others have strictly higher order. The test cancels a single leading coefficient. It succeeds exactly for opposite signs among $C_a,C_j$.

In increasing order on $S$ the signs of the $C_i$ alternate except across the pole, where they agree. Thus $C_a,C_j$ have opposite signs on the same side and equal signs on opposite sides.

== The vertical pair
Use the same basis. Its quadratic part in $X$ interpolates at the two nonzero coordinates and zero, taking the average of the vertical values at zero. The coefficient of $Y$ uses their half-difference divided by the vertical magnitude. For each vertical label the quadratic coefficient has order $-w_a-w_j<-eta$, and for the other labels the $Y$ coefficient is zero. The other polynomial coefficients have strictly higher order by ordinary interpolation. The two vertical signs agree, and the quadratic coefficient signs alternate at the three distinct positions. This proves the same test.

The orientation is now fixed. Pages 193 and 203 supply the labelled indices and the class. The number of binary queries remains $n log_2 n+O(n)$ given the scalar table. #h(1fr) □

#pagebreak()
#tag[215   /   THE TWO POSSIBLE ORDERS]
= The residual ambiguity after triples
Suppose $n$ is odd and $abs(B)=3$. Keep all ordinary and Hessian-centered scalar tables and every signed valuation projection of the ordinary order through size three. We show that the exterior reversal from page 213 is always possible in this observation model, after common ramification.

#band[The only other candidate reverses the order of the whole list while preserving the internal order on $B$. It has the same central sign and it changes the index of every exterior label. For distinct height germs it gives a second real right class.]

The adjacency conditions hold since the two exterior neighbors are both below all of $B$ or both above. All the other exterior comparisons reverse in just the required fashion. More explicitly, reading outwards from either end of $B$ starts with the same direction of comparison on both sides and then alternates. The parity test on page 213 is unchanged. Exterior labels move to the other side at the same distance in the list from the block. One side starts with an exterior saddle, the other with an extremum, so the indices change.

== Contacts and signs
Keep the labelled position contacts. They are still obtained by taking minima of consecutive contacts, since the three positions form a strictly closer cluster. Each distance from outside to any member of $B$ has the same order. The valuations of the adjacent height gaps under this reordering satisfy the same formula with the transported contacts. Indeed the exterior edges are simply read in reverse, and for the two edges meeting $B$ the internal differences have higher order. In the sum on page 204 each outside position has the same distance order to every inner edge. The same argument applies to the shorter list in the vertical case. Uniqueness of the recursion gives the claimed contacts, and page 209 gives the same scalar tables.

On triples meeting $B$ in at most one point all first-coordinate comparisons reverse together. With two inner points only the two edges to the exterior can be parallel. Their relative signs are unchanged. Within $B$ all leading differences have nonzero vertical components. Their relative vertical signs are determined by the unchanged internal order and cut, using $Y=b/X$ or the two vertical signs. Parallelism itself is read by the scalar inequality. This covers all conditional bits on triples by pages~239 and 244 of the foundation paper. On pairs the unit row fixes the initial sign relation. For a tie at the pole the vertical labels can be matched by sign.

#pagebreak()
#tag[216   /   SHARPNESS ON ONE PATH]
= Even heights can hide a change of side
Here is sharpness even with the separate scalar tables of *all* stationary orders supplied. Let $N>=2$ be even, $n=N+3$ and $p=2$. Take the following $n$ distinct heights in position order.
$ 3t^(3N), quad 2t^(3N), quad t^(3N), quad
 -(N+j)t^(N+2), quad -j t^(N+2) quad (1<=j<=N/2). $
Use the first three entries only once, followed by the displayed pairs in increasing $j$. All heights are even in $t$, and the comparisons on page 193 hold with $sigma=-1$.

The first two gap orders are $3N$ and the others are $N+2$. The first contact depth is one, since the full denominator is $n-1=N+2$. The three inner points gain another $(3N-N-2)/2=N-1$ in depth. Thus their positions and mutual differences have order $N$. All other positions and remaining differences have order one. We have $eta=2N$. Both minimal covers are one.

#band[On the two sides of a single analytic path, with labels identified by the even heights, the numbers of minima are $N/2$ and zero. This realizes both extreme counts for the sign. For $n>=7$ one rational model with $n$ entries realizes this very path through a fixed positive sample.]

Indeed the exterior positions reverse across zero, moving to the left. The interior positions keep their order and signs. The new cut is $p'=N+2$. Use page 193 for the counts and page 197 for the analytic realization. At $n=5$ the same negative form and its deformations use six entries by page 63.

== What is unchanged
The substitution $t mapsto -t$ preserves orders of all labelled minors. It commutes with taking stationary derivatives in state variables, so all separate stationary scalar tables agree, without any genericity hypothesis. The same holds for centering by Hessian orders. In fact on at most three original labels even the integral evaluation orders agree exactly. The next page proves this stronger statement.

#pagebreak()
#tag[217   /   THE FIRST CHANGING RELATION]
= What happens on four labels
On page 216 call the three inner labels $B$. For a triple $S$ the projected orders, with labels matched by critical values, are as follows. Use $u$ for the leading coefficient vector of $X$ at order one, zero on $B$.
#table(columns: (19%,56%,25%),inset:5pt,stroke:none,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [$abs(S ∩ B)$],[Projected order on three labels],[Colength],
 [0 or 1],[$O bold(1)+t O u_S+t^2 O^S$],[3],
 [2],[$O bold(1)+t O e_a+t^N O^S$, exterior label $a$],[$1+N$],
 [3],[$O bold(1)+t^N O^S$],[$2N$])

The coordinate differences put the order inside the given lattice. In the first row all $Y$ positions vanish to at least second order. In the second row both inner labels agree to order $N$. Page 209 computes the colengths in the table, proving equality. The only changing vector in these formulas is $u_S$, replaced by its negative. Thus no membership test inside any projected triple can distinguish the two sides.

On $B union {a}$ the three inner deletion costs are $N+1$ and the exterior deletion cost is two. The relative sign in the conductor comparison therefore reverses. The binary answer on page 214 is necessary. The example on page 198 already forces three labels in even rank.

== A seven-sheet example
For $N=4$ the heights in position order for $t>0$ are
$ t^6 (3t^6,2t^6,t^6,-5,-1,-6,-2). $
The numbers of minima, saddles and residual maxima are $(2,4,1)$ and $(0,4,3)$. The heights distinguish all seven sheets on either side. The ordinary order on all three inner labels is constant modulo $t^4$ and contains every multiple of $t^4$. The four-label comparison uses order four on the inner entry and order one on the exterior one.

Thus the support size of an appended row and the number of labels retained in the projection play different roles. The final row has only two nonzero entries.

#pagebreak()
#tag[218   /   A TEST USING ONLY COLENGTHS]
= Is the family equivalent to its reversal?
Suppose a real analytic family in the setting of page 203 has distinct *even* labelled height germs. Use the original disk units. The sheets are analytic there because distinct analytic heights rule out any nontrivial permutation in the descent of an analytic potential. Equivalently each height singles out a unique sheet on the punctured disk.

#band[For each $S$ of size at most four and $i,j in S$ distinct, test whether
$ delta(S)+delta(S without {i,j})>delta(S without {i})+delta(S without {j}), $
$ delta(S without {i}) equiv.not delta(S without {j}) mod 2. $
The family is real right equivalent over the disk to its parameter reversal if and only if *no* pair passes both tests. If $n$ is even, checking through triples suffices.]

If a pair passes, page~249 of the foundation paper detects a changed signed valuation set on that projection. Right equivalence would preserve the complete labelled order because the heights are unchanged and distinct. Conversely, if no pair passes, all required signed projections agree by the same reversal criterion. The recovery theorem on page 211 now gives the same normal form up to reflection. The height germs themselves agree, so the uniqueness proved on page 195 gives equivalence on the original disk. When the rank is even the sign is the same for the family and its reversal.

Thus a question comparing two real problems can have a purely unsigned answer even when the individual labelled indices require additional real observations. On page 217 the first obstruction has size four.

== Verification and scope
The decoder #raw("invariants/lab/d_orientation.py") uses only comparisons of the heights, projected colengths and the indicated binary answers. It chooses the fourth-label test only in the three-point case and skips it for known sign in even rank. The script #raw("check_d_orientation.py") checks the inverse on 7884 contact patterns, including the vertical case, and checks the exterior reversal whenever the block has size three. On seven rational arcs it computes probe answers directly by elimination and augmentation of minors. It also checks the sharp examples through fifteen sheets.

The binary observations are existence tests over positive real coefficients as on page~123 of the foundation paper. This cost counts answers, with no assumption that finite numerical sampling detects the successful coefficient.

#pagebreak()
#part[XVII   /   The exceptional real inverses][219   /   AN INVERSE FOR THE THREE EXCEPTIONAL TYPES]
= How many index lists fit the heights? <einverse>
Fix a positive central sample of type $E_6^+,E_7$ or $E_8$ as on page 82. Remove the positive scale square. Prescribe the $n$ real analytic critical heights of the local family, distinct as germs, tending to the central value. Use increasing heights to label the sheets for positive parameter. Count the real right classes after allowing finite ramification.

#band[*Exceptional inverse.* The two counts in the middle are independent of how quickly different heights meet. In the last column the relative Hessian determinant signs are also given. It reports the maximum remaining number of index lists.]
#table(columns:(20%,26%,26%,28%), stroke:none, inset:6pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Type],[Right classes],[Index lists],[With relative signs],
 [$E_6^+$],[41],[7],[1],
 [$E_7$],[768],[24],[2],
 [$E_8$],[4056],[70],[4])

Under a condition on the leading heights we can do more. Write the heights as $C(t)+t^D h_j (t)$ with analytic $h_j$ and $D=12,9,15$ respectively. For each type take the first $n$ entries of
$ H=(0,7,11,12,13,14,17,18). $
Require $abs(h_j (0)-H_j)<=epsilon$ for all labels, with $epsilon=2^(-14),2^(-19),2^(-23)$ respectively.

#band[In these boxes all classes occur without ramification. After the signed projections on triples are known, at most *one* additional four-label bit recovers the index list. For the complete right class the respective sharp costs are *one, one and two* bits.]

In all three cases triples can leave the number of local minima ambiguous. We give exact examples and a decoder. For arbitrary distinct germs the first table and page 227 apply. At $E_6$ four labels always recover the indices by page 230.

For $E_6^-$ replace the height list by its negative in reverse order, solve for $E_6^+$, then reverse the indices and replace $i$ by $2-i$. The function change is $F(X,Y) mapsto -F(-X,Y)$. Each central type and sign uses one sample fixed before varying the heights.

#pagebreak()
#tag[220   /   NORMAL FORMS AND WEIGHTS]
= Three finite polynomial maps
Write the real normal forms, including the constant parameter, as
$ F(X,Y)=X^3/3+X A(Y)+P(Y). $
In the following table each $a_j$ or $p_j$ stands for an arbitrary polynomial of degree at most $j$.
#table(columns:(14%,23%,24%,20%,19%),stroke:none,inset:5pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Type],[$A$],[$P$],[Weights of $X,Y$],[$D$],
 [$E_6^+$],[$a_2$],[$Y^4/4+p_2$],[$4,3$],[12],
 [$E_7$],[$Y^3+a_1$],[$p_4$],[$3,2$],[9],
 [$E_8$],[$a_3$],[$Y^5/5+p_3$],[$5,3$],[15])

At zero parameters the gradient equations form a weighted homogeneous regular sequence. The bases of the central algebra are precisely the monomials with variable coefficients in the table. In the first and third cases this follows by quotienting by two pure powers. In the second case use $X^2=-Y^3$, $X Y^2=0$ and $Y^5=0$. The resulting seven monomials are independent by the Hilbert series. Their weights in increasing order, and the analogous weights in the other cases, are
$ (0,3,4,6,7,10), quad (0,2,3,4,5,6,8), $
$ (0,3,5,6,8,9,11,14). $

These bases work for arbitrary coefficients. Reduction by the highest weighted parts spans, since every lower term decreases the weight. For a direct dimension check put
$ R(Y)=P'(Y)^2+A(Y) A'(Y)^2. $
After quotienting by $X^2+A$ the second equation is multiplication by $X A'+P'$ in a free module of rank two over the polynomial ring in $Y$. Its determinant $R$ has degree $n$ with fixed nonzero leading coefficient. This proves the dimension and also counts multiplicities over each $Y$ by its root order.

Thus the table is a miniversal family by the argument on page 21. Take the monic characteristic polynomial of multiplication by $F$ in the indicated basis. Its coefficients are polynomial in the $n$ independent parameters. This is the Lyashko–Looijenga map $L$ with the common height retained.

#pagebreak()
#tag[221   /   PROPERNESS IN THE EXCEPTIONAL SERIES]
= An elementary zero fiber calculation
We check properness directly to apply the classical covering argument to our particular coordinates. Assume all complex critical values vanish. If both $A$ and $P$ are nonzero consider
$ T=2A P'-3A' P, quad deg T<= n-1. $

#band[At every root of $R$ the order of $T$ is at least the order of $R$.]

Indeed on $X^2=-A$ the two values of $F$ as functions of $Y$ are
$ f_(plus.minus)=P plus.minus (2/3)A sqrt(-A). $
They satisfy
$ f'_+ f'_-=R, quad 2A f'_±-3A' f_(plus.minus)=T. $
Use local Puiseux orders in $Y$.

Where $A$ is a unit, only one of the two derivatives can vanish, since otherwise both values would have to vanish at distinct points over the same $Y$. At the vanishing derivative the corresponding value is zero, giving the required inequality.

At a common zero of $A$ and $R$ the state $X=0$ is critical, so $P=P'=0$. Write $a$ for the order of $A$ and $b_+,b_-$ for the orders of the two values. They are finite since $R$ is nonzero. We have
$ v(R)=b_+ + b_- - 2, quad v(T)>=a+max(b_+,b_-)-1. $
Here $min(b_+,b_-)<=3a/2$ and $a<=3$. The lower bound on $v(T)$ is at worst $1/2$ below $v(R)$, and both orders are integral. This proves the claim. #h(1fr) □

Consequently $T=0$. This would make $P^2/A^3$ constant, impossible by the degrees on page 220. If $A=0$ identically then every root of $P'$ has value zero. The pure power argument on page 194 and the missing next coefficient give the central polynomial. If $P=0$ identically we are in $E_7$. Every root of $A'$ must be a root of $A$, since otherwise the two values above it would be nonzero at critical points. Hence $A=Y^3$.

This proves the zero fiber assertion. The positive parameter weights $D$ minus the respective monomial weights give properness and finiteness as on page 194.

#pagebreak()
#tag[222   /   COUNTING CLASSES OVER A DISK]
= Using the classical component counts
At distinct critical values the differential of the ordered values is the evaluation of the basis of page 220 at the critical points. It is invertible. For real coefficients and distinct real values every point is real, since conjugation must preserve each value. Thus the real map on such parameters to the open convex region of increasing values is a proper local diffeomorphism, and each connected component maps diffeomorphically onto the region.

#band[Goryunov's #link("https://pcwww.liv.ac.uk/~goryunov/mors.pdf#page=10")[*Morsifications of Rational Functions*, Appendix, Corollary A6] gives $82,768,4056$ connected components of real morsifications with all values real and distinct, in the respective miniversal bases.]

A free constant is a product factor and changes no component count. Weighted dilations identify the count for our polynomial bases with the local one. Indeed they preserve the locus, and any compact path in it can be scaled into an arbitrarily small weighted ball, with the endpoints joined to their scaled versions by dilation. This use of the classical result supplies the exhaustion in the finite certificate below.

== Real right equivalence
The proof on page 195 applies to $L$ here. The ordinary cubic forces the linear part of the first coordinate to be $a X$. The second coordinate has leading weighted term $d Y$. There is no pure power of $Y$ of weight equal to that of $X$, and $2 "wt"(Y)>"wt"(X)$. Thus $a=1$ over the reals. The conditions on $d$ are $d^4=1,d^3=1,d^5=1$ respectively. Only in $E_6$ is there a nontrivial real symmetry on the weighted leading forms, reflection of $Y$. After removing this symmetry the induced map on the central algebra is unipotent, so the finite order argument on page 195 applies.

Reflection acts freely in the six-point problem. A fixed parameter would force every critical point onto $Y=0$ by distinctness of heights. There are at most two there. This proves the right class counts on page 219. For arbitrary analytic height germs use the Puiseux lifting argument of page 203 in each component. The order of the values is fixed on the positive side. The index list is constant on a component, so one target suffices to compute every list for all distinct germs.

#pagebreak()
#tag[223   /   FROM HEIGHTS TO FLAGS]
= The leading evaluation matrix
Within the boxes on page 219 solve first at $h(0)$. The analytic inverse in each component continues the solution at $h(t)$. For weights $u,v$ on page 220 the potential
$ C(t)+t^D F_(h(t)) (x/t^u,y/t^v) $
is analytic. Every variable coefficient has a positive weight, so at zero we get the central form apart from the prescribed constant. The argument of page 196 gives every inverse in this way.

Order the monomial columns on page 220 by increasing weight. The first three are $1,Y,X$. Write $M$ for evaluation of this ordered basis at the unscaled points over $h(0)$, in height order. An initial minor of size $j$ uses the first $j$ columns and any $j$ labels.

#band[For the stated boxes every initial minor is nonzero. Hence every ordinary projected Smith list is the corresponding prefix of the weights on page 220.]

To see the implication, the displayed monomials in the original state variables lift a basis of the local critical algebra. Their evaluation rows are $t$ to their respective weights times the corresponding rows of an analytic matrix with constant term $M^t$. The least minor orders therefore use the successive first rows. Each sheet determinant of the Hessian has order $c=2(D-u-v)$, the last weight, with leading coefficient the nonzero determinant at the unscaled point. This gives the centered lists as well.

== Which minors need checking
The weights $d_i$ satisfy $d_i+d_(n+1-i)=c$ and strictly increase. The residue pairing on page~251 of the foundation paper makes the first $n-j$ columns orthogonal to the first $j$ with respect to the diagonal of inverse Hessian determinants. Consequently it suffices to check initial minors through size $floor(n/2)$, along with the full evaluation rank and the Hessian signs. This argument does not assume the initial minor assertion to obtain the duality.

The full rank follows already from distinct critical values. Page 224 gives simultaneous interval tests for all the smaller minors. The resulting order signs and triangle signs will distinguish the classes.

#pagebreak()
#tag[224   /   THE FINITE CERTIFICATE]
= A uniform contraction around every root
The file #raw("invariants/lab/data/exceptional_heights.txt.gz") gives 4865 numerical starting points, one for each proposed right class. Each line contains $n$, then the $n$ coordinates $X_i$ followed by the $n$ coordinates $Y_i$, in order of the heights. In $E_6$ we require $Y_1<Y_2$, choosing one member of the reflection pair.

For each row solve for $z$, comprising the $n$ parameters in the order of the lower coefficients of $P$ and $A$, then the coordinates in the file order. The equations $G(z,h)=0$ have three entries per label,
$ F(X_i,Y_i)-h_i, quad F_X (X_i,Y_i), quad F_Y (X_i,Y_i). $
The height equations alone at the starting positions are linear in the parameters. Solve them and use four Newton steps in all variables at the central target $H$. Retain a dyadic center $z_0$ and a dyadic approximate inverse $C$ of the derivative there.

#band[With radii $r_j$ given by three times $epsilon$ times the larger of one and the sum of the absolute entries in row $j$ of $C$ in the height columns, use the closed box $B$ about $z_0$. The verified bounds are
$ abs((C G(z_0,h))_j)< 2 r_j/5, $
$ sum_l abs((I-C D_z G(z,h))_(j l)) r_l < r_j/4. $
The first holds throughout the target box and the second also throughout $B$.]

The map $z mapsto z-C G(z,h)$ is a strict contraction of $B$ into itself in the weighted maximum norm. The derivative bound also implies invertibility of $C$. Each box therefore contains a solution. The signs on page 225 distinguish the solutions across boxes, and reflection supplies the other 41 at rank six. Page 222 proves exhaustion.

The script #raw("invariants/lab/exceptional_heights.py") uses #link("https://python-flint.readthedocs.io/en/latest/arb.html")[Arb ball arithmetic] at 310 bits, including outward bounds for the radii. It checks the signs of the Hessian determinants and, at positive determinants, $2X_i$. For a small initial minor it can translate the coordinates by exact constants to narrow the interval. The columns through size four are $1,Y,X,Y^2$, so these translations have determinant one on every prefix.

#pagebreak()
#tag[225   /   THE SIGNED DECODER]
= Which answers separate the charts?
Use the binary test on page 211. On a set $S$ of $j+1$ labels its two exponents are both $d_(j+1)-1$. On the layer just below $d_(j+1)$ the attainable coefficient vectors are the span of the first $j$ evaluation columns. This follows by elimination using an invertible leading minor. All higher coefficients are free by the conductor. Thus the sign comparison uses the unique relation among these restricted rows of $M$.

#band[For $i in S$ the relation coefficient is proportional to
$ (-1)^("position of "i" in "S) det M_(S without {i},1 dots j). $
The positive test succeeds for two opposite signs. Three labels give the order of the $Y$ coordinates up to reversal. Four labels compare the orientations of two triangles sharing an edge.]

Record every triangle sign up to a common reversal, which can be done by such comparisons since the exchange graph of triples is connected. The script checks that this record together with the $Y$ order distinguishes all the representatives on page 224. In fact the groups left after sorting just the $Y$ coordinates are very small.

#table(columns:(1fr,1fr,1fr,1fr,1.7fr),inset:5pt,stroke:none,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Type],[Size 1],[Size 2],[Size 3],[Different counts of minima],
 [$E_6^+$],[39],[1],[0],[1],
 [$E_7$],[764],[2],[0],[2],
 [$E_8$],[3587],[233],[1],[227])

Entries count groups. The last column counts groups with at least two different minimum counts. Each size-two group needs one separating bit for its class. The size-three group needs two in the worst case, and only one for its index list. The script checks the decision on every representative. The lower bounds follow from the group sizes and the count changes.

Here the *entire* signed table on triples is equivalent to that order. All scalar data on these subsets are fixed by page 223. The only conditional signs on triples are comparisons of the two differences at a common label. On pairs the unit fixes the sign. Apply the signed comparison on pages~238–242 of the foundation paper.

#pagebreak()
#tag[226   /   A WORKED INVERSE]
= A group with three different classes
For $E_8$ in the certified box, suppose the order of heights as labels read along increasing $Y$, up to reversal, is
$ (5,6,3,4,7,8,1,2). $
There are exactly three classes. Each label has the same critical height across these three solutions of the inverse problem.

#table(columns:(20%,54%,26%),stroke:none,inset:6pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Chart],[Indices in order of height],[Minima],
 [643],[1, 2, 0, 1, 1, 2, 1, 2],[1],
 [1507],[0, 1, 0, 1, 0, 1, 1, 2],[3],
 [1775],[0, 1, 0, 1, 0, 1, 1, 2],[3])

#band[In $S={1,2,3,5}$ compare labels 1 and 3. A positive answer gives chart 643. Otherwise the index list is known. For the class, compare 1 and 2 in $S={1,2,4,7}$. A positive answer now gives 1775 and a negative one gives 1507.]

For both tests the fourth weight is six. The row adjoined on the chosen set is $t^5 (e_i+z e_j)$ with $z>0$. All orders here use the parameter in the displayed height model, before any optional extension.

== Reproducing the calculation
Run #raw("python3 -B invariants/lab/exceptional_heights.py") at the repository root. The optional argument #raw("--csv charts.csv") exports the verified order, triangle signs and index list of every chart. The triangle signs are in lexicographic order of increasing triples relative to the first one. With #raw("8 --chart 643") the script instead encloses the parameters and the sixteen state coordinates at the stated height center, using a second contraction of radius $2^(-150)$. Chart numbers start at one in each type and refer to the order of the corresponding lines in the compressed file.

The numerical proposals came from continuation of real simple points, including paths interchanging consecutive heights at distinct critical points. The proof uses the inequalities, distinctness and the classical count. No correctness assumption on numerical continuation or the starting digits is required.

#pagebreak()
#tag[227   /   NO CONDITION ON LEADING COEFFICIENTS]
= What the conductor alone decides
Consider the relative signs of the Hessian determinants on all the real sheets. The full conductor tests on page~123 of the foundation paper give these signs up to simultaneous reversal. They can be measured on any common splitting disk using the positive real side. In order of increasing critical height, an index word determines the signs by $(-1)^("index")$.

The certificate on page 224 groups the index words by relative signs. The following entries count relative sign patterns with the indicated number of distinct index words.
#table(columns:(1.2fr,1fr,1fr,1fr,1fr,1.2fr),stroke:none,inset:5pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Type],[1 word],[2 words],[3 words],[4 words],[All words],
 [$E_6^+$],[7],[0],[0],[0],[7],
 [$E_7$],[14],[5],[0],[0],[24],
 [$E_8$],[7],[17],[7],[2],[70])

#band[For $E_6^+$ the seven possible index words are
$ "000111", quad "001011", quad "001101", quad "001112", $
$ "010011", quad "010101", quad "010112". $
Their relative parity patterns are distinct. Thus the height order and full conductor signs always recover every index in this type.]

These counts hold over the entire cone of distinct real values by page 222. They also hold for any prescribed distinct analytic height germs after allowing finite ramification. The upper bound at $E_6$ even persists for real simple points with height ties. Break ties in any specified order by small variations, possible since evaluation at simple points is invertible. This does not change their indices.

== How many classes give the same number of minima?
In increasing order of the possible counts, the multiplicities of right classes are
$ E_6^+: (8,33) quad "for two and three", $
$ E_7: (298,86,86,298) quad "for zero through three", $
$ E_8: (1511,410,214,410,1511) quad "for zero through four". $
They account for every class. Pages 228–229 explain why all these counts can occur with the same scalar observations, and how the statements transfer to fixed samples.

#pagebreak()
#tag[228   /   GENERIC RESTRICTION RANKS]
= Ordering the critical points algebraically
We show that even all the separate stationary scalar tables can agree across the inverse classes. We first need irreducibility of the complex cover obtained by ordering the simple points of each family on page 220.

#band[On a nonempty Zariski open set the $n$ critical points have full symmetric monodromy.]

Take the open set with simple points and distinct $Y$ coordinates. The certificate provides examples. As on page 107, prescribe two ordered positions with different $Y$. Their gradient equations impose four independent linear conditions on the parameters, using $X,X Y,Y,Y^2$. Hence the incidence before open restriction is a bundle of affine spaces over an irreducible base. The nonempty open restriction is irreducible, proving double transitivity.

For a transposition at $E_6^+$ or $E_8$ take
$ A=Y^2, quad P'=Y+Y^l, quad l=3 " or " 4. $
Then $R=Y^2 ((1+Y^(l-1))^2+4Y^2)$. The factor in parentheses has simple nonzero roots, by taking the gcd with its derivative. At $E_7$ take $A=Y^3$, $P'=Y$, with $R=Y^2 (1+9Y^5)$. In every case the origin is a double critical point and all others are simple. At zero the second state derivative in $Y$ is one, so eliminate $Y$. The remaining function starts with $X^3/3$. Adding a small multiple of $X$ and circling zero interchanges just the pair.

In these examples the two nearby points can have equal $Y$ coordinates along that particular loop. Compute the transposition first on the open set of simple points alone. The two-point incidence over that larger set is still connected, since a finite étale cover over an irreducible base has each component dominant, and its restriction was irreducible. Thus the monodromy there is symmetric. Its ordered cover is smooth and connected, hence irreducible, and stays irreducible under nonempty open restriction. #h(1fr) □

Consequently a rational polynomial condition on the coefficients and ordered positions holds generically unless it is identically obstructed. Algebraic independence of the $n$ heights suffices for simultaneous avoidance of every proper algebraic subset over $QQ$ on this cover. Indeed it has dimension $n$, and the heights are polynomial functions on it.

#pagebreak()
#tag[229   /   ALL JET ORDERS AND ONE SAMPLE]
= Explicit common observations
Choose a point strictly inside the corresponding box on page 219 by taking
$ h_j=H_j+epsilon/16 exp(2^((j-1)/n)), quad 1<=j<=n. $
As on page 198 these numbers are algebraically independent. Keep any analytic higher terms in $h(t)$ with this leading vector. The heights of the actual family are $C(t)+t^D h_j (t)$.

#band[All labelled scalar tables of the ordinary order and, separately, of every stationary order $P_m$ agree across the full set of inverse classes. So do the Hessian-centered ordinary tables. The extra four-label answers in the certified inverse remain necessary.]

For a fixed $m$ evaluate monomials with both exponents less than $n(m+1)$ on every sheet with all state derivatives of orders one through $m$, together with the values on the requested subset. These rows span the Taylor image by division in each state variable by the product over all labels of the corresponding linear factor to power $m+1$. The divisors are distinguished and kill every jet through order $m$. The matrix has full column rank over the fraction field by ordinary interpolation at distinct points with multiplicities.

A monomial of weight $d$ contributes a row factor $t^d$, and each derivative column has the inverse power corresponding to the weight of the derivative. The remaining entries are polynomial in the unscaled positions. Every maximal minor therefore has a fixed monomial factor in $t$. The remaining determinant either vanishes identically on the ordered cover or is a unit by page 228. Thus the orders of all minors are independent of the inverse branch. The same argument applies with just the derivative columns. Subtracting the latter colength from the former gives the projected colength of $P_m$, by taking the kernel of the derivative projection on the image lattice. Page 2 now applies. Centering was addressed on page 223.

== Statistical realization
Use the fixed centers and spanning tests on pages 82–88 and the analytic argument on page 197. One choice of sign and type uses a single central sample in a rational model of size $n$. Absolute heights use the common rescaling of the sample, equal to one at the center. In particular $C(t)$ can have any prescribed variation with the actual central value at zero. All index counts include the additional positive scale direction, which does not alter the indices.

#pagebreak()
#tag[230   /   ARBITRARY RATES IN RANK SIX]
= Four labels always suffice at $E_6$ <esix>
Assume a central $E_6^+$ point with six simple real sheets on the specified side of an analytic disk, split if necessary. Retain the order of their heights, breaking ties in any order. No size or separation hypothesis on the gaps is needed.

#band[*Sharp recovery theorem.* The ordinary scalar table through size four and at most six positive binary tests on four labels recover all the labelled Morse indices. Even the entire signed projections through three labels need not determine the number of minima. The rule for $E_6^-$ is on page 219.]

In fact the graph on page~251 of the foundation paper is *complete* at size four. Its edge test works over either the real or the complex disk. We prove this first, with the decoder on page 232. We use the ordinary order and the gradient equations. A general complete intersection with the same special algebra can fail the edge test.

== Triple quotients
In the coordinates of page 220 write
$ A(Y)=a Y^2+b Y+c, quad P'(Y)=sigma Y^3+d Y+e $
with $sigma=plus.minus 1$, all five parameters zero at the center. The special algebra is $R=k[X,Y] slash (X^2,Y^3)$ over the residue field $k$. A triple $T$ has a projected special algebra $R slash I_T$ of length three, as on page~252 of the foundation paper.

If its embedding dimension is two, then $I_T$ is the square of the maximal ideal of $R$. Otherwise it is curvilinear, isomorphic to $k[z] slash (z^3)$. Since $X^2=0$, the image of $X$ is in the square of the maximal ideal, so $Y$ generates this quotient. Hence $1,Y,Y^2$ are an integral basis on that triple by reduction. In particular
$ X=B_0+B_1Y+B_2Y^2, quad B_0,B_1 in t O, quad B_2 in O $
there. The $Y$ positions are pairwise distinct on the generic fiber. Every slope of $X$ in $Y$ on the triple is in $t O$ and the second divided difference belongs to $O$.

Thus $gamma_J=0$ for two labels $i,j$ and a disjoint pair $J$ requires at least one of $J i,J j$ to be curvilinear. Indeed the two kernels must differ by the special algebra test.

== Why a gradient hypothesis matters
Take $u_i=plus.minus 1,plus.minus 2,plus.minus 3$, $Y_i=t u_i$, $X_i=t^2 u_i^3$. The monomials $1,Y,Y^2,X,X Y,X Y^2$ are an integral basis. Indeed $Y^3=t X$ and $X^2=14t X Y-49t^2 Y^2+36t^4$ by the polynomial of the six nodes. The two relations give the same special algebra. By Vandermonde minors every projected list is a prefix of $0,1,2,2,3,4$. Thus $gamma_J=0$ for *every* two-element $J$ and outside pair. Pages~253–262 of the foundation paper exclude even a gradient of a different central type by a signed test on five labels.

#pagebreak()
#tag[231   /   A DIVIDED DIFFERENCE OBSTRUCTION]
= Two triples with a common edge
Write $s_(i j),r_(i j k),q_(i j k l)$ for divided differences of $X$ as a function of $Y$ of orders one, two and three. Only form them on distinct generic $Y$ positions.

#band[If triples $123$ and $234$ are curvilinear then the remaining pair $14$ either has equal $Y$ positions or its slope $s_14$ has *strictly negative* valuation. In particular the pair lies in no curvilinear triple.]

Suppose the $Y$ positions of 1 and 4 differ, so all four are distinct. Put $q=q_1234$. The critical equations are
$ X^2+A(Y)=0, quad (2a Y+b)X+P'(Y)=0. $
The first difference on 14 and the third difference on 1234 of the first equation yield
$ (X_1+X_4)s_14= -a(Y_1+Y_4)-b, $
$ (X_1+X_4)q+s_12 r_234+r_123 s_34=0. $
Take the third difference of the second equation in both orders, starting at 1 and at 4. The product rule gives
$ (2a Y_1+b)q+2a r_234=-sigma, $
$ (2a Y_4+b)q+2a r_123=-sigma. $
Average and eliminate using the two preceding formulas. This gives
$ -sigma=a(r_123+r_234)+s_14 (s_12 r_234+r_123 s_34). $
By page 230 both second differences are integral and $a,s_12,s_34$ vanish at zero. This proves the assertion. #h(1fr) □

== Every pair has a complementary test
Suppose a pair $i,j$ has no edge in the graph. For each of the six pairs $J$ on the remaining four vertices one has $gamma_J=0$, since the complementary difference is equal to it. Color $J$ by a choice of $i$ or $j$ making the corresponding triple curvilinear.

At any vertex two of its three incident edges have the same color. Together with that color they give two curvilinear triples sharing two labels. The two other endpoints themselves form a colored edge. This contradicts the assertion just proved. Hence every pair is an edge, as claimed.

#pagebreak()
#tag[232   /   THREE PARITY COMPARISONS]
= A decoder independent of the collision
Label the sheets 1 through 6 by increasing height. To compare any two labels $i,j$, split the remaining four as two pairs $J,K$. Try the three partitions in any fixed order, stopping at the first with
$ gamma_J=delta(J i j)+delta(J)-delta(J i)-delta(J j)>0. $
This succeeds by page 231 and uses only the ordinary scalar table through four labels.

For $T=J,K$ use the positive binary test on page 211 with $S=T i j$, and let $b_T=1$ for yes and $-1$ for no. The complementary identity on page~250 of the foundation paper gives the relative sign of the two Hessian determinants as $-b_J b_K$. Thus equal answers mean different parity of the two indices. A nonsingular square contributes a common sign which cancels.

#band[Compare the pairs $12,34,35$ in that order. Record a one for different parity and a zero for the same parity. For $E_6^+$ use the following lookup.]
#table(columns: (1fr,1fr,1fr,1fr), stroke:none, inset:5pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Bits],[Indices],[Bits],[Indices],
 [011],[000111],[101],[010011],
 [010],[001011],[110],[010101],
 [001],[001101],[111],[010112],
 [000],[001112],[100],[Impossible])

This is exactly the seven-word list on page 227, so the decoder also works for ties. Three comparisons of relative parity are optimal if these comparisons and height order are the only information. All seven words occur at any fixed distinct height germs after finite ramification. We claim no six-bit lower bound for the individual positive tests. The sharp *label* lower bound follows from pages 225 and 229.

== More than the indices
The signed projections through four labels recover the signed valuation set on all six by pages~251–252 of the foundation paper. For these conclusions it is enough to work with minors and signs in the classical critical algebra. The placed scalar interpretation supplies a measurement of each required colength and positive feasibility test. The assertion about the right class on page 219 still uses the specified boxes.

#raw("invariants/lab/e6_orientation.py") implements this rule with arbitrary input labels. The chart calculation tests all 41 representatives. The independent #raw("check_e6_orientation.py") uses minors over the rational polynomial ring on 71 arcs, including 50 with ties. For both signs it compares the recovered indices to the Hessians. It also reconstructs the full signed generators from the smaller projections.

#pagebreak()
#part[XVIII   /   Numerical coefficients at the first separation][233   /   BEYOND THE HEIGHT BOXES]
= A four-label inverse with coefficients <coefficients>
Take a real analytic family as on page 219 with $n$ simple real sheets off the center. We work on a common splitting disk with fixed central type and quadratic summands. Retain every label, including at ties. The question here is recovery over the splitting disk, allowing further finite ramification.

Take the ordinary scalar table and the labelled height germs. In a test on page 211 with $gamma_J>0$ keep the unique successful *real coefficient*, allowing either sign. This is a stronger observation than the binary answer. It can equally be read by taking a ratio of minors on the ordinary critical order.

#band[*Exceptional recovery theorem.* At the first weighted rescaling that separates any heights, suppose each limiting critical point has Hessian corank at most one. Then the coefficients on projections through *four labels* determine the real right class and all labelled indices. The hypothesis itself is decided by the unaugmented observations on page 234.]

In particular this holds for every set of distinct first heights, with no box, general position or separation condition. It also holds whenever each first height occurs at most three times. In the case of distinct limiting positions only $2n-5$ coefficients are needed, including any required to fix the orientation. The scalar table can be truncated through four labels in ranks six and seven and five labels in rank eight by page~252 of the foundation paper.

== The proof
The first three rows of the evaluation action recover the affine coordinates of the limiting points up to a triangular change. When points coincide, determinants recover tangent directions and in some cases a quadratic coefficient as well. Rigidity of the critical equations then fixes the first polynomial. The local height inverses at its critical points determine the entire arc.

The signed test of page 230 for the $E_6$ indices continues to apply without the hypothesis on this page. For the present proof we use the actual coefficients and treat all three types together.

#pagebreak()
#tag[234   /   A TEST ON THE ORIGINAL ORDER]
= Is every remaining cluster curvilinear?
Let $u>v$ denote the weights of $X,Y$ on page 220 and $D$ the weight of the polynomial. Use $nu$ for order on the disk. Subtract one common height germ, for example the first entry $h_1$. Put
$ D s=min_(i!=j) nu(h_i-h_j), quad H_i=t^(-D s)(h_i-h_1). $
At least one difference is nonzero by page 221. Take $s$ integral by ramification and use the same units throughout. Scale the states by $x=t^(s u)X$, $y=t^(s v)Y$ and divide the centered potential by $t^(s D)$.

This gives an analytic arc in the polynomial family on page 220. Indeed its heights stay bounded, so properness on page 221 bounds the coefficients, which were Laurent series. Its points stay bounded by the elimination polynomial and $X^2=-A(Y)$. Call the limiting polynomial $F$.

Two labels belong to the same limiting position precisely when $H_i (0)=H_j (0)$ and $delta(i j)>s v$. The second condition says that the limiting $Y$ coordinates coincide. Two distinct critical points above the same $Y$ must have opposite nonzero $X$ and different values. This proves the rule. Each cluster size is the local length by flatness.

== A correction for the contacts
For a pair in different clusters set $c_(i j)=0$. Within a cluster of size two use $c_(i j)=nu(H_i-H_j)/3$. Within one of size at least three use $c_(i j)=delta(i j)-s v$. Put $c(S)=sum_({i,j} subset.eq S)c_(i j)$. With $w_j$ the ordered monomial weights on page 220 the criterion is
#band[$ delta(E)=s sum_j w_j+c(E). $]
The colength on the left minus the first summand is exactly the colength of the scaled critical order. In the monomial basis one removes the row factors $t^(s w_j)$, and in the scaled order the clusters split as a direct product. Page 235 identifies the contribution of each factor.

#pagebreak()
#tag[235   /   ONE RESIDUAL VARIABLE]
= What a cluster contributes
At a critical point of $F$ with local length $m>=2$ and Hessian corank one, eliminate the nondegenerate variable analytically, including the parameters. In a local coordinate $z$ the residual function has type $A_m$. This means that at the center it starts, after its constant, with a nonzero multiple of $z^(m+1)$. The projected scaled order is monogenic, with colength the sum of the pair contacts in $z$, by Vandermonde.

If $m=2$, the difference of its two critical values has order three times their contact. This follows by integration of the derivative, a unit times the product of the two linear factors. If $m>=3$, then $X!=0$ at the center of this cluster. Indeed $X=0$ at a singular point forces $A'=0$. In corank one the $Y$ second derivative is then nonzero. Elimination of $Y$ leaves the cubic $X^3/3$ at the first nonzero degree. Consequently at $m>=3$ one can use $Y$ itself for $z$. Differences of $X$ are multiples of differences of $Y$ with integral coefficients. The original pair colength is exactly $s v+nu(Y_i-Y_j)$.

#band[Thus each curvilinear cluster contributes exactly the sum of its $c_(i j)$. A point of corank two contributes strictly less.]

For the last assertion the length is at least four, since the partials have no linear terms and remove at most two independent quadratics. Project the scaled points to a general linear form. Its contacts are the minima of the two coordinate contacts, at most $delta(i j)-s v$. The suborder it generates has colength their sum. Inclusion in the scaled order is strict because a single generator cannot generate the special algebra of embedding dimension two. This proves the test on page 234.

== Inside a cluster
Assume the test succeeds from now on. For $m>=3$ even the order of the scaled $Y_i$ on the real side is available up to reversal by triple signs, since $Y$ dominates every original difference. For $m=2$ use a linear coordinate nonzero on the Hessian kernel. Its two leading differences are along that kernel in the scaled plane. In particular the contact in this coordinate is known even at a horizontal tangent.

#pagebreak()
#tag[236   /   MINORS WITH REPEATED POSITIONS]
= The leading determinants
Take the ordered monomials of page 220. For $j$ labels $S$ write $M_j (S)$ for the first $j$ monomials evaluated on the *scaled* sheets, with labels as columns in a specified order. Define
$ r_j (S)=[t^(c(S))] det M_j (S). $

In each cluster write the two coordinates of its scaled points as analytic functions of the local variable on page 235 and of the parameter. This uses the analytic critical graph. Replace repeated columns of the cluster by successive divided differences in that variable, starting at order zero. The determinant loses the Vandermonde product within the cluster, of valuation exactly its contribution to $c(S)$. The resulting columns tend to the successive Taylor coefficients of the evaluated functions. This follows for powers by polynomial division, or for analytic functions by Cauchy integration on a fixed small circle.

#band[For every $j$-set one has
$ delta(S)>=s sum_(l<=j)w_l+c(S), $
with equality precisely when $r_j (S)!=0$.]

Indeed every other minor has the same contact lower bound after the row factors are removed. Its total row weight is strictly higher. This proves the claim, allowing arbitrary coincidences and vanishing minors.

== One exchange
Let $S=J i,T=J k$ give equality with $abs(J)=j-1$. Use the same order on $J$ in the two determinants, then append the distinguished column. Since $c$ is a sum of nonnegative pair contributions,
$ gamma_J>=s(w_(j+1)-w_j)+c_(i k)>0. $
Here $j<n$. The coefficient in the test on $J i k$ with $i$ first and $k$ second is
$ r_j (T) slash r_j (S). $
To see this take the first $j$ original rows and expand their determinant on $J$ and a variable last label along that column. Divide by $t^(delta(J))$. This is an integral combination of rows, zero on $J$, attaining both coordinate minima of page~239 of the foundation paper. Their normalized ratio is the stated one, hence also the coefficient by page~244 there.

#pagebreak()
#tag[237   /   RECONSTRUCTION IN THE PLANE]
= Recovering positions and tangents
First suppose there are at least two distinct limiting $Y$ coordinates. Compare two possible families with the same observations. The nonzero $r_2$ on pairs of distinct centers are ordinary differences of $Y$. All are comparable by exchanges since any two bases of a matrix are connected by basis exchanges. They give $Y$ up to a common affine change. In a cluster with nonhorizontal tangent the leading coefficient of an internal $Y$ difference at order $c_(i j)$ is obtained in the same units by comparing with a pair to a different $Y$ center. Zero in this test recognizes a horizontal tangent.

The $r_3$ on distinct centers are affine area determinants in coordinates $(Y,X)$. If the centers span the plane, these nonzero determinants are connected by the same exchange argument. They give the row $X$ up to scaling and addition of $1,Y$ combinations, by taking one base triangle. In the collinear case subtract a linear function of $Y$ so the centers have $X=0$.

#band[The common ambiguity is a triangular affine change
$ Y mapsto d Y+e, quad X mapsto a X+b Y+c, quad a d!=0. $]

For an internal pair $i,j$ at a center $P$ and a label at another center $Q$, the determinant in that order is
$ r_3 (i,j,k)=theta_Y (X_Q-X_P)-theta_X (Y_Q-Y_P), $
where $theta=[t^(c_(i j))]((Y_j,X_j)-(Y_i,X_i))$. In the spanning case every nonzero determinant of this form can be compared with a base triangle containing $i,k$. With $theta_Y$ known, any $Q$ at a different $Y$ recovers $theta_X$, including when the determinant vanishes.

If the centers are collinear, their $Y$ coordinates are pairwise distinct. Nonzero determinants for a given internal pair are connected by changing the outside label. For pairs at different centers compare $i,j,k$ and $i,k,l$ with $k,l$ the second pair. This puts all nonzero transverse components in common units. If none occur, the tangent lines are already known. This proves the assertion in every case.

#pagebreak()
#tag[238   /   ONE MORE COEFFICIENT]
= Reading the quadratic term of a graph
At a cluster of size at least three write the scaled critical graph for $F_X=0$ locally as
$ X=X_P+q_1 (Y-Y_P)+q_2 (Y-Y_P)^2+dots. $
The first coefficient specifies the tangent on page 237. For three labels at that center the confluent determinant on page 236 is
$ r_3 (i,j,k)=q_2 product_(alpha<beta) [t^(c_(alpha beta))](Y_beta-Y_alpha), $
in the order of those labels. The product is nonzero. If one other center lies off the tangent, the triple can be compared with a triple using that center and the first two labels. This recovers $q_2$ in the same affine coordinates. A zero is detected by the colength test alone.

#band[In particular two possible first polynomials can be compared in coordinates with identical positions, tangent lines and, wherever this argument applies, second coefficients.]

For the proof we will only require the second coefficient at clusters of length at least four. Page 241 excludes a possible alignment that could interfere with these measurements at lengths four and five.

== Distinct positions
In this case at most $n-2$ ratios choose $Y$. Fix a nonzero difference and compare all other positions to its first endpoint using the second endpoint as reference. A vanishing difference is already known. There is a base triangle since the full evaluation matrix is invertible by page 220. Fix the $X$ values there by a triangular affine change. Through a pair of its vertices with distinct $Y$ one area determinant comparison then determines each additional $X$. Thus $n-3$ more ratios suffice.

No slope in this reasoning presupposes distinct projections to $Y$ away from the base pair. One can also implement every step by comparing nonzero determinants and detecting zeros from the table. The remaining problem is whether different potentials in these triangular coordinates could give the same measurements. We first treat the case of clusters of size at most five.

#pagebreak()
#tag[239   /   RIGIDITY OF THE FIRST POLYNOMIAL]
= A five-dimensional space of differences
Let $F$ be the first limiting polynomial. Let $L$ be a second one brought into the coordinates of $F$ by page 237. Thus $L$ still has weight at most $D$. Assume at least two distinct $Y$ coordinates and local lengths at most five. At lengths four and five use the matching quadratic coefficients on page 238, justified on page 241. Write $I$ for the gradient ideal of $F$.

#band[At every common position $P$ one has $L-F in frak(m)_P I_P$ in the local analytic ring.]

The critical values agree there. For a simple point use $I_P=frak(m)_P$. At a multiple point choose a direction transverse to the common kernel as first variable and write $z$ for the parameter along the kernel. In the cases requiring quadratic agreement take the first variable in the $X$ direction. Solving out the first derivative gives a graph $x=g(z)$ for $F$, and $x=h(z)$ for $L$, in coordinates centered at the position. The two functions are sums of their residual functions and a unit times the square of the difference from their respective graphs.

The residual functions differ by order at least $m+1$ at length $m$. By the common tangent we have $g-h=O(z^2)$, improved to $O(z^3)$ for $m=4,5$. Thus $L-F$ lies in
$ (x-g,z)(x-g,z^m)=frak(m)_P I_P. $
This proves the assertion, valid also at a horizontal tangent of length two.

== Global membership
The finite algebra is a product of the local algebras after complexification, and all support points are real. Hence $L-F in I$. Reduction with the highest weighted parts on page 220 uses multipliers of weights at most $u$ and $v$ for $F_X,F_Y$, respectively. The remainder is zero by independence of the basis. Since $v<u<2v$, this gives
$ L-F=V dot nabla F, quad V=(a X+b Y+c,d Y+e). $
The two partials minimally generate the local ideal at every position, since it has finite colength in the plane. Thus the local assertion says exactly that $V(P)=0$ at all these positions.

#pagebreak()
#tag[240   /   COLLINEAR SUPPORT]
= When an affine field can remain
If the centers span the plane, the vector field on page 239 is zero. If the centers are collinear they lie on a graph $X=ell(Y)$ since at least two have different $Y$. The only possible nonzero field is a constant multiple of $(X-ell(Y),0)$.

At a multiple point let $T$ span the common Hessian kernel. Differentiate the gradient of $L-F=V dot nabla F$ along $T$ at the center. The two terms involving $V(P)$ and $(D^2 F)T$ vanish. The left side also vanishes. Consequently
$ (D^2 F)(D V)T=0. $
If $V$ is nonzero, every such tangent is therefore parallel to the line or horizontal.

#band[Then $ell^2+A$ has a double zero at every multiple point, in addition to its zeros at all simple points.]

For tangency to the line use differentiation of $F_X$. For a horizontal kernel one has $X=A'=0$. These zeros exceed the degree bound. Indeed their count is at least four unless there are only two positions, one simple and one multiple. In that case $n<=6$ under the length bound, so the degree bound is two. Hence $A=-ell^2$.

If $ell$ is nonzero as a polynomial, consider the opposite branch $X=-ell(Y)$. The restriction of $F_Y$ to it has degree three at $E_6$ and four at $E_8$, with nonzero highest coefficient. The case $E_7$ is already impossible from $deg A=3$. All roots would have to be at the intersection of the two lines. There $X=A'=P'=0$, so $P''!=0$ by the corank condition. The root is simple, a contradiction.

== The remaining symmetry
For $ell=0$ the field only changes the coefficient of $X^3$. An extra constant rescaling of $X$ restores equality without moving any center or changing $Y$. When two first polynomials in the normal forms of page 220 agree after a triangular change, comparing the cubic and the coefficient of $X^2$ fixes the first coordinate. The leading and next pure powers of $Y$, or of $A$ in type $E_7$, fix the second one up to the reflection at $E_6$. This is the symmetry on page 222.

#pagebreak()
#tag[241   /   AVAILABILITY OF THE QUADRATIC COEFFICIENT]
= A line tangent at a large cluster
We justify the comparison used on page 239. Suppose a cluster of length at least four has all other centers on its tangent. Keep at least two distinct $Y$ coordinates. Make an affine substitution $z=X-ell(Y)$ for the line and translate and rescale $Y$ so the large cluster is at zero. The polynomial has the form
$ F=k z^3/3+L(Y)z^2+U(Y)z+R(Y), $
where $L$ is affine, $L(0)!=0$, and $deg U<=3$. We have $U=O(Y^2)$ by tangency. The critical graph has $z=O(Y^2)$, so the restriction $R$ is constant through degree three. Also $R'$ vanishes at every other center. It cannot be identically zero since some first heights differ.

This excludes $E_6,E_7$ by $deg R<=4$. At $E_8$ there are just two positions. Take the second at one, so $R'$ is a nonzero multiple of $Y^3 (Y-1)$. Now $U$ is a multiple of $Y^2 (Y-1)$, necessarily nonzero since the quartic of $R$ must cancel on the critical graph. Rescale the polynomial and $z$ to make both multiples one.

#band[If both lengths are at least two, this configuration is impossible.]

Substitution of the critical graph at either point with $L$ nonzero gives the residual function
$ R-U^2/(4L)-k U^3/(24 L^3)-k^2 U^4/(64 L^5)+O(U^5). $
This follows by solving $2L z+k z^2+U=0$ at $z=0$. Cancellation at zero forces $L(0)=-1$. At one, the Hessian determinant must vanish. Since $R''(1)=U'(1)=1$, this forces $L(1)=1/2$.

The residual coefficient of $Y^5$ at zero is now $3/40$, so the length there is four. The other length must be four as well. But its cubic and quartic coefficients in $Y-1$ are
$ 1/2-k/3, quad -k^2/2+k-3/4. $
They cannot vanish together. This proves the assertion, in particular excluding the alignment at lengths four and five when all lengths are at most five.

#pagebreak()
#tag[242   /   THE HIGHEST LOCAL LENGTHS]
= Normalizing a long univariate cluster
Continue with at least two distinct $Y$ coordinates. A curvilinear cluster of length at least six is possible here only in $E_7$ or $E_8$. Call it $P$. Use $w=X_P!=0$ and write $z=Y-Y_P$. Introduce $d,e,f$ by
$ U(z)=-A(Y)/w^2=1+2d z+(d^2+2e)z^2+2(f+d e) z^3. $
Thus $X slash w=sqrt(U)=1+d z+e z^2+f z^3+dots$ on the critical graph. Put $Q=P_0'(Y) slash w^3$ where $P_0$ denotes the pure polynomial called $P$ on page 220.

#band[At length $m$ the difference $Q-sqrt(U) U'$ has order $m$.]

This is the remaining critical equation. The coefficients of $sqrt(U)U'$ at degrees four, five and six are, respectively,
$ 5e(d e+2 f), quad -2(e^3-3f^2), quad -7f(d f+e^2). $
They follow by squaring the series for the graph. Thus $e^3=3f^2$ in all these cases. Neither $e$ nor $f$ vanishes, since otherwise $U$ would be a square of a linear polynomial and the displayed difference would vanish identically.

At $E_7$ the polynomial $Q$ is cubic or lower. Thus $f=-d e/2$ and $e=3d^2/4$. At $E_8$ and length seven use $d f+e^2=0$, giving $e=d^2/3$, $f=-d^3/9$. In both situations the shape is unique after rescaling $z$ to make $d=1$. In the rescaled variable use the derivative of $P_0 slash w^3$ in that variable for $Q$.

Indeed $U$ and the truncation $Q$ determine $F$ up to an additive constant, the factor $w^3$ and a triangular change. The unique remaining point is simple. The two distinct first heights fix the factor and the constant. The real normal form comparison on page 240 applies. As the two centers have different $Y$, their labels fix the orientation of $Y$ as well.

#pagebreak()
#tag[243   /   SIX AT ONE POSITION IN RANK EIGHT]
= Two simple points or a double point
For $E_8$ with $m=6$ rescale the coordinate $z$ on page 242 by $f slash e$, so that $e=f=3$. Denote the new $d$ by $k$. Then
$ U=1+2k z+(k^2+6)z^2+6(k+1)z^3, $
and $Q$ is the quartic truncation of $sqrt(U)U'$. The elimination polynomial in these coordinates is
$ Q^2-U(U')^2=z^6 R_2 (z), $
$ R_2 (z)=&2025(k+2)^2 z^2+216(k^3+3k^2+8k+21) z \
 &+252 k(k+3). $
Here $k!=-2$ by the nonzero quartic coefficient. Page 241 and its proof show that a center off the tangent is available. With three centers the bound on $deg R'$ there already gives this. Thus page 238 applies.

== Two simple points
Match the quadratic graphs as on page 239. There $L-F$ now vanishes to order at least six on the graph of $F$ at the large cluster, so belongs to $I$, enough for the vector field formula. The field vanishes at both simple points. At the large cluster its value is tangent since $nabla(L-F)=0$ there.

If the simple points have different $Y$, the second component of the field is zero everywhere. Thus it also vanishes at the large cluster, whose tangent is nonhorizontal. Apply the argument on page 240. Its degree count here uses three centers including a multiple point.

Otherwise the field has a constant direction, being a constant vector times $Y-Y_0$ where $Y_0$ is the shared coordinate of the simple points. On $X=g(Y)$ at the large cluster the gradient of $L-F$ vanishes to order at least three by the matching graphs. The first component in the differentiated field formula gives
$ 2g(Y)(V_X-g'(Y)V_Y)=O((Y-Y_P)^3), $
where subscripts on $V$ indicate its components. Since $Y_P!=Y_0$ and $g$ has nonzero quadratic coefficient, a nonzero constant direction is impossible. The field is again zero.

#pagebreak()
#tag[244   /   THE REMAINING DOUBLE POINT]
= A quartic separating the shapes
If the remaining center is double, $R_2$ on page 243 has a double root. Its discriminant is
$ 11664(2k+7)^2 B(k), quad B(k)=k^4-k^3-24k^2-36k+36. $
At $k=-7/2$ the root $b=14/45$ has $Q(b)=U'(b)=0$ and $U(b)=832/6075$. These give distinct simple points at the same projection, already treated. Thus $B(k)=0$. Write
$ b=-4(k^3+3k^2+8k+21) slash (75(k+2)^2). $
At all four roots of $B$ we have $b U'(b)!=0$.

== An observable quantity
Let $X=g(Y)$ be the graph at the large cluster, and $Q_0$ the other center. Put $Delta=Y_(Q_0)-Y_P$. Use the quantity
$ T=frac(X_(Q_0)-X_P-q_1 Delta,q_2 Delta^2), $
with the coefficients of page 238.
The denominator is nonzero. All triangular changes cancel, so pages 237–238 recover this number. In the coordinates of page 243,
$ T=(Q(b) slash U'(b)-1-k b) slash (3 b^2). $

#band[The four values of $T$ at the roots of $B$ are distinct. They are the roots of
$ 3T^4+30T^3-150T^2+100T-375=0. $]

For verification work modulo $B$ over the rationals. The denominator of $b$ and the elements $b,U'(b)$ have gcd one with $B$ after clearing denominators. Form the matrix of multiplication by the displayed expression for $T$ on $1,k,k^2,k^3$. Its characteristic polynomial is the displayed quartic divided by three, with gcd one with its derivative. This four-dimensional calculation is included in the checks on page 249.

Consequently the parameter $k$ is determined. As on page 242 there are only two centers. Their different heights fix the scalar and their positions fix the orientation. This finishes all cases with at least two different $Y$ coordinates.

#pagebreak()
#tag[245   /   A SINGLE PROJECTED POSITION]
= Two centers over one coordinate
Suppose now the limiting $Y$ coordinates all coincide. The two centers have $X=plus.minus w!=0$ and different heights. Write $z=Y-Y_0$ at this coordinate. Both $A'$ and $P'$ vanish there. Write
$ A=-w^2+a z^2+b z^3. $
If $A$ is constant, then $P'$ is a pure power with all its roots at this coordinate. This gives $3+3$ in $E_6$ or $4+4$ in $E_8$ with $Y_0=0$. The difference of heights fixes $abs(w)$ and the labels at the two centers. The lower height is at positive $X$.

Otherwise choose $w$ to refer to the larger cluster. Indeed the residual derivatives are $P'+A' X$ on the two branches. Their difference has order one or two, so the smaller length is at most two. The coefficients in $X A'$ on the branch at $w$, starting in degree one, are
$ 2a w, quad 3b w, quad -a^2 slash w, quad -5a b slash (2w), $
$ -(a^3+6b^2 w^2) slash (4w^3), quad -7a^2 b slash (8w^3). $

#band[The other possibilities are exactly $5+1$ at $E_6$ and $5+2$ at $E_7$.]

If $a!=0$ the two lengths must be one and $n-1$, since otherwise their sum is too small. At $E_7$ the fourth coefficient cannot cancel as $b=1$. At $E_8$ cancellation of the fourth requires $b!=0$ and the sixth then cannot cancel. At $E_6$ necessarily $b=0$, $Y_0=0$, $a^2=sigma w$ and $P'=sigma z^3-2a w z$.

If $a=0$ and $b!=0$ the lengths are two and $n-2$. A common linear term of $P'$ would prevent this. At $E_8$ the quartic coefficient cannot cancel. At $E_7$ we have $b=1$, $Y_0=0$ and $P'=-3w z^2$. The two first heights in each case fix $w$ with sign and the additive constant. We next resolve the remaining signs using the smaller observations.

#pagebreak()
#tag[246   /   ORIENTING THE CLUSTERS]
= The local order on the common projection
In each cluster on page 245 the limiting $X$ is nonzero, so $Y$ is a local coordinate. The original triple tests give the order of the actual $Y$ positions up to reversal within each cluster. The residual derivative in the scaled variable is an analytic unit times the product of the $m$ linear factors in this cluster. Its sign factor is the sign of the central coefficient of degree $m$ in that derivative.

Consequently at the leftmost point the sign of the second derivative is the sign factor times $(-1)^(m-1)$. It is positive exactly when the height increases to the next point. For even $m$ this comparison fixes the orientation if the factor is known. For odd $m$ it determines the factor even without an orientation. The residual indices in either order are determined by the adjacent comparisons. Add a negative direction exactly on the branch with $X<0$.

+ For $4+4$ both factors are positive. For $5+1$ the fifth coefficient on page 245 fixes the sign of $a$. A reversal in the large cluster is permitted by the central reflection.
+ For $3+3$ compare area determinants using two labels at the first center and one at the second, then one at the first and two at the second, keeping one label in each. The two nonzero determinants on page 236 are the corresponding leading $Y$ differences times the common $X$ gap up to the ordering signs. This fixes the relative orientation, leaving just the common reflection.

== Five and two in rank seven
The two-point order is fixed as above. At the large center the limiting graph is $X=w-Y^3 slash (2w)+dots$. Take four labels there, then exchange the fourth for a label at the other center. Use $r_4$ on page 236 with rows $1,Y,X,Y^2$. The first determinant is a fixed nonzero multiple of the six leading pair differences, by the cubic coefficient. The second is a fixed nonzero multiple of the three differences of the retained triple, by the gap to $-w$. Reversing the five-point order changes just the second sign.

The needed ratio sign would use five labels directly. Its complementary test uses four. All index parities were already determined above, so the identity on page~250 of the foundation paper gives the required sign from the smaller test. This fixes the last orientation.

#pagebreak()
#tag[247   /   FROM FIRST POSITIONS TO ENTIRE ARCS]
= Why the local inverses suffice
We have matched the first polynomials, after reflection if allowed. At different limiting $Y$ coordinates page 237 aligns the orders within all clusters of size at least three. Indeed a leading internal difference can be compared to a difference to another center. Both are dominated by the $Y$ coordinate on the original disk. Cases with only one limiting $Y$ were treated on page 246.

At each limiting position of local length $m$ take a miniversal base of the function germ, including the constant. The map from a neighborhood of the first polynomial in the family of page 220 to the product of these local bases is an analytic isomorphism of germs. Indeed analytic versality on page 21 gives the local maps. Their differentials are projection of the monomial variations to the respective critical algebras. The full algebra is the product of these algebras and those monomials are a basis. Apply the inverse function theorem.

== A real inverse in one variable
After splitting, the local bases can use the centered univariate polynomial with leading term $epsilon Z^(m+1)/(m+1)$, $epsilon=plus.minus 1$, and all terms through degree $m-1$. For $m>=3$ choose the coordinate increasing in $Y$ on the critical graph. Its order on the sheets is the one already determined. For $m=2$ the two heights themselves fix the order once the cubic sign is chosen. At $m=1$ there is just the height parameter.

On ordered simple real roots of the derivative with zero sum and an arbitrary constant, the ordered value map has invertible differential by polynomial evaluation. It is proper over the region of strict alternating adjacent comparisons specified by the sign. Indeed bounded values bound the positions by dilation. In a contrary normalized limit all critical values would be equal, forcing a pure power by counting multiplicities. Root collisions give adjacent ties. The source is connected and the target convex, so the map is one-to-one. Nonadjacent ties are allowed.

This recovers every local base parameter at each small positive time. Hence the scaled parameter germs agree, and undoing the scaling proves the theorem on page 233. The index is the sum of the known transverse index and the one-variable index. The fixed models of page 229 apply to these families as well. #h(1fr) □

#pagebreak()
#tag[248   /   INTERPOLATING THE FIRST POLYNOMIAL]
= From proof to linear equations
Assume two distinct first $Y$ coordinates occur and every local length is at most five. The reconstruction of the first polynomial can then be implemented by linear algebra after obtaining the ratios on pages 236–238.

Choose scales for the nonzero $r_2$ and $r_3$ separately. Use single exchanges starting from a minor with at least two different centers. Within a multiple cluster, internal edges with a nonzero tangent component can be changed one endpoint at a time. This gives the links between different internal pairs in the collinear argument on page 237. At least one nonzero area involving two centers exists. Otherwise all centers and all tangents are on one line, excluded by the line argument on page 240, including its horizontal double-line case.

Using one representative per center, take $i,j$ at different $Y$. Set $Y_i=X_i=X_j=0$. For the other coordinates use
$ Y_k=r_2 (i,k), quad X_k=r_3 (i,j,k) slash Y_j. $
These choices are compatible because the scaling of the $X$ row remains free after fixing the units of $Y$. Form a parametrized polynomial graph $b(z)$ at each cluster of length $m$, with Taylor terms through degree $l=floor(m/2)$. Use the position alone at a simple point, the tangent at length two or three and also the quadratic term at four or five. At a horizontal length-two point use $X$ as parameter.

#band[For the unknown polynomial $L$ of weight at most $D$, impose
$ L(b(z)) equiv H_i (0) mod z^(m+1), quad
 nabla L(b(z)) equiv 0 mod z^(l+1). $]

The true polynomial satisfies these equations by the critical graph expansion. For any solution, comparison with the exact graph leaves the first congruence unchanged, since the displacement and gradient both have order at least $l+1$ and $2l+2>=m+1$. Thus its difference from the true polynomial is in the local ideal on page 239. The Hessian still kills the required tangent. Pages 239–240 therefore prove uniqueness, with only the free cubic on the double line, which can be set to $X^3/3$. This interpolation does not require guessing the normalizing triangular change.

#pagebreak()
#tag[249   /   AN EXAMPLE AND CHECKS]
= A five-label sign from four labels
In rank seven take $s=1$ and give the polynomial on the scaled disk by
$ F_t=X^3/3-X+(X-1)B, quad B=Y^3-147t^2 Y-286t^3. $
The two derivatives give $X^2=1-B$ and $(X-1)(Y^2-49t^2)=0$. The first cluster has $X$ tending to one and $Y slash t$ in the order
$ -11,-7,-2,7,13. $
Use labels 1 through 5 in that order. The second cluster has $X$ tending to negative one and $Y slash t=-7,7$ on labels 6 and 7. On the original disk the full colength is $28+10+1=39$ by page 234. The indices in this label order are $1,0,1,0,1,1,2$, by the two Hessian entries on $Y=plus.minus 7t$ and the negative determinant on $X=1$.

For the distinguished pair $4,6$ consider $J={1,2,3}$ and $K={5,7}$. With the determinant orientations of page 236 the coefficient on $J$ is
$ frac(r_4 (1,2,3,6),r_4 (1,2,3,4))=frac(4,18 dot 14 dot 9)=1/567. $
Indeed the cubic graph coefficient is $-1/2$ and the $X$ gap is $-2$. The complementary coefficient is
$ frac(r_3 (5,7,6),r_3 (5,7,4))=7/3. $
Its positive sign and the opposite index parities determine the first sign. Three of the labels have the identical height $-2/3$ in scaled units.

== Reproduction
#raw("invariants/lab/exceptional_coefficients.py") implements the test, position recovery and rational interpolation on page 248. The remaining normalizations and local inverses are mathematical arguments. #raw("check_exceptional_coefficients.py") checks the computations on pages 241–245 symbolically, both ratios here by exact series, 15 product configurations and five polynomial interpolations. One interpolation splits a length-four cluster. Newton lifting after scaling the local roots gives precision 44 in that example, beyond its full minor order 36. Sign-only recovery of the whole class outside the boxes of page 219 is not asserted.

#pagebreak()
#part[XIX   /   The full exceptional inverse][250   /   ALL REAL ANALYTIC ARCS]
= The number of labels for the full inverse <exceptional-full>
Keep the observation model of page 233. Both the scalar readings and the numerical coefficient queries now have a size cutoff. Each coefficient query uses the two entries in the positive test of page 211, allowing signs and recording the successful value. Fix the central type and nonsingular quadratic data. All critical points in the collision are simple and real on the specified side. Allow a common finite ramification.

#band[*Exceptional recovery theorem for arbitrary height germs.* The labelled heights and the observations through *four labels* recover all Morse indices. Four are necessary in each type. For the entire real right class the following bounds are sharp.
#table(columns:(1fr,1fr,1fr,1fr),stroke:none,inset:4pt,
 [Central type],[$E_6^(plus.minus)$],[$E_7$],[$E_8$],
 [Labels],[4],[4],[5])
In rank eight at most one extra *sign* on five labels is needed after the four-label data. This can happen only at a $D_7$ point of the first rescaling.]

These are bounds for the original order. The probes do not act on an auxiliary family chosen by the decoder. No assumptions on leading coefficients or contact orders are required. Labels at identical height germs are retained. In rank six the simpler sign-only result for the indices is on page 230.

== Where the additional sign occurs
A right symmetry of a smaller critical point may no longer extend to a symmetry of the original central germ. At a $D_7$ point the short coordinate can first appear in a determinant of four rows. Comparing this determinant with another one requires a fifth label. The sharp example has identical scalar readings even when all separate stationary orders are supplied.

Pages 267–271 give the lower bound for indices, even with identical integral triples and all separate stationary scalar tables. We will compare two possible arcs giving the same observations. The argument through the first rescaling on pages 234–238 will be used repeatedly. The following pages justify its use on smaller clusters and resolve the points of corank two left open there.

#pagebreak()
#tag[251   /   SUCCESSIVE RESCALINGS]
= Which order is being measured?
At a step of the proof take an exceptional germ with its local labelled heights, in the analytic normal form of page 220. Use page 234 to rescale it at the first separation of these heights. Denote the resulting critical coordinates by $(X,Y)$, its limiting polynomial by $F$, and the scaled heights by $H_i$. Write $B$ for the scaled critical order.

#band[On these labels the *original projected order* has generators
$ t^b hat(X), quad t^a hat(Y), quad 0<a<b<2a, $
where $(hat(X),hat(Y))$ are analytic functions of $(X,Y,t)$ reducing to $(X,Y)$ at $t=0$. The exponents $a,b$ are known.]

Initially this holds with $a=s v,b=s u$ as on page 234. Constants in the generators can be subtracted freely. The ambient order is preserved by analytic changes of state and by eliminating nonsingular quadratic directions.

Suppose an exceptional point remains at a center of $F$. Express $hat(X),hat(Y)$ near this center in local exceptional normal form coordinates $x',y'$ over the parameter. The ordinary cubic at every such center is $X^3/3$ in translated coordinates. Thus the linear part of $hat(X)$ at the center is a nonzero multiple of $x'$, and that of $hat(Y)$ has nonzero $y'$ coefficient. This also follows directly from the list on page 253.

Subtract a multiple of $t^a hat(Y)$ from $t^b hat(X)$ to remove the entire linear $y'$ term over the disk. The multiplier is divisible by $t^(b-a)$. Divide both generators by appropriate units to normalize the two diagonal entries. After the next rescaling the new exponents are
$ a+s'v', quad b+s'u', $
using the next weights and height scale. Since $v'<u'<2v'$, every higher term, and the $x'$ term in the second coordinate, disappears in the normalized reductions. This proves the assertion inductively. In particular these reductions are identities on the whole scaled algebra at zero, including its nilpotent elements.

#pagebreak()
#tag[252   /   DETECTING THE REMAINING TYPE]
= A test using only pairs and heights
Use original colengths throughout. To find the centers, use page 234 with $a$ from page 251 in place of $s v$. For a nonsingleton cluster $C$ of length $m$ put
$ g=min_(i!=j in C) nu(H_i-H_j), quad
 l=min_(i!=j in C) delta(i j)-a. $
Let $d$ be the least order of an internal position difference in scaled coordinates, taking the lesser of the two coordinate orders. Then $d<=l$.

#band[At $m=2$ the point has type $A_2$. For $m>=3$ the following tests are disjoint and exhaustive.
#table(columns:(23%,28%,49%),stroke:none,inset:4pt,
 [Type],[Length],[Test],
 [$A_m$],[$m>=3$],[$g=(m+1)l$],
 [$D_4$],[$m=4$],[$g<=3l$],
 [$D_m$],[$m>=5$],[$g=(m-1)l$],
 [$E_6,E_7$],[$m=6,7$ resp.],[$g<=(4 " or " 9/2)l$, respectively.])]

Indeed the tests use only $m<=n-1$ at each step. A remaining point cannot be the sole position by the first height separation. Page 95 gives the possible types. At $A_m$ use the coordinate $Y$ on page 235, so $l=d$. Integrate the residual derivative over the largest adjacent gap. Its absolute value on the middle third is comparable to the product of the distances to the positions. Each has order $d$ there. This gives $g=(m+1)d$, with the lower bound on order for every gap immediate by integration.

At $D_4$ use page 55, giving $g=3d$. At an exceptional point rescale once more by its own weights. Boundedness of those coordinates gives $d>=v' g slash D'$, enough for the last row. At $D_m$ with $m>=5$, the largest differences point along the double line of the cubic, which has a nonzero $Y$ component. Thus $l=d$ and the remaining test follows by the rescaling on page 253. In particular one can use the curvilinear proof without computing the full colength.

#pagebreak()
#tag[253   /   THE SPECIAL CUBIC]
= Locating the points of corank two
At such a point we have $X=0$ and $A=A'=P'=P''=0$ at its $Y$ coordinate. For nonzero $A$ there is at most one since $deg A<=3$. If $A$ vanishes identically, use the double roots of $P'$ of degree three or four. In degree four there could be two double roots. We address that case separately below.

Translate the point to the origin. Its cubic is
$ X^3/3+alpha X Y^2+beta Y^3/3. $
It has three distinct lines if $4 alpha^3+beta^2!=0$, giving $D_4$. For a double line $alpha=-w^2,beta=2w^3$ with $w!=0$, and the repeated line is $X=w Y$. A triple line is $X=0$ and gives an exceptional point. Every other center has $Y!=0$, since the only point over zero is the origin.

== The largest differences at a double line
Apply page 193 locally with coordinates $U,V$, with $U$ along the double line. After removing one height, rescale with weights $2,m-2$ and degree $2m-2$, using the height exponent $g$. The parameters stay bounded by page 194, hence so do the critical points. At least two limiting $U$ positions differ. Indeed their monic polynomial has zero linear coefficient, so a single position would force all to be zero. Then the pole parameter and all the nonconstant lower coefficients vanish, contrary to height separation. Thus $d=g slash (m-1)$ and all differences of this order point along the repeated line.

== When two such centers occur
If there are two points of corank two the rank is eight, $A=0$ and $P'$ has exactly two double roots. Both points have type $D_4$ and the entire first polynomial is a sum in separate variables. The arguments on pages 254–257 will also be used for this case. In particular the method for a local cubic only needs one exterior label at a different $Y$, which each of the two clusters supplies.

#pagebreak()
#tag[254   /   A COMPARISON ACROSS CLUSTERS]
= Measuring a scaled difference
We specify which parts of the earlier proof work under page 251. In increasing weight the first four monomials of the original generators are
$ 1, quad t^a hat(Y), quad t^b hat(X), quad t^(2a) hat(Y)^2. $
Every other monomial has weight strictly above $2a$. In a minor on at most four labels, remove the row factors. The remaining rows are functions on the scaled critical order, and their reductions are the indicated ordinary monomials in $X,Y$.

One may therefore use pages 236–238 unchanged with weights $0,a,b,2a$ when every repeated position in the selected columns is curvilinear. For determinant comparisons the same must hold on the union. This recovers the center configuration, including one representative for each corank-two point. The tangent and quadratic comparisons at all other centers still hold when the required off-tangent center exists.

== An internal pair at a center of corank two
Let $i,j$ be labels there and $q$ one exterior label with limiting $Y$ different. Let $d_(i j)$ be the lesser of the two position contacts in scaled units. Then
#band[$ d_(i j)=min(delta(i j)-a, delta(i j q)-a-b). $]
In fact, let $(theta_Y,theta_X)$ be the leading difference at that order, in coordinates $(Y,X)$, and let $R=(R_Y,R_X)$ be the limiting chord from the center to $q$. Equality in the first term holds if $theta_Y!=0$ and in the second if
$ theta_Y R_X-theta_X R_Y!=0. $
These are also necessary by the strict weights. At least one holds.

When the first equality holds, the coefficient on the triple comparing $j,q$ after $i$ gives $theta_Y slash R_Y$ by taking the reciprocal. The conditional difference is positive since $b>a$. Thus after fixing the first $Y$ coordinates we know the $Y$ component of every leading difference, including zero. This conclusion applies at arbitrary internal contact orders, because analytic coordinate corrections divisible by $t$ change a difference of order $d_(i j)$ only above that order.

#pagebreak()
#tag[255   /   COMPARING DIRECTIONS]
= Reading the repeated line
For two incident pairs at the same center $P$ compare the area determinants on $i,j,q$ and $i,k,q$ of page 254. When both attain their lower bounds, the ratio of the displayed transverse components is available on four labels. Indeed on the union the normalized determinant has order at least $d_(i j)+d_(i k)$, by subtracting the column at $i$ from both other internal columns. The resulting lower bound on the conditional difference is $2a-b>0$.

#band[At a $D_m$ point, $m>=5$, we recover the repeated line of its cubic together with the exterior positions, up to the same triangular change. We can then tell exactly which internal leading differences point along this line.]

Take a pair at the least contact. Its direction is the repeated line by page 253. If the centers span the plane, calibrate its area with $q$ against a triangle of centers through $P,q$, using one exchange. This works also when the area is zero by the colength test. When the centers are collinear the repeated line can be compared to their line by testing for zero. Any transverse slope may be set to a fixed nonzero number by rescaling the remaining coordinate. If an exterior multiple point is used to fix the transverse scale, compare the triangles $i,j,q$ and $i,q,q'$ at that point. The same exchange bound holds, subtracting at $i$ and at $q$.

There is an exterior $q$ off the repeated line, as the calculation on page 258 shows. For every internal pair based at $i$ take $k$ at least contact with $i$, obtainable by the ultrametric inequality. Use this $q$ for the two areas in the first paragraph. The value of $theta_Y$ and the relative area determine whether the given direction agrees with the repeated line. In particular, for two possible families with the same calibrated first polynomial, a nonzero $theta_Y$ has a fixed sign in these coordinates.

== Which coordinates need to be calibrated?
For a cubic with three distinct lines we only need the $Y$ components on page 254. At a triple line we use that same information to orient a smaller exceptional inverse. The following arguments give the calibrations without choosing a symmetry independently at each center.

#pagebreak()
#tag[256   /   A FOUR-POINT CLUSTER]
= Rigidity at a cubic with distinct lines
Suppose first there is just one $D_4$ point of the first polynomial. Match the exterior positions and the graph coefficients as on pages 237–238. These use at most one label at the $D_4$ point. A quadratic graph term is needed only at an exterior cluster of length four. Page 241 still excludes alignment there, since its argument at the second position used only singularity of the Hessian before the nonzero cross term forced corank one.

In the notation of page 239, $L-F$ vanishes through degree two at the $D_4$ position. Every series of order at least three belongs to the maximal ideal times the local gradient ideal there by page 51. Consequently the same affine field argument applies. The field vanishes at every center.

In the collinear case use page 240 at the curvilinear centers. At the $D_4$ point the restriction of $F_X$ to any line through it has a double zero. This gives the same degree contradiction unless $A=-ell^2$. If $ell$ is nonzero the opposite branch must have all its roots at the intersection. Here the intersection is the $D_4$ point, where the order on that branch is exactly two, since the two quadratic parts have no common direction. This is less than the degree of the restricted equation. Thus only the same harmless pure cube rescaling on page 240 remains.

If there are two $D_4$ points, page 253 gives the product form directly. In rank eight the missing cubic in $P'$ makes the two roots opposite. Write $P'=(Y^2-c^2)^2$ for $c>0$. The two heights order these roots by monotonicity and determine $c$ by their difference, a positive constant times $c^5$. Thus again the first polynomial and the orientation are fixed up to the original allowed symmetry.

#band[The local inverse at each $D_4$ point needs both a choice of index list and a choice of coordinates in its miniversal base.]

A local right equivalence need not extend to the original exceptional germ. Even with the first polynomial fixed we will need to show equality of the local base parameters in the *same* charts.

#pagebreak()
#tag[257   /   ORIENTING THE LOCAL CUBIC]
= The index list and the local symmetry
Restrict the scaled order $B$ to the four labels. On any triple the three rows $1,hat(Y),hat(X)$ are a basis of the projected scaled order. Indeed in the special local algebra the kernel of a triple projection has dimension one, hence is the socle, the square of the maximal ideal by page 51. Reduction gives the claim.

Thus for a triple $T$ the original colength is $a+b+delta_B (T)$. On the four-set and on pairs the corresponding lower bounds add $3a+b$ and $a$ to the scaled colengths. In particular a complementary test with a common pair has conditional difference at least $2a-b$ plus the scaled one. The ratio of the leading triple minors is measured by the original four-label test and gives the same sign as the scaled test by cofactor expansion. By the trace dual identity with empty complementary set, this gives every relative Hessian determinant sign inside the cluster.

The three lists on page 50 are distinct under relative parity. Hence all indices are recovered even with ties. Weight scalings on the positive side and the state changes preserve these indices.

== Fixing the parameters
Use a common local chart as on page 51. For the same labelled heights and indices, the two resulting cubics at each small positive parameter are related by an affine transformation respecting the labels. This follows from pages 52–53. At ties the equal saddle coefficients in the affine relation are interchangeable. For a parallelogram the determinant signs fix the opposite pairs and the actual values fix the coefficients on the square.

The linear part preserves the fixed homogeneous cubic, hence belongs to a finite group by permutation of its three distinct complex lines. It is constant since three labelled points determine the affine map continuously. The leading differences at *all* contacts span the plane. Otherwise at the first cubic rescaling of page 55 the limiting points would lie on a line, with every multiple point tangent to it by subtracting the equations on a converging pair. There are at least two positions. Both quadratic derivatives would thus have at least three zeros on that line with multiplicity, impossible.

By page 254 the linear part therefore preserves the differential of $Y$. In the original translated coordinates the $X^3$ and $X^2Y$ coefficients force it to be the identity. Translation must also vanish since the two quadratic partials and the quadratic base direction are independent. The two local parameters agree.

#pagebreak()
#tag[258   /   THE DOUBLE LINE]
= A small linear system from the exterior
Consider a center of type $D_m$, $m>=5$. No other center has corank two. Translate this position to zero, subtract its height and straighten the double line to $Z=0$ by a triangular change. From page 220 the exact first polynomial in these coordinates is
$ F=k Z^3/3+L Z^2 Y+B Z Y^3+R Y^4+T Y^5, quad k L !=0. $
Indeed the cubic is as on page 253 and there are no other terms. For $E_6$ we have $B=T=0$, for $E_7$ we have $B!=0,T=0$, and for $E_8$ we have $T!=0$. The graph solving $F_Z=0$ along the long axis starts at $Z=-B Y^2 slash (2L)$. On it the terms through degree six are
$ R Y^4+(T-B^2 slash (4L))Y^5-k B^3 Y^6 slash (24L^3). $
By page 94 the first degree is $m-1$.

== Away from zero
Use $z=Z slash Y$ at exterior points. The two critical equations become
$ k z^2+2L z+B Y=0, quad
 L z^2+3B z Y+4R Y+5T Y^2=0. $
A point on $Z=0$ requires $B=0$ and can only be the simple point $Y=-4R slash (5T)!=0$. If it were the only exterior point, the local length would be seven, requiring $R=0$. This proves the off-line assertion on page 255.

#band[With exterior length at least two the first equation determines $(k,L,B)$ up to common scale from positions and, if needed, a tangent.]

For $B!=0$, the first equation writes $Y$ as a quadratic in $z$. Distinct positions give distinct nonzero $z$, and at a multiple point $z$ is a local coordinate on that graph. Division by $z$ gives the line $Y slash z$ as an affine function of $z$. For $B=0$, an axial point and an off-axis point give independent rows. If all are off-axis, $z$ is the same nonzero constant. Two different $Y$ coordinates or a nonzero tangent along this line supply independent rows in that case too.

#pagebreak()
#tag[259   /   FIXING THE SCALE]
= From the exterior to the first polynomial
Continue with exterior length at least two. Once the ratio on page 258 is determined, two possible polynomials differ, after proportional scaling, only by $R'Y^4+T'Y^5$. Two distinct exterior $Y$ positions force both coefficients to vanish by differentiation. So does a single multiple position with a nonhorizontal tangent. A horizontal Hessian kernel at an exterior point is impossible, since $A$ in the original coordinates has no further multiple root. The tangents used here are available by pages 237 and 254.

In these cases the nonzero height difference from the central position to some exterior position fixes the common scale. If there are distinct positions at just one exterior $Y$, their heights differ. Their difference first fixes the scale. Now the value and derivative of $R'Y^4+T'Y^5$ at that nonzero $Y$ force both coefficients to vanish.

== Just one exterior label
The point is off the double line, with $z=Z slash Y!=0$ there. The following cases exhaust the possibilities by length.
+ At $E_6$ the length at zero is five. Here $B=T=0$ and the two equations determine $k slash L$ and $R slash L$.
+ At $E_7$ the length is six, so $R=T=0$. The second equation determines $B slash L$ and the first gives $k slash L$.
+ At $E_8$ the length is seven. Here $R=0$, $T=B^2 slash (4L)$ and $B!=0$. At the exterior point put $r=B Y^2 slash (L Z)$. Then
$ 1+3r+5r^2/4=0. $
The root $-2$ would give $k=0$ in the first equation. Thus $r=-2/5$, which determines the remaining ratios.

#band[In the last case the exterior point satisfies $Z=-5B Y^2 slash (2L)$. It lies off the quadratic graph $Z=-B Y^2 slash (2L)$ determined at zero.]

Again the height gap fixes the scale. We now have the first polynomial in all double-line cases, including its normal form symmetry as on page 240. Its local height inverse must still be placed in these coordinates.

#pagebreak()
#tag[260   /   PLACING A SMALLER D TYPE]
= The long coordinate and the Morse indices
Fix the same local chart for the two arcs being compared. At the double line write the local normal form of page 193 as
$ U V^2-2beta V+P(U). $
The differential of $U$ at zero is a positive multiple of $k Z/3+L Y$ from page 258 and that of $V$ is a nonzero multiple of $Z$. This follows by matching the cubic. The sign of the local $D_m$ form is fixed.

For differences of the points use page 255 to distinguish the edges parallel to the double line at their leading order. These are precisely the nonexceptional edges on page 212, since all analytic changes act on the leading differences by their derivatives at the center. On these edges the $Y$ component fixes the orientation of $U$, including its absolute sign, because the sign of $L$ is fixed. The absolute comparison here is within the common chart.

#band[Thus the exterior order in the local inverse of pages 212–214 is known in its correct direction. No additional sign is needed for the labelled indices, even in odd rank.]

Indeed retain one label from the exceptional block, if present, and order the retained set by the ordinary comparisons just obtained. Inside the block the height order and the inequalities on page 213 determine the two saddles and any additional position. When the block is empty use page 199. A vertical pair can be interchanged. This gives the index list by page 193, and by page 203 determines $P$ and $beta^2$ in the local chart. Thus at most the choice between $beta$ and $-beta$ remains.

If $beta=0$ there is no choice. For $beta!=0$ the $U$ positions for the two choices coincide label by label, even with nonadjacent height ties, by the ordering argument and the unique cell inverse. The $V$ positions are $beta slash U$. If an exceptional edge exists, its leading $V$ component is nonzero. Since both coefficients in the linear expression for $Y$ in $U,V$ are nonzero, reflection of $V$ changes the leading $Y$ component of that edge. Page 254 detects the change even when one of the two components being compared is zero.

#pagebreak()
#tag[261   /   THE TRANSVERSE COORDINATE]
= When every leading edge is horizontal
Assume $beta!=0$ and all first differences of $V$ in $U$ vanish in the residue field. Take the largest depths of $U$ as on page 212, in order
$ D,D,C,w_4,dots,w_m, quad nu(beta)=D+T, quad
 2T=C+sum_(i>=4) w_i. $
Here $D$ denotes a position depth. The comparison of the two local charts has reduced to reversing $V$. Every original scaled coordinate is analytic in $U,V,t$ on the cluster, by page 251 and the local chart. The reductions of these functions at zero parameter are fixed for both arcs.

For $j$ labels the divided difference of order $j-1$ of $V=beta slash U$ is
$ W=(-1)^(j-1) beta slash product_(i=1)^j U_i. $
Take the first three positions in depth order. Then $nu(W)=T-D-C$. It is negative for $m=5$ and at most zero for $m=6$. At $m=7$ it may be positive. In that case all second differences vanish on reduction. Take the four deepest positions instead. Now
$ nu(W)=T-D-C-w_4<0 $
by $2T<=C+4w_4$ and $w_4<=C<=D$.

== A divided difference rule
In the selected set of size $j=3$ or 4 all lower divided differences of $V$ vanish at the center. Denote the divided difference on this whole set by brackets. For any analytic function $f(U,V,t)$ we have
#band[$ f[1,dots,j]=(f_V (0)+o(1)) W + [U^(j-1)] f(U,0,0)+o(1). $]
Here $o(1)$ means positive order. To see this, interpolate $V$ by a polynomial $p$ on the first $j-1$ nodes. Its coefficients vanish at zero by Newton interpolation. Apply ordinary analytic divided differences to $f(U,p(U),t)$. The change at the last node is a first derivative factor times $V_j-p(U_j)$, which equals $W$ times the product of the differences from the preceding nodes. Division gives the formula. On any proper subset just use the Taylor coefficients of $f(U,0,0)$ on reduction.

#pagebreak()
#tag[262   /   TESTING THE LOCAL REFLECTION]
= A comparison with an exterior label
Write the selected set on page 261 as $S=I i$ of size $j$ and write $p(T)$ for the order of the Vandermonde product of the $U$ coordinates on $T$. Let $D_j$ be the sum of the first $j$ row weights on page 254. Put $d(S)=p(S)+min(0,nu(W))$.

Any normalized determinant on $S$ has order at least $d(S)$ by page 261 after dividing out the Vandermonde. On $I$ the corresponding bound is $p(I)$. Use the first $j$ rows before restoring their weights. After division by the Vandermonde on $S$, their determinant has the form
$ (c+o(1))W+c_0+o(1), quad c!=0. $
Indeed for $j=3$ the coefficient $c$ is the coordinate Jacobian up to sign. For $j=4$ subtract the constant and linear part of $Y^2$ in $Y$ at the center. Its quadratic coefficient along $V=0$ is $(Y_U)^2!=0$, and its first derivatives vanish. Expansion gives the same Jacobian times this square up to sign.

The constants are identical for the two arcs, whereas $W$ changes sign. If $nu(W)=0$ and one leading term cancels, exactly one colength exceeds $D_j+d(S)$. Otherwise both attain that bound and the leading coefficients differ. For $j=4$ they have opposite signs.

== The other determinant
For $j=3$ use a label $q$ at a center off the repeated line. For $j=4$ take the unique exterior label on page 259. On $I q$ the first $j$ rows attain $D_j+p(I)$ with the same leading coefficient for both arcs. Divide just by the Vandermonde on $I$. The remaining condition at $j=3$ is the off-line condition. At $j=4$ the quadratic graph of $V=0$ is the one on page 259. Indeed along this axis the central gradient has order five, so $F_Z$ on page 258 forces the same quadratic coefficient. The exterior point misses that graph.

On $S q$ expansion at $q$ gives a lower bound $D_(j+1)+d(S)$, using the next available weight in defining $D_5$. Thus $gamma_I>0$ by the strict weight increase, using $delta(I)>=D_(j-1)+p(I)$. The cofactor ratio distinguishes the arcs. This needs just a sign on five labels if $j=4$. Its exponents can use colengths through size four by the test with preliminary rows on page~239 of the foundation paper, since positivity of the conditional difference is already proved.

#pagebreak()
#tag[263   /   AN EXCEPTIONAL POINT INSIDE ANOTHER]
= The triple line
The last possibility on page 253 has a triple line at the translated origin. Write the first polynomial after subtraction of its value as
$ F=X^3/3+B X Y^3+D Y^4/4+E Y^5/5. $
There are no other terms by the derivative conditions. At $E_7$ we have $B=1,E=0$ and $D!=0$, giving a local $E_6$. At $E_8$ we have $E=1$. The local type is $E_6$ if $D!=0$ and $E_7$ otherwise. In the latter case $B!=0$ since there must be an exterior center.

For $B!=0$ exterior positions satisfy
$ X=-Y(D+E Y) slash (3B), quad (D+E Y)^2+9B^3 Y=0. $
By substitution the height difference from the origin is
$ h(Y)=Y^4 (5D-4E Y) slash 180. $
When $B=0$, the same polynomial relation for $Y$ and height formula hold at the double point $X=0$, $D+Y=0$.

== Recovering the first polynomial
At $E_7$ the only exterior coordinate is $-D^2/9$. Its height difference fixes $D$ by an odd ninth power. At $E_8$ with $D=0$ the exterior coordinate is $-9B^3$ and the height fixes it by a fifth power. In both cases the original $Y$ translation is then fixed by the missing next coefficient on page 220.

At $E_8$ with $D!=0$ and distinct exterior positions, write their coordinates as $Y_i=c y_i$ using page 237 to recover $y_i$ in common units relative to the origin. The two numbers $180 h(Y_i) slash y_i^4$ give the affine function
$ 5c^4 D-4c^5 y_i. $
Thus $c,D$ and then $B$ are determined. For just one double exterior position we have $Y^2=D^2$. At $Y=-D$ we have $B=0$ and the tangent is horizontal. At $Y=D$ we have $B!=0$ and it is nonhorizontal. Page 254 distinguishes them by the earlier pair test with contact from the height gap. The height formula again fixes the signed scale. This completes the calibration at the triple line.

#pagebreak()
#tag[264   /   ASSEMBLING THE LOCAL BASES]
= Keeping the orientation in the recursion
At a triple line use the special-point chart of page 247, now with an exceptional factor. The differential argument there applies without change, since the variations still span the product of the local critical algebras. Fix the same analytic chart for the two candidate families, after matching the first polynomials up to the original symmetry. We must prove equality of the parameters of this smaller exceptional factor in that chart.

#band[At any recursive exceptional step the sign of a leading difference in the new $Y$ direction can be fixed by comparison with an exterior position from the preceding step.]

More precisely, suppose the difference of the new scaled $Y$ coordinates has nonzero reduction. In the local coordinates before this rescaling the difference in $y'$ then strictly dominates that in $x'$, by the weights on page 251. The same holds inside a curvilinear group of size at least three for which $Y$ is a local coordinate, since the scaled $X$ difference is an integral multiple of the scaled $Y$ difference. By page 251 the preceding $Y$ difference has the same leading term up to a known nonzero linear factor. Compare to an exterior label at the preceding level by the three-label ratio on page 254. This determines the orientation required in both situations.

Consequently when at least two projected positions occur, the reflection of a smaller $E_6$ can be fixed. When only one occurs, use the orientations within the groups of size at least three in the list on page 245. At a smaller $E_7$ this even avoids the complementary step on page 246. At the original $E_7$ the four-label complementary argument there applies directly. No comparison uses a changed data source.

== Termination
At each step page 252 separates the cases. The curvilinear proof uses the smaller colengths and ratios on pages 254 and 236. The only larger test invoked there was replaced by the complementary sign or by the preceding orientation. The cubic and double-line cases were solved on pages 256–262. The triple line reduces the exceptional rank strictly. A local $D_7$ can occur only at the initial rank eight. All local parameters thus agree in the same charts, with the additional sign when required, and the local indices already agree without it. Undo the first rescaling and use page 222. This proves the upper bounds on page 250. #h(1fr) □

#pagebreak()
#tag[265   /   THE FIVE-LABEL LOWER BOUND]
= A real reversal inside $E_8$
At the first scale take $Z=X-5Y/4$ and
$ F=Z^3/3+(5/4)Z^2 Y+Z Y^3+Y^5/5. $
This gives the shape on page 259. The long residual coefficient in degree six is $-8/375$, so the origin has type $D_7^-$ with the orientation of page 260. The only other point is $Q$ at $(Z,Y)=(-2,1)$, with value $8/15$. Indeed the two derivatives vanish there, and the origin accounts for seven positions. Translating $Y$ to remove the fourth power in the pure polynomial brings the family to page 220, with a common adjustment of the height origin. The triangular change preserves the determinant comparisons below.

Use the real local bases on page 247. Keep the height at $Q$ fixed. At the origin choose the local arc on page 193 with $m=7$, sign negative and positions
$ U_i=t^2 u_i, quad V_i=t^5 b slash u_i, quad
 (1 slash u_i)_i=(-7,-8,5,4,3,2,1), quad b=sqrt(product_i u_i). $
Indeed the reciprocal sum is zero, the product is positive and
$ -product_i (U-t^2 u_i)=U^2 P'(U)+t^14 b^2. $
Thus take $beta=t^7 b$ and use zero integration constant. The local critical values are $t^12$ times distinct constants, given by $P$ at $t=1$ minus $b^2 slash u_i$. Their ranks in label order are $7,6,3,2,4,1,5$.

#band[On the original disk use $s=2$ in the construction of page 234 read backwards. Compare this arc with its reversal $t mapsto -t$, with the same height labels.]

The local polynomial coefficients except $beta$ are even. The inverse function theorem on page 247 gives the actual analytic arc in the exceptional parameters. All seven internal heights and the exterior height are even and the original state scalings are $t^10,t^6$. The fixed sample construction on page 229 therefore realizes both sides of one path. Every ordinary and separate stationary scalar table is preserved under reversal by equality of the orders of minors. The two local sign choices have the same indices. The comparison keeps all labels and uses the real side $t>0$ for each arc.

#pagebreak()
#tag[266   /   THE FIRST CHANGING COEFFICIENT]
= Four labels miss the reversal
Use the example on page 265. In scaled coordinates all pair contacts of internal points are two. Second divided differences of $V$ in $U$ have order one and third differences have order negative one. The curvature of the long axis is nonzero by page 258, and $Q$ misses both the tangent line and its quadratic graph. With the first weights $0,6,10,12$, pages 254 and 261–262 consequently give
#table(columns:(2fr,1fr,1fr,1fr,1fr),stroke:none,inset:6pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Colengths by size],[1],[2],[3],[4],
 [Internal only],[0],[8],[22],[39],
 [Including $Q$],[0],[6],[18],[34])

For instance the internal triple uses the nonzero quadratic coefficient times a Vandermonde of order six. On four internal labels the Vandermonde has order twelve and the third difference subtracts one. With $Q$ the triple or quadruple uses only the Vandermonde of the internal labels.

#band[All colengths through size three are even. Therefore every coefficient test through four labels gives exactly the same real number on the two sides.]

Indeed on $J i k$ the leading coefficient ratio changes by $(-1)^(delta(J i)-delta(J k))$, as on page~249 of the foundation paper. This proves the claimed lower bound even with numerical coefficients, all scalar tables and the height germs.

In contrast, fix three internal labels $J$, a fourth internal $i$ and the exterior $k$. The five-label comparison is available by page 262 and changes sign since $39-34=5$. More explicitly the full conductor orders are $28+10$ on the internal labels and $28$ at $Q$, by the two Hessian scalings. The full colength is $147$. Complementation gives $delta(J i k)=22-147+4 dot 38+28=55$, so $gamma_J=55+22-39-34=4$.

A real analytic right equivalence would preserve the labelled order since the heights are distinct. It would preserve the last sign as well. Thus the two classes are different even after further common ramification, proving sharpness. #h(1fr) □


== Scope of the computation
#raw("invariants/lab/check_exceptional_clusters.py") verifies the polynomial identities, twelve analytic examples and the determinant orders on a representative set of leading terms for page 265. It finds 140 changed signs on five labels and none through four. The transfer to the analytic path uses pages 261–262. The local lifting and the upper bound are written proofs. #raw("cluster_types") in #raw("exceptional_coefficients.py") implements the pair test on page 252.

#pagebreak()
#tag[267   /   SHARPNESS FOR THE INDICES]
= The same integral order on every triple
We prove that four labels in the Morse assertion on page 250 are necessary in each exceptional type. The same examples give the lower bound for the right class in ranks six and seven.

#band[*Three-label obstruction.* For each type there are two real analytic arcs with distinct labelled height germs in common and different numbers of minima. Their ordinary integral projections agree on every triple. Their scalar tables agree on all subsets of every separate stationary order, even after arbitrary common rational power series rows are appended.]

In the last statement coefficients in $QQ[[t]]$ are allowed, with no bound on support. A positive real feasibility test on four labels distinguishes the arcs. We give the two different successful real coefficients on page 271.

== The internal choice
Use the cubic family
$ C_q (U,V)=U^3/3-U V^2+q V^2-U, quad q=plus.minus sqrt(3). $
In the indicated order its critical points and values are
#table(columns:(13%,27%,20%,20%,20%),stroke:none,inset:5pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Label],[Point],[Height],[$q>0$ index],[$q<0$ index],
 [1],[$(1,0)$],[$-2/3$],[0],[1],
 [2],[$(-1,0)$],[$2/3$],[1],[2],
 [3],[$(q,sqrt(2))$],[0],[1],[1],
 [4],[$(q,-sqrt(2))$],[0],[1],[1])
This follows from $C_U=U^2-V^2-1$ and $C_V=2(q-U)V$. All are simple and no three lie on a line. The $V$ positions are the same, including the horizontal pair over zero. In the exceptional family they will be the less costly direction of the original order. The higher terms will break the tie in the third and fourth heights without altering this comparison.

The two signs come from a single algebraic conjugation. A suitable choice of the exterior points lets us keep this conjugation while prescribing all the same height germs.

#pagebreak()
#tag[268   /   THE EXTERIOR POSITIONS]
= A rational center at the first separation
Use the scaled polynomial
$ F=X^3/3+X(-Y^2+B Y^3)+D Y^4/4+E Y^5/5. $
Use the following choices. Constant translations of $Y$ remove the next coefficient as required in the normal forms on page 220.
#table(columns:(20%,15%,15%,15%,35%),stroke:none,inset:5pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Type],[$B$],[$D$],[$E$],[Exterior $Y$ intervals],
 [$E_6^+$],[0],[1],[0],[$Y=plus.minus 2$],
 [$E_7$],[1],[$1/4$],[0],[$(0,1)$ for all three],
 [$E_8$],[$1/100$],[3],[1],[$(-4,-3),(-2,-1.5),$ $(-1.5,-1),(0,1)$])

The origin has type $D_4$ with cubic as on page 267. The remaining positions satisfy
$ S(Y)=Y^2 (D+E Y)^2+(B Y-1)(2-3B Y)^2=0, $
$ X=Y^2 (D+E Y) slash (2-3B Y). $
They are simple, real, nonzero in both coordinates and have distinct projections. Use the sign changes at the indicated endpoints in rank eight. At rank seven,
$ S=(9Y-8)(16Y^2-23Y+8)/16. $

== A coefficient field
Let $K$ be the splitting field over $QQ$ of the corresponding $S$ with $sqrt(2)$ adjoined. Then $sqrt(3) in.not K$. For the two smaller ranks only $sqrt(2)$ and possibly $sqrt(17)$ are needed. In rank eight the monic quartic has coefficients integral at three and reduces to $Y^4+Y-1$ there, irreducible by trial of the linear and irreducible quadratic factors over $FF_3$.

In each case generate a finite ring over $ZZ_((3))$ by the roots of these monic polynomials with separable reductions. Its reduction modulo three is reduced, being a quotient of a tensor product of products of finite separable fields. If $sqrt(3)$ lay in the fraction field, multiply it by a least nonnegative power of three to enter the ring. Its square vanishes modulo three, so the element is divisible by three. This contradicts minimality or gives $1/3$ in a finite integral extension.

#pagebreak()
#tag[269   /   LIFTING THE TWO SIGNS]
= Prescribing the whole height germs
Put $tau=t^3$. Work near the scaled polynomial on page 268, varying the $n$ coefficients of the miniversal family. Denote the varied polynomial by $G$. We describe local coordinates on this parameter space so that the coefficient field in the analytic inverse is explicit.

Near the origin translate to a moving center determined by $G_(X X)=G_(X Y)=0$. The derivative in the two variables at the original center is diagonal with entries $2,-2$. In translated variables write the terms through degree two as
$ c_0+c_1 X+c_2 Y+c_3 Y^2. $
Together with the $n-4$ exterior critical values, these are local analytic parameters over $K$. The exterior positions follow by the implicit function theorem. The differential of the full list is projection to the four-dimensional local critical algebra and the exterior evaluations. Indeed the center correction adds multiples of the two partials, removing the two unwanted quadratic terms. The projected basis $1,X,Y,Y^2$ is independent since the quadratic relations are $X^2-Y^2,X Y$. Apply page 247. In this construction all inverse Taylor coefficients are obtained by field operations over $K$.

Give the exterior values their initial values plus distinct positive integer multiples of $tau$. Set
$ (c_0,c_1,c_2,c_3)=(tau^3 z_0,tau^2 z_1,tau^2 z_2,tau z_3). $
In the translated coordinates put $(X,Y)=tau(U,V)$ and divide by $tau^3$. At $tau=0$ this gives the cubic on page 267 at $z=(0,-1,0,q)$.

#band[Prescribe the four values in these units to be $(-2/3,2/3,0,tau)$. The implicit function theorem gives one analytic solution near each sign, with the labelled points on page 267 as limits.]

The derivative of the four heights in $z$ is evaluation of $1,U,V,V^2$, invertible on the displayed points. Thus all parameters and labelled coordinates have Taylor coefficients in $K(sqrt(3))$. The field involution over $K$ interchanges the two solutions coefficient by coefficient. This only uses uniqueness in the recursive equations. Both real arcs converge by the analytic inverse theorem.

#pagebreak()
#tag[270   /   THREE PROJECTIONS]
= Why the integral triples agree
Return to the original family by the inverse rescaling with $s=1$. The two state weights in the order are $a=v,b=u$ on page 251. Thus $b-a<=2<3=nu(tau)$. Use the scaled positions before the final row factors. At the four internal labels, differences are $tau$ times the differences on page 267 up to $O(tau^2)$. Each exterior position has the same constant term on both arcs, with errors $O(tau)$.

Every exterior chord from the origin has nonzero slope $X slash Y$ in $K$. The internal finite slopes are zero or have square $2 plus.minus sqrt(3)$, so no exterior chord is parallel to one of them. No two exterior chords have the same slope. For $B!=0$ use $(X slash Y)^2=1-B Y$. The two slopes at $B=0$ are opposite. Also no three exterior points are collinear. At rank seven substitute a line in the rational formula on page 268, which gives at most two roots. At rank eight the irreducible quartic gives transitivity, so collinearity of three would imply collinearity of all four by considering the missing label. The line equation would then give four roots of a cubic.

#band[On each triple the three rows $1,t^a Y,t^b X$ are a basis. The projected order is the same for both signs.]

For three internal labels subtract a common position. The two scaled differences lose one factor $tau$ each, leaving independent rows modulo $t$ with the same $Y$ row. Thus the order contains all rows divisible by $t^(b+3)$. Its remaining generators are the unit and the row $t^(a+3) V$ using the common internal coordinates on page 267. The $O(t^(a+6))$ errors are immaterial.

For at most one internal label the scaled areas are units by the exterior tests above. The order contains $t^b O^3$ and the other rows agree modulo that lattice. For two internal labels and one exterior the area has order three by the slope condition. The smallest positive exponent is $a$ and the last is $b+3$. To check equality in this case keep the internal difference, as on page 271. In all cases higher monomials cannot improve the determinant order, by the same column subtractions and strict weights.

#pagebreak()
#tag[271   /   WHICH CONSTANTS ARE ALLOWED?]
= The coefficient that changes
For the last triple on page 270 use the unit and normalize the $Y$ row to vanish at the first internal label and be $t^a$ at the exterior one. Its other entry is $t^a$ times the internal $Y$ difference divided by the exterior $Y$ difference from the first label. This ratio agrees modulo $t^6$ for both arcs. The $X$ row after clearing those same two labels supplies the remaining supported generator at $b+3$. This proves equality on the triple and completes the integral comparison.

== All stationary scalar tables
The normal form parameters, positions and heights on the original disk are carried between the two families by the involution on page 269. Every minor over the resulting series field keeps its order. In particular the first jet method of page 229, with jets through any fixed order, gives identical scalar tables at every separate stationary order. Common rows over $K[[t]]$ may be appended as extra values with zero derivative columns before taking the kernel. This proves the same assertion for simultaneous row queries of any support, provided the coefficients are in this field. It also applies to queries incorporating the given heights, which are fixed by conjugation.

#band[On the four internal labels the test comparing 1 and 3 with the other two held at zero has unique successful coefficient $1+q$. This is positive on exactly one arc.]

Indeed its numerator and denominator are the oriented leading minors of $1,V,U$ on $2,4,3$ and $2,4,1$ in that order. They are $-2 sqrt(2)(1+q)$ and $-2 sqrt(2)$. The conditional difference is positive by page 257. Thus the positive test distinguishes the arcs while every fixed rational trial misses the change.

All exterior indices agree by simplicity of the limiting points. The interior lists differ by one minimum and one maximum. The opposite sign of $E_6$ follows by page 219. Apply the fixed sample realization on page 229 to both arcs at one center. Analytic state changes preserve the orders of values, including all stationary orders. Adding an independent square has the same property, by restricting to its zero section and extending functions constantly. This proves the obstruction on page 267 and completes the sharp label bounds on page 250. #h(1fr) □

#pagebreak()
#tag[272   /   AN EXACT LIFT IN RANK SIX]
= Reproducing the conjugate pair
The script #raw("invariants/lab/check_exceptional_triples.py") first verifies the exterior root and slope conditions for the three ranks by rational arithmetic. It then constructs both series on page 269 through order 47 in rank six. In translated coordinates on the scaled disk it uses
$ G=X^3/3+A X Y^2+Y^4/4+h Y^3+c_3 Y^2+c_1 X+c_2 Y+c_0. $
Thus the origin is the moving center and $A(0)=-1,h(0)=0$. This is a local parameter system since translating $Y$ back to remove the cubic recovers the missing $X Y$ coefficient with nonzero derivative. The exterior coordinates at zero are $(2,-2)$ and $(2,2)$. Use heights $-4/3+tau$ and $-4/3+2tau$ there, keeping the internal targets on page 269.

== Lifting by linear systems
There are six parameters and twelve coordinates, with three equations per label for the value and the two derivatives. In the internal equations use the divided version of page 269. Work on the rational basis $1,sqrt(2),sqrt(3),sqrt(6)$. Each step of the implicit expansion uses the same $72$ by $72$ rational matrix. The script inverts it at each of the two starting configurations and checks all eighteen equations through the stated order.

#band[On the original disk the full colength is $42$. The computation checks all colengths on both sides and equality of all triple projections by stacking the two matrices. The joint four-label colength on the internal points drops strictly.]

All these tests use the monomial rows from page 220 with the original weights. Translation of $Y$ preserves the row modules. Each tested minimum is below the truncation order, so reduction to this precision suffices. The checks include the two exact coefficients of page 271. They test the finite calculation separately from the proof for all orders and all jet levels.

Use the additional argument #raw("--csv families.csv") to export the parameters and positions in the displayed coordinates before the final state rescaling. The last four entries in each row are exact rational coordinates in the indicated basis. The series for the original height is obtained by multiplying its scaled value by $t^12$.

#pagebreak()
#part[XX   /   The simple real inverse][273   /   ALL SIMPLE TYPES]
= Sharp cutoffs for the real inverse <simple>
Suppose the central germ after splitting has simple type $A_n,D_n$ or $E_n$. Its $n>=2$ critical points are real and simple on the chosen side of an analytic disk. Retain the labels after splitting, including at height ties, and give the positive and negative ranks of the split quadratic part. The parameter is fixed. Work with the ordinary evaluation action. On subsets through size $k$ read the scalar table and retain the successful real coefficients of the two-entry tests on page 233. At $k=0$ give no readings.

#band[*Simple inverse theorem.* With the labelled height germs given, the entries below are the least $k$ for all labelled Morse indices and for the real analytic right class on the original disk. For the indices the first nonzero term of each height difference suffices, marking exact ties.]
#table(columns:(36%,16%,16%,16%,16%),stroke:none,inset:4.6pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Type],[Known],[Known],[Hidden],[Hidden],
 [Central real form],[Indices],[Class],[Indices],[Class],
 [$A_2$],[0],[0],[0],[0],
 [$A_3$],[0],[0],[3],[3],
 [$A_n$, $n>=4$],[3],[3],[3],[3],
 [$D_4$, one real line],[0],[0],[4],[4],
 [$D_4$, three real lines],[4],[4],[4],[4],
 [$D_n$, odd $n>=5$],[4],[4],[4],[4],
 [$D_n$, even $n>=6$],[3],[3],[4],[4],
 [$E_6,E_7$],[4],[4],[4],[4],
 [$E_8$],[4],[5],[4],[5])

“Known” supplies the signed real normal form. “Hidden” supplies only the complex type, and the bound is for the whole complex type over the reals. The lines at $D_4$ count distinct real lines of the binary cubic. At four or more labels the underlying complex type itself need not be supplied, by page 274.

The results concern simple singularities of the potential. Simple *generic points* alone would not imply this hypothesis on the central germ. The statistical applications use analytic right equivalence, which preserves both the critical orders and the indices. The split directions add their negative rank to every index.

#pagebreak()
#tag[274   /   WHAT THE DATA MEAN]
= Deciding the central type
Put $g=min_(i!=j)nu(h_i-h_j)$ for the actual critical heights, and $l=min_(i!=j)delta(i j)$ for the ordinary order, using common units on any splitting disk. For a simple central germ the ratio $g slash l$ obeys the following rules.
#table(columns:(32%,68%),stroke:none,inset:6pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [$A_n$],[$n+1$],
 [$D_n$],[$n-1$, including $D_4$],
 [$E_6,E_7,E_8$],[At most $4,9/2,5$, respectively])

The first two equalities follow by the arguments on pages 252–253 without the initial anisotropic scaling. The ordinary pair colength is the minimum order of a coordinate difference. For the last row use the lower weight times $g slash D$ from page 234. The alternatives for each $n$ are disjoint. Thus even the hidden columns of page 273 can be used with only the promise of simplicity and the rank, at the cost of at least a pair test to perform this preliminary classification when needed.

== Returning from the splitting disk
Use one analytic normal form over the actual parameter disk for each of the two germs under comparison. Its existence follows from the splitting and versality arguments on pages 20–21. On a common ramification the inverses in this chapter give equality of the normal form parameters up to a constant central symmetry. At $A_n$ use page 275, at $D_n$ with $n>=5$ use page 195, and at the exceptional types use pages 222 and 264. For $D_4$ the affine comparison on page 257 gives a fixed linear symmetry. Use the invariant quadratic complement of page 51, so translation must vanish also here.

The equality of parameter germs under this same symmetry holds before ramification by injectivity of substitution of a power. This proves descent of the right class. The indices are computed on the indicated real side. This argument makes no assertion about extending an arbitrary permutation of labels at a permanent tie. If the height germs are distinct, every right equivalence matching the actual values automatically matches their labels. The resulting integral order and all its stationary orders are then determined in that labelling.

#pagebreak()
#tag[275   /   ONE RESIDUAL VARIABLE]
= When heights alone suffice
Remove the split squares. In type $A_n$ the centered derivative is $epsilon product_i (x-u_i)$ with $sum u_i=0$, $epsilon=plus.minus 1$. Choose the positive sign when $n$ is even by changing the orientation. Each adjacent height comparison in position order is strict, with sign $epsilon (-1)^(n-i)$ between positions $i,i+1$. A lower endpoint relative to its neighbor is a minimum and the indices alternate.

On triples the leading differences are all proportional, so the sign test on page 211 recovers betweenness, hence the order up to reversal. For even $n$ the first height comparison resolves the orientation. For odd $n$ it gives $epsilon$ independently of reversal, and reversal is allowed. The ordered inverse on page 247 recovers the parameters. At length two the lower height itself specifies the minimum. At length three with known sign the central position has the unique highest or lowest value, and the two endpoint assignments differ by reflection.

#band[For $n>=4$ even a known sign and all integral pair projections need not determine the labelled indices.]

For four successive positions starting at a maximum prescribe the two sequences of ranks
$ 2,1,4,3 quad "and" quad 3,1,4,2. $
At a minimum negate all four heights instead. Extend in the same way by strict alternation at the remaining positions, taking successive new highs and lows as needed. Use the ordered inverse with simple constant nodes. Scale every position by $t$ and every height by $t^(n+1)$. All pair projections are just pairs agreeing modulo $t$. Labels two and three switch indices. The real right classes are therefore different. For $n=3$ with the sign hidden, the position ranks $1,3,2$ and $2,1,3$ give the corresponding obstruction.

== The four-point cubic
For the one-real-line cubic the affine relation has a two-against-two sign pattern, and for three real lines a singleton pattern. Indeed the two gradients on page 51, a pair of squares and the conjugate square in complex notation, have local degrees zero and $-2$. Each saddle counts negatively. Hence the one-real-line inverse has just the list with both extrema on page 50. With the sign hidden full relative parity distinguishes the lists. The example on page 267 by itself, with the fourth height perturbed as on page 269 and scaled by a cubic power, gives identical integral triples and different extrema at the three-real-line form.

#pagebreak()
#tag[276   /   THE TWO LONG SERIES]
= What the sign saves in the $D$ series
For $n>=5$ the recovery on page 211 applies. It gives the central real sign when it was not supplied, since the cut determines it by page 193, also for a tied vertical pair. For even $n$ with known sign, two labels cannot suffice. Choose two valid counts $q$ on the right of the pole giving different numbers of minima. The choices $2,4$ work at positive sign and $1,3$ at negative sign. Assign the same set of distinct heights in an order satisfying the successive comparisons of each cell, possible since the inequalities form an oriented path. Apply the inverse and scaling on pages 193–196. In both cases every integral pair consists of entries agreeing modulo $t^2$.

For odd $n$ the lower bound of page 216 uses the negative sign. Negate both potentials and reflect the long coordinate to give the positive form, with identical negated heights and reversed indices. Pages 277–278 give an obstruction for every $n>=5$ when the real form is hidden, covering the change from three to four labels in even rank.

== Real forms at the exceptional points
At rank six allow either sign of the pure quartic in the two candidates. All weighted and colength tests are unchanged. In the triangular comparison the leading coefficient of $X^3$ fixes the real scale of $X$ and then the sign of the quartic is unchanged by any admissible change of $Y$. This applies also after the extra pure cube normalization on page 240. In the double-line proof the first polynomials agree by the height scale on page 259. On a single projection the $5+1$ case gives the sign by $a^2=sigma w$ on page 245. In the $3+3$ case the sign factor of either residual cubic derivative is the quartic sign, recovered by page 246.

It follows that no assumed real form is needed for the exceptional bounds. The lower bounds hold with that form fixed by pages 265–271.

== How much of the heights enters the indices?
The ordinary one-variable and pole inverses use just comparisons for the indices. At an exceptional separation use leading terms of all pair differences to determine the first heights relative to a common height, then use the same data inside each cluster after dividing by the known power. Pages 252–264 need no further terms to determine the indices. In particular the final test between the two local signs on page 262 is only for the class.

#pagebreak()
#tag[277   /   A CONJUGATE PAIR IN EVERY RANK]
= Varying the hidden real form
Let $K$ be any countable subfield of $RR$. Choose $d>0$ in $K$ with no square root there, or first adjoin a positive transcendental $d$ over $K$ and use $K(d)$ as ground field. Denote that field by $k$ and take $c=plus.minus sqrt(d)$. For rational probes one can take $k=QQ,d=2$.

Put $N=n-3>=2$, $C=(-1)^(N+1)$. Use the potential
$ c X Y^2-2b Y+P(X), quad P(0)=t^(3N) r. $
Prescribe three inner positions $t^N z_i$ and $N$ exterior positions $t v_j$ in $X$. Write $tau=t^(N-1)$ and impose
$ sum_i 1/z_i+tau sum_j 1/v_j=0. $
For $G(X)$ equal to $C$ times the monic polynomial of all the positions, set
$ X^2 P'(X)=G(X)-G(0), quad b^2=c G(0). $
The reciprocal condition makes the division exact. The other coordinate is $b slash (c X)$, with critical height $P(X)-G(0) slash X$.

== A nonsingular limit
Choose initial $z_i=c w_i$, $w=(-2,-1,2/3)$, $r=0$, and distinct positive rational exterior positions $v_j$ as below. Put $V=product_j v_j$. The leading coefficient of $b^2$ at $t^(4N)$ is $d^2 V product_i w_i$. Make it a square in $k$ and choose the positive root.

#band[The inner height targets are $t^(3N) V d$ times $(10/3,19/6,-34/9)$. The exterior targets are $t^(N+2)$ times the critical values at $v_j$ of the primitive with zero constant and derivative
$ C X product_j (X-v_j). $]

One explicit choice is $v_j=M^(2j)$ with the last multiplied by three, for a sufficiently large positive integer $M$. Then $V product w_i$ is a square. Consecutive absolute height gaps starting at zero grow in successive orders of $M$. Indeed the gap ending at $v_j$ is asymptotic in magnitude to $v_j^(j+2) product_(l>j)v_l slash ((j+1)(j+2))$ by rescaling the interval. Thus all these targets are distinct.

#pagebreak()
#tag[278   /   THE TWO SCALED INVERSES]
= Solving for the same heights
Define
$ L(Z)=t^(-4N)G(t^N Z), quad M(W)=t^(-n)G(t W). $
These are polynomial in $tau$ with the positions as parameters. In the inner calculation use $Z-z_i$ and $tau Z-v_j$ as factors. In the exterior calculation use $W-tau z_i$ and $W-v_j$. Both linear coefficients are zero. For a polynomial $R$ of this kind define
$ f_R (X)=integral_0^X (R(s)-R(0)) slash s^2 thin d s-R(0) slash X. $
The scaled inner heights are $r+f_L (z_i)$ and the scaled exterior heights are $tau^2 r+f_M (v_j)$, by substitution. They are analytic near our data.

At zero parameter $M$ gives exactly the exterior primitive on page 277. On the reciprocal constraint write $s=sum z_i$, $p=product z_i$ at zero. The inner polynomial is $L=-V(Z^3-s Z^2-p)$. Hence
$ f_L (Z)=-V(Z^2/2-s Z+p slash Z). $
Substitution gives the displayed inner targets on page 277 for both signs of $c$.

== The derivative is invertible
Use $s,p$ as local coordinates on the constrained triple, since the remaining elementary symmetric function is fixed by the reciprocal equation and all three roots are distinct and nonzero. The exterior map at zero depends only on the $v_j$. Varying them gives all variations of the primitive spanned by $X^2,dots,X^(N+1)$ by differentiation of the product. Evaluation on the exterior positions is invertible. The remaining three columns from $r,s,p$ reduce, up to units, to evaluation of $1,Z,1 slash Z$. Here too the arguments of evaluation contribute no derivatives by stationarity.

This proves analytic lifting in $tau$. The two solutions are interchanged by conjugation over $k$, since the scaled height targets are in $k$. The choice of the leading square root on page 277 makes the coefficients of $b$ conjugate as well. Thus every stationary scalar table agrees, even with any common additional rows over $K[[t]]$, by the proof on page 271.

#pagebreak()
#tag[279   /   THE EXACT CUTOFF WITHOUT A SIGN]
= What changes in the hidden form
The two arcs on pages 277–278 have identical integral projections on triples. Indeed all exterior $Y$ coordinates have order $2N-1$ and the inner ones have order $N$. On the inner block the normalized leading positions have the form $(c w_i,h slash w_i)$ for a fixed nonzero $h$. No three are collinear. For a triple the projected order is therefore
#table(columns:(34%,66%),stroke:none,inset:6pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [Inner labels],[Projected order on $S$],
 [At most one],[$O bold(1)+t O v_S+t^2 O^S$],
 [Two],[$O bold(1)+t O e_j+t^N O^S$ with exterior $j$],
 [Three],[$O bold(1)+t^N O^S$])
Use zero on the inner labels in the row $v$. For the first row of the table take $1,X,X^2$. For the other two use $1,X,Y$. In the middle case the leading $Y$ difference within the inner pair is nonzero. Subtraction of a constant and the orders of the coordinates give containment, and these determinants give equality.

Normalize the long coordinate to point in the direction of $c X$. The central sign on page 193 is $C "sign"(c)^(n-1)$. On the positive choice two positions are negative. On the other choice all the exterior positions become negative in this orientation, leaving just one positive position. Thus the numbers of minima are $floor((N+1)/2)$ and zero. In odd rank the central sign is unchanged. In even rank the two signs differ. This proves the remaining lower bound of page 273.

== Scope of the arithmetic obstruction
Even an arbitrary choice of a countable coefficient field in advance permits this example. The height germs can be included in the common coefficient data since their coefficients lie in $k$. On the other hand, a positive real test can decide the missing sign by page 214. It allows a coefficient chosen by feasibility, which may be outside the common field. The lower bound is about fixed rows and their scalar readings. The integral action together with the mark has the stronger equivalence property on page~282 of the foundation paper.

== A rational check
For computation set $z_i=c w_i$, $r=c^2 h$ and use $T=c tau$. Divide the inner equations by $c^2$. Then the whole system on page 278 is rational in $T$. In particular in the scaled exterior polynomial the inner factors are $W-T w_i$. The script #raw("invariants/lab/check_simple.py") lifts this system modulo $T^6$ for ranks five through thirteen, verifies both position orders and tests the leading minors on every triple. It also checks the univariate alternating examples through rank one hundred.

#pagebreak()
#part[XXI   /   The first continuous quartic family][280   /   THE MODULUS AT NINE]
= Four labels at a real $X_9$ point <quartic-inverse>
Does the cutoff for simple points survive a continuous central parameter? We take the first such family in two residual variables. The central germ after splitting starts with a homogeneous quartic with four distinct complex projective roots. All nine nearby critical points are simple and real on the specified side. The central quartic itself is hidden.

#band[*Quartic inverse theorem.* In the observation model of page 273, four labels suffice for all indices and for the real analytic right class on the original disk. This includes recovery of the central real quartic up to linear equivalence. Four are necessary even at one fixed positive definite central quartic.]

The indices again require only the leading terms of the height differences, including their signs and exact ties. The right class uses the full height germs. The split quadratic ranks are given. For the statistical realization one can use the nine-variance model of page 96. No extra sample directions are required.

== Strategy
The two coordinates now have the same weight. The first accessible determinants give affine areas. A ratio of two such areas compares positions, including infinitesimal directions when the leading positions repeat. The limiting polynomial has total critical length nine. All its individual singularities are simple after this first separation, in the sense of the $A,D,E$ classification.

For noncollinear centers we will use the affine field argument on page 239 and a separate calculation for a point of corank two. When all centers lie on one line, the area data can leave a relative slope undetermined. We solve that problem directly with quartic equations. In the case of two positions of lengths five and four, a sign from the real height order enters even after the position and tangent calculations.

The recognition of the complex type also extends. At length nine and corank at most two the alternatives are $A_9,D_9,X_9$ by page 96. The ratio on page 274 takes values $10,8,4$, respectively, by page 282 below.

#pagebreak()
#tag[281   /   THE QUARTIC FAMILY]
= Why a first separation exists
Let $f$ be the squarefree quartic and let $F$ be any polynomial with highest part $f$. Since $f_x,f_y$ have no common projective zero, the critical algebra has length nine. Choose homogeneous representatives of a basis modulo these two cubics, with degrees $0,1,1,2,2,2,3,3,4$ by page 96. Reduction by highest degree gives a basis also for $F$. Indeed cancellation of the highest parts of multiples of the two derivatives comes from their single Koszul relation, which lifts using the derivatives of $F$. Subtracting that relation lowers the proposed maximum degree.

#band[Unless $F$ is a translate of $f$ plus a constant, every local length is at most seven. At least two positions and at least two values occur.]

First we justify the length bound. At a point with zero Hessian translate to zero and remove its constant. Write $F=C+f$ with $C$ cubic. A zero cubic gives the stated exception. At nonzero $C$ with distinct lines we have $D_4$. With a double line take coordinates with $C=x^2 y$. In the quartic let $a,b$ be the coefficients of $y^4,x y^3$. At least one is nonzero by squarefreeness. Page 94 gives $D_5$ if $a!=0$ and $D_6$ otherwise, since the first residual coefficient then is $-b^2/4$ at degree five. A triple line gives $E_6$ or $E_7$ by the same two coefficients and page 95. The corank-one bound is on page 282.

Thus every local germ is simple or nonsingular as a critical point. Its centered function belongs to the local maximal ideal times the gradient ideal by the Euler identity of its normal form and the chain rule. If all critical values agreed at $h$, global reduction in degree at most four would give
$ F-h=V dot nabla F $
with $V$ affine and vanishing at every center, as on page 239. Its linear part must be one fourth of the identity, by the homogeneous Euler identity and the absence of linear syzygies of $f_x,f_y$. It cannot vanish at two positions. This proves the claim.

#pagebreak()
#tag[282   /   LOCAL LENGTH AND GLOBAL SCALE]
= Completing a square at a long cluster
At a corank-one point translate to zero, remove the constant and take $x=0$ as Hessian kernel. Let $m$ be the length. The critical graph of $F_x$ starts with $x=k y^2+O(y^3)$. At $m>=4$ the terms of weight through four for weights $2,1$ are exactly $A(x-k y^2)^2$ with $A!=0$, since the residual function vanishes through degree four.

If $k=0$, the term $x y^3$ must be present, or the polynomial is divisible by $x^2$. Its nonzero coefficient gives residual order six by completing the square in $x$. Thus $m=5$. If $k!=0$ and $m>=5$, the coefficients of $x^2 y,x y^3$ have ratio $1:-k$ when nonzero, by cancellation in weight five. Matching those terms and the coefficient of $x^2 y^2$ gives
$ F slash A=(x-k y^2+b x y+c x^2)^2+f_3 x^3+f_4 x^3 y+f_5 x^4. $
The first nonzero one of $f_3,f_4,f_5$ gives residual order six, seven or eight. Indeed solve the expression inside the square first. Adjusting that graph to kill $F_x$ changes the value only in higher order. All three cannot vanish. This proves the bound on page 281.

== Rescaling an arbitrary analytic arc
Use the central quartic and the nine basis parameters of page 281 as a miniversal family by pages 21 and 96. Remove the constant term. Among nonzero coefficients of degrees $j=1,2,3$ take the least ratio of order to $4-j$ and call it $s$. Some such coefficient must occur by simplicity off zero. Substitute $(t^s X,t^s Y)$ and divide by $t^(4s)$, ramifying as needed.

The limiting polynomial has highest part $f$ and a nonzero lower part in the chosen complement. It cannot be a translate of $f$, since the cubic of such a translate lies in the span of the partials. The scaled points are bounded, as unbounded points would give a common direction annihilating both leading cubics. Apply page 281. Hence $s$ is the least pair colength, and $4s$ is the least height difference order.

#pagebreak()
#tag[283   /   THE FIRST TWO COORDINATES]
= Reading directions from the original order
After rescaling, denote the polynomial at zero by $F$. Call the positions at zero centers. Subtract any one scaled height throughout. The original order is generated on the labelled points by $t^s X,t^s Y$. For every pair let
$ c_(i j)=delta(i j)-s. $
This is exactly the lesser order of the scaled coordinate differences. Its positivity groups the labels into centers. By flatness each center has local length its group size. The height gap orders within a group after subtracting $4s$ and the least $c_(i j)$ there determine the local type by page 274.

#band[On three labels a scaled area of order $d$ contributes determinant order $2s+d$. If $d$ is a lower bound for every normalized minor, equality of the colength with $2s+d$ detects a nonzero area coefficient there.]

Indeed the first three rows are the unit and the two coordinates. Any other choice costs at least $3s$ before the normalized determinant. We compare two such leading areas with two labels in common by page 236. Here the row weight increases by $s$ after three rows.

== Noncollinear centers
At distinct centers use $d=0$. The nonzero areas determine all positions up to a common affine change. For two labels at a center $P$ put
$ theta_(i j)=[t^(c_(i j))] ((X_j,Y_j)-(X_i,Y_i)). $
With a label at a different center $Q$ take $d=c_(i j)$ by subtraction of columns. The coefficient is the determinant of $theta_(i j)$ and $Q-P$. If nonzero, compare to a triangle of centers using one of the pair and the label at $Q$. Subtracting the internal columns gives the same contact lower bound on the union, so the conditional difference is at least $s$. Thus in a common affine frame the two components are known using two independent chords. Zeros are detected by the table.

These leading vectors are retained at every internal contact order. There is no requirement that a pair which splits late also be at the least depth in its cluster.

#pagebreak()
#tag[284   /   THE MISSING SLOPE]
= What is known on a line
On any line the two cubic gradient equations cannot both vanish identically. At most three centers are collinear. A multiple point at which the line is tangent to the critical scheme counts at least twice, by taking first differences of the equations.

Suppose all centers lie on $y=0$. Some internal leading vector has nonzero $y$ component. Otherwise when there are three positions one multiple position would give four zeros. When there are two positions both are multiple by page 281, giving the same contradiction.

#band[Up to common translation and scaling of $x$ we know all the positions on the line. Up to a single further scaling we know the $y$ component of *every* leading vector.]

Use a transverse internal pair at one center and change the exterior label in the area on page 283. This gives ratios of the separations along the line. Then compare transverse pairs at different centers by a single exchange between $i,j,k$ and $i,k,l$ with the first pair $i,j$ and the other $k,l$. The union has the sum of the two contacts as a lower bound before the row weights. At the same center we can compare transverse edges sharing an endpoint by page 255, now with $a=b=s$ in the determinant bounds.

For clarity, there is no connectivity assumption about transverse edges at a point of corank two. If such a point occurs, there can only be two centers. The line has a double zero at the point of corank two, so the other point has corank one and tangent off the line. Its edges compare with every transverse edge at the first point. In the remaining cases all clusters are curvilinear and all internal leading vectors in each are parallel. This proves the assertion.

== How much freedom remains?
With three centers the tangents at all multiple points are parallel. Indeed the two derivatives on the line are proportional cubics. The derivative along the line is nonzero as a polynomial since some values differ. A shear $x mapsto x+c y$ makes $F_y (x,0)=0$. Then $F_(x x)!=0$ at each center by the three distinct roots, giving the claimed common tangent. With two centers the same shear can fix one transverse tangent. It need not fix a second one.

#pagebreak()
#tag[285   /   CURVILINEAR DATA]
= The residual coefficient in a chosen direction
At a cluster of length $m>=2$ and corank one choose a coordinate $y$ nonconstant to first order on the tangent. When the centers are collinear and the tangent is transverse, use the coordinate vanishing on their line. Translate to the cluster origin. In scaled coordinates $F_x=0$ defines the critical graph $x=g(y)$, since $F_(x x)!=0$. Its tangent is known when the frame of page 283 is known. On the line of page 284 there may still be an unknown linear term of $g$.

#band[For $m>=3$ the coefficient $[y^2]g$ is determined in this frame if one exterior position lies off the tangent. In either case the leading residual coefficient is determined from the first height differences.]

For the quadratic coefficient use three labels at this center, dividing by their Vandermonde in $y$ as on page 238. The three leading pair coefficients in $y$ are known. Compare the area to the one obtained by exchanging the third label for the exterior position. The same Vandermonde order is a lower bound on the four-label determinant before restoring row weights. The increase after three rows is strict. This works even with the unknown linear term when the exterior chord is in $y=0$, since the area against that chord only uses the $y$ difference.

For the residual calculation let $l$ be the least internal contact and $z_i$ the leading positions in $y$ at that scale, up to translation. Thus differences at higher orders are set to zero. Locally the derivative on the graph is an analytic unit times the product of all $m$ linear factors. Denote the value of that unit at the center by $C$. Choose labels at adjacent distinct $z_i<z_j$. For scaled heights $H$,
$ [t^((m+1)l)] (H_j-H_i)
 = C integral_(z_i)^(z_j) product_(a=1)^m (Z-z_a) thin d Z. $
The integral is nonzero by constant sign in the interior. Hence the coefficient of degree $m+1$ in $F(g(y),y)$ is $C slash (m+1)$. This argument needs the transverse components, even if the tangent slope is unknown. The full order of the internal positions is determined by the signs of their leading $y$ differences.

#pagebreak()
#tag[286   /   MANY CURVILINEAR CENTERS]
= When the affine field vanishes
Suppose all centers are curvilinear or simple, at least three occur and no length exceeds six. Compare $F$ with a second polynomial $G$ in the frame of pages 283–284. If the centers are collinear use the shear there on both polynomials. The positions, heights and tangent lines agree. At lengths four and higher the quadratic terms of the graphs agree by page 285. Indeed in the noncollinear case one other center is off the tangent and in the collinear case every other center is.

As on page 239, $G-F$ belongs to the maximal ideal times the gradient ideal at every center of length at most five. At length six the discrepancy still vanishes through degree five on the critical graph because the transverse error has order at least three and is squared. Thus $G-F$ belongs to the gradient ideal everywhere and
$ G-F=V dot nabla F $
for an affine vector field $V$, by page 281. It vanishes at every center except possibly the one of length six.

== Noncollinear support
If the field is nonzero it vanishes on a line containing all the shorter clusters. Thus it has fixed direction, and does not vanish at the large center. That direction is tangent there by differentiating the identity. Choose the local coordinates of page 282. On $x=g(y)$ the gradient of $G-F$ vanishes to order at least three by the graph agreement. As on page 243 the first component forces $V_x-g' V_y$ to vanish to order at least three on this graph, since $F_(x x)$ is a unit. This contradicts the nonzero quadratic coefficient at length six. Hence $G=F$.

== Collinear support
The field vanishes on the full line since it vanishes at two centers. By the Hessian calculation on page 240 and the common transverse tangent it is of the form $(0,c y)$. Write
$ F=P(x)+y^2 L(x)+y^3 M(x)+a y^4. $
The other polynomial has coefficients $(1+2c)L,(1+3c)M,(1+4c)a$. If some length is at least four with nonzero quadratic coefficient of the critical graph, comparison of $-L'(x_i) slash P''(x_i)$ forces $c=0$. Page 287 deals with the zero coefficient and with length seven.

#pagebreak()
#tag[287   /   SEVEN OR THREE ON A LINE]
= The remaining collinear arguments
Continue in the collinear setting of page 286. If the graph coefficient vanishes at a cluster of length at least four, $L$ has a double zero there. If $L$ is nonzero, the other two positions are simple since $deg L<=2$. This would give length seven, excluded on page 286. If $L=0$, all three have length at least two. A length at least four requires $M$ to vanish there. In fact $a$ must also vanish by the zero graph coefficient and the residual order. Then the polynomial is at most linear in $x$ in its terms involving $y$. The coefficient of the leading $y^3$ term in the residual at either other point is $M(x_j)$. It is nonzero since $deg M<=1$ and $M$ cannot be identically zero with $a=0$. Page 285 therefore fixes $c$ in these cases too.

If all lengths are at most three they must be three each. Both $L$ and $M$ vanish at the three positions, hence identically. Comparing the residual quartic coefficient at any one position fixes $a$ by page 285. This proves equality in all cases of page 286.

== A point of length seven
Use the form on page 282 in coordinates with the large position at zero and $x=0$ its tangent. In that notation $k!=0$, $f_3=f_4=0$, $f_5!=0$. No exterior point is on the tangent since $F(0,y)=A k^2 y^4$. Put $u=y slash x$, $w=1 slash x$ at any exterior point. Then
$ w^4 F slash A=(w-k u^2+b u+c)^2+f_5. $
The expression in parentheses cannot vanish at a critical point, by differentiation in $w$. The $u$ derivative forces $2k u=b$. Thus all exterior positions lie on a single line through zero.

Take this line to be $y=0$ by a shear, so $b=0$. The coefficient $k$ is then measured by page 285. The gradient in the $y$ direction is simple transversely at the exterior points since the expression in parentheses is nonzero. Hence the two exterior roots counted with multiplicity and zero account for the cubic derivative on the line. Their positions and some nonzero height difference fix $F(x,0)$, determining $A,c,f_5$. In case of a double exterior position its two heights fix its local order as on page 247.

#pagebreak()
#tag[288   /   TWO CURVILINEAR POSITIONS]
= The two remaining partitions
With just two curvilinear positions and no length seven the only possibilities are $6+3$ and $5+4$. Place the larger at zero and the other at $(1,0)$. The first tangent cannot be the line through the two points. Indeed a corank-one point of length at least three on its tangent line contributes at least three to the degree of the restricted derivative. A second position would force this derivative to vanish identically, contradicting different heights. Thus both tangents are transverse. Use the shear to make the first tangent $x=0$.

Let $r=3$ or $4$ denote the second length. First take $k!=0$ in the formula on page 282. With $w=1 slash x,u=y slash x$, put
$ J=w^4 F slash A=(w-k u^2+b u+a-1)^2+p w+q u+h, $
where $a=1+c$ and $(p,q,h)=(f_3,f_4,f_5)$. At the second position $w=1,u=0$, the two critical equations are
$ J_u=w J_w-4J=0. $
They give $q=-2a b$ and $h=a/2-a^2-3p/4$. Also $J(1,0)=a/2+p/4!=0$ after subtracting the first height.

#band[In both partitions $a b!=0$.]

If $a b=0$ then $q=0$ and $p!=0$, since otherwise the length at zero is seven. Thus $r=4$. The equation $J_u=0$ is the product of the linear factor $b-2k u$ and $w-k u^2+b u+a-1$. On the first factor through the second position the other equation has order at most two since it is a nonzero quadratic in $w$. On the second factor the other equation becomes $-3p w-4h$, of order at most two after substitution. If both factors pass through this position, $a=b=0$ and the first order in $w$ must be simple by corank one. The sum is then at most three. Here the lengths add by intersection with a product, equivalently by the orders after restricting to the two smooth graphs. This proves the assertion.

#pagebreak()
#tag[289   /   A PURE POWER CALCULATION]
= Fixing the last slope
In the first case of page 288 put $B=b^2 slash (4k)$ and $z=1-2k u slash b$. On $J_u=0$ we have
$ w=a slash z+1-a-B+B z^2. $
Substitute into $z^2 (w J_w-4J)$. The resulting polynomial has constant term $-2a^2$ and degree at most $r$. Here $p=0$ for $r=3$. Since the local length at $z=1$ is $r$, the polynomial is $-2a^2 (1-z)^r$. Its coefficients of degrees one, three and four before comparison are
$ a(2-2a-2B-3p), quad -14a B, quad -3B p. $
Consequently the possibilities are
#table(columns:(1fr,1fr,1fr,1fr),stroke:none,inset:5pt,
 fill:(x,y)=>if calc.even(y){rgb("#f1f5f6")},
 [$r$],[$a$],[$B$],[$p$],
 [3],[$7 slash 27$],[$-1 slash 27$],[0],
 [4],[$28 slash 75$],[$-16 slash 75$],[$-98 slash 225$])
The measured $k$ determines $b^2$ and the height at $(1,0)$ gives $A$. The choices of $b$ are interchanged by reversing $y$. The residual coefficient of odd degree at the even-length point changes sign. Page 285 selects it.

== Zero quadratic coefficient
Here the lengths are $5+4$. Instead write
$ J=w^2+(b+c u)w+d+e u+g u^2+h u^3, quad h!=0. $
Then $d=(-2-3b) slash 4$, $e=-c$. If $c=0$, $J_u$ depends only on $u$ and has order at most two. Corank one or direct substitution gives length at most two. Thus $c!=0$. Solve $J_u=0$ as $w=1+p u+q u^2$. Vanishing of the first three coefficients above the constant in $w J_w-4J$ gives
$ b=-32/15, quad p=-5c/12, quad q=-25c^2/864. $
Now $A$ is fixed by the height and $h=-c q/3$. The leading residual coefficient at zero is $-A h^2/4$, fixing $abs(c)$. Reversal of $y$ is again decided by the length-four point. This completes the curvilinear classification.

#pagebreak()
#tag[290   /   ONE POINT OF CORANK TWO]
= The exterior data determine the cubic
There is at most one center of corank two. The two derivatives restricted to a line through two such centers would have double zeros at both. Let the center be zero and subtract its height, so
$ F=C+Q $
with $C,Q$ homogeneous of degrees three and four. First take at least two exterior centers. All centers cannot be collinear. Moreover no exterior points lie in the same projective direction. For a nonzero vector $v$ the critical equation along its line reduces to $nabla C(v)+t nabla Q(v)=0$ at $t v$ for $t!=0$, and $nabla Q(v)!=0$. The same computation shows that at any multiple exterior center the tangent is never radial.

#band[At an exterior center $P$ one has $C(P)=4 F(P)$. This identity extends along the critical graph through any order below the local length, with the right side held constant.]

Indeed $C=4F-(X,Y) dot nabla F$ by Euler. Along the critical graph the gradient vanishes to the local length and the height difference to one higher order. Thus Taylor data on each graph give Hermite interpolation conditions on $C$ in distinct projective directions. Page 285 recovers the quadratic graph terms when needed, since zero is off each tangent.

== How many conditions?
At a point of type $D_4$ or $D_5$ at zero the total exterior length is five or four. Use up to three conditions at each exterior position. This gives at least four in total. They fix a binary cubic, since a difference would have at least four projective zeros counted with multiplicity.

At type $D_6$ the exterior length is three. We also know the double line by the largest differences at the origin, using page 253 and both components on page 283. This is a further double zero of the difference, distinct from the exterior directions since $nabla C$ vanishes there. At $E_6$ or $E_7$ the cubic is a cube of a linear form. Its two values in independent directions determine that form by real cube roots.

Finally, with $C$ fixed, the quartic difference has a double projective zero at every exterior position by the gradient equations, improved to a triple zero at any multiple position by the tangent. That gives at least five zeros unless there are just two simple exterior points. Page 291 addresses that case.

#pagebreak()
#tag[291   /   THE TRIPLE LINE AND A SINGLE EXTERIOR POINT]
= Completing the exterior calculation
Two simple exterior positions force length seven at the origin, hence $E_7$. The quartic must vanish along the triple line of the cubic, or the length would be six. That direction is distinct from the two exterior ones and supplies the fifth zero needed on page 290.

Now assume one exterior position $P=(1,0)$, of length $r$. Its tangent is not radial, by page 290. Use the shear of page 284 to make it $x=1$. Along $y=0$ the derivative $F_y$ then vanishes doubly at both ends and so vanishes identically. The derivative along the line has a double zero at zero and a simple zero at one. The height at one fixes $A!=0$ in the representation
$ F=A(x^4/4-x^3/3)+C x(x-1)y^2+(D+E x)y^3+H y^4. $
The quadratic term in the graph at $P$ is $-C slash A$. It is measured whenever $r>=3$. On that graph the residual coefficients in degrees three, four and five are
$ D+E, quad H-C^2 slash (2A), quad -C E slash A. $
This follows by substituting $x=1-(C slash A)y^2$ since any further correction changes the value only from degree six.

#band[All coefficients are determined from the data, apart from two sign checks on page 292.]

+ If $r=2$, the origin has type $E_7$. Its cubic forces $C=D=0$ and its length forces $H=0$. The residual cubic fixes $E$ by page 285.
+ If $r>=3$, $D=-E$. At $r=3$ the known residual quartic fixes $H$. If $C=0$ the length six at zero forces $D=0$. Otherwise the cubic has a double line.
+ At $r=4,5$ we have $H=C^2 slash (2A)$. For nonzero $C$ the fifth coefficient determines $E$ even if that coefficient vanishes. For $C=0$ the remaining polynomial has the term $D(1-x)y^3$, $D!=0$, so $r=5$ and the origin has type $D_4$.

#pagebreak()
#tag[292   /   THE TRANSVERSE SIGNS]
= Two local comparisons at the origin
First consider $r=3$ on page 291 with $C!=0$. The double line is $x=w y$ with
$ w^2=-C slash A, quad D=-2A w^3/3. $
Write $Z=x-w y$. The cubic becomes $Z^2 (-A Z/3-A w y)$. The quartic vanishes along the double line, since the length is six. Its coefficient $b$ on $Z y^3$ is nonzero by squarefreeness. With $L=-A w$ the coefficient in degree five after solving out $Z$ along this line is $-b^2 slash (4L)$ as on page 281. The oriented long coordinate $U$ has linear term $L y$ times a positive constant along the line. Thus the local type is $D_6^-$ independently of the sign choice.

The local orientation algorithm on pages 211–213 therefore gives the absolute order of the long coordinate, including the orientation outside the exceptional block. Indeed the original leading edge directions are those of the scaled points: both original coordinates have weight $s$. Parallelism is detected by strict inequality in the triple test and the relative sign on any parallel pair is unchanged. Use any nonexceptional edge. Its leading $y$ component is calibrated on page 284. Its sign relative to $U$ gives the sign of $L$, which determines $w$ and $D$.

== The other sign
At $r=5$, $C=0$ the local cubic at zero is $-A x^3/3+D y^3$. On the graph at one the residual coefficient at degree six is $-D^2 slash (2A)$, so we know $abs(D)$. To fix the sign, apply page 257 to the local four-point cluster. The triple bases and the strictly higher weight of the fourth row apply with both first-coordinate weights equal to $s$. The relative index signs therefore match, and the affine comparison gives a linear map between the two central cubics.

In the physical coordinates at zero this map preserves the differential of $y$, since the leading differences span the plane and their $y$ components are calibrated. Comparing $x^3$ and $x^2 y$ then fixes the first coordinate, forcing equality of $D$. This determines the first polynomial in the last case of page 291.

#pagebreak()
#tag[293   /   FITTING THE LOCAL CHARTS]
= Why the frames suffice
We now have the same first polynomial for both arcs after a real affine change. At each corank-one center of length at least three we also have the same order in a local coordinate. Indeed either page 283 gives both components or the transverse order on page 284 suffices. In the two-center cases the line cannot be tangent at length at least three by the argument on page 288. At length two use the two heights. This settles the local univariate parameters by page 247.

#band[At a remaining center of corank two the original four-label probes still recover all local parameters in one common chart.]

For $D_4$ apply page 257 with the equal weights. If both components of leading differences are calibrated, the cubic symmetry is fixed immediately. In the two-center case the calibrated transverse component suffices since the cubic in page 291 has nonzero $x^3$ coefficient and no $x^2 y$ term. For $D_5,D_6$ the local triple comparisons of parallel directions are unchanged by the equal weights, as on page 292. The repeated line is transverse to every exterior chord, since the cubic gradient vanishes on it and the quartic gradient does not. Use the known orientation on that line for the argument of page 260.

When the exceptional block there is nonempty, reflection of the short coordinate changes some leading vector. If only the transverse component is known, it still changes. Indeed in the two-center case the simple line of the cubic cannot contain the other center, since the cubic takes four times its nonzero height difference there. The short coordinate direction is this simple line. If all leading edges are horizontal in local normal form, use pages 261–262 with $j=3$. The weight increase after the third row remains strict.

At $E_6,E_7$ rescale again by page 251 starting with equal previous weights. The new weights satisfy the strict inequalities there. The calibrated transverse component fixes the orientation of the new $Y$ direction by page 264, since no exterior chord is on the triple line. Thus the smaller exceptional inverse uses at most four labels. All index decisions in this paragraph and above use only first differences of heights. In the second case on page 292 the sign of $D$ itself need only be fixed for the class, since the cubic indices and the transverse sign at the other position are already known.

#pagebreak()
#tag[294   /   RETURN TO THE ORIGINAL DISK]
= The parameter of degree four
For the miniversal family of the central quartic one basis coefficient has degree four in the states. It can vary even when all lower coefficients vanish. We explain why the local parameter calculation still determines it.

Use the vector space of all real polynomials of degree at most four near the common first polynomial $F$. Its dimension is fifteen. Evaluation in the local critical algebras of $F$ is surjective by page 281. The kernel has dimension six and consists exactly of the polynomials
$ V dot nabla F quad "for affine fields" V. $
Indeed these give six independent polynomials by the highest degree argument on page 281. They are the tangent space of the action by affine changes of the two variables.

#band[Take a common affine slice with complementary tangent space of dimension nine. Every nearby polynomial is taken into the slice by a unique affine change close to the identity.]

This is the inverse function theorem on the slice times the affine group. Apply these changes to the scaled arcs. They preserve the original order since both coordinate weights are the same. They also preserve all calibrated leading differences since the changes specialize to the identity. Now choose the same local charts on this slice for both families. As on page 247 the map to the product of the local miniversal bases has invertible derivative. The parameter equalities on page 293 give equality of the two parameter germs in this slice. Thus the scaled polynomial arcs are affinely equivalent.

Undoing the scaling preserves analyticity of this affine change on the splitting disk. Its translation is multiplied by $t^s$. The equivalence descends to the original parameter even if we used ramification. Indeed compare the two original quartic normal forms, retaining the matrix and translation as six unknowns. At the limiting matrix the derivative of polynomial comparison in these variables has rank six, again by absence of affine syzygies. Select six coefficient equations with invertible derivative. Their unique analytic solution on the base gives the change already found after ramification. The other equations then hold by injection.

This proves the upper bound on page 280. It also explains the role of the modulus. The nine-dimensional slice carries all local critical values and deformation directions simultaneously. No choice of a central modulus from a list of real representatives is needed.

#pagebreak()
#tag[295   /   A POSITIVE DEFINITE LOWER EXAMPLE]
= Five exterior critical points
For the other direction start at a scaled quartic $F=C+Q$ with
$ C=x^3/3-x y^2, $
$ Q=x^4/4-x^3 y/10-3x^2 y^2/2+3 x y^3/10+4y^4. $
The quartic is positive definite and squarefree. For example $Q(1,z)$ has positive leading coefficient, no real root by Sturm division and discriminant $189976957/4000000$. The direction at infinity is nonzero.

The origin is a $D_4$ point. For every nonzero critical point write $z=y slash x$. The direction $x=0$ is excluded by the gradient equations. Equating the two directions of the gradients of $C$ and $Q$ gives
$ S(z)=160z^5+3z^4-130z^3-4z^2+10z+1=0, $
$ x=2z slash Q_y (1,z), quad y=z x. $
There are five simple real roots by the consecutive intervals with endpoints
$ -1, quad -1/2, quad -1/4, quad -1/5, quad 0, quad 1/2, quad 1, $
omitting the interval from $-1/2$ to $-1/4$. Substitution or a gcd excludes zeros of $Q_y (1,z)$ on them. These five positions are simple by the total length.

== The two incidence checks
Modulo three the quintic is irreducible. Thus the exterior positions are transitive under the Galois group and adjoining their coordinates and $sqrt(2)$ does not give $sqrt(3)$ by the argument on page 268. No three exterior points are collinear. Otherwise an orbit of collinear triples would use each of the five points equally often, hence contain at least five triples. Two must share a pair, since five triples use fifteen pairs with repetitions. That would give four collinear points, impossible on two cubics without a common component.

The chords from the origin have distinct directions. None is parallel to an internal edge in the two configurations on page 267. Indeed their slopes $y slash x$ are nonzero and cannot have square $2 plus.minus sqrt(3)$, since the field does not contain $sqrt(3)$. The set of those two squares is closed under reciprocation.

#pagebreak()
#tag[296   /   SHARPNESS AT THE FIRST MODULUS]
= Lifting the quartic example
Vary the polynomial of page 295 on a nine-dimensional affine slice as on page 294, defined over the rationals by choosing a complement to the affine fields. Use the moving center and four coefficients on page 269. The implicit parameter map has the same invertible derivative, now with five exterior values. We again obtain the two internal configurations, even with the fourth height perturbed to break its tie. Both solutions have distinct labelled heights in common and are interchanged by conjugation over the exterior splitting field with $sqrt(2)$ adjoined.

On the original disk take weight one for both coordinates and multiply the scaled height by $t^4$. All varying terms of degree below four acquire positive powers in the original variables. Terms of degree four vary analytically and reduce to $Q$ at zero. Thus the two central germs agree, including their modulus.

#band[All ordinary integral triples agree. All separate stationary scalar tables agree, also with any fixed rational series rows appended. The number of minima differs by one.]

Indeed use the height and conjugation argument on page 271. For the integral comparison put $tau=t^3$ as before. A triple of internal positions gives the rows agreeing modulo $t^4$ by the nonzero internal areas. A triple with at most one internal point gives the rows agreeing modulo $t$, since the limiting area is nonzero. With two internal points the order consists of the rows agreeing modulo $t$ with the two internal entries also agreeing modulo $t^4$. The nonparallelism on page 295 gives equality by the determinant order. The four-label comparison of page 271 still has coefficient $1+q$ by page 257 with equal weights.

The statistical realization is available in one fixed nine-entry model by pages 96–101. The center is fixed before the signs of $q$ are chosen. This proves sharpness for both claims on page 280. #h(1fr) □


== Verification
#raw("invariants/lab/check_quartic_inverse.py") verifies the graph substitutions on pages 291–292, the pure power and zero-curvature calculations on page 289 and the exterior polynomial on page 295. A second check encloses all five exterior positions by rational intervals and excludes zero from each of the ten area determinants. The classification of the limiting configurations, analytic parameter recovery and descent are written arguments.
#pagebreak()
#part[XXII   /   Cubics in three variables][297   /   A MODULUS AT EIGHT]
= Five labels at a real $P_8$ point <cubic-inverse>
Consider an analytic potential whose residual germ starts with a homogeneous cubic in three variables, defining a smooth complex projective curve. This is the simple elliptic family $P_8$. Assume its eight critical points are real and simple on the chosen side. Keep the parameter, the labels and the ranks of the split quadratic directions. The cubic, including its real form and modulus, is hidden.

#band[*Cubic inverse theorem.* In the observation model of page 273, five labels are necessary and sufficient both for the individual Morse indices and for the real analytic right class over the original disk. Arbitrary separation rates and height ties are allowed.

For the indices use only the initial terms of the height differences and the record of exact ties. For the class use the entire marked height germs.]

The lower bounds already hold at equal pair orders by the reconstruction theorem on page~267 of the foundation. We prove the upper bounds. First we reconstruct a cubic polynomial from a possibly nonreduced critical scheme. When a singular point has two residual variables we use one exterior label in the measurements on that cluster. Finally the local inverses must agree in the same affine coordinates.

== Recognizing the family
In corank $k$ the quotient by the central derivatives has length at least $1+binom(k+1,2)$ by retaining degrees through two. For $k=3$ there are twenty monomials through degree three and at most twelve relations. Equality at length eight requires three independent quadratic derivatives without linear syzygy. There can be no common projective zero. Indeed the fourth power of the maximal ideal then vanishes by the length count. Every quartic must therefore be in the ideal of those three quadrics, since no lower cancellations are possible.

Thus through length eight the only addition to the simple types is $P_8$, by pages 94–96. The ratio of the first height order to the least pair order is three here, distinct from the three alternatives at length eight on page 274. The type need not be supplied.

#pagebreak()
#tag[298   /   THE FIRST CUBIC]
= One scale and several centers
Write $f$ for the central cubic. The three derivatives form a regular sequence. Their quotient has Hilbert series $(1+z)^3$. Higher terms of the central germ can be removed by the weighted argument on page 83, since all weights above three vanish in this quotient. By page 21 use a miniversal family with homogeneous representatives of the eight basis elements, including the constant and the varying cubic.

Discard a common constant. For the coefficients of the lower basis elements of degrees $j=1,2$, take the least ratio of their orders to $3-j$ and call it $s$. Such a term must occur. Rescale the coordinates by $t^s$ and the function by $t^(3s)$, allowing ramification. The limiting polynomial $F$ has top part $f$. It cannot be a translate of $f$ with an added constant, since the quadratic part of a translate lies in the span of the derivatives.

#band[All points are bounded after rescaling. There are at least two distinct limiting positions, called centers, and their heights are not all equal. In particular $s$ is the least pair order and $3s$ is the first height order.]

An unbounded sequence would give a nonzero common zero of the leading derivatives. The critical algebra of $F$ has length eight by reduction in highest degree, as on page~269 of the foundation. Each local length equals the number of sheets there. By page 299 every such length is at most six and every local germ is simple.

Suppose the common height were $h$. At each center the weighted Euler identity in local normal form puts $F-h$ in the local maximal ideal times the gradient ideal. Global reduction in degree three gives $F-h=V dot nabla F$ with an affine field $V$ vanishing at each center, by page 239 in three variables. Its linear part is one third of the identity by the absence of linear syzygies of the top derivatives. This contradicts the two centers.

For the related problem of isotopy classes of Morse cubics, see V. A. Vassiliev, #link("https://arxiv.org/pdf/2404.17891#page=47")[*Isotopy classification of Morse polynomials of degree 3 in real three-space*, §8] on two singularities. We give the local calculations needed for the marked inverse.

#pagebreak()
#tag[299   /   WHICH CLUSTERS CAN OCCUR?]
= The local lengths of a cubic
A center with zero Hessian would give a translated homogeneous cubic. At a center with Hessian of rank one write the quadratic term as a square with nonzero coefficient. On its kernel plane the cubic is nonzero since a homogeneous ternary cubic divisible by a linear form is singular in projective space. Three distinct lines give $D_4$. On a repeated line the coefficient of the transverse variable times the square along the line must be nonzero by smoothness. Splitting the square therefore leaves a nonzero fourth power along that line. A double line gives $D_5$ and a triple line gives $E_6$ by pages 94–95.

== One-dimensional kernel
Take the kernel as the $x$ direction and the transverse variables as $y,z$. A nonzero pure cubic in $x$ gives $A_2$. Otherwise the term $x^2 L(y,z)$ has $L!=0$ by smoothness. Splitting the transverse quadratic form of matrix $H$ gives residual quartic coefficient $-L H^(-1) L^T/2$, using Hessian normalization. If nonzero this gives $A_3$.

In the null case choose coordinates so that the function at the center is
$ y z+x^2 z+x(a y^2+b y z+c z^2)+C(y,z), $
where $C$ is homogeneous cubic. The critical graph starts with $y=-x^2$ and $z$ of order at least three. Its fifth coefficient in the residual value is $a$. If $a=0$, $z$ has order at least four and the sixth coefficient is $-C(1,0)$. These cannot both vanish or the polynomial would be divisible by $z$. This gives $A_4$ or $A_5$.

#band[Consequently a multiple center has type $A_2$ through $A_5$, $D_4,D_5$ or $E_6$. Its type is detected by its length and the internal pair and height orders, using the local calculation on page 252.]

Indeed eliminating a nonsingular direction preserves the least scaled coordinate order of a difference. Subtract $s$ from the pair orders and $3s$ from the height orders. At lengths four and five the curvilinear ratios are five and six, compared with three and four for $D_4$ and $D_5$. Length six needs no further test.

#pagebreak()
#tag[300   /   DETERMINANT COMPARISONS]
= Coordinates, tangents and quadratic terms
Use the original order. In the scaled positions write $c_(i j)=delta(i j)-s$ for the contact of a pair and $theta_(i j)$ for the first coefficient of the difference from $i$ to $j$ at that order. A positive contact groups the two labels at one center. An affine volume uses four ordered labels and the rows consisting of one and the three scaled coordinates.

#band[For a determinant on a selection of labels, work first in scaled coordinates. Subtracting a column from another in the same cluster extracts at least the corresponding contact. At a curvilinear center one may extract the full Vandermonde of the selected local coordinates. Restore row costs of $0,s,s,s,2s$ for minors through size five.]

The Vandermonde assertion is page 236 applied to the analytic critical graph with a coordinate nonzero to first order along the tangent. After division the columns specialize to the successive Taylor coefficients. With just two columns one can instead divide their difference by $t^(c_(i j))$, retaining the vector $theta_(i j)$. These bounds hold for arbitrary monomial rows after removal of the row factors.

For a four-set, equality in the resulting lower bound on colength holds exactly when the leading volume there is nonzero. If two such four-sets share three labels, the union and intersection bounds give a positive conditional difference whenever their extracted orders sum to at least the sum for the two four-sets. The gain is at least $s$ from the fifth row. Hence page 236 gives the ratio of the leading volumes with the common three columns first. In particular this applies to the Vandermonde bounds, which add nonnegative pair costs.

== Further rules
Two incident edges at one multiple center can use the sum of their contacts in the union bound by subtracting their common endpoint. For a pair in each of two clusters subtract within each cluster. Thus comparisons to a basis, or between two replacements of a basis, give actual leading components. Throughout the proof a zero volume at the stated order is recognized by strict inequality of colengths. No coefficient is requested in that case.

#pagebreak()
#tag[301   /   CURVILINEAR CENTERS]
= When the centers span space
Suppose every multiple position has a one-dimensional kernel. On each such cluster its leading vectors are parallel to the tangent. Use a coordinate $z$ along it. Once the leading $z$ differences have been calibrated in common units, they determine the full local order of the real labels.

#band[For length $m>=2$ they also give the residual coefficient of degree $m+1$ in that coordinate, using the first height differences after scaling. All lower nonconstant residual coefficients vanish.]

Indeed the least depth gives at least two leading $z$ positions. Integrate the residual derivative between two adjacent distinct leading positions as on page 285. The unit factor at the center is determined because the polynomial integral has constant nonzero sign in the open interval. The proof works with two transverse variables by the same implicit function theorem. At length at least three the quadratic graph vector modulo the tangent is the second divided difference at the center.

== Spanning centers
A basis of four centers and the exchanges on page 300 put all centers in a common affine frame. For an internal pair at $P$, replace one of the other vertices in a basis containing $P$ by the second label at $P$. The three replacements give the entire leading vector of the pair. At a center of length at least three take two chords forming a basis modulo the tangent. Replacing either of those exterior labels by a third internal label determines the two components of the quadratic graph vector modulo the tangent, after division by the known leading Vandermonde.

Compare two candidate cubics in this frame. At length $m<=5$ the difference belongs locally to the maximal ideal times the gradient ideal of the first. In fact the critical graphs agree to first order, and to second order for $m>=4$. Their discrepancy is squared after restriction to the first graph, so the value difference there has order at least $m+1$. Its transverse derivatives vanish at the center. This is exactly the membership calculation on page 239 with two transverse variables.

Global reduction gives an affine field vanishing on all centers. They span, so the cubics agree. The labelled local orders also agree.

#pagebreak()
#tag[302   /   COPLANAR CENTERS]
= What can be recovered on a plane?
Continue to assume only simple and curvilinear centers. A line contains at most two centers and is never tangent at one of two. Indeed each derivative on it has degree at most two. On a plane the common zero scheme of the three derivatives has length at most four. Two general linear combinations have no common component, since the common zero scheme is finite, including at infinity. Apply Bézout. A center with tangent in the plane contributes at least two.

With three or four coplanar centers there is therefore a transverse tangent. In the triangle case at most one multiple center is tangent to the plane. If it were the only multiple center it would have length six, impossible. Put the plane at $z=0$.

#band[The centers are determined in their plane up to an affine change. All leading $z$ differences within clusters are known up to one common scale. At transverse clusters of length at least three the quadratic graph vectors over $z$ are known in plane coordinates.]

Use an internal pair and two other centers. A transverse pair gives a nonzero volume at its predicted order and is detected this way. It gives the areas of all triangles through its center in common units by exchange. Holding the three centers fixed, exchange the extra internal label to compare transverse differences, retaining one endpoint in each cluster. All edges in a given transverse cluster are connected by incident comparisons. To read a quadratic vector use a triple there and one other center, in comparison with a pair there and two other centers. The vertical component of the tangent is one in the graph parameter. Therefore the resulting two plane determinants do not depend on the unknown tangent slope.

== Four centers
Shear one transverse tangent to the vertical. Then $F_z$ on the plane vanishes doubly at that point and at the other three points. It is a quadratic, hence zero by the three distinct directions. Thus
$ F=G(x,y)+z^2 M(x,y)+c z^3 $
with $M$ affine. The plane cubic $G$ is unique. A difference would vanish doubly at all four points and contain every joining line. Each plane Hessian is invertible by the plane length bound. All multiple centers are transverse.

#pagebreak()
#tag[303   /   A TRIANGLE OF CENTERS]
= A single undetermined plane coefficient
To finish the four-center case, a multiple center $P$ has $M(P)=0$ and residual cubic coefficient $c$. If all multiple centers have length two, all four centers must be double. Thus $M=0$ and page 301 determines $c$. Otherwise $c=0$ and the quadratic graph vector $B$ at a longer center gives
$ nabla M=-(nabla^2 G)(P) B. $
This determines $M$.

== Three centers
Choose any transverse multiple center and shear its tangent to the vertical. The restriction of $F_z$ to the plane is a homogeneous quadratic about this center vanishing at the other two. If one of those has tangent in the plane, the quadratic has a double directional zero there. Indeed the tangent is off the chord and its derivative kills $F_z$. Thus $F_z$ vanishes on the entire plane. At that planar tangent the transverse Hessian entry must be nonzero, since the full Hessian has rank two. The cluster is contained scheme-theoretically in the plane by the factor $z$ of $F_z$. Hence its length is at most two.

It follows that a longest cluster is transverse, of length $m>=3$. Put this center $P$ at zero and the others $Q,R$ at the first two coordinate vectors. Make its tangent vertical and subtract its height. Write $A,B$ for six times the heights at $Q,R$.

#band[All possible cubics now have the form
$ F=G+q x y z+z^2 (a x+b y), $
$ G=A(x^2/2-x^3/3)+B(y^2/2-y^3/3)+L x y(1-x-y). $]

The value and first derivatives fix the restrictions on the three sides, leaving only the product of the three line equations. The term $z^3$ vanishes by $m>=3$. Write $(r,u)$ for the measured quadratic graph vector at $P$. The graph equations and the residual coefficients $d_4,d_5$ give
$ a=-A r-L u, quad b=-L r-B u, $
$ d_4=-(A r^2+2L r u+B u^2)/2, quad d_5=q r u. $
We use $d_5$ only for $m>=4$. Substitution of the quadratic graph suffices since further corrections first affect order six.

#pagebreak()
#tag[304   /   THE LAST COEFFICIENTS ON A TRIANGLE]
= Determining the mixed terms
The plane Hessian at $P$ is invertible by transversality and $(r,u)!=0$, or the whole vertical line there would be critical.

If the tangent at $Q$ is in the plane, then $q=0$ as on page 303. Write that tangent as $(v,w,0)$, $w!=0$ by the chord condition. Its slope is known. Indeed the leading vector of an internal pair at $Q$ lies in the plane. Compare the triangle of centers with the two triangles obtained by replacing another vertex by the second label. Each nonzero leading area lies in the same plane. The union volume vanishes at its lower bound, so the conditional differences are positive. Expanding on the corresponding planar rows gives both components by page 236. Now $A v+L w=0$ fixes $L$. The same argument applies at $R$. This test for planar tangency uses only the scalar table and coefficients on at most four labels.

== Only transverse tangents
For $r u!=0$ the fourth coefficient fixes $L$. If $m>=4$ the fifth coefficient fixes $q$, completing this case.

Suppose $r!=0,u=0$, allowing exchange of the plane coordinates. If $A=0$ then $a=0,L!=0$ and $d_4=d_5=0$. Thus $m=5$. At $Q$ the Hessian kills $(q,0,L)$ and the cubic restricted to that direction is zero. The length there is at least three, leaving no length for $R$. Hence $A!=0$ and $m=3$.

#band[In all remaining cases $m=3$. The lengths at $Q,R$ are three and two in some order. At least one of $A,B$ is nonzero by page 298. Take $A!=0$, retaining $r!=0$ in the case $r u=0$.]

Write the two normalized tangents as $(v,w,1)$ at $Q$ and $(p,l,1)$ at $R$. Both $w,p$ are measured by comparing a pair at each of two centers with a pair at $P$ and the two exterior labels. Use the chord to $Q$ or $R$, respectively. The Hessian equations give
$ A v+L w=0, quad -L v+(B-2L)w+q=0, $
$ q w+2a=0, quad q p+2b=0. $
For known $L$ the first two give $q$. When $u=0$, $a=-A r!=0$ determines $q$ by the third equation. The last gives $b$ and hence $L$.

The vertical components put each transverse cluster in its local order. At the possible planar tangent the cluster has length two and the two heights suffice by page 247. Thus all the curvilinear parameters are aligned once the cubic is fixed.

#pagebreak()
#tag[305   /   TWO CURVILINEAR CENTERS]
= Two transverse axes
The only partitions left are $5+3$ and $4+4$. Put the centers at $P=0,Q=(1,0,0)$ with heights $0,h$, where $h!=0$. By a shear eliminate the two terms $x(1-x)$ times a transverse linear function using the derivative of $h(3x^2-2x^3)$. The transverse quadratics at the ends have rank one. Their kernels are distinct. Otherwise take the common kernel to be the $y$ axis. The $y^3$ term is zero by the lengths. The $y^2 z$ term is nonzero by smoothness and splitting $z$ gives length three at each end, a contradiction.

Use the respective kernels as the $y,z$ axes. The same length argument gives
$ F=h(3x^2-2x^3)+(1-x)A z^2+x B y^2+a y^2 z+b y z^2. $
Volumes with two labels at each end recover all leading differences on each axis up to independent scales. Indeed holding the other pair fixed, compare incident pairs by page 300. Volumes with three labels at one end and one at the other now give the quadratic graph components
$ k=-a slash (2A), quad l=-b slash (2B) $
along $z$ at $P$ and $y$ at $Q$. These use only the component transverse to the tangent and the chord.

#band[The two residual quartic coefficients, in order, are
$ -B^2 slash (12h)-A k^2, quad A^2 slash (12h)-B l^2. $
At $4+4$ both vanish, fixing the nonzero $A,B$ uniquely over the reals by a cubic equation.]

Indeed each is obtained by solving the two transverse equations to second order. At $5+3$ put the longer cluster first. Its fifth coefficient $b k^2$ vanishes, so $k!=0,l=0$. The first quartic gives $A k^2=-B^2 slash (12h)$. The sixth coefficient at $P$ is $-B^3 slash (216h^2)$. To see this substitute $x=-B y^2 slash (6h)$ and $z=k y^2$ through degree six. The missing graph terms start in degree four by evenness in $y$, so the value error starts in degree eight. Page 301 therefore fixes $B$ and then $A$. This completes the curvilinear cases.

#pagebreak()
#tag[306   /   A TWO-DIMENSIONAL KERNEL]
= A cubic on the exterior directions
Let $P$ be a center of type $D_4,D_5$ or $E_6$. Translate it to zero and set its value to zero. A chord to any other center is off its kernel plane. Otherwise all three quadratic derivatives on the line would have a double and a simple zero. Choose one exterior center $Q$, taking it to $(1,0,0)$ with the kernel at $x=0$. Put $v=(y,z)$.

#band[With $h$ the height at $Q$ one has
$ F=h(3x^2-2x^3)+x B(v)+C(v), quad h!=0, $
where $B,C$ are homogeneous quadratic and cubic. Write $g=B+C$.]

Indeed the rank-one quadratic has only the $x^2$ term. The critical equations at $Q$ eliminate the $x^2 v$ terms and give the formula. For $x!=0$ put $p=v slash x$. Then
$ F=3h x^2+(g(p)-2h)x^3. $
The exterior centers correspond to the critical points of $g$ at which
$ x=(1-g(p) slash (2h))^(-1), quad F=h x^2. $
The second derivative in the $x$ direction at fixed $p$ is $-6h$. Eliminating $x$ gives a function of $g$ whose derivative is $x^3$. In particular the lengths agree. At these centers all kernel vectors have zero $x$ component. A critical point of $g$ with $g=2h$ would give a singularity of the projective top at $(1,p)$ and is impossible.

== What data are missing?
For all exterior positions the signed coordinate $x$ is needed, since its square alone can leave the value of $g$ ambiguous. The next page gives a way to measure it. For $D_4$ we then recover the exterior positions in a common plane. For $D_5$ the exterior length is three, and for $E_6$ it is two. A single univariate polynomial describes each of these last two configurations. We must still check that choices of local coordinates at different centers are compatible.

#pagebreak()
#tag[307   /   KEEPING AN EXTERIOR LABEL]
= Projecting a cluster from one point
Write $B_P$ for the scaled local order on the labels near $P$ and $delta_P$ for its projected colength. Call a triple at $P$ a basis triple if the special fiber of its projected scaled order has embedding dimension two. Then the unit and the two plane coordinates are an integral basis. Indeed $x$ is analytic in those coordinates and the parameter, with zero linear part in the states at the center. In a length-three local algebra of embedding dimension two the maximal ideal has square zero. The assertion follows by Nakayama.

#band[For a basis triple $I$ and any exterior label $q$ specializing at $Q'$, the colength on $I q$ is $3s+delta_P (I)$. Exchanging $q$ for any other exterior label gives the ratio of their limiting $x$ coordinates.]

Use the original volume on page 300. On $I$ remove the evaluation determinant of a basis of its scaled order. Every scaled row has integral coordinates after this division. Specializing the affine rows gives the constant and the two plane coordinates, with the $x$ row zero there. The fourth column thus contributes $x(Q')$. In the union bound take the same factor on $I$ and the fifth row cost. The conditional difference is at least $s$. The proof also shows that the leading volume, divided by $x(Q')$, is the leading determinant of $1,y,z$ on $I$ up to the ordering sign.

== Comparing internal triples
Keep $q$ fixed and exchange a label of a basis triple for another one, again giving a basis. The two volume coefficients compare the internal determinants exactly. Indeed for any set $J$ of at most four internal labels, expansion at $q$ gives
$ delta(J q)>=abs(J)s+delta_P (J), $
with one additional $s$ at size four. Use supermodularity of $delta_P$ on the union and intersection. Hence the conditional difference is again at least $s$.

These arguments do not assume that the observer is given the scaled order. We will identify the required triples or show that the relevant exchanges are forced in both candidates. The upper bound is five original labels including the exterior one.

#pagebreak()
#tag[308   /   A CUBIC WITH DISTINCT LINES]
= Calibrating the exterior plane at $D_4$
In this case every triple at $P$ is a basis triple on page 307. The projection kills a one-dimensional ideal in the special local algebra, necessarily the socle, which is exactly the square of the maximal ideal. Thus the exterior $x$ coordinates are determined. Also the local triple determinant ratios give relative signs of the local Hessian determinants on the four labels, by the complementary test on page~250 of the foundation. Indeed the complementary test on two labels uses the unit row. Pages 50 and 257 then give the local plane indices, using only height comparisons. Add the negative rank of the square of sign $h$.

#band[Choose two incident edges at $P$ with independent leading vectors $v_1,v_2$. Use these as the basis of the kernel plane. Then every exterior position and every leading vector internal to any exterior center are known in the same three-dimensional frame.]

The leading differences at $P$ span the plane by page 257. Some two independent ones share an endpoint since the graph of incident edges is connected. The choice is detected by the volume of the three labels and $Q$ with the two contact costs extracted. Normalize the two vectors separately.

== Reading the components
Let $i,j,k$ be the chosen triple, with the edges based at $i$, and let $q$ be at $Q$. For an exterior label $r$ at a different center compare $i,j,q,r$ with $i,j,q,k$. The ratio gives the second component of $v(r)$ up to the column ordering sign, since $v(q)$ has zero limit and $x(q)$ tends to one. Use the other edge for the first component. Divide by the measured $x(r)$ to pass to $p$ on page 306.

For a pair $r,r'$ at the same exterior center compare $i,j,r,r'$ with $i,j,r,k$. The pair difference has zero leading $x$ component by page 306. Thus the common factor $x(r)$ cancels and the two edge choices again give both components. The costs for the two incident edges and for the exterior pair can all be extracted in the union, proving positivity by page 300. This argument also works over a second $D_4$ point.

#pagebreak()
#tag[309   /   THE FOUR EXTERIOR LABELS]
= Interpolating the exterior cubic
At $D_4$ the binary cubic $C$ has distinct lines. Thus the exterior polynomial $g$ has isolated critical scheme of length four. Positions, values and leading differences are now known by pages 306–308. The following calculation determines $g$ in the calibrated coordinates unless there is just one exterior position.

With four positions no three are collinear. The six-line argument on page 302 proves uniqueness. With three positions there is one double point. The only possible difference is a multiple of the three side equations multiplied together. Its Hessian at the double point is invertible for a nonzero multiple, whereas it must kill the common tangent. Thus the difference is zero.

== Two exterior positions
In the exterior plane use positions $(0,0),(1,0)$ with centered values $0,H$. Undo this change after interpolation. The values differ by the Euler argument of page 298 applied in two variables. Shear as on page 305 and use coordinates $u,w$. Then
$ g=H(3u^2-2u^3)+(a+b u)w^2+c w^3. $
Put a multiple point first, so $a=0$. For lengths two and two, $b=0$. The residual cubic coefficient in $w$ fixes $c$ by page 301 after division by the factor $x^3$ of page 306. For lengths three and one, $c=0$. The quadratic graph coefficient of $u$ over $w$ is $-b slash (6H)$.

This last coefficient is also measured. Compare the three labels at the longer center and one at $P$ to two there, one at the shorter center and the same label at $P$. Expanding the limiting columns after divided differences at the longer center amounts to taking plane areas in $p=v slash x$, multiplied by the product of the three exterior $x$ coordinates in each determinant. Indeed the fourth position tends to the origin, and one can divide each of the other columns in the remaining three rows by its $x$ coordinate. The leading $w$ differences and both $x$ coordinates are known. Thus page 300 gives the claimed coefficient.

In all these cases we have the whole first polynomial. Every exterior cluster is simple or curvilinear of length at most three. Its local order is known from the calibrated differences.

#pagebreak()
#tag[310   /   THE SECOND PLANE AND THE DOUBLE LINE]
= One exterior center, or three exterior labels
If all four exterior labels on page 309 are at $Q$, the plane germ there must also be $D_4$. A corank-one cubic germ in two variables has length at most three by the first calculation on page 299 with one transverse variable. Thus $B=0$ and the polynomial on page 306 separates. The same four-label index calculation applies at $Q$, now retaining an exterior label at $P$.

#band[For the analytic class the two local cubic identifications can be made in the same plane coordinates.]

With full heights, the local $D_4$ charts at $P$ agree by an affine identification as on page 257. Its limiting linear map identifies the two binary cubics $C$ and carries the leading differences of the labels to each other. In particular it matches the two chosen vectors on page 308. This gives equality of $C$ in that frame even in the separated case. In every case, once the first polynomial is common, use the same local charts on both sides. The symmetry left in each such chart fixes two independent leading differences by page 308, so is the identity. Page 257 then gives equality of the local parameters, also for the second cluster if present.

== A $D_5$ cluster
Use coordinates with $C=y^2 z$, leaving freedom to rescale $y$ and inversely rescale $z$ by the square. The coefficient of $z^2$ in $B$ is nonzero. The residual fourth power along $z$ has sign opposite to $h$ by splitting $x$. This fixes the local real form. Use the long and short normal coordinates $U,V$ of page 260. Their differentials at the center are nonzero multiples of $d z,d y$, respectively.

All parallelism and orientation comparisons on incident edges in pages 211–213 are available. The plane of leading vectors is embedded linearly and the extra coordinate has zero differential there. To apply page 307 we will need a basis triple and, in one case, the sign of an exchange of two such triples.

#pagebreak()
#tag[311   /   THE LONG COORDINATE]
= Three exterior positions counted with length
For $D_5$ a triple is a basis triple on page 307 exactly when its complementary pair within the cluster points along the long direction. Indeed the special local algebra in normal form has
$ U V=0, quad V^2=c U^3, quad U^4=0, quad c!=0. $
The kernel of the long pair projection is generated by $V,U^2$. Its annihilator is the square of the maximal ideal. Use complementary ideals on page~252 of the foundation. Conversely any other pair kernel has a linear term involving $U$, which does not annihilate $U^2$.

Nonexceptional pairs are exactly the long pairs and they are detected by page 212. Thus we have the exterior $x$ coordinates. For the last test on page 214, each triple obtained by omitting one of the two compared labels has a complementary pair containing the unused exterior member of the *local* five labels. It is a long pair. Hence page 307 gives that sign also. This determines the local indices and, given full heights, all parameters up to reflection of $V$.

== The polynomial on exterior directions
Write
$ g=d y^2+2b y z+c z^2+y^2 z, quad c!=0. $
Here $c$ denotes the transverse coefficient of $g$. Its critical points are on the graph $2c z=-2b y-y^2$. The values and lengths are those of
$ W(y)=d y^2-(2b y+y^2)^2 slash (4c). $
The exterior positions in this formula have distinct $y$ coordinates at distinct centers. With three centers use a nonexceptional pair at $P$ and one label at $Q$. Exchange the fourth label between the other two centers. The two volumes are proportional to their $x y$ products, where $y$ is in the plane of $g$. The common long vector cancels. Thus we have all $y$ coordinates up to scale, which is enough by page 310. With two centers the same normalization is free.

The derivative of $W$ is now known up to a factor. Different values at adjacent distinct positions determine it by integration. Restore the constant at zero. The fourth, third and second coefficients of $W$ determine $c,b,d$ in that order.

#pagebreak()
#tag[312   /   FITTING THE SHORT COORDINATE]
= The last reflection at $D_5$
If all exterior labels are at $Q$, then $W$ on page 311 is a pure fourth power times a constant. Order these three labels up to reversal by their parallel edges. The two outer values exceed the middle value for a negative quartic coefficient and lie below it for a positive one, by the derivative signs. The factor $x^3$ here is one. Normalize the magnitude by scaling $y$. Thus $b=d=0$, and $y mapsto -y$ is a symmetry of the whole first polynomial. Use it to align the two candidate orders at $Q$. With two or three distinct exterior centers any double cluster is oriented by its heights.

Now use the same local charts. With full heights suppose the two nonzero choices of $beta$ at $P$ differ by sign, with $V=beta slash U$ as on page 260. For an exceptional edge $i,k$ use a local exterior label $j$ outside its block. The pair $i,j$ is long. The leading plane area on $i,j,k$ changes sign, since the short component of the exceptional edge changes sign.

#band[If all edges are long, take instead the three deepest labels. The leading plane area again changes sign.]

Indeed page 261 gives the second divided difference of $V$ on these three with strictly negative order. Its contribution to the area after division by the Vandermonde dominates the bounded quadratic graph term. The coefficient is a fixed nonzero Jacobian. In both cases the triple is a basis triple by page 311. In the exceptional case the remaining two labels cannot both belong to the exceptional block.

Compare the volume on $i,j,k,q$ to that on $i,j,q,r$ with $q$ at $Q$ and $r$ at another exterior center. The latter has the same nonzero leading coefficient for both candidates since the long edge and the exterior positions agree. If all are at $Q$ use an internal pair $q,r$ there. Its tangent has nonzero $y$ component, and its leading difference agrees since the oriented local parameters agree by page 247. The extra contact is extracted also on the union by expanding after subtraction of the two exterior columns. As on page 307 the two volumes compare, so opposite signs are impossible. This fixes the local parameters.

#pagebreak()
#tag[313   /   A TRIPLE LINE]
= Measurements inside the $E_6$ cluster
Take $P$ of type $E_6$. The cubic and the transverse quadratic on page 306 may be written
$ C=y^3, quad B=d y^2+c z^2, quad c!=0 $
by a shear of $z$ and real scalings. Splitting $x$ at $P$ gives a residual fourth power along $z$ of coefficient $-c^2 slash (12h)$. This fixes the local real form. Normalize $abs(c)=1$.

#band[Keeping one exterior label $q$ in the tests gives the local $E_6$ inverse on pages 250–264. In particular we recover the plane indices. Given the full heights we recover the local parameters up to reflection of the long coordinate.]

To see this, by a moving affine change specializing to the identity keep $q$ at $(1,0,0)$. On a set $I$ at $P$ first require zero value at $q$. Divide the resulting rows on $I$ coordinatewise by $t^s (1-x)$. Their lattice has colength
$ Delta(I)=delta(I q)-abs(I)s. $
Indeed evaluation at $q$ is surjective. The conditional differences of $Delta$ are the original ones with $q$ retained in the common set. The normalized ratios are unchanged since $1-x$ has residue one on the cluster.

The new rows include $1,y slash (1-x),z slash (1-x)$. Every further row is $t^s$ times an analytic function on the local chart. This follows by subtracting the value at $q$ from each scaled monomial before dividing. Eliminate $x$ by its transverse equation. The two displayed nonconstant functions form analytic coordinates on the local plane. Make affine changes over the disk to align their constant and linear parts with the local normal variables. Subtract constant and linear parts from the further rows as well.

In the $E_6$ rescaling on page 234 the first three weights are now $0,3l,4l$ for some $l>0$. The reductions after removing weights are exactly $1,Y,X$ on the scaled algebra, since $4l<6l$. Every other row costs at least $s+6l$ before evaluation of an analytic function on that algebra.

#pagebreak()
#tag[314   /   FINDING A BASIS AT LENGTH SIX]
= A triangle inside the cluster
For clarity, the $E_6$ proof only compares minors of size at most three, with at most four labels in their union. The center and type tests use pairs and the corrected contacts on pages 252 and 254. They need the lower bound $6l$ on the fourth row weight. The curvilinear comparisons and the $3+3$ orientation use pages 236–238 and 246. A smaller $D_4$ uses page 257 and a smaller $D_5$ uses pages 255 and 260–262 with three rows. All determinant lower bounds hold for analytic functions after removing the weights. The full monomial colength criterion of page 234 is unnecessary. This proves the assertion on page 313.

#band[There is a detectable basis triple at $P$ containing a pair pointing along the long coordinate. Hence the exterior $x$ coordinates are measured by page 307.]

At the first local $E_6$ scale, use a triangle of distinct noncollinear positions, or two distinct positions and a leading internal direction off their line. This choice is visible by the area tests on pages 236 and 254, using $Delta$. If the positions are on one vertical line, page 245 gives $Y$ as a local coordinate in each multiple group. Otherwise for two positions at different $Y$ the required internal contact is supplied by page 254 using the other position.

Such a triangle has at least one difference with nonzero leading $Y$ component, which before this local rescaling points along the long axis. Its three rows $1,Y,X$ attain the contact bound. In the original local order $B_P$, use the actual normal variables before rescaling. They cost $3l,4l$, and higher monomials start at $6l$. Thus the unit and the two normal variables attain the projected colength. Every higher monomial has zero reduction in that basis. Indeed replacing any row by such a monomial strictly increases the determinant bound, with the same contact factor. Hence the special maximal ideal has square zero.

== Why such a triangle exists
Only the collinear case needs proof. There are at least two positions. If every internal direction were parallel to their line, each multiple position would count at least twice on it. The quadratic and cubic derivatives cannot both vanish on a line. Hence the only possible lengths are five and one. We rule them out on the next page under the assumed parallelism.

#pagebreak()
#tag[315   /   A HESSIAN SIGN AT THE EXTERIOR POINT]
= Two complementary five-label tests
At lengths five and one on page 314 the quadratic derivative $X^2+A(Y)$ vanishes identically on the line. Thus it factors as $(X-L(Y))(X+L(Y))$ with the first line containing both positions. Here $L$ is affine and nonzero since a double line precludes a simple point. The cubic derivative restricted to either line has degree three by the $E_6$ form. On the second line its zeros must all be at the longer position, since the simple point cannot be on both lines. The lines intersect there. The first partial has zero gradient there and the differential of the second kills the assumed tangent, so the symmetric Hessian vanishes.

Thus the longer position is $D_5$. Its leading directions at minimum contact follow its double line by page 253. In that direction both quadratic parts of the derivatives vanish. This would give a triple root of the restricted cubic on the first line, impossible with the other position. This proves page 314.

== Comparing a label at $P$ to one at $Q$
Let $S$ be the detected basis triple and $I$ its complementary triple among the six. In the local special algebra
$ R=RR[U,V] slash (U^3,V^2) $
with $U$ long, the square of the maximal ideal is its own annihilator. Thus $I$ is also a basis by page~252 of the foundation. Keep a long pair from $S$ and write $i$ for its remaining label. The special algebra on $I i$ is the quotient by the annihilator of the kernel of that pair, namely the quotient by $(U V)$. Indeed the pair kernel is $(V,U^2)$.

On that quotient the rows $1,y,z,x$ are independent. The linear part of $y$ is a multiple of $V$, $z$ has nonzero $U$ component, and the graph of $x$ contains $-c z^2 slash (6h)$ modulo $y^2$ and cubic terms. Thus the colength on $I i$ is $3s+delta_P (I i)$. On $I q$ it is $3s+delta_P (I)$ for $q$ at $Q$. The union bound of page 307 and $delta(I)>=2s+delta_P (I)$ give conditional difference at least $s$. The complementary test on page~250 of the foundation uses five labels too. Together they give the relative Hessian sign at $i,q$.

#pagebreak()
#tag[316   /   FINISHING THE TRIPLE LINE]
= Recovering the transverse sign
Use the notation of pages 306 and 313. In the plane of exterior directions the polynomial is
$ g=y^3+d y^2+c z^2, quad abs(c)=1. $
If the two exterior positions agree, then $d=0$. Otherwise the second one has $y=-2d/3,z=0$. The value there is $4 d^3 slash 27$, which is determined by the exterior $x$ coordinate on pages 306 and 314. This determines $d$ with its sign.

#band[The sign of $c$ is fixed by the comparison on page 315. In particular, just knowing the real form of the plane germ at $P$ would leave a further question about the exterior indices.]

Indeed the Hessian sign at the internal label $i$ is known by page 313 and the transverse sign $h$. The comparison therefore gives the Hessian sign at $q$. At $Q$ the known $x$ direction has sign opposite to $h$. The $y$ direction has sign that of $d$ if $d!=0$. At $d=0$ the two exterior sheets form an $A_2$ cluster and the higher of their two values has the negative residual direction. This leaves a single unknown factor of sign $c$. Thus the entire first polynomial and all indices are determined. At the other simple position apply the factor $x^3$ in the plane and the transverse sign of page 306.

== The reflection at $P$
With the full heights, the remaining $E_6$ choice on page 313 is reflection of the long variable. The central polynomial on page 306 admits the symmetry $z mapsto -z$, fixing both exterior positions. It induces this reflection in the local normal form at $P$. Indeed after solving the transverse equation the residual function is even in $z$. Eliminate higher weights by page 83 with an equivariant vector field, obtained by averaging over the group of order two. The leading form is already diagonal in the required variables.

Take a reflection-invariant affine slice on page 317 by averaging a projection onto the affine orbit tangent space. Choose the common chart at $P$ equivariantly as well. The monomial basis is stable and the decomposition of the parameter derivative on page 21 can be averaged before taking the flow. Thus reflecting the second family, if necessary, acts by the indicated reflection on the local parameters. At the exterior centers the local parameters are fixed by their heights, including in the double case. Thus the charts can be made to agree simultaneously.

#pagebreak()
#tag[317   /   RETURN TO THE BASE]
= How the local inverses fit together
For the indices, one adds the known negative rank of each transverse Hessian to the local residual index, and finally the given negative rank of the original nonsingular part. Curvilinear comparisons use only the first terms in the height differences. The local $D_4,D_5,E_6$ index decisions use just these terms too. In particular at two $D_4$ centers one may use page 308 at both ends without determining the common coordinate system of the two local cubic charts.

#band[For the analytic class we have a common first polynomial $F$ and equality of every local parameter in common charts. At a curvilinear point the order in a chosen tangent coordinate fixes those parameters by page 247.]

The space of polynomials of degree at most three in three variables has dimension twenty. The tangent to the affine changes at $F$ consists of the twelve independent polynomials $V dot nabla F$ for affine fields $V$. Independence follows by the highest terms of the partials, which have no constant or linear syzygies. These polynomials are exactly the kernel of the map to the product of local critical algebras by the reduction in degree three. Choose a common complementary slice and take the two scaled arcs into it by analytic affine changes specializing to the identity.

The arguments above apply on the slice. In particular all leading differences, and the observed orders on the original disk, are preserved by these changes. We can take the local charts to be fixed on this slice. The map to the product of the local miniversal bases has invertible derivative by the preceding kernel calculation and page 247. Equality of the parameters therefore gives equality in the slice, including the coefficient controlling the cubic modulus.

Undo the scaling. The linear change remains integral and the translation acquires the factor $t^s$. To descend the affine comparison use twelve independent coefficient equations at the limiting linear map, exactly as on page 294. The derivative has rank twelve by the same absence of syzygies, now for the central homogeneous cubic. The analytic solution is defined over the original disk. Adding back the split directions and the common height convention proves the theorem on page 297. #h(1fr) □

#pagebreak()
#tag[318   /   UNEQUAL RATES]
= Four integral labels still fail
We give examples with different pair orders. Besides sharpness they explain the role of the transverse sign on page 316. Write $epsilon=plus.minus 1$, $u=epsilon t^6$. In scaled coordinates let
$ F_epsilon=3x^2-2x^3+6 epsilon x z^2+y^3
 +a t^2 y z^2+b t^5 y z+d t^8 y $
$ quad +e t^6 z^2+g t^9 z+c t^12+k t^8 x y+l t^12 x^3. $
The eight varying coefficients are real analytic functions of $u$ shared by both choices. Use their respective initial values
$ (a,b,d,e,g,c,k,l)=(0,1,-3,42,-72,0,0,0). $
The actual potential is $t^3 F_epsilon (x slash t,y slash t,z slash t)$, so the central cubic has the required smoothness. The first separation gives $E_6$ at $P=0$ and $A_2$ at $Q=(1,0,0)$.

#band[Both arcs can have the same eight pairwise distinct labelled height germs. Every integral projection on at most four labels agrees, as does every separate scalar table at every stationary order. Yet the labelled Morse indices differ. A positive test on five labels distinguishes the two arcs.]

Near $P$ substitute $x=u X,y=t^4 Y,z=t^3 Z$ and divide by $t^12$. This gives
$ 3X^2+6X Z^2+Y^3+a Y Z^2+b Y Z+d Y+e Z^2+g Z+c $
$ quad +u(-2X^3+k X Y)+l u^3 X^3. $
At $u=0$ solve $X=-Z^2$. The remaining critical equations give
$ Y=12(Z+3)(Z-1)(Z-2), quad p(Z)=3Y^2+Z-3=0. $
The signs of $p$ alternate at $-4,-3,0,1,3/2,2,3$. Hence all six points are real and simple. At these points the limiting value reduces to
$ H(Z)=5Z^4-24Z^3-14Z^2+144Z-144. $
They are distinct. Indeed the coefficient columns of $1,H,dots,H^5$ in ascending powers modulo $p$ have determinant one modulo five. Thus their evaluation matrix is invertible in characteristic zero.

#pagebreak()
#tag[319   /   SIMULTANEOUS LIFTING]
= Keeping all eight heights fixed
Near $Q$ put $x=1+u^2 D,y=t^4 Y,z=epsilon t^9 W$. The three gradient equations after division by $t^12,t^8,t^9$ are
$ -6x D+6u W^2+k Y+3l x^2=0, $
$ 3Y^2+a u^2 W^2+b u W+d+k x=0, $
$ 12x W+2u(a Y+e)W+b Y+g=0. $
At zero the solutions are simple, with $Y=plus.minus 1$. The residual value $(F_epsilon-1) slash t^12$ is analytic in $u$. At zero it is $Y^3+(d+k)Y+c+l$, giving $minus.plus 2$ at these two points.

#band[Prescribe the six values $H(Z_i)$ in the units at $P$, with $Z_i$ the ordered roots on page 318, and the two residual values $minus.plus 2$ at $Q$. The coefficient system has a unique analytic solution near the indicated initial tuple.]

The critical points lift by the implicit function theorem with the eight coefficients free. At $P$ the derivative of the six values with respect to the first six coefficients is evaluation of
$ Y Z^2, Y Z,Y,Z^2,Z,1. $
These are a polynomial basis through degree five upon substitution for $Y$. The last two coefficients do not enter at zero. At $Q$ their two columns are $Y,1$, again invertible on the two positions. Apply the implicit function theorem a second time. Thus the prescribed heights are exact. All eight labels are accounted for, and all points stay simple.

== Which indices change?
At $P$ the weighted change of coordinates is invertible off zero and the divided function uses a positive factor. The residual plane Hessian determinant at the limiting label $i$ is $-p'(Z_i)$ and its first diagonal entry is $6Y_i$. Add a positive square in $X$. This gives the six indices $2,1,0,1,2,1$ for both choices of $epsilon$.

At $Q$ the transverse signs are negative in $x$ and the sign of $epsilon$ in $z$. The remaining sign is that of $Y$, by the leading term $6t^4 Y$ in the Schur complement. In the order $Y=+1,-1$ the two indices change from $1,2$ to $2,3$.

#pagebreak()
#tag[320   /   THE INTEGRAL PROJECTIONS]
= The same rows on four labels
Use the actual positions on the splitting disk, multiplying the coordinates on pages 318–319 by $t$. Their leading rows on the six internal labels at $P$ are
$ z=t^4 (Z_i+O(t^6)), quad y=t^5 (Y_i+O(t^6)), quad
 x=-epsilon t^7 (Z_i^2+O(t^6)). $
At $Q$ they are $x=t+O(t^13), y=plus.minus t^5+O(t^11), z=O(t^10)$.

#band[On the six leading plane points $(Z_i,Y_i)$ any three are affinely independent, and any four columns of $1,Z,Y,Z^2$ are independent.]

Four give an ordinary cubic Vandermonde up to row operations. Three are dependent exactly when their $Z$ sum is zero. The other three would then also have sum zero by the missing fifth degree of $p$. Thus the monic sextic would factor as two monic depressed cubics. Comparing degrees four and two with the square of $Z^3-7Z+6$ forces both linear coefficients to be $-7$. The cubic coefficient fixes the sum of the constants, so the linear term cannot differ from that square. This contradicts the extra term $(Z-3) slash 432$.

== Integral equality
On four internal labels use the unit and the three displayed coordinate rows. The leading matrix after removing the row powers is invertible. Thus their span contains $t^7 O^4$. Reversing the $x$ row on one side matches all four rows modulo that lattice.

On three internal and one exterior label use rows $1,x,z,y$ with respective orders $0,1,4,5$. The leading determinant is a nonzero triangle area. With two labels of each kind the leading determinant is nonzero by the internal $Z$ difference and exterior $Y$ difference. In both cases the rows match modulo $t^5 O^4$, which both spans contain.

The unit and coordinates generate each projected order as an algebra. The row comparisons therefore give equality of the integral orders, including smaller sets by projection. The pair orders are four within $P$, five within $Q$, and one between the two centers.

#pagebreak()
#tag[321   /   A SINGLE BINARY DECISION]
= The fifth label detects the sign
In complex series substitute $t mapsto i t$ in the first arc, with $i^2=-1$. Its $u$ becomes the one for the second arc. In the actual, unscaled positions the $x,y,z$ rows become the second ones multiplied by $i,i,1$, respectively. This follows directly in both charts.

#band[Every projected scalar table therefore agrees at every separate stationary order. This remains true with any fixed additional rows, each row having all its entries in a common $t^j RR[[t^4]]$ for some $j>=0$. These include the given heights.]

Indeed the substitution preserves valuations. Constant coordinate rescalings give invertible changes on any fixed space of jets. Form the stationary rows by killing the state derivatives through the chosen order as on page 229. The extra rows change by units individually. Complexification preserves all Smith orders, giving the claim over the reals.

== The positive test
Take the first three labels at $P$ in increasing $Z$ order as $I$, the fourth as $r$ and a label at $Q$ as $q$. The colengths on $I,I r,I q$ are respectively $9,16,10$. The rows on page 320 achieve these orders since higher rows cannot reduce the leading determinants. On $I r q$ the colength is eighteen. Indeed in scaled units every minor on the internal four costs at least $3+4+6=13$ by the distinct row weights through degree one and the least quadratic weight six. Expansion at $q$ and restoration of the row costs gives at least $13+5$. The extra row $z^2$ attains it by the four-column determinant on page 320.

The conditional difference is one. The successful coefficient of $t^7 e_r+lambda t e_q$ is therefore
$ lambda=-epsilon frac(det(1,Z,Y)_I,det(1,Z,Y,Z^2)_(I r)). $
The numerator is twelve times the first three roots' sum times their Vandermonde. The denominator is minus twelve times the four-root Vandermonde. Their ratio is positive by the root intervals on page 318. Hence a positive coefficient exists exactly for $epsilon=-1$. This verifies all the claims on page 318.

#pagebreak()
#tag[322   /   THE STATISTICAL CONSEQUENCE]
= One observation rule through length eight
Combine pages 273 and 297. Consider any analytic critical point of finite complex Milnor number at most eight. Suppose every nearby sheet is real and simple on the chosen side and the ranks of the split quadratic part are given. At length one use just the nonsingular data.

#band[Over this unrestricted class five labels are necessary and sufficient both for all the Morse indices and for the analytic right class. For indices the fifth label can be required already with eight distinct heights and three different pair orders. If the corank is at most two, the index bound drops to four.]

The observation rule uses the ordinary scalar readings and the successful numerical coefficients on the subsets, together with the height data specified on page 297. For the example of page 318 a single positive test suffices once the two candidates are specified. The general upper bound uses numerical ratios.

One fixed rational covariance model can exhibit both sides of the example, with strictly positive samples. Apply page 17 with three residual variables and Milnor bound eight. Use the same small factor in the realization of the two germs, by taking it sufficiently small for both in the open set of jets on page 20. Subtract the common value at a reference label in each family. The additive parameter terms disappear. The two resulting height lists agree, as do the integral projections through four labels and all separate stationary scalar tables. The extra scale direction is positive. The changed Morse indices therefore remain different.

== Exact checks
#raw("invariants/lab/check_cubic_inverse.py") checks the local graph calculations, the six ordered roots by rational sign changes, and the independence of the six powers of the height. It lifts the eight coefficients and the critical points simultaneously through degree seven in $u$ over the rational algebra of the roots. The option #raw("--csv") exports the coefficients in the basis $1,Z,dots,Z^5$ modulo $p$.

As a separate check, $p$ splits into six distinct linear factors modulo 499. In this specialization the code tests all 256 colengths for both signs, equality on all seventy four-sets, and 120 five-label comparisons per sign. The analytic lifting, equality for every stationary order and general classification are written proofs.

#pagebreak()
#part[XXIII   /   An optimal model for ternary cubics][323   /   EIGHT VARIANCES]
= A fixed model for the entire real $P_8$ family <cubic-model>
The realization on page 322 allows many diagonal entries. How small can the model be if we ask for every central smooth ternary cubic and all its analytic unfoldings? The central position may move as in the plane results on page 90.

#band[*Optimal realization.* Eight variances are necessary and sufficient. The following one rational four-dimensional diagonal covariance space works. Its rows have the form $(1,a,b,c)$ with
$ (a,b,c)=(-1/2,0,0), quad (1/2,0,0), $
$ (-1,-2,0), quad (-1,1,plus.minus 1), $
$ (1,4,0), quad (1,-2,plus.minus 2). $
The central samples lie on one explicit rational path of strictly positive samples. General analytic unfoldings use sample changes in the same model, including changes that break the symmetry of the path.]

In particular the two families on page 318 occur in a model of the smallest possible size for versal realization. One can even use the same factor for both likelihoods. The real equivalence allows the one positive scale square and a parameter-dependent additive term. This statement concerns the $P_8$ family. Page 322 also treats other types at length eight.

== Why the number is optimal
The sample of a diagonal model contributes at most one real parameter per diagonal entry. Simultaneous scaling is absorbed by scaling the state and adding a constant. At a central function of Milnor number eight the general unfolding requires seven independent directions modulo the gradient ideal and constants. Differentiate a proposed realization of a miniversal family at zero. State changes contribute only to the gradient ideal, and the central function itself has zero class by the homogeneous Euler identity. Thus the sample must supply all seven directions. This is the argument on page 74.

For the upper bound use two groups of one row and two groups of three. The transverse coordinates in a three-row group form a triangle. Its second and third moments give the two transverse terms in a real Hesse cubic. The motion of the center gives the last direction in the Milnor algebra.

#pagebreak()
#tag[324   /   A PATH WITH ZERO HESSIAN]
= Two triangles and two singletons
In group order take
$ a=(-1/2,1/2,-1,1), quad r=(0,0,1,-2), quad n=(1,1,3,3). $
Let $49/100<=u<=11/20$. Use the central variances $d_i=1+u a_i$ throughout each group. Write $M$ for the average with group probabilities $m_i=n_i/8$. After diagonal division at this center take
$ X_i=a_i slash d_i-M(a slash d), quad Z_i=r_i slash d_i. $
Separate the scale and write the normalized variances as one plus linear forms. In the first two groups use $X_i x$. In each triple take $X_i x+Z_i L_j$ with
$ L_1=-2y, quad L_2=y+sqrt(3)z, quad L_3=y-sqrt(3)z. $
This just scales the last state and permutes the last two rows if necessary. Subtracting the mean in $X$ changes the basis by the scale direction. Thus the linear model is fixed.

#band[Choose a signed group functional $N$ by
$ N(1)=1, quad N(X)=N(X^2)=N(Z^2)=0. $
Use group masses $W_i=(m_i+N_i)/2$, spread equally within each group. The actual sample entry is $8 d_i W_i slash n_i$.]

The four equations are nonsingular. In the indicated row order their determinant is $36 slash ((4-u^2)(1-u^2))^2$. Page 326 verifies positivity. With $R=y^2+z^2$ and $T=y^3-3y z^2$ the within-triple averages of $L,L^2,L^3$ are $0,2R,-2T$. Hence the means of all normalized linear forms vanish for $M$, and the first and second moments vanish for $N$. Page 64 gives zero gradient and Hessian for the profile.

== The remaining cubic
Put $H=M+3N$. The cubic of the profile is minus one sixth of
$ A x^3+B x R+C T, $
$ A=H(X^3), quad B=6H(X Z^2), quad C=-2H(Z^3). $
All three coefficients are rational functions of $u$. The overall factor can be absorbed by a real cube root.

#pagebreak()
#tag[325   /   THE REAL MODULUS]
= The Hesse parameter of the profile
A smooth real plane cubic is real projectively equivalent to a member
$ v_1^3+v_2^3+v_3^3-3k v_1 v_2 v_3=0, quad k in RR, quad k!=1. $
See A. Bonifant and J. Milnor, #link("https://content.ems.press/assets/public/full-texts/serials/lem/63/1/15340/online/10.4171-lem-63-1-2-2.pdf#page=33")[*On real and complex cubic curves*, Theorem 6.3]. A scalar on the equation is absorbed by scaling all three variables. Thus this classification applies to the leading function in real linear coordinates.

In the forms on page 324 set $v_j=x+L_j$. The Hesse polynomial becomes
$ 3(1-k)x^3+9(2+k)x R-6(1-k)T. $
When $A C!=0$, rescale $x$ and the pair $y,z$ by real cube roots to reduce the two pure coefficients to one.

#band[The coefficient still to be matched is
$ lambda=B slash root(3,A C^2), quad
 lambda(k)=frac(3(2+k),root(3,4)(1-k)). $
It suffices to traverse the whole real line with nonzero derivative. The value $-3 slash root(3,4)$ corresponds to the singular triangle $v_1 v_2 v_3=0$ and is skipped for smooth cubics.]

== Locating the center
Page 326 gives a zero $u_C$ of $C$ and a later zero $u_A$ of $A$. In the open interval between them, $A>0,C<0$. There $B$ has a unique zero. The coefficient $lambda$ decreases strictly from positive infinity to negative infinity. Thus for each $k$ one solves
$ 4 (1-k)^3 B^3=27(2+k)^3 A C^2 $
in this interval. There is exactly one solution, including at $k=-2$ where $B=0$.

It follows that the central cubic covers the required family. Higher order terms of the central germ are removable by page 298. The choice of coordinates fixes a real identification with the prescribed function. To get all its unfoldings we still need a differential calculation, since varying a single parameter only covers the modulus.

#pagebreak()
#tag[326   /   A RATIONAL SIGN CERTIFICATE]
= One interval for all smooth real classes
Define two rational functions, differentiating in $u$,
$ E=3C(X_4-X_3)+B(Z_4-Z_3), $
$ J=3A C B'-B(C A'+2A C'). $
The first tests sample changes within the triples. The second tests variation of the modulus, since
$ lambda'=J slash (3 A C root(3,A C^2)). $

Here is an exact sign calculation using only the four equations on page 324. For each rational function in the table, reduce to lowest terms with denominator positive at the left endpoint. For a numerator or denominator $P$ of degree $d$ use the coefficient list in *increasing* powers of $v$ of
$ (100+100v)^d P((49+55v) slash (100+100v)). $
The denominator lists are strictly positive. The table gives the numbers of positive then negative coefficients of the numerator. No coefficient is zero.

#table(columns:(54%,23%,23%),stroke:none,inset:4pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f2")},
 [Function],[Positive],[Negative],
 [$W_i-n_i slash 64$, $i=1,2$],[6],[0],
 [$W_i-n_i slash 64$, $i=3,4$],[5],[0],
 [$A$],[6],[1],
 [$B$],[2],[3],
 [$C$],[1],[5],
 [$E$],[0],[6],
 [$J$],[16],[0])

To reproduce the lists without inversion set $p=Z_3^2 slash Z_4^2$. Then
$ N_3=frac(X_1 X_2,(X_3-X_1)(X_3-X_2)-p(X_4-X_1)(X_4-X_2)), quad N_4=-p N_3. $
Use the constant and linear equations for $N_1,N_2$. This is also checked by independent matrix inversion in the script on page 328.

Descartes' rule gives one positive root for each of the three mixed lists. Direct substitution gives $C(1/2)<0<B(1/2)$ and $B(13/25)<0<A(13/25)$. Hence $u_C<1/2<u_B<13/25<u_A$. The table proves the derivative assertion of page 325 and the uniform strict mass bound $W_i slash n_i>1/64$.

#pagebreak()
#tag[327   /   SAMPLE DERIVATIVES]
= Six directions below the cubic
At a selected smooth cubic consider the critical algebra of the profile with its maximal ideal filtration. Its associated graded algebra is the quotient by the three partial derivatives of the cubic, by the regular sequence argument on page 298. The dimensions are $1,3,3,1$. We need the sample derivatives and one to span. Multiplying by the unit $S_w$ on page 18 replaces their span by that of the reciprocals of the eight normalized linear factors. For a factor $1+l$ use $1-l+l^2$ through degree two.

== Group averages
The derivatives of the cubic give, in degree two,
$ 3A x^2=-B R, quad 3C(y^2-z^2)=-2B x y, quad 3C y z=B x z. $
A quadratic basis is $R,x y,x z$. The averages of the reciprocals within each group have lower terms $1-X_i x$ and quadratic term $X_i^2 x^2+2 Z_i^2 R$. Thus they span three directions through degree two. Indeed the three rows
$ 1, quad X, quad 2 Z^2-B X^2 slash (3A) $
are independent by the four-row determinant on page 324.

== Within each triangle
Use the contrasts $(-1/3,1/6,1/6)$ and $(0,1,-1) slash (2 sqrt(3))$. They give $y,z$ respectively on the three forms $L_j$. Applied to their squares they give $-(y^2-z^2)$ and $2y z$. For either $w=y$ or $w=z$ the resulting reciprocal combination through degree two is therefore
$ -Z_i w+2Z_i (X_i+B Z_i slash (3C))x w. $

#band[For each $w$ the two triangles supply both the linear and the quadratic direction, since both radii are nonzero and $E!=0$ by page 326. Together with the averages this gives rank seven modulo the third power of the maximal ideal.]

This accounts for six nonconstant directions. The only remaining class is cubic. The calculation with quadratic relations is valid modulo the third power regardless of the higher terms of the profile.

#pagebreak()
#tag[328   /   THE LAST DIRECTION]
= Motion of the center supplies the socle
Differentiate the normalized profile along the path of page 324. Modulo the gradient ideal and constants this is a sample variation. Indeed all other changes come from the choice of state coordinates, the critical scale and an additive function. The separated scale variable can be set to zero. The profile along the path has no constant, linear or quadratic terms, so its derivative starts with the cubic having coefficients $-(A',B',C') slash 6$.

#band[This cubic is nonzero in the graded quotient. The invariant cubics in the ideal of the leading derivatives are spanned in coefficient coordinates by
$ (3A,B,0), quad (0,2B,3C). $
Adjoining $(A',B',C')$ gives determinant $-3J!=0$.]

In fact a cubic in that ideal is a linear vector field applied to the leading cubic. Average the field over the permutations of the three $L_j$. For an invariant cubic this does not change the result. A matrix commuting with these permutations acts separately by scalars on the $x$ axis and the transverse plane, by a rotation through a third of a turn and a reflection. These are the two displayed directions.

Thus the sample variations and one span the full algebra by page 327. Apply the analytic flow on page 21 at the chosen center. Strict positivity persists on shrinking parameter neighborhoods, and the uniform dimension and optimality assertions of page 323 follow. #h(1fr) □

== Two explicit statistical centers
The top cubic of page 318 is $-2x^3+6 epsilon x z^2+y^3$. At $epsilon=1$ it has $k=-2$, since it is $y^3-2T(x,z)$ in the notation of page 324. At $epsilon=-1$ it is $y^3-(x+z)^3-(x-z)^3$ and has $k=0$. The corresponding $u$ are about $0.5103133841$ and $0.5026750278$.

#raw("invariants/lab/ternary_cubic.py") verifies the sign certificate and two direct jet rank calculations. With #raw("--hesse") and a rational $k$ it returns a polynomial and an isolating interval for the center. The optional #raw("--csv") exports its nodes and approximate positive central samples. The sample deformations follow by analytic versality.

#pagebreak()
#part[XXIV   /   The odd cubic inverse][329   /   TWO SIGN TESTS]
= A four-value problem inside $P_8$ <odd-cubic>
Keep the setting of page 297. Assume the residual family after subtraction of a parameter function is odd under simultaneous negation of the three states. Equivalently it admits a presentation
$ F=L+C slash 3 $
with a linear term vanishing at the central parameter and a varying homogeneous cubic smooth in projective space. We justify this normal form on page 330. Use the specified real side and eight real simple sheets.

#band[*Odd inverse theorem.* The labelled heights and at most two positive binary tests on five labels determine every Morse index and the analytic right class over the original disk. Arbitrary contact orders and ties are allowed. Both five labels and two bits are sharp in the worst case.]

A test is a positive real feasibility query as on page 211. We first prepare the tests from the ordinary scalar table through five labels, or from fifteen scalar readings on unions of opposite pairs if the pairing is given. Pages 349–350 use the heights to remove these preliminary measurements. Page 346 treats a supplied central form.

== The real answers
Center the heights by subtracting their mean. They come in opposite pairs. Write the nonnegative representatives in order
$ 0<=h_1<=h_2<=h_3<=h_4. $
For all four positive and distinct, the three possible index lists on the positive representatives are
#table(columns:(25%,35%,40%),stroke:none,inset:4pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f6")},
 [Class],[Three-state indices],[Plane indices],
 [Lower], [1, 2, 2, 2], [0, 1, 1, 1],
 [Upper], [2, 2, 2, 3], [1, 1, 1, 2],
 [Both], [1, 2, 2, 3], [0, 1, 1, 2])

An opposite label gets the complementary index in three variables. Add the fixed negative rank after this operation. The last column is the classification on page 50, now applied to transformed heights. All three occur at any four prescribed distinct positive real numbers in the polynomial problem. For analytic height germs some answers can fail to extend through the collision. Page 333 gives the complete list after ramification.

#pagebreak()
#tag[330   /   THE ODD NORMAL FORM]
= Scaling without losing the symmetry
At the central point choose the odd vector field in the higher-degree elimination on page 298. This is possible by averaging the equation under negation of the states with negation of the function. The field then has an odd flow. The homogeneous critical algebra has Hilbert series $(1+z)^3$. Its odd part has dimension four, represented by the three linear terms and one cubic. Apply the parameter argument of page 21 in this part. Indeed divide an odd parameter variation into basis and derivative terms there, and take the odd part. State derivatives are even and the vector field can be taken odd. This proves the asserted presentation.

For nonzero parameter, zero itself cannot be a simple critical point of an odd family. Thus $L$ is nonzero there. Set $s$ equal to half the least order of its coefficients. After splitting, write $L=t^(2s) L_*$ with $L_*$ nonzero at the center. Scaling $x=t^s v$ and dividing by $t^(3s)$ gives $L_*+C slash 3$. The positions are bounded by smoothness at infinity. Their limits occur in nonzero opposite pairs.

#band[The largest common pair depth is $s$ and $r=nu(h_4)=3s$. On the original base, if all the given heights are analytic there, $s$ must be integral for any analytic solution.]

Indeed some limiting height is nonzero by page 298. Equivalently, at most two of the four limiting projective directions counted with length lie on $L_*=0$, by page 332. An opposite pair has contact $s$. For descent both $2s$ and $3s$ must be integers.

== The four directions at nonzero parameter
If $h_1>0$, put $L=1$ as an affine chart at each sufficiently small positive parameter. The polar comparison on pages~398–399 of the foundation paper identifies the problem with a plane cubic of critical values
$ g_i=-4 slash (9 h_i^2). $
This transformation is strictly increasing. Conversely homogenizing that plane cubic gives exactly the odd potential with the prescribed heights. The radial sign adds one negative direction at each positive height. Pages 52–53 therefore give the table on page 329. With ties retain a lower extremum only if $h_1<h_2$, an upper one only if $h_3<h_4$. There must be at least one extremum.

#pagebreak()
#tag[331   /   THE ZERO LEVEL]
= When an opposite pair is tied at zero
At a fixed parameter take $z=L$. The cubic $C(x,y,0)$ has a repeated projective root precisely when a critical direction lies on $z=0$, by page~399 of the foundation. It cannot vanish identically by smoothness. Thus only one direction can occur. A simple critical point there requires a double root, as the triple-root computation on page 332 shows.

Use $x^2 y$ for the restriction. On $z=1$ the cubic has nonzero $y^2$ coefficient by smoothness at the repeated root. By translations remove the $x^2,x y$ terms to get
$ g=x^2 y+c y^2+d x+e y+g_0. $
At the zero pair the positions are $(0,y,0)$, with $c y^2=-3$. Hence $c<0$. The Hessian has an indefinite $y,z$ block and remaining entry $2 y slash 3$. The indices are one and two.

#band[The exterior three values give a univariate quartic with positive leading coefficient. Existence is equivalent to $0<h_2<=h_3<h_4$. There is one class. The indices at these positive heights are $2,2,3$.]

Indeed splitting the negative square leaves
$ W(x)=d x+g_0-(x^2+e)^2 slash (4c). $
Its values are $-4 slash (9h_i^2)$ for $i=2,3,4$. The two outer positions are minima and the middle one is a maximum. Normalize $c=-1$ by inverse scalings of $x^2,y$. With the derivative monic and depressed, the ordered values of this quartic determine it by page 247, up to reflection exchanging the two outer assignments. Every such depressed quartic is obtained by choosing $e,d,g_0$. Reflection is an affine change of the plane. The two added negative directions are the split square and the radial direction.

Conversely the homogenized cubic is smooth. At infinity check the double direction by $c!=0$ and the simple root by the tangential derivative. Away from infinity all critical values of $g$ are strictly negative. This proves existence and uniqueness, with the two zero labels still to be distinguished if their individual indices are requested.

#pagebreak()
#tag[332   /   THE FIRST SCALE]
= At most two directions can be small
At the limiting scaled polynomial on page 330 take $z=L_*$. A zero-height direction corresponds to a repeated root of the restriction of $C$ to $z=0$. For a double root the computation on page 331 gives one opposite pair of simple points. A triple root gives a pair of length two at each end.

To see the latter assertion take $C(x,y,0)=x^3$. Complete the square in the affine cubic on $z=1$. The coefficient of $y^2$ is nonzero by smoothness. Shear $y$ by an affine function of $x$ and translate $x$ to write
$ g=x^3+a x+b+c y^2. $
The pair at infinity again has $c y^2=-3$ and hyperbolic $y,z$ block. The kernel is the $x$ direction and the cubic on it is nonzero. This gives $A_2$. In the affine plane the remaining function is univariate cubic plus a negative square. The two exterior positive representatives have indices two and three if simple. Their heights must then be strictly ordered.

#band[The number of $h_i$ of order greater than $r$ is at most two. Here an identically zero height has order infinity. Indeed each such pair contributes one to the length at the unique zero direction.]

The count uses flatness of the scaled algebra or of its polar quotient on page~400 of the foundation. For a real splitting the limiting direction has real lifts. This also shows directly why three vanishing normalized magnitudes cannot be prescribed, even though the four-value problem on a punctured disk may have three different solutions at each parameter.

== Local choices at a double point
When two directions are small, focus on one end of the limiting zero pair. The two nearby heights there must be distinct. Up to simultaneous negation and exchange of ends, the choices are
$ (h_1,h_2) quad "or" quad (-h_1,h_2). $
The first requires $h_1<h_2$. The lower value has index one and the higher has index two by the transverse hyperbolic block. Thus for $0<h_1<h_2$ the first choice gives positive indices one and two and the second gives two and two. For $h_1=0$ the choices agree. For $h_1=h_2>0$ only the second is possible.

#pagebreak()
#tag[333   /   PRESCRIBED HEIGHT GERMS]
= Which of the three answers extend?
Prescribe analytic heights on the positive side tending to zero in four opposite pairs. Work first after any necessary ramification. Require $h_2>0$ and let $m$ count the magnitudes of order greater than $r=nu(h_4)$. Use the names on page 329.

#band[*Existence and count.* Start with the three classes and apply the following rules.
+ For $m=0$, keep exactly the choices allowed by the two strict outer comparisons on page 330.
+ For $m=1,2$, require $h_3<h_4$. With $h_1>0$ keep Upper, and keep Both as well if $h_1<h_2$. With $h_1=0$ use the single answer of page 331.
+ For $m>=3$ there is no solution.]

All strict comparisons are between germs, so that an arbitrarily late separation counts. In particular the number of distinct classes after ramification can be zero, one, two or three.

== No small magnitude
The rescaled heights $H_i=t^(-r) h_i$ are units. Apply the plane inverse to the four negative functions $b_i=-4 slash (9 H_i^2)$. The cubic may now have several limiting critical points. One way to justify the construction directly is to use pages 50–58 on the heights $t^3 b_i$, then substitute $t$ times the plane coordinates and divide by $t^3$. This division is analytic. The scale on page 56 is at least one, so by page 55 the quadratic and linear parameters have orders at least one and two. The constant has order at least three by evaluation at a critical point.

The resulting plane cubic has smooth top at zero and no zero critical value. Homogenize by page~398 of the foundation, take the odd potential on page 330, and restore the scale $t^s$. Conversely any solution in this case gives just such a plane cubic since the limiting directions avoid the zero hyperplane.

For $m=1,2$, the limiting exterior positions may coalesce. We show next that their possible local deformations and those at the zero direction are independent.

#pagebreak()
#tag[334   /   INDEPENDENT LOCAL PARAMETERS]
= One end of each opposite pair
At any limiting scaled polynomial the critical algebra has a homogeneous monomial basis of degrees $0,1,2,3$ with multiplicities $1,3,3,1$. This follows by highest degree reduction from the central cubic. The inversion of the three coordinates acts by the parity of the degree. The local factors are exchanged in opposite pairs.

#band[Specifying arbitrary classes on one local factor of each pair specifies an odd class uniquely. Thus variations by linear and cubic terms map onto the product of the critical algebras at the chosen ends.]

Choose four such variations giving a basis. Use the same local flow and inverse function argument as on page 247, with constants at the chosen ends included. We may choose the local miniversal parameters independently. The opposite parameters are then obtained by negation and the state involution. All operations are analytic over any base on which the prescribed local parameter germs are analytic.

== One small direction
Use the limiting plane construction on page 331 with the three exterior negative heights obtained from the nonzero limits of $H_i$. The univariate quartic may have a multiple critical point. If the two larger values agree in the limit above the smallest, take a simple minimum and a double critical point above it, for example a primitive with derivative proportional to $(x+2)(x-1)^2$. If all three agree, take a fourth power and a constant. The other cases use the ordinary quartic inverse, allowing two equal minima.

The local exterior height change from $g$ to the positive height has strictly positive derivative at each limiting value by page~399 of the foundation. Hence the positive fourth-power sign at a triple, and the ordered maximum and minimum at a double, persist in the residual variables. Any admissible nearby triple occurs by pages 247 and 58. At the simple zero pair choose $H_1$ or $-H_1$ at one end. If $H_1!=0$ these choices give the two different lists in the theorem.

Conversely the exterior residual quartic has a strictly highest middle value when its three positions are simple. At a double it splits into a higher maximum and a minimum, and at a triple it splits as a positive fourth power. In each case the highest exterior value is unique. This proves the necessity of $h_3<h_4$ and the last index three for $m=1$.

#pagebreak()
#tag[335   /   FITTING THE CUBIC]
= Two small directions and uniqueness
For two small magnitudes take the limiting polynomial on page 332. The two negative exterior values of $g$ can always be realized by the depressed monic cubic there, with a double point if they coincide. All exterior lifts with $h_3<h_4$ follow from the local univariate inverse. At the selected end of the zero direction prescribe either available pair of page 332, in scaled units. A double point realizes each strict pair by the same inverse. Apply page 334, then restore the original scale. Necessity follows from the local index calculation on page 332, including the case where the exterior points also split from a double point.

#band[*Uniqueness on a common base.* For each answer on page 333 all its realizations are analytically right equivalent on any common base of existence, even if the eight sheets require a further splitting.]

Use the odd polynomial normal form. At any small positive parameter pages 330–331 give a linear identification of the two potentials. In the nonzero case this is the extension of the affine identification of the two plane cubics. With a zero pair use the affine quartic calculation of page 331. A linear identification over the splitting field can be found from three independent directions with their actual representatives. There are finitely many label permutations. One works at infinitely many parameter values tending to zero and hence identically, by the Laurent expansion of the resulting matrix. The comparison is real on the positive side.

== Extending a linear map
Take a Smith factorization of this meromorphic matrix into two integral isomorphisms and diagonal orders $a<=b<=c$. Both homogeneous cubics have smooth reductions. If $a<0$, the first coordinate point of the source must have a nonzero partial of its cubic there. At least one term involving the square of that coordinate has a unit coefficient. Substitution therefore requires $2a+c>=0$. Applying the same argument to the inverse when $c>0$ gives $2c+a<=0$. These inequalities exclude either strict sign, so the matrix extends invertibly.

The derivative of linear comparison at the limiting matrix has rank nine by the absence of linear syzygies on the three partials. Select nine coefficient equations and descend by the inverse function theorem as on page 317. This completes page 333.

#pagebreak()
#tag[336   /   THE BINARY DECODER]
= Two bits on five labels
At each nonzero parameter choose the positive representative from each opposite pair, with one arbitrary representative at an exact zero. Denote the labels by $1,2,3,4$ as on page 329. Let $c_i$ be their linear relation coefficients. The signs of their ratios are the relative signs of the three-state Hessian determinants by page~404 of the foundation.

#band[The index at label 3 is always two. Compare 1 to 3 and 4 to 3. For positive representatives the first comparison distinguishes one from two and the second distinguishes two from three. At the zero pair the first comparison assigns its two different indices.]

The opposite index is three minus the given one. At nonzero height ties the index within each tied group is constant. Thus the tests give the entire labelled list and distinguish all choices on page 333. At a nonpositive result for the binary feasibility query the successful coefficient is negative. With columns $k,-k,l$ held at zero, the coefficient comparing $i$ to 3 has the sign of $-c_i slash c_3$. Hence a positive answer indicates *different* parity.

== Choosing the other two labels
In each test $k,l$ are the remaining two indices. Retain both ends of $k$ and the positive representative of $l$. These five labels must permit the alignment on page~403 of the foundation. Any two positive representatives with nonzero normalized limiting heights already agree in orientation whenever they approach the same direction, by their heights.

If two magnitudes are small take $k=2$ in the first test and $k=1$ in the second. Any alignment of the two small directions is possible by reversing the complete pair, which does not change the answer. With at most one small direction any remaining pair works. The original order in the odd normal form gives the same observations by analytic coordinate change.

If the pairing was not supplied, distinct nonzero magnitudes identify the pairs, and two exact zeros identify one pair. With a tie at an outer end the table already gives a unique answer. At just a middle tie take $k=4$ in the first test and $k=1$ in the second. The middle magnitudes cannot both be small since that would give at least three small directions.

Thus the ordinary scalar table through five gives the required exponents by page 211. With the pairing given use the alternative on pages~405–406 of the foundation. No numerical coefficient has to be read.

#pagebreak()
#tag[337   /   BOTH LOWER BOUNDS]
= Three indistinguishable collections of projections
Take four positive constants $a_1<dots<a_4$ algebraically independent over a chosen countable subfield $K$ of the reals. Use heights $h_i=2 t^3 a_i slash 3$ and their negatives. All three answers exist over the base itself by taking the three constant plane cubics for $g_i=-1 slash a_i^2$ and restoring the scale $t$. We claim that all three have identical integral projections through four labels.

== A common field of description
There is no parallelogram on page 52 since the $g_i$ satisfy no additive relation. Normalize the first three critical positions in each plane and write the fourth as $(a,b)$. The four values are rational functions of $a,b$, the nonzero multiplying coefficient and the additive constant, say $C,c$. Since the four values are algebraically independent, the four parameters are algebraically independent too. Matching parameters therefore identifies the three generated fields over $K$ with the labelled $g_i$ fixed.

#band[These isomorphisms extend with the positive $a_i$ themselves fixed.]

Indeed over $K(a,b,C)$ the $g_i$ are distinct monic linear polynomials in $c$. Thus the square classes of $-1 slash g_i$ are independent by their orders at these four linear factors. Adjoining the four square roots therefore has degree sixteen. The identifications can use the chosen positive roots, whether or not they preserve other signs.

== Four labels
Write $p_i$ for the affine positions with initial coordinate one. The scaled representatives are $a_i p_i$. Their linear relation has entries $rho_i slash a_i$ from page 52. No signed sum of these entries vanishes, by linear independence of the four square roots over the smaller field. Hence one label per direction gives four affinely independent positions. The same is true with exactly one opposite pair and two other directions by the determinants on page~403 of the foundation. Such projections give all values congruent modulo $t$.

For two opposite pairs the order consists of constants, $t$ times all rows odd on the pairs and $t^2$ times the normalization. Indeed the two directions are independent, and a quadratic can distinguish the even values. This description too is common. Smaller sets follow by projection.

#pagebreak()
#tag[338   /   WHAT THE SCALARS MISS]
= Even complete stationary tables agree
The field identifications on page 337 carry the normal forms and all labelled positions to each other. They preserve the order of every minor on the disk. Thus the original scalar tables agree on every labelled subset. For stationary lifts through any finite order adjoin the derivative columns and take their kernel as on page~278 of the foundation. The same argument applies with any additional common rows over $K(a_1,dots,a_4)[[t]]$. The real Smith lists are unchanged by extension of the coefficient field.

#band[Four labels cannot suffice even with the complete height germs and all these separate scalar data. At least two binary answers are needed when the input before asking questions is identical for all three classes.]

Indeed the integral projection itself determines the answer to any membership test on that projection, and on the four-sets those orders are identical. The three classes give three different labelled index lists. A binary decision tree distinguishing them has depth at least two. Page 336 attains both bounds. This proves page 329.

== What changes at higher contacts?
With fixed ordered positive heights normalized at the largest scale one may instead see different polar colengths before asking any sign questions. To make this precise use the notation on page 333. For $m=0$ use the three consecutive gaps of the four values $t^3 b_i$ and apply page 56. Denote the plane base depth by $d$ and the extra contacts by $c_(i j)$. On $j$ directions the polar colength is
$ b'_j (d-1)+sum_({a,b} subset.eq J) c_(a b), quad
 (b'_0,dots,b'_4)=(0,0,1,2,4). $
Indeed page 59 gives the colength before dividing plane coordinates by $t$. The cost of that scaling is $b'_j$ by the conic basis on page~402 of the foundation. This formula also covers coincidences at a nonzero normalized value.

For $m=1,2$ the polar clusters are all curvilinear or simple. Their polar colengths on any restriction are the sums of pair contacts of the directions retained. This follows by the local Vandermonde and the product decomposition at distinct centers. Pages 339–340 give those contacts and the exact descent rules.

#pagebreak()
#tag[339   /   ANALYTIC OR SPLIT]
= The original disk and one small direction
Assume the given $h_i$ are analytic in the original parameter. For any admissible class on page 333 we give the least ramification for an analytic potential and separately for analytic sheets. All orders below are in units of the original parameter. The answer in each case is the least common multiple of the denominators of the required exponents. Always require $r slash 3$ by page 330.

For $m=0$ add the requirements of page 56 on $t^3 b_i$ as on page 338. Necessity follows by the affine chart and multiplying the plane coordinates by $t$, multiplying its heights by $t^3$. Sufficiency is page 333. The roots of the required radial units are analytic near the positive choices. Thus no further quadratic extension is needed.

#band[For $m=1$ put
$ A=nu(h_4-h_2)-r, quad B=nu(h_4-h_3)-r, quad a=A slash 4, quad b=a+(B-A) slash 3. $
The only possible nonzero polar contacts are $c_(23)=c_(24)=a$ and $c_(34)=b$. Require $a,b$ for the sheets and the potential, except that if $h_2=h_3$ require only $2a$ for the potential.]

If $A=0$ the only collision possible is between labels 3 and 4. It occurs for $B>0$ by the univariate quartic on page 334. The double point has contact $B slash 3$. If $A>0$ all three coalesce. Indeed a positive quartic with all three critical values equal must be a fourth power up to translation and constant, by counting zeros with multiplicity. The triple calculation on page 58 now applies. The two outer positions have heights $h_2,h_3$, the central one $h_4$. The larger adjacent gap gives the order $a$ for the longer position interval. The smaller gap gives the shorter interval order $b$, including equality. For tied minima the only changing quadratic coefficient is proportional to the squared separation in the centered quartic.

These contacts are also those on the projective directions since each chosen end is locally an analytic section of the cover. Page 334 realizes all the necessary local lifts together. This proves the rule.

#pagebreak()
#tag[340   /   TWO SMALL DIRECTIONS]
= Cube roots of the two gaps
In the case $m=2$ define
$ a=(nu(h_4-h_3)-r) slash 3. $
For the small pair put
$ b=cases((nu(h_2-h_1)-r) slash 3 &"for Both", (nu(h_2+h_1)-r) slash 3 &"otherwise"). $
The first choice is used only for $0<h_1<h_2$. For a zero height the two expressions coincide.

#band[The only possible nonzero contacts on the polar scheme are $c_(34)=a,c_(12)=b$. Require $a,b$ in addition to $r slash 3$ for both the potential and the sheets. Thus in the full odd problem both ramification degrees divide twelve.]

Indeed each limiting cluster here has length at most two. For the exterior pair use the ordinary cubic gap in the positive heights, or two separate positions when $a=0$. At one end of the zero direction take the difference of the signed pair assigned on page 332. After scaling these are precisely the displayed gaps before division of their orders by three. Use page 58 at each double point. The two local functions are realized together by page 334. This proves the rules and the bound, with page 56 covering the case of no small directions.

== An example distinguishing the two scales
Take the four nonnegative functions
$ t^6, quad t^6+t^7, quad t^3, quad 2t^3. $
Then $r=3$, $m=2$, $a=0$. At Upper the two small representatives of the same sign are near opposite ends of the zero direction. The signed gap at one end has order six before scaling, so $b=1$. At Both they are near the same end, and $b=4 slash 3$. Thus one class exists on the original disk and the other needs a cubic ramification. Their polar pair colengths are different. The ordinary scalar readings on full pairs already detect the change by page~405 of the foundation.

By contrast three magnitudes of order higher than $r$ preclude any odd solution with smooth central cubic. This is an obstruction at the closed point of the parameter disk even when the prescribed eight values are distinct at each small nonzero parameter.

#pagebreak()
#tag[341   /   AN EXPLICIT INVERSE]
= Three solutions over a single number field
For a rational example take the eight heights
$ plus.minus 2 t^3 a_i slash 3, quad (a_1,a_2,a_3,a_4)=(1,2,3,5). $
We give all three odd classes and show that even the central cubics are inequivalent over the complex numbers. Take $L=t^2 Z$. For $C$ homogenize the polynomial
$ g(X,Y)=-1+A(X^3 slash 3-X^2 slash 2)+B(Y^3 slash 3-Y^2 slash 2)+c X Y(X+Y-1) $
with $A=-9 slash 2$, $B=-16 slash 3$. The first three critical points of page 52 give values $-1,-1 slash 4,-1 slash 9$. Their Hessian determinants are
$ J=24-c^2, quad K=A(2c-B)-c^2, quad M=B(2c-A)-c^2. $
Put $D=J K+J M+K M=(c+6)(9c^3+64c^2+48c-288) slash 3$. Substitution gives the fourth point $(x,y)=(J M,J K) slash D$, with determinant $-J K M slash D$. The top binary cubic has discriminant $D slash 3$.

#band[The last height equation is $P(c)=0$, where
$ P=300 D^2 (g(x,y)+1 slash 25). $
This polynomial has degree nine. Its leading coefficient is $-100$ and its constant term is $67571712$.]

The signs at the endpoints below and those of $J,-J K M slash D$ throughout the respective intervals follow by substitution and the displayed factors.
#table(columns:(24%,20%,26%,30%),stroke:none,inset:4pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f6")},
 [Interval], [Ends of $P$], [Determinants], [Class],
 [$(-12,-11)$], [$+,-$], [$-,+$], [Upper],
 [$(-2,-1)$], [$-,+$], [$+,+$], [Both],
 [$(2,3)$], [$+,-$], [$+,-$], [Lower])

Each interval thus gives one solution. Every root away from $J K M D=0$ gives the required simple fiber. The homogenization is smooth by the negative nonzero critical values. A normalized plane cubic for these four labelled values has no remaining affine freedom, so page 53 proves uniqueness in each interval. Page 342 excludes any exceptional roots.

#pagebreak()
#tag[342   /   THREE REAL EMBEDDINGS]
= All scalar readings agree
For reproducibility the coefficients of $P$, from degree nine down to the constant, are
$ -100, -4067, -67968, -600000, -2916864, -6675840, $
$ 1990656, 47775744, 99532800, 67571712. $
The following small computations in the polynomial ring over the indicated prime field certify irreducibility. Use monic greatest common divisors.
#table(columns:(22%,48%,30%),stroke:none,inset:4pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f6")},
 [Prime $p$], [Second argument after $P$], [Result],
 [11], [$P'$], [1],
 [11], [$c^(p^j)-c$, $j=1,2,3,4$], [$c+1$ each],
 [17], [$c^p-c$], [1])

Thus at 11 the degrees are one and eight. After removing the simple linear factor no factor of degree at most four is possible. Any factorization over the rationals would therefore have a linear factor. The reduction at 17 excludes this, since both reductions preserve the full degree. In particular $J K M D$ cannot vanish at a root of $P$.

#band[The three real embeddings of $QQ[c] slash (P)$ identify all the labelled heights and the separate stationary scalar data of page 338, with any additional common rational rows.]

The positions are the signed vectors $t a_i p_i$ of page 337. The four relation coefficients on the affine plane are proportional to
$ (-K M,-J M,-J K,D). $
Dividing by $a_i$ and taking any signed sum gives a polynomial of degree four. Its leading coefficient is a signed sum of $1,1 slash 2,1 slash 3,3 slash 5$, which is nonzero by the denominator five. Irreducibility therefore gives the four-label independence needed on page 337. Consequently the three examples have identical integral projections through size four as well.

All labels and stationary comparisons here are fixed before evaluating a real embedding. The signs of the two answers on page 336 can change with the embedding. The next page shows just how different the three central singularities are.

#pagebreak()
#tag[343   /   THE CENTRAL TERNARY FORM]
= Even the central cubics differ
Let $H(C)$ be the determinant of the matrix of second derivatives of the homogeneous cubic $C$ on page 341. For this family direct differentiation gives
$ H(H(C))=alpha C+beta H(C), $
$ alpha=48 ((c+2)(c+4)(c+6)(c+12))^2, $
$ beta=-16(c^6+36c^5+498c^4+3408c^3 $
$ +12096c^2+20736c+12672). $
The two forms on the right are independent. The minor of the coefficients at $X^3,Z^3$ is $-18c^2-81c slash 2+216$, nonzero by page 342. Also $alpha!=0$.

#band[The ratio $R=beta^4 slash alpha^3$ is invariant under invertible linear changes of coordinates. It generates the entire degree-nine field of page 342.]

Indeed a substitution with determinant $d$ multiplies the substituted Hessian determinant by $d^2$ and its iterate by $d^8$. The coefficients $alpha,beta$ therefore acquire factors $d^8,d^6$. This proves invariance, including over the complex numbers.

For generation reduce modulo 17 and work modulo $P$. In the increasing power basis of $c$ the row for $R$ is
$ (15,3,5,7,9,12,11,15,8). $
One can check the division by multiplying this row by $alpha^3$ modulo $P$. The denominator is invertible since $P$ has no linear root there. The matrix with successive rows for $1,R,dots,R^8$ has determinant 13 modulo 17. These powers are therefore independent over the rationals, as claimed.

Thus the three embeddings already give different invariants of the leading forms. An analytic right equivalence at the center would identify these forms by its linear part. This proves inequivalence before taking any perturbation. The calculation also explains why prescribing the central cubic is a significant extra hypothesis for this inverse. The central form alone distinguishes these examples if it is supplied.

The file `check_odd_cubic.py` verifies the polynomial identities, modular certificates and real signs by exact arithmetic. It also checks the two-test rule directly on families with nonconstant contacts.

#pagebreak()
#part[XXV   /   The real flex and the central form][344   /   REAL INVARIANTS]
= Which flex gives the observed family? <given-form>
The four-value inverse on page 50 has a geometric meaning. With distinct values it chooses a flex tangent of the plane cubic on page~413 of the foundation. The full marked action makes the choice. We now ask whether a supplied central form in the odd inverse of page 329 can do the same. We will also remove the scalar table from that theorem.

Take a real plane cubic $g$ realizing four distinct real heights $b_1<dots<b_4$. Write $P(w)=product_i (w-b_i)$ and let $F_w$ be the ternary homogenization of $g-w$. Use the invariants $S,T,D_0$ of page~414 of the foundation, and define
$ U(w)=T(F_w) slash (72 abs(D_0)), quad
 V(w)=S(F_w) slash (72 abs(D_0))^(2 slash 3). $
Thus $U^2-P=V^3$. The quadratic $U$ is the flex polynomial $Q$ times the sign of $D_0$. The polynomial $V$ is affine.

#band[For any $w>b_4$ the three real solutions satisfy
$ U_"Lower"(w)>U_"Upper"(w)>U_"Both"(w). $
Consequently the three ternary forms $F_w$ are pairwise inequivalent under real invertible linear changes.]

Indeed
$ cal(T)(F)=T(F) slash sqrt(T(F)^2-S(F)^3) $
is invariant under these changes whenever the denominator is real and positive. The determinant enters to the sixth power. At $F_w$ the ratio is $U(w) slash sqrt(P(w))$, so the inequality suffices.

For the odd inverse with nonzero scaled heights $H_i$, take $b_i=-4 slash (9 H_i^2)$ as on page 333 and $w=0$. Homogenizing gives the scaled homogeneous form $C$. An overall real scalar on a ternary cubic is absorbed by a scalar change of coordinates. The invariant thus reads directly on the degree-three term of the residual function. The points at which we take the limit in this statement will be important.

#pagebreak()
#tag[345   /   ORDERING THE REAL FLEXES]
= A strict inequality outside the heights
The signs of $U$ at the four heights are the negatives of the plane Hessian determinant signs, by page~414 of the foundation. The leading sign is that of $D_0$. It is the negative of the product of the four Hessian signs. Indeed in the coordinates of page 341 with arbitrary coefficients the same calculation gives $D_0=J K+J M+K M$ and fourth determinant $-J K M slash D_0$.

#table(columns:(30%,15%,12%,12%,12%,19%),stroke:none,inset:4pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f6")},
 [Class], [$b_1$], [$b_2$], [$b_3$], [$b_4$], [Leading],
 [Lower], [$-$], [$+$], [$+$], [$+$], [$+1$],
 [Upper], [$+$], [$+$], [$+$], [$-$], [$+1$],
 [Both], [$-$], [$+$], [$+$], [$-$], [$-1$])

The difference of the first two quadratics is affine, negative at $b_1$ and positive at $b_4$. It is strictly positive to the right of $b_4$.

#band[Compare Upper and Both by taking the *sum* first. It vanishes between $b_3$ and $b_4$. At this point their two affine functions $V$ agree, since cubing is injective on the reals.]

If their quadratics were equal somewhere to the right of $b_4$, these same affine functions would agree at a second point. They would then be identical, so the two quadratics would have identical squares. By their leading signs they would be negatives of one another. Equality would require a zero of the last quadratic to the right of $b_4$. This is impossible since its two zeros lie between $b_1,b_2$ and between $b_3,b_4$. The difference Upper minus Both has positive leading coefficient, proving the strict inequality.

In fact this second comparison is strict even in the limit at arbitrary height ties for every $w$ strictly beyond the limiting interval. Pass to the limit of a zero of the sum in the closed interval and of the two zeros of the last quadratic. The same proof applies. We justify the limits next.

#pagebreak()
#tag[346   /   THE CENTRAL LIMIT]
= The selection rule on a disk
Use the notation $r,s,m,H_i$ of pages 330–333. For $m=0$ all the $H_i$ are units. Put $b_i=-4 slash (9H_i (0)^2)$. For each admissible answer use the limit of its polynomial $U$ as the four distinct ordered values approach these $b_i$.

#band[*Central form theorem.* For $m=0$ with at least two different $b_i$, the central cubic and the heights alone determine the answer. Match $cal(T)$ with $U(0) slash sqrt(P(0))$. If all four $b_i$ coincide, Lower and Upper have the same central form whenever both occur, and Both has a different one. For $m=1,2$ all admissible answers have the same central form.]

The limits are unambiguous. The three choices are continuous on the open ordered chamber by local inversion on page~411 of the foundation and constancy of the signs. The finite map on page~409 there gives bounded coefficients near a finite height tuple, with only finitely many limit candidates. Intersect the open chamber with shrinking balls about the tuple. The intersection of the nested compact closures of the images is connected and finite, hence a singleton. The coefficients of $V$ also converge by taking real cube roots at two points. For exact ties among simple critical points, perturb the heights slightly by the same invertible differential. The limiting choice still applies to that polynomial.

== Separating Lower from Upper
Suppose $b_1<b_4$. In the Lower case the determinant at the fourth point remains nonzero in the scaled limit. Indeed its group contains only saddles. By page 56 applied to the auxiliary heights on page 333 there is no extra contact in this group. The base depth there is one, so the fourth point is simple after division of the plane coordinates by the parameter. The analogous statement holds at the first point for Upper.

Thus the first difference on page 345 still has strict opposite signs at the ends of the interval. The second inequality holds by the limit argument there. This proves selection even if some of the scaled critical points coincide or some heights agree identically.

#pagebreak()
#tag[347   /   THE CASES OF AMBIGUITY]
= At most one bit with a known central form
If all four $b_i$ agree, write their common value as $b$. The only monic $Q$ in the inverse algebra is $(w-b)^2$ by page~409 of the foundation. The leading signs on page 345 give $cal(T)=1$ for Lower and Upper, and $-1$ for Both. The limiting plane cubic is a translated homogeneous binary cubic plus the constant $b$. Indeed the base depth on page 346 now exceeds one. All positions coalesce and the normalized quadratic and linear terms vanish by page 55. The two binary tops at Lower and Upper have positive discriminant, so both have three real projective roots. They are linearly equivalent by matching these three roots and absorbing the real scalar. Homogenization gives the same real ternary central class.

For $m=1,2$ the construction on pages 334–335 starts from the very same limiting polynomial for all answers. The choices enter only in the deformation. Uniqueness for a given answer proves that its central form must be this one up to real linear equivalence.

#band[With the central form given there are at most two possible lists, including the two assignments at a zero pair. Whenever a further test is needed, it can be taken on five labels. Even with all the ordinary scalar data available, five labels and one bit are sharp.]

For the upper bound compare labels 1 and 3 on page 336. It separates Lower from Upper, or Both from Upper, and also distinguishes the assignments at zero. The central invariant and the height comparisons tell which rule applies. Add the given negative quadratic rank at the end as on page 329.

== Why knowing the central form can fail
On the next page we keep the entire scaled limit fixed and choose a small positive height at one or the other end of its zero pair. The resulting central forms are identical. The ambiguity persists for eight distinct height germs and for the right class itself. It can occur in a single covariance model by page 328, since the construction there realizes all analytic unfoldings of a given central cubic.

#pagebreak()
#tag[348   /   A FIXED CENTRAL CUBIC]
= A lower bound with eight distinct heights
Use the scaled polynomial $Z+C slash 3$, with
$ C=X^2 Y-3 Y^2 Z+2 X Z^2-7Y Z^2-20Z^3. $
On $Z=1$ split the negative square as on page 331. The derivative of the remaining quartic is $(X+3)(X-1)(X-2) slash 3$. Its values at $-3,2,1$ respectively are $-77 slash 3,-61 slash 4,-15$. Thus $C$ is smooth, and the four representatives can be taken as
$ (0,1,0), quad
 l_X (X,(X^2-7) slash 6,1), quad X=-3,2,1, $
$ (l_(-3),l_2,l_1)=(sqrt(3 slash 77),2 slash sqrt(61),1 slash sqrt(15)). $
All points are simple. The first point has index one and height zero. Its opposite has index two.

#band[Keep the exterior heights $2 l_X slash 3$ fixed. Prescribe either $t$ or $-t$ at the first point in scaled units. Page 334 realizes both choices analytically with the same limit. Restore the scale $t$. The heights now agree, with smallest magnitude $t^4$, but the answers are Both and Upper.]

To check the four-label projections, any three representative vectors at the limit are independent by the two conics. For one label in each direction, affine independence follows as well. The four unscaled rational directions have a unique rational linear relation with nonzero coefficients. For affine dependence after choosing signs and multiplying by the indicated factors, there would have to be a nonzero rational relation among
$ 1, sqrt(77 slash 3), sqrt(61) slash 2, sqrt(15). $
These are independent by the distinct square classes. Thus the same descriptions as on page 337 hold for all four-label projections. The two opposite pairs case uses only independence of their limiting directions and separation by a quadratic.

The Hessian orders are three at all eight points and the total colength is twelve. The complement formula on page~250 of the foundation gives every remaining colength from the smaller ones. The full ordinary scalar tables therefore agree. This proves sharpness on page 347.

#pagebreak()
#tag[349   /   PREPARING THE QUERIES]
= The heights suffice to set both tests
The first version of the odd inverse used ordinary scalar data to choose exponents. The predictions for each *candidate* give a stronger measurement rule.

#band[*Height and bit theorem.* Given the labelled heights, choose in advance at most two positive two-entry membership tests on five labels. Their answers alone suffice to select the class and assign the indices. No separate scalar table or opposite pairing is required. With the central cubic given one such bit always suffices. Both counts are sharp.]

Use a common splitting disk and express depths as integers on it. Only the ordering, ties and orders of the heights and gaps are needed to set the tests when the central class is hidden. As on page 211 the oracle answers membership for some positive real coefficient. The full analytic heights are retained to specify the right class.

For a candidate $P$ use its polar colengths $delta_P$ from pages 338–340. Write $E$ for the four directions, and compute
$ d_i (P)=2s+delta_P (E)-delta_P (E without {i}). $
Compare $i,j$ on the five labels of page 336, using the exponents $d_i (P)-1,d_j (P)-1$. A true candidate gives a positive answer just for different parity by pages~403–406 of the foundation.

== Certifying a negative answer
Suppose instead the actual candidate is $R$. If the two differences
$ d_i (P)-d_i (R), quad d_j (P)-d_j (R) $
are unequal with at least one nonpositive, the answer must be negative. To see this, impose zeros at the three common labels. The normalized two-coordinate order is the congruence of page~244 of the foundation with exponent $gamma>0$ and unit multiplier. The normalized orders of the two proposed entries equal $gamma-1$ plus the displayed differences. A negative order precludes membership. For nonnegative orders, if the smaller is below $gamma$, the two orders must be equal. This proves the test for rejection.

This argument allows us to choose a query which works only in a specified case, even when the deletion costs used by the query have yet to be determined.

#pagebreak()
#tag[350   /   THE TWO QUERIES]
= Separating all candidates before measuring
For $m=1,2$ use the first comparison on page 336, between 1 and 3. For an ambiguous nonzero pair choose the exponents of Both. They agree with those of Upper except possibly at direction 1 of this comparison, by pages 339–340. At equality the signs distinguish. Otherwise rejection for Upper follows by page 349. At an exact zero the exponents do not depend on the assignment. This handles all small magnitudes, including a middle tie.

Suppose $m=0$. An outer tie leaves at most one answer, so assume both outer gaps are positive. Use the plane rule on page 56. There is a common base contribution $D$ to every deletion cost, by page 338. The extras are the sums of extra contacts with the chosen direction. They come from the lower group containing label 1 for Lower, from the upper group containing 4 for Upper, and from both for Both. These two groups are disjoint.

#band[If every extra is zero, use the ordinary two comparisons to 3. Otherwise write $l,u$ for the extra contributions at the lower and upper extrema when present. For the pair $1,4$ the three cost pairs after subtraction of $D$ are
$ "Lower" : (l,0), quad "Upper" : (0,u), quad "Both" : (l,u). $]

Here at least one of $l,u$ is positive. If the middle magnitudes are distinct, the pairing is known. Compare 1 and 4 twice, using first the costs for Lower and then those for Upper. The first accepts exactly Lower and the second exactly Upper. Indeed they each have opposite parities on these two labels. For the other singleton class apply rejection on page 349. For Both either rejection applies or the costs agree and the parities are equal.

== A tie between the middle heights
If there is any extra it comes from just one triple containing both middle labels. Let $i$ be the opposite extremity, outside the triple. Compare $i$ with 3 using the other extremity as the complete pair. At $i$ all costs agree. At 3 they take two values according as the triple contributes or not. Use each value once. The two classes with an extremum at $i$ have opposite parities on $i,3$ and take different costs. The third gives two negative answers. This proves the rule.

When the central form is supplied, at most two candidates remain including label assignments. If two remain, retain just one of the comparisons on which their predicted answers differ. This gives the one-bit rule. Pages 338 and 348 give the lower bounds in the two settings.

#pagebreak()
#tag[351   /   COMPUTING THE LIMITS]
= A direct calculation at repeated values
For $m=0$ the selection rule on page 346 can be used without an auxiliary path of distinct values. Use the affine inverse of page~418 of the foundation for every class allowed by the *limiting* outer comparisons. In those cases there is a realization with four simple points. For the remaining candidates use the following formulas.

#band[If $b_1=b_2$, set $z=w-b_1$, $e=sqrt((b_3-b_1)(b_4-b_1))$. Then
$ U_"Lower"=z(z+e), quad U_"Both"=-z(z-e). $
If $b_3=b_4$, set $z=w-b_4$, $e=sqrt((b_4-b_1)(b_4-b_2))$. Then
$ U_"Upper"=z(z-e), quad U_"Both"=-z(z+e). $]

For the lower equality, both indicated candidates have a zero at $b_1$ by the sign change on page 345. Put $Q=z(z+c)$ after translation, choosing the monic sign. The minors on page~416 of the foundation at zero constant term force $c^2=e^2$. For $b_1<b_3<b_4$ the signs at $b_3$ determine which root to use. Continuity gives the formula for all remaining ties. The upper equality follows by reflection. The two prescriptions for Both agree where they overlap.

== Reproducing the decisions
The function `limiting_quadratics` in the foundation's `inverse_algebra.py` returns all three polynomials for ordered rational plane values. For a simple solution its algebraic numbers are expressed in the real root specified by the solver. The function `ternary_invariants` computes the two Hessian coefficients of page 344.

The separate `plan` function in `odd_cubic.py` takes the four ordered nonnegative magnitude polynomials on the original disk. Its output lists the common ramification, the five labels and the two integer row exponents for each comparison. One can restrict the possible class names before choosing the queries. For the example on page 340 the only query on the cubic splitting disk compares labels 1 and 3 at exponents nine and five. A positive answer selects Both.

#pagebreak()
#part[XXVI   /   Counting every exceptional sign test][352   /   OPTIMAL SEARCH]
= How many binary answers identify the class? <binary-search>
Return to the closed boxes of page 219 for $E_6^+, E_7,E_8$. Give the ordered height germs and the indicated central real form. The unknown is the real analytic right class. We now charge for *every* comparison on page 225, including those on triples. A test on a set $S$ uses two different labels $i,j in S$. With $d_1,dots,d_n$ the increasing weights on page 220, ask for membership of
$ t^(d_(abs(S))-1)(e_i+z e_j) quad "for some real" z>0 $
in the projected ordinary order. Use the same parameter as in the boxes. The next question can depend on the previous answers. No scalar table is required.

#band[*Optimal costs.* The following are simultaneous optima for worst depth and mean depth under the uniform distribution on the classes. For an allowed maximum number $k$ of labels, the mean is the final column divided by the second.]
#table(columns:(17%,20%,18%,19%,26%),stroke:none,inset:4pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f6")},
 [Type],[Classes],[$k$],[Worst],[Sum of depths],
 [$E_6^+$],[41],[$>=4$],[6],[223],
 [$E_7$],[768],[$>=4$],[10],[7424],
 [$E_8$],[4056],[4],[13],[48916],
 [$E_8$],[4056],[5],[13],[48661],
 [$E_8$],[4056],[$>=6$],[12],[48632])

At three labels identification is impossible in every row by page 225. For $E_6^-$ use the reversed and negated box of page 219. The same costs apply. At $E_8$ the last saving in worst depth is possible with just two tests above four labels. On the other hand allowing a fifth label alone strictly improves mean depth.

The group counts use the classical real component numbers on page 222. The decision calculation below uses the individual signs certified on pages 224–225. A trace description of the full space of inverse classes appears on page~432 of the foundation paper.

#pagebreak()
#tag[353   /   THE AVAILABLE BITS]
= Exhausting the possible first answers
For $k=abs(S)$ the bit is the comparison of two cofactors of the first $k-1$ columns in the weight order of page 223. Their zero-based row positions in the increasing list $S$ give the two alternating signs on page 225. All minors in question are nonzero throughout the boxes. At $E_8$ the certificate retains also the minors of size four, on the columns $1,Y,X,Y^2$.

For larger sets use the complementary identity on page~250 of the foundation. The comparison on $S$ for $i,j$ and the comparison on $(E without S) union {i,j}$ agree exactly when the two Hessian determinants have different signs. On a pair the bit is always positive. Thus the signs through size four and the index list of each proposed chart give its answer to every possible test.

#band[At $E_8$ there are 1764 questions on sets of three or more labels. For each allowed size bound, minimize the larger child over all possible first questions. The results for $k=4,5,6$ are respectively
$ 2332, quad 2077, quad 2030. $]

The counts follow by enumeration. A direct way to reproduce it is to put one bit per chart in a vector for every minor, with one denoting a negative determinant. Take the exclusive or of two such vectors for the two omitted labels, complementing when the positions have different parity. For a complementary question use the preceding identity with the parity of the indices. Count the ones and zeros in the resulting vector.

A depth-twelve search can accommodate at most $2^11=2048$ classes after its first question. This proves the lower bound of thirteen at both four and five labels. At six labels the information bound from $4056>2^11$ is attained, as the construction on page 354 shows.

The ordinary scalar readings cannot improve these costs since their values are independent of the chart by page 223. Even arbitrary monomial exponents on the two entries cannot improve the worst case. On constant normalized heights the congruence on page~244 of the foundation has constant unit representative. Indeed the minimizing cofactors are powers times constants. Thus an exponent choice gives either a constant answer or this same bit.

#pagebreak()
#tag[354   /   MATCHING THE LOWER BOUNDS]
= A balanced test at each stage
For $m>=1$ put $d=ceil(log_2 m)$ and $B(m)=(d+1)m-2^d$. This is the least sum of leaf depths of an unrestricted binary tree with $m$ leaves. Indeed a deepest sibling pair and a leaf at least two levels shallower can be replaced by a single deep leaf and a shallow sibling pair, decreasing the sum. Thus optimal depths differ by at most one. Counting leaves gives the stated formula.

#band[If the best larger child at the first question has size $u$, a lower bound for $N$ classes is
$ N+B(u)+B(N-u). $
The increments of $B$ are nondecreasing. This proves the bound for every less balanced first question too.]

For the first two rows of page 352 take the unrestricted bound. At $E_8$ use the child sizes of page 353 for the first two bounds and the unrestricted bound at six labels. These give exactly the sums on page 352.

== A deterministic search attaining the bounds
At each step choose the available question with the smallest absolute difference between the two child sizes among the remaining charts. Break ties lexicographically on $(S,i,j)$ with $S$ an increasing tuple and $i<j$. Compare the entire tuple $S$ before $i,j$, with a proper prefix first. Use the following sizes.

+ For the first three rows use size four throughout.
+ For the fourth row use four and five throughout.
+ For the last row use six twice, then three and four.

Replaying each tree on every certified chart reaches that chart alone. The leaf counts in increasing depth order are
#table(columns:(24%,29%,47%),stroke:none,inset:3.5pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f6")},
 [Type],[Depths],[Number of leaves],
 [$E_6^+$],[5, 6],[23, 18],
 [$E_7$],[9, 10],[256, 512],
 [$E_8$ at four],[11, 12, 13],[324, 3164, 568],
 [$E_8$ at five],[11, 12, 13],[69, 3929, 58],
 [$E_8$ at six],[11, 12],[40, 4016])

This is a finite certificate for the given height boxes. No general optimality principle for greedy decisions is assumed.

#pagebreak()
#tag[355   /   THE FIRST TWO QUESTIONS]
= How often are more than four labels needed?
For twelve tests at $E_8$ one optimal first comparison uses
$ S={3,4,5,6,7,8}, quad i=3, quad j=5. $
It selects 2026 classes on a positive answer and 2030 otherwise. In the first group compare 5 and 7 on ${1,2,4,5,6,7}$. In the second compare 4 and 5 on ${1,3,4,5,6,8}$. The four remaining sizes are $1016,1010,1016,1014$ in positive-first order. The rest of the tree uses at most four labels. All three displayed questions use exponent eight.

#band[Two questions above four labels are necessary in the worst case even if all eight labels are allowed. Alternatively one can attain both optima with a single six-label question followed by tests on at most five labels.]

For the lower bound, only eight first questions leave at most 2048 classes in either child. For each of them look at the best larger child available in one more question on at most four labels. Take the worse of the two first answers. The minimum of those eight worst cases is 1030. Since only ten further bits would be available, this exceeds capacity by six. The alternative tree uses the same first question and the rule on page 354 with sizes four and five thereafter. It has 40 leaves at depth eleven and 4016 at depth twelve.

== One further restriction
A first bound of six, second bound of five and then four throughout is impossible in twelve tests. The following exhaustive recursion verifies this last, stronger statement. For a set of remaining charts $A$ with $d$ available answers, return true at size at most one and false if $abs(A)>2^d$. Otherwise try all questions of size at most $max(4,d-6)$. Discard nonsplitting questions and any split with a child larger than $2^(d-1)$. Return true if and only if some retained question has both child calls true at $d-1$.

Nonsplitting questions are dispensable since the allowed sizes only decrease. The recursion at all 4056 charts and $d=12$ returns false. Thus using only one six-label question in the alternative tree has a cost in the later five-label questions.

#pagebreak()
#tag[356   /   REPLAYING THE DECISIONS]
= An explicit path to a real class
Take chart 643 on page 226. In the last tree on page 354 its answers, with one for positive membership, are
$ "110101010111". $
The first two select a group of 1016 classes. The third asks about labels 3 and 8 on ${3,5,7,8}$ with exponent five and receives a negative answer. After all twelve comparisons the unique index list for this chart is
$ (1,2,0,1,1,2,1,2). $
For this demonstration the class number is supplied in advance to simulate the answers. For an unknown class only the observed answers are used.

#band[Run `exceptional_heights.py` with `--decisions` followed by an output path. In addition to the contraction and sign checks it writes the verified trees for all three ranks. The file `exceptional_search.py` implements both construction and replay.]

For each central type the export stores the target heights and the base-two exponent of the permitted radius on page 219. The weights are in the order of page 220. Each tree node stores five items. They are the ordered set of labels, the two distinguished labels, the child on success and the child on failure. An integer leaf is a chart number, starting at one. The corresponding row of the index table lists the indices in increasing height order. The row exponent of a test on $k$ labels is the $k$th weight minus one.

== Scope of the count
The costs are for the analytic class, with the central real form as specified. Recovering only the index list can take fewer answers. The individual queries in the count ask for positive feasibility of the displayed two-entry rows. A numerical coefficient, a test with several independently variable entries or an unrestricted measurement on the full order can have a different cost.

Even if separate stationary scalar tables with common number field rows are free, the same worst-case lower bounds hold within these boxes. Choose rational normalized heights as on page~431 of the foundation. The transitivity there gives identical separate data simultaneously on every candidate. The sign patterns remain the certified ones. This rational choice is an existence argument, independent of the specific center used for numerical verification.

#pagebreak()
#part[XXVII   /   Positive samples on symmetric matrices][357   /   A FOUR BY FOUR MODEL]
= The effect of allowing noncommuting directions <matrix-models>
For open cubic jet control in two variables a diagonal covariance model needs ten variances and attains that bound by page 22. Now take the three-dimensional space of symmetric matrices spanned by $I,A,B$ with
$ A=mat(0,0,1,0;0,0,0,1;1,0,2,0;0,1,0,-2), quad B=mat(0,0,0,-1;0,0,1,0;0,1,0,2;-1,0,2,0). $
Use covariances $r(I+x A+y B)$ near the identity. The matrices $A,B$ do not commute. Give the sample as $4W$, with $W$ symmetric positive definite and of trace one. Page 360 derives the resulting profiled objective
$ log "Tr"(W(I+x A+y B)^(-1))+1 slash 4 log det(I+x A+y B) $
up to a constant and a positive factor.

#band[At $W_0="diag"(7,7,1,1) slash 16$ the profile vanishes through degree three. All sufficiently small cubic jets without constant term occur by varying $W$.]

Indeed write $t=x^2+y^2$. The determinant is $1-6t+t^2$. The trace of the inverse against $W_0$ begins $1+3t slash 2$ with no cubic term. The linear map from the ten entries of a symmetric $W$ to the ten coefficients of the trace through degree three has determinant of absolute value $2^24$ by the first four powers of $-x A-y B$. The constant fixes the trace. The truncated logarithm is invertible, proving the claim.

== A singularity at a diagonal sample
Even the diagonal change $W=W_0+epsilon "diag"(-1,1,0,0) slash 4$ produces the cubic jet $epsilon (x^3-3x y^2)$. It stays positive for $abs(epsilon)<7 slash 4$. For nonzero $epsilon$ the cubic has three distinct real projective roots, so this gives a real $D_4$ germ. Full jet control uses all symmetric variations.

The question is whether such simultaneous rank and positivity at the dimension bound can persist for arbitrarily high degrees. The next theorem gives an affirmative answer for two shape variables.

#pagebreak()
#tag[358   /   GROWTH AND EXACT SIZE]
= A linear bound with diagonal samples
Allow a rational linear space of real symmetric covariances. It has dimension $k+1$ and contains the identity. We measure size by the order $n$ of the matrices. The directions of this space need not commute. The sample can still be required to be diagonal in fixed coordinates.

#band[*Linear realization theorem.* With diagonal positive samples, the conclusion on page 17 holds in this larger model class with $n<=C_k M$. The necessary lower bound is $M$. All germs use the identity center. There is a common choice of $O_k (M)$ sample entries to vary, including the one used for normalization.]

There is a second result for exact jet control. Here use all symmetric positive definite samples. Require an open neighborhood of the zero jet through degree $d>=1$ in the specified shape coordinates, dropping the constant.

#band[*Optimal symmetric jet sizes.* The minimum matrix order is exactly $d+1$ in one or two shape variables. For every fixed $k>=3$ it is of order $d^(k slash 2)$. In all cases the model and a positive sample giving the zero jet can be rational.]

These are different resource counts. With diagonal samples there are $n-1$ independent normalized entries. With general samples there are $binom(n+1,2)-1$. For the linear realization theorem we charge only the former. The fixed diagonal *covariance* spaces of page 173 obey the stronger commutativity constraint. Page 368 settles the growth question in both classes by changing the coordinates used for interpolation.

== Proof
The starting point is the symmetric inverse on pages~435–441 of the foundation. A tree of matrix blocks supplies independent coefficient functionals and an orthogonal basis makes selected diagonal measurements sufficient. To turn this into a statistical realization we must solve an additional positive moment problem for the determinant of the same matrices. We do this on pages 359–361. For the exact planar minimum we will replace the tree by a path or cycle with a reflection symmetry.

#pagebreak()
#tag[359   /   A POSITIVE MOMENT RULE]
= A one-variable calculation with unequal powers
Choose $r>=1$ positive numbers $p_i$ with $p=sum_i p_i<1$. Find nodes $0<a_1<dots<a_r=1$, positive weights $w_i$ and a weight $w_0$ at zero. All weights sum to one. Require
$ w_0+sum_(i=1)^r w_i slash (1-a_i t)
 =product_(i=1)^r (1-a_i t)^(-p_i) mod t^(h+1). $

#band[There is a unique solution with $w_0=0$ and $h=2r-2$. There is also a unique solution with $w_0>0$ and $h=2r-1$. In each case the moment equations have invertible differential in the free nodes and weights.]

Put the left side over the product denominator. For $w_0=0$ its numerator has factors $1-b_j t$ with $a_j<b_j<a_(j+1)$. For $w_0>0$ there is one additional node $0<b_0<a_1$. This is the interlacing and partial fraction argument of page 28, now including a zero slope when required. The change between the free weights and interlacing nodes is an analytic isomorphism locally.

In the logarithm the coefficients through $h$ vanish precisely when the power sums of orders one through $h$ vanish on the following ordered nodes with residues. Give $a_i$ residue $1-p_i$ and each $b_j$ residue $-1$. Include the left endpoint zero with residue $p-1$ when $w_0=0$ and $p$ otherwise. The total is zero. Every proper prefix has nonzero sum, alternating in sign. There are $h+2$ nodes with endpoints fixed at zero and one.

For either starting sign the argument on pages 30–31 applies. In detail the normalized residues proportional to the inverse node derivatives have the specified prefix signs by divided differences. The map to this convex region is proper by the first-cluster argument. The Jacobian of the moments in the interior nodes is a Vandermonde times nonzero row and column factors. Thus the map is a diffeomorphism. The case $h=0$ is immediate. This proves the rule including the differential assertion.

#pagebreak()
#tag[360   /   A COMMON POSITIVE SAMPLE]
= The determinant of the same pencil
For $L=sum_j x_j A_j$ use covariances $r(I+L)$ and sample $n W$ with $W$ positive definite of trace one. After profiling the scale as on page 18 the relevant function is
$ F_W=log(S_W slash B), quad
 S_W="Tr"(W(I+L)^(-1)), quad B=det(I+L)^(-1 slash n). $
In any finite local quotient, matching a target $f$ is again the linear problem $S_W=B exp(f)$. Independence of the coefficient matrices on a lower set gives an open neighborhood of zero in those coefficients of the profile, once we have $S_(W_0)=B$ at a positive sample. This uses the triangular jet logarithm, exactly as on page 18.

#band[For either tree of page~439 of the foundation, let $d$ be the largest degree required. One can choose rational nonzero edge strengths and a positive rational sample scalar on each vertex block such that $S_(W_0)=B$ through *all* degrees at most $d$.]

Write $v$ for the number of vertices, $q=2^k$ for the block size, $t=sum_j x_j^2$. By page~437 of the foundation the determinant is the $q$th power of the scalar tree determinant with edge strengths multiplied by $sqrt(t)$. In particular $B$ uses exponent $-1 slash v$ there. A vertex block of total sample mass $m_i$ contributes $m_i$ times the corresponding scalar diagonal inverse. These are series in $t$, by the absence of odd closed walks.

Put $h=floor(d slash 2)$. First keep only $h$ disjoint edges on the path of length $d$ for a pure power. At least one vertex is left isolated. Give edge $i$ strength $sqrt(a_i)$. The determinant uses $1-a_i t$ and each of its endpoints supplies $1 slash (1-a_i t)$. All isolated vertices supply one. Use page 359 with $r=h$, $p_i=1 slash v$ and positive zero mass. Divide each mass equally within its group. For $h=0$ use any positive masses.

The first $h+1$ rows in these grouped masses are an invertible Vandermonde. Thus small nonzero changes of the edges can be absorbed by the masses through order $h$. They remain positive and are rational for rational strengths. This proves the claim.

#pagebreak()
#tag[361   /   THE LOCAL MODEL]
= Linear size for a Milnor bound
For the jet assertion of page 358 with general samples, the coefficient rank on page~435 of the foundation and the positive rule on page 360 give the required upper bounds. The rank condition is necessary. An open set after the jet logarithm and multiplication by $B$ requires the full coefficient rank of the linear map in $W$. Thus the dimension and single-coordinate lower bounds there apply as well. Page 27 treats one variable. The sharper plane construction begins on page 362.

For the Milnor assertion take $N=(k+1)M+binom(k+1,2)$ and use the cross through product $N$, with $d=N-1$. The one-variable case already follows from page 27. In higher dimension use the following modification with $h=floor(d slash 2)$.

#band[Append a path of $2h$ new vertices to the common root. At the initial step of page 360 pair the new vertices consecutively. All original vertices are then isolated. In the positive solution after perturbation keep the masses of the original vertices equal.]

This is the same Vandermonde system. The original principal block of $W_0$ is scalar, so any orthogonal change within that block preserves the diagonal sample. In the inverse the coefficient matrices compressed to this block are still independent on the cross by the shortest paths on page~437 of the foundation. This block has size at least $N$. By page~440 there one rational orthogonal choice makes the first $N-1$ diagonal differences relative to the last coordinate of the block span the nonconstant coefficients on every lower set of size at most $N$. Conjugate the model once by that choice.

Now vary only these diagonal sample entries and the compensating entry. For $I=frak(m) J^2$ on page 127 use the projection and scaling on page 128. At scale zero the right side of $S_W=B exp(f_epsilon)$ is attained by $W_0$. The matrix of the stated variations has full rank on the nonconstant rows. This persists at small positive scale and produces a positive solution. The same variations with the constant span the gradient quotient there. Undoing the scaling and applying pages 20–21 proves the analytic result.

The size is still $O_k (N)$. A length-$M$ critical point needs $M-1$ independent variations modulo constants as on page 126. This proves the linear growth claim.

#pagebreak()
#tag[362   /   EXACT SIZE IN TWO VARIABLES]
= Paths for even sizes and cycles for odd sizes
Set $n=d+1$, $h=floor((n-1) slash 2)$. Use vertices $0,dots,n-1$. For even $n$ join consecutive vertices in a path. For odd $n$ add the last edge from $n-1$ to zero to make a cycle. On the oriented edge from $j$ to its successor put
$ c_j (x+"i" y), quad "i"^2=-1, $
and on the reverse edge put $c_j (x-"i" y)$. All $c_j$ will be positive real strengths. All other entries of the linear pencil $L$ are zero. Require equal strengths on edges exchanged by reflection, using
$ j mapsto n-1-j quad "on a path", quad j mapsto -j mod n quad "on a cycle". $

#band[This Hermitian pencil is real symmetric on a fixed orthonormal basis. For a reflection-invariant diagonal $W$ its trace profile of page 360 is a function of $t=x^2+y^2$ through degree $n-1$. Only $h$ nonconstant equations have to be solved to give the zero jet.]

Indeed the reflection followed by conjugation is an antilinear involution commuting with the pencil for real inputs. Use a real orthonormal basis of its fixed space. For each reflected pair take the normalized sum and the imaginary unit times the normalized difference. Retain a fixed vertex unchanged. These vectors also form a complex orthonormal basis. The matrix of the pencil is now real and symmetric and $W$ remains diagonal.

Any closed walk of length below $n$ has equally many forward and backward steps. This follows on the cycle because a nonzero winding takes at least $n$ steps. Thus the diagonal of every power below $n$ depends only on $t$. Expand the inverse as a geometric series and the logarithm of the determinant by traces of powers. This proves the assertion. In particular the strengths and masses enter the first $h$ equations analytically, even when some strengths are zero.

To control general jets, all real symmetric variations are used in this fixed basis. Their rank will follow from the two-variable criterion on page~436 of the foundation.

#pagebreak()
#tag[363   /   RANK FOR EVERY COMPLEX DIRECTION]
= Testing the spectrum at just one real point
On the path with all strengths nonzero, $L(x,y)$ is cyclic at every nonzero complex pair. At least one of $x+"i"y,x-"i"y$ is nonzero and a recurrence started at a suitable end shows that an eigenvector is determined by its first entry there.

#band[On the odd cycle with nonzero strengths, cyclicity in all nonzero complex directions is equivalent to simple spectrum of the real symmetric weighted adjacency matrix $L(1,0)$.]

Necessity follows from diagonalizability. Suppose first one of $x+"i"y,x-"i"y$ vanishes. The remaining matrix is a one-way cyclic shift with nonzero weights. The successive powers applied to a coordinate vector already span the whole space.

Otherwise take $r^2=x^2+y^2$ and put $u=(x+"i" y) slash r$. Divide the pencil by $r$. An eigenvector $v$ satisfies
$ c_j u v_(j+1)+c_(j-1) u^(-1) v_(j-1)=lambda v_j $
with cyclic subscripts. On the infinite periodically extended chain set $w_j=u^j v_j$. The equation becomes
$ c_j w_(j+1)+c_(j-1) w_(j-1)=lambda w_j, quad w_(j+n)=u^n w_j. $

The transfer over one period on consecutive pairs of values has determinant one. Each step has determinant $c_(j-1) slash c_j$, and these telescope. Two independent eigenvectors would force the transfer matrix to be $u^n I$, hence $u^n=plus.minus 1$. For sign plus this would give a multiple eigenvalue at $L(1,0)$. For sign minus replace $w_j$ by $(-1)^j w_j$. Since $n$ is odd this gives a periodic solution at $-lambda$, again impossible for two independent solutions. This proves the criterion.

In particular checking one ordinary rational characteristic polynomial is enough to certify the full jet rank for an odd cycle. The restriction to complex pencil directions in the proof is important. Testing just real directions for an arbitrary pencil would miss possible rank failure at a nonreal point.

#pagebreak()
#tag[364   /   THE DISCONNECTED LIMIT]
= Starting with disjoint pairs of vertices
First set some strengths to zero. For even $n$ keep the middle edge as one pair. When the graph is a cycle, keep the edge opposite vertex zero as one pair. In every case give this distinguished edge strength one. The remainder is constructed symmetrically. Use $m$ as in the table, with $n>=2$.

#table(columns:(17%,18%,30%,15%,20%),stroke:none,inset:4pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f6")},
 [Size],[Pairs on each side],[Other vertices],[$r$],[$h$],
 [$4m$],[$m-1$],[Two isolated],[$m$],[$2m-1$],
 [$4m+2$],[$m$],[None],[$m+1$],[$2m$],
 [$4m+3$],[$m$],[Zero isolated],[$m+1$],[$2m+1$],
 [$4m+1$],[$m-1$],[Path on three],[$m+1$],[$2m$])

Use consecutive disjoint pairs on each side. In the first row leave the two vertices next to the distinguished pair isolated. In the third row the isolated vertex is the fixed vertex zero. In the last row keep also the two edges from zero to its neighbors, with equal strengths. This is the three-vertex path. All remaining edges have strength zero for now.

== The radial nodes
For a pair of strength $c$ the two eigenvalues at $(1,0)$ are $plus.minus c$ and both diagonal inverse entries are $1 slash (1-c^2 t)$. Assign the same strength to reflected pairs. The three-vertex path with strengths $c$ has eigenvalues $0,plus.minus sqrt(2)c$. Its center gives $1 slash (1-2 c^2 t)$ and each end gives the average of this term and one.

#band[Let $a_i$ denote the $r$ distinct positive squared eigenvalues, ordered increasingly. The distinguished one is $a_r=1$. A reflected pair of components has exponent $p_i=2 slash n$ in the inverse determinant of page 360. For the distinguished component and the three-vertex path it is $1 slash n$.]

Each $p_i$ counts positive eigenvalues with that square, divided by $n$. Their sum is at most one half. The mass at each node can be divided equally among equivalent vertices on the pairs. The allocation at the three-vertex path requires one more step.

#pagebreak()
#tag[365   /   RESTORING THE EDGES]
= Positivity and simple spectrum together
Apply page 359 to the exponents of page 364. In the first and third rows use $w_0>0$ on the isolated vertices. In the second row use $w_0=0$. In the last row also start with $w_0=0$. Assign the first node to the three-vertex path and initially put its entire mass at the center. The table gives exactly the number $h$ of radial equations in every case.

#band[The strengths set to zero may be restored by sufficiently small positive perturbations. The radial moments can still be matched with strictly positive masses at all vertices.]

The independent variables at the limit are the free positive squared eigenvalues and free grouped masses of page 359. They have invertible differential in the first $h$ equations. Thus one can adjust them analytically as all the missing strengths vary, preserving reflection. In the last row give each end of the three-vertex path a small mass $eta>0$, keeping its total mass fixed in this operation. The central mass is then $w_1-2eta$ before correction. This too is a small perturbation, so the same argument restores the equations with all masses positive. This proves the claim even when only the mass perturbation has been made.

== Choosing the order of perturbations
On a path there is no further condition. On the odd cycle temporarily keep zero the two bonds separating the component containing vertex zero from the rest. First turn on every other missing strength, equal on reflected edges. The rest is now an even path with nonzero strengths. It has simple spectrum by the recurrence and no zero eigenvalue by the determinant at zero. The component at zero is either a single vertex or a three-vertex path. Its spectrum is simple and disjoint from the other component by the original distinct node choices and continuity. Now turn on the last two bonds small enough to preserve simple spectrum.

Apply page 363 and the basis criterion on page~436 of the foundation. We have full coefficient rank and a positive sample at the desired size. Both hold on an open set of real symmetric shape pairs by solving the square moment system in the sample. Choose a nearby rational pair. The solution is rational since the truncated determinant power is rational. This completes the exact plane assertion on page 358.

#pagebreak()
#tag[366   /   SMALL INTEGER STRENGTHS]
= Reproducing models at the dimension bound
List the independent strengths in edge order starting at vertex zero. In a cycle multiply the first entry of the list by $1 slash sqrt(2)$ to obtain the actual strength on that edge and its reflection. This removes the square root when passing to the fixed basis on page 362.

#table(columns:(14%,42%,44%),stroke:none,inset:4pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f6")},
 [Size],[Input list],[Lower bound on each diagonal of $W$],
 [2],[1],[$1 slash 3$],
 [3],[1, 2],[$1 slash 11$],
 [4],[1, 2],[$1 slash 17$],
 [5],[2, 1, 4],[$1 slash 30$],
 [6],[1, 1, 2],[$1 slash 37$],
 [7],[3, 2, 1, 5],[$1 slash 300$],
 [8],[1, 5, 2, 8],[$1 slash 80$],
 [9],[8, 4, 1, 5, 10],[$1 slash 100$])

All listed lower bounds are strict. Write $A=L(1,0)$ in the fixed basis. For the coefficients $b_j$ of $B$ as a series in $t$ through order $h$ use
$ b_0=1, quad 2j n b_j=sum_(i=1)^j "Tr"(A^(2i)) b_(j-i). $
This follows by the trace logarithm. Solve $"Tr"(W A^(2j))=b_j$ for $0<=j<=h$ with equal entries in each reflected two-dimensional block. Simple spectrum at the odd sizes and positivity follow by the rational calculations in `symmetric_jets.py`. The size four model gives page 357.

#band[For a prescribed polynomial $P$ of degree below $n$ with zero constant term the routine `fit` solves $S_W=B exp(lambda P)$ through degree $n-1$. Halve $lambda$ from one until the exact symmetric sample is positive definite. The open neighborhood proof ensures termination.]

For larger sizes the code proposes strengths numerically and checks each returned model over the rationals. The finite search in that implementation does not give a uniform precision guarantee. The proof for every size is the perturbation argument on page 365.

#pagebreak()
#tag[367   /   A FIXED CHOICE OF DIAGONAL ENTRIES]
= Checking the compression on finite examples
The diagonal theorem of page 361 can be checked without forming a generic orthogonal matrix symbolically. Within the original vertices it suffices to mix only their distinguished coordinates. Indeed the independence proof on page~438 of the foundation uses just this principal block. It still has size at least $N$.

The file `tree_jets.py` constructs both families of trees. Its positive sample is certified by a scalar calculation. In the scalar tree put $a_e$ for the strength of edge $e$ and $t$ for the sum of squares of the states. On the component at vertex $v$ after deleting its edge to $u$, write $G_(v,u)$ for the diagonal inverse at $v$. By Schur complementation it is
$ G_(v,u)=(1-t sum_(w tilde.op v,w!=u) a_(v w)^2 G_(w,v))^(-1). $
Leaves start at one. Two passes give all such series and hence the full diagonal entries by omitting no neighbor. Their average gives the normalized trace needed for the determinant recurrence of page 366. Solve the grouped weight equations on page 360 by rational arithmetic.

#band[For the following cases `diagonal_samples.py` gives one rational orthogonal basis per row. In each case the same $N$ diagonal entries suffice for every lower set of size $N$.]
#table(columns:(17%,18%,25%,40%),stroke:none,inset:4pt,
 fill:(x,y)=>if calc.even(y){rgb("#eaf5f6")},
 [Variables],[$N$],[Matrix size],[Lower sets checked],
 [2],[13],[208],[101],
 [3],[10],[560],[500],
 [4],[7],[656],[307])

Use a product of Householder reflections on the indicated block. For its first $N$ resulting columns evaluate the quadratic forms of the matrix coefficients of the actual inverse. Difference the first $N-1$ values against the last. The script checks that every required square determinant is nonzero by reduction modulo $1000000007$. It enumerates lower sets by adding one monomial at a time when every predecessor is present.

These examples check the simultaneous choice and positivity. Their constants are not optimized. The asymptotic order uses the count on page~439 of the foundation and the parameter lower bound on page 361.

#pagebreak()
#part[XXVIII   /   Optimal growth for the Milnor bound][368   /   BOTH MODEL CLASSES]
= The size needed for arbitrary unfoldings <optimal-growth>
Fix $k>=1$ shape variables and a Milnor bound $M$. Use one rational linear covariance model of dimension $k+1$, the identity center, strictly positive samples and the full local conclusion on page 17. In particular the only additional square is the positive scale square. Count the matrix order, denoted by $n$. Allow the choice of central sample and the analytic state coordinates to depend on the germ.

#band[*Size theorem.* In fixed dimension the minimum order of such a universal model satisfies
#table(columns:(48%,23%,29%),stroke:none,inset:5pt,
 [Covariances and samples],[$k=1$],[$k>=2$],
 [Both diagonal],[$Theta(M)$],[$Theta_k (M)$],
 [Both general symmetric],[$Theta(M)$],[$Theta_k (sqrt(M))$])
For symmetric covariances with diagonal samples the order is also linear, as on page 358.]

For the lower bounds a single length-$M$ germ with a versal unfolding already needs $M-1$ effective sample directions by differentiating in its critical quotient modulo constants. A sample rescaling contributes only an additive parameter function in the profile. The available dimensions are at most $n-1$ or $binom(n+1,2)-1$ respectively. When $k=1$ the whole pencil through the identity is simultaneously diagonalizable. Off-diagonal sample entries then have no effect.

== The upper bounds in one formula
Set
$ N=(k+1)M+binom(k+1,2), quad d=D_k (N) $
with $D_k$ from page~442 of the foundation. *Any* open jet design through degree $d$ as on page 18 or page 360 suffices. We prove this transfer on pages 369–370. Since $d=O_k (N^(1 slash k))$, pages 41 and 358 then give all upper bounds. In particular for general symmetric matrices with two shape variables it suffices to take
$ n=ceil(2 sqrt(3M+4))-2. $
The proof uses nonlinear local coordinates before a uniform dilation. It imposes no simultaneous sampling condition on all lower sets in the original coordinates.

#pagebreak()
#tag[369   /   TRANSFERRING A JET DESIGN]
= Matching in a quotient of small length
Write $f$ for the prescribed central germ with its constant removed. Its gradient ideal is $J$ and $I=frak(m) J^2$ as on page 127. The algebra $A=R slash I$ has length at most $N$. By page~442 of the foundation choose analytic local coordinates $y_1 (x),dots,y_k (x)$, zero at the origin, in which monomials through degree $d$ span $A$. We can take a polynomial change with invertible derivative. The degree of this change itself is unrestricted.

For either kind of open jet design use $S_W,B$ from page 360, with diagonal matrices in the diagonal setting. Take a positive normalized baseline $W_0$ with $S_(W_0)=B$ through degree $d$. For each exponent $alpha$ of positive degree at most $d$ one can choose an allowed trace-zero variation $U_alpha$ satisfying
$ S_(U_alpha) (z)=z^alpha+O(norm(z)^(d+1)). $
Indeed open jet control implies full rank of the linear coefficients by the invertible truncated logarithm. Restrict to exponents whose monomials in $y$ complete one to a basis of $A$.

#band[Use the actual shape input $z=epsilon y(x)$ for $epsilon>0$ small. In $A$ the functions
$ epsilon^(-abs(alpha)) S_(U_alpha) (epsilon y) $
extend analytically to $epsilon=0$ and there give a basis of the maximal ideal. Thus their inverse coefficient matrix is bounded near zero.]

This step uses the ability to prescribe all low coefficients in the *fixed* model. The higher terms cannot spoil independence, even if many monomials in a given degree satisfy relations. Their substituted coefficients start in order $d+1$ of $epsilon$, and at most $d$ powers are divided off.

The dilation here is made in the state coordinates of the realization. It changes neither the covariance space nor the identity center. The earlier coordinate change that made low degrees span is essential. For instance a pure coordinate on a univariate quotient of length $N$ can still have a nonzero power of order $N-1$ inside a presentation by several variables.

#pagebreak()
#tag[370   /   POSITIVITY AND THE UNFOLDING]
= One power of the dilation is left over
In the algebra $A$ of page 369 set $lambda=epsilon^(d+1)$ and consider the discrepancy
$ B(epsilon y) exp(lambda f)-S_(W_0) (epsilon y). $
This is in the maximal ideal and has coefficients of order at least $d+1$ in $epsilon$, since the baseline agrees through degree $d$. Apply the bounded inverse on page 369. The required variation of the actual sample is
$ sum_alpha epsilon^(-abs(alpha)) O(epsilon^(d+1)) U_alpha=O(epsilon). $
Thus it is trace preserving and sufficiently small for strict positivity.

#band[For the resulting fixed central sample $W_*$ the profile in the original state variables satisfies
$ F_(W_*) (epsilon y(x)) equiv lambda f(x) mod frak(m) J^2. $
The equality is exact in the finite algebra, even when $f$ has essential Taylor coefficients far above $d$.]

The logarithm in the quotient is well defined since all units used have constant one. The ideal $J$ is unchanged by multiplying $f$ by $lambda$. Page 127 gives equality of gradient ideals and analytic right equivalence by a flow fixing the origin. The profile derivatives in the chosen sample directions are $S_(U_alpha) slash S_(W_*)$. They still span the maximal ideal of $A$ by multiplication by a unit, and hence span the gradient quotient together with one. The parameter argument on page 21 now gives every prescribed analytic unfolding over its own base. This proves page 368. #h(1fr) □

== The two size questions
In the original coordinates the cross sampling theorem on page 180 requires one fixed set of sample nodes to support many different sets of coefficients. Its independent random construction has a logarithmic loss, necessary for that sampling scheme by pages 182–183. The proof here requires just a moderate total degree on a full jet design. The hard part moves to the choice of coordinates of the given finite algebra. This is why the random sampling obstruction and the linear diagonal bound are compatible.

The transfer applies equally to the full symmetric designs. Their extra sample directions give the square root in the second row of the table on page 368.

#pagebreak()
#tag[371   /   A DETERMINISTIC DIAGONAL GRID]
= A second proof for the required jets
The diagonal upper bound can also be obtained using a product of equal angle grids. This avoids an existence theorem for spherical designs. Use the continuous laws $P,Q$ and the weight $w$ on page 130. Take $l$ Chebyshev nodes of the first kind on each axis as on page 27, all $l^k$ combinations given equal mass for the logarithmic term. For $l>=d+1$ this empirical law integrates every monomial of degree through $d$ exactly against $P$ by cosine orthogonality. Therefore the inverse determinant target has exactly the reciprocal moments of $Q$ through that degree, by page 129.

#band[For $l>=C_k d$ a nonzero polynomial $f$ of degree at most $d$ nonnegative on this grid has $Q f>0$. Thus these *fixed* grids give the required strict positive moment rule and full row rank.]

In angles let $g(theta)=f(cos theta)$ coordinatewise, $b(theta)=min_i sin^2 theta_i$, and let $theta'$ be a nearest grid point using reflection on the torus. Put $delta=pi slash (2l)$. Reproduce $g$ with the product of the $k$ single-scale kernels $K_d$ of page 133. For $d delta<=1$, subtraction at $theta,theta'$ and integration give
$ integral b(theta) abs(g(theta)-g(theta')) dif theta
 <=C_k d delta integral b(theta) abs(g(theta)) dif theta. $
Indeed differentiating the trigonometric sum in the first variable costs a factor $d$ by the same finite difference estimate as on page 133. Moving that variable up to $delta$ preserves the localization bound up to constants. For the coordinate minimizing $sin^2 eta_i$ at the integration point $eta$, keep the factor $1-cos(4d eta_i)$. The quotient estimate on page 134 bounds the weighted difference kernel by
$ C_k d delta product_i d(1+d abs(theta_i-eta_i))^(-3). $
Its integral in $theta$ is $O_k (d delta)$. This proves the estimate.

It bounds the negative part when the grid values are nonnegative. Apply page 130 and take $d delta$ sufficiently small. Separation and rational perturbation as on page 138 finish the second proof.

#pagebreak()
#tag[372   /   A NINE BY NINE EXAMPLE]
= Both real signs of $A_27$ in one model
The transfer can use a smaller quotient when the central type is specified. Consider the two variables $x,y$ and the ideal
$ I=(x^29,x^15 y,x y^2,y^3). $
The standard monomials are the powers of $x$ through degree 28, those powers through degree 14 multiplied by $y$, and $y^2$. This gives length 45. Take the local coordinates
$ u=x, quad v=y+x^2+x^7. $

#band[All monomials in $u,v$ through degree eight give a basis of $A=RR{x,y} slash I$. Thus the size-nine jet model on page 366 permits matching any sufficiently small target after dilation in this algebra.]

To verify the basis use columns $u^a v^b$ in increasing total degree and then increasing $a$. In the row of $x^i y^j$ the entry is
$ binom(b,j) binom(b-j,l), quad i=a+2(b-j)+5l. $
Use zero unless $0<=j<=b$ and $l$ is a nonnegative integer at most $b-j$. In the displayed standard row order the determinant is $-224$ by integer elimination. The two powers in the change of coordinates replace many higher degrees by accessible lower ones.

== Identifying the central germ
Prescribe in this quotient
$ lambda (sigma x^28+y^2), quad lambda>0, quad sigma=plus.minus 1. $
Here we do not assume that $I$ equals the ideal of page 127 for this target. Instead solve the $y$ derivative by the implicit function theorem. Its solution has $y=O(x^15)$ since at zero the $y$ Hessian is $2lambda$ and the derivative at $y=0$ is divisible by $x^15$. Thus the residual univariate function starts with $sigma lambda x^28$. Splitting and a real analytic unit root identify the germ with the claimed real form and a positive square.

The gradient ideal contains $I$ since setting $y$ to its critical graph and reducing modulo $x^27$ kills every generator. Consequently the sample variations span the gradient quotient modulo constants as soon as they span the indicated quotient modulo constants. Both signs therefore have versal sample families.

#pagebreak()
#tag[373   /   TWO POSITIVE RATIONAL SAMPLES]
= An exact determinant certificate
Use the pencil of size nine from page 366, in the fixed real basis of page 362. Denote its two direction matrices by $A_1,A_2$. In the quotient of page 372 write
$ M=I_9+epsilon(u A_1+v A_2), quad
 epsilon=2^(-20), quad lambda=epsilon^9. $
Set $D=det M$. Use a symmetric trace-one matrix $W$ and put $H=[s] det(M+s W)$. The actual data are $9W$.

#band[For each $sigma=plus.minus 1$ there is a rational sample with
$ H^9=(1+9lambda (sigma x^28+y^2))D^8, $
$ W_(i i)-sum_(j!=i)abs(W_(i j))>1 slash 100 quad "for every " i. $
The equality is taken in the quotient and the linear trace map there is invertible.]

For reproduction first form the inverse of $M$ by the finite geometric series through power 28. Use the 45 independent entries of $W$ as columns in the 45 coefficient equations
$ "Tr"(W M^(-1))=D^(-1 slash 9)+lambda(sigma x^28+y^2). $
The two target monomials are killed by the maximal ideal. Thus the sum on the right already equals the product of the determinant power and the desired exponential. Compute that power by the log derivative recurrence of page 366, now using all degrees in the two shape variables and the factor $j n$ at degree $j$. Substitute $epsilon u,epsilon v$ and solve by rational elimination.

The script `plane_sample.py` checks nonsingularity by solving the square system over the rationals. It checks the margins and independently expands the determinant with a variable $s$ satisfying $s^2=0$. The determinant identity verifies the profile since $H=D "Tr"(W M^(-1))$ and the constant terms of $D,H$ are one. Strict diagonal dominance gives positivity. The optional export supplies both full symmetric samples and the single pair of rational direction matrices.

The scale square of the likelihood and the $y$ square on page 372 are both positive. The two realizations differ in the sign of the remaining power. No minimal size for this individual type is claimed.

#pagebreak()
#part[Guide   /   Topics and the variance example][374   /   TOPIC INDEX]
= Topics and the variance example <routes>
#table(columns: (16%, 84%), stroke: none, inset: 1.75pt,
 fill: (x,y) => if calc.even(y) {rgb("#f1f5f6")},
 [#link(<readings>)[2–16]], [Recovering real indices by projected colengths and the Hessian.],
 [#link(<realization>)[17–27]], [Realization within fixed bounds, with unfoldings and a scale square.],
 [#link(<moving>)[28–40]], [Moving pencils. Two global inverses from positions and likelihood gaps.],
 [#link(<designs>)[41–46]], [Moment designs for the realization theorem.],
 [#link(<ambiguity>)[47–62]], [Equal heights with different indices. The complete four-value inverse at $D_4$.],
 [#link(<sizes>)[63–89]], [Minimum model sizes and positive samples for the simple types.],
 [#link(<uniform>)[90–101]], [One model per Milnor bound through nine, including the quartic modulus.],
 [#link(<product>)[102–109]], [Unbounded ambiguity with identical heights and stationary scalar tables.],
 [#link(<fixed>)[110–120]], [Fixed pencils, sharp counts and the local height inverse.],
 [#link(<bifurcations>)[121–125]], [Caustic, Maxwell and Stokes multiplicities in the fixed sample space.],
 [#link(<sparse>)[126–139]], [Uniform realization by matching an entire hyperbolic cross.],
 [#link(<quintic>)[140–145]], [Exact minimum for quintic jets in every dimension.],
 [#link(<adjugate>)[146–154]], [General symmetric models and the disputed count at size six.],
 [#link(<ten>)[155–172]], [The sharp size at ten and the first nonzero central height class.],
 [#link(<lower>)[173–183]], [A single logarithm and its necessity for independent sampling.],
 [#link(<sextic>)[184–191]], [The exact minimum for sextic jets in every dimension.],
 [#link(<dinverse>)[192–202]], [All real $D_n$ height inverses at one center. A sharp triple test.],
 [#link(<darcs>)[203–210]], [Unequal rates. Contacts, descent and the opposite real side.],
 [#link(<fourtest>)[211–218]], [A sharp fourth-label test for the full real inverse.],
 [#link(<einverse>)[219–229]], [The exceptional real inverses. Certified four-label comparisons.],
 [#link(<esix>)[230–232]], [Four labels for arbitrary real height germs at $E_6$.],
 [#link(<coefficients>)[233–249]], [Numerical probes at the first weighted separation.],
 [#link(<exceptional-full>)[250–272]], [All exceptional arcs. Four labels for indices, five for the class.],
 [#link(<simple>)[273–279]], [Sharp cutoffs for all real simple types with and without the real form.],
 [#link(<quartic-inverse>)[280–296]], [The first continuous quartic family and its sharp inverse.],
 [#link(<cubic-inverse>)[297–322]], [Cubics in three variables and the sharp five-label inverse.],
 [#link(<cubic-model>)[323–328]], [Eight variances for the entire real ternary cubic family.],
 [#link(<odd-cubic>)[329–343]], [The odd cubic inverse from two binary tests.],
 [#link(<given-form>)[344–351]], [When the central form selects the real flex.],
 [#link(<binary-search>)[352–356]], [Optimal adaptive tests for the exceptional real inverse.],
 [#link(<matrix-models>)[357–367]], [General symmetric covariances, optimal jets and linear growth.],
 [#link(<optimal-growth>)[368–373]], [Sharp growth in both covariance classes and a nine by nine example.])

When real critical points meet, how much of their Morse theory can we read from the lattice of functions on the solutions? We study a variance hyperplane with $p$ equal sample entries on one side and $q$ on the other. The sample sum on the second side crosses a critical value. We ask for the indices of the individual solutions, with their labels retained but their coordinates hidden.

#band[*Recovery theorem.* At the symmetric collision on page 3, let $q>=1$ and $p>=4$. Specify the real side. The following three-site observations determine which sheets are real, their Morse indices and every restricted Smith list.

+ For odd $p$, mark the symmetric branch and read only four-element sets containing it.
+ For even $p$, read all subsets through size four. No mark is needed.

Four is sharp for the labelled indices with these marking conventions. Without a mark in the odd case even the full hierarchy cannot assign them.]

For odd $p$ the two colengths on four sheets are 3 and 4. At the midpoint scale on page 4 the squared readings are 10 and 9. Both tests detect rectangles in a sign cube. For even $p$ some directions give two ramified sheets. Their location identifies the symmetric branch.
