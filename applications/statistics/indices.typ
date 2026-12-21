#set document(title: "Real critical points of diagonal covariance models")
#let ink = rgb("#162e43")
#let teal = rgb("#00665f")
#set page(paper: "a4", margin: (x: 22mm, top: 23mm, bottom: 22mm),
 header: [#text(font: "Libertinus Serif", size: 9pt, fill: teal)[FINITE FIBERS   /   ARITHMETIC TENSOR GEOMETRY #h(1fr) RESEARCH DRAFT]],
 footer: context [#line(length: 100%, stroke: 0.45pt + rgb("#c7d9d6"))
 #text(font: "Libertinus Serif", size: 9pt)[21 December 2026 #h(1fr) Evaluation and recovery   /   #counter(page).display()]])
#set text(font: "Libertinus Serif", size: 11.6pt, fill: ink)
#set par(leading: 0.64em, justify: true)
#show heading: set text(font: "Libertinus Serif", fill: teal)
#show heading.where(level: 1): set text(size: 21pt, fill: ink)
#show heading.where(level: 2): set text(size: 14pt)
#show link: set text(fill: teal)
#let band(body) = block(width: 100%, fill: rgb("#eaf5f2"), inset: 11pt, radius: 3pt, body)
#let tag(body) = text(font: "Libertinus Serif", size: 10pt, weight: "bold", fill: teal, body)
#tag[01   /   MAIN QUESTION]
= Real critical points of diagonal covariance models
When real critical points meet, how much of their Morse theory can we read from the lattice of functions on the solutions? We study a variance hyperplane with $p$ equal sample entries on one side and $q$ on the other. The sample sum on the second side crosses a critical value. We ask for the indices of the individual solutions, with their labels retained but their coordinates hidden.

#band[*Recovery theorem.* At the symmetric collision on page 3, let $q>=1$ and $p>=4$. Specify the real side. The following three-site observations determine which sheets are real, their Morse indices and every restricted Smith list.

+ For odd $p$, mark the symmetric branch and read only four-element sets containing it.
+ For even $p$, read all subsets through size four. No mark is needed.

Four is sharp for the labelled indices with these marking conventions. Without a mark in the odd case even the full hierarchy cannot assign them.]

== A converse in a larger class
*Local realization, pages 17–25.* Given bounds on the number of variables and the Milnor number, a single rational linear covariance model realizes every real analytic isolated critical germ within those bounds, with all analytic unfoldings, up to positive scaling, a parameter function, a change of coordinates and one positive square. Isolation is required after complexification.

== What changes with parity?
For odd $p$, the two colengths on four sheets are 3 and 4. At the midpoint scale on page 4 the squared readings are 10 and 9 respectively. Both tests detect rectangles in a sign cube. Their counts recover the distances that control inertia.

For $p=5$ there are sixteen local branches. A pair containing the mark belongs to seven or four rectangles. Seven gives indices $(1,3)$ for the other branch below and above the collision. Four gives $(2,2)$. The mark has indices $(0,4)$.

For even $p$ some directions give two ramified sheets. Their location identifies the symmetric branch. Pages 6–10 give the inverse including the residual ambiguity in the choice of lifts.

== What the full action sees
Pages 11–13 connect the full action to the discriminant and a sharp bound on the alternating Morse count. The proof uses the evaluation action of the foundation paper. The classical route uses projected colengths and the Hessian. Pages 14–15 show why the family matters. Two sample paths in a single product model have identical scalar hierarchies but different absolute alternating counts. No priority claim is made.

#pagebreak()
#tag[02   /   THE GENERAL COMPARISON]
= The lattice behind an action
Let $O$ be a discrete valuation ring with uniformizer $tau$, $v(tau)=1$, and fraction field $K$. Split a finite generically étale algebra over $K$ and label its sheets by $E$. Choose an order in $O^E$ of full rank. Evaluate generators as the rows of $V$ and denote its columns by $v_i$. For $S subset.eq E$ let $M_S$ be the projected row module. Then
$ delta(S) = "length"_O (O^S slash M_S) = min_(abs(I)=abs(S)) v(det V_(I,S)). $
The second equality follows by Smith reduction. These are the lattice entropy coordinates of El Maazouz, equation (5), up to transposition. Changing generators or the uniformizer preserves them. Replacing the order by its normalization can erase all of them.

== The placement and its inverse
Put $C_S = sum_(i in S) v_i ⊗ e_i ⊗ e_i$ at sites $0, 1/2, 1$. Write $Z(S)$ for its exponential placed value at scale $s>0$, using the local collinear rules of the comparison preprint cited on page 16. We use the forward formula of *Evaluation actions on finite fibers*, pp. 4–7, as the tensor input. For $m=abs(S)>0$, $r=exp(-2s)$ and a positive probability vector $b$ on $S$, set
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
Write $Y_s$ for the action after lowering each sheet's valuation by half its Hessian determinant order, as in Theorem H of *Evaluation actions on finite fibers*. The critical equations are a complete intersection in the smooth model coordinates. Indeed they cut out a finite flat germ with as many equations as model coordinates, so they have the expected codimension.

#band[*Centered list.* For $0<=j<=D$, take $j-D/2$ with multiplicity $binom(D,j)$, then add $B$ further zeros. This is the entire centered Smith list for either parity.]

In the odd case this follows immediately by the common shift in the binomial list. Suppose $p=2k$. For $x>=0$, page 20 of the foundation paper asks for the multibranch Hilbert function with branch precisions
$ l_U=ceil(k-1/2-x), quad l_B=ceil(k-2x). $
Negative precisions are zero. We have $l_U>=l_B$ after truncation and $l_U<=k$. This follows by comparing the arguments when $x>=1/2$, and checking the ceilings below $1/2$.

== The unramified directions suffice in low degrees
In the chart with last sign positive, the balanced directions are the $k$-subsets of the other $D=2k-1$ coordinates. On this layer polynomials of degree $k-1$ interpolate. For any one point, multiply indicators for its $k-1$ positive coordinates. This has value one only at the target on that layer.

Let $P$ be the degree at most $k-1$ space on the full sign cube. Its orthogonal complement for ordinary summation is $chi P$ where $chi$ is the product of all signs. This follows by complementing character supports. A vector in $P$ supported only on the balanced layer is orthogonal to $chi P$, whose projection there is onto. It must vanish. Thus restriction to the unramified directions is injective on $P$.

At every radial degree below $l_U$, unramified outputs already give the full rank of that degree. The Hilbert function at these precisions is therefore exactly the one with $l_U$ on every line. The counting identity on page 20 gives the same strictly negative orders as in the unramified binomial calculation. Self-duality supplies the positives. The remaining $B$ entries are zero. #h(1fr) □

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
$ (2x^4(x-1)^2(x^2-3))/((x+1)^8(x+2)^2). $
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
#tag[17   /   LOCAL REALIZATION]
= How general are critical collisions?
The hyperplane model has strong symmetries. To decide how far to generalize its inverse, we need to know which critical point configurations are possible in a linear covariance model. Here we allow more diagonal entries, keeping the dimension of the model fixed.

#band[*Local realization theorem.* Fix $k,M>=1$. There exists a single rational linear subspace of diagonal covariances, of dimension $k+1$ and containing the identity, with the following property.

Let $f(x,u)$ be any real analytic germ, with $x in RR^k$ and any finite number of parameters $u$. Suppose $f(x,0)$ has a critical point at zero of finite complex Milnor number at most $M$. For a suitable analytic family of strictly positive diagonal samples, the Gaussian negative log likelihood on this model is locally equivalent to
$ C(u)+lambda f(x,u)+z^2, quad lambda>0. $
The coordinate change is real analytic, preserves $u$, and sends the central origin to the identity covariance. The extra variable is the scale of the covariance.]

Here equivalence allows an additive function of the parameters and a positive constant factor. We may take the sample sum equal to the number of diagonal entries. The model is chosen before knowing $f$. No rationality of the analytic coordinate change is required.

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

*Proof.* For each nonzero formal Laurent series with coefficients rational in $c$, the leading coefficient has only finitely many zeros and poles. Exclude these, and also the poles of all higher coefficients, a countable set. Then the order is constant. Apply this to all minors of a query. Identically zero series remain zero. The formulas on pages 6–7 of the foundation paper determine the entire answer from these valuations.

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
