#set document(title: "Morse indices from four branches")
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
= Morse indices from four branches
When solutions meet, a count with multiplicity forgets which functions can still separate them. Fix the integral algebra of functions and evaluate it on small labelled subsets of solutions. How much of that information has a classical description? Can it determine a real statistical quantity?

#band[*Main theorem.* Consider a variance hyperplane with $p$ identical samples on one side and $q$ on the other, with $p >= 5$ odd and $q >= 1$. At the symmetric collision of page 3, mark the symmetric branch. Three-site midpoint readings on just the four-element subsets containing that branch determine

+ the Morse index of every local branch on each specified side of the collision,
+ every restricted Hilbert function of the directions and every restricted Smith list of the local evaluation order.

Four is sharp for the labelled indices. Without the mark even the complete hierarchy cannot assign the indices.]

== Two routes to the same answer
The classical input is the colength of the projected evaluation lattice. On four branches its two possible values are 3 and 4. At the scale on page 4 the squared exponential midpoint takes the values 10 and 9 respectively. Both tests detect an affine rectangle in a sign cube. Counting rectangles through a pair recovers its folded Hamming distance, which controls the real inertia.

For $p=5$ there are sixteen local branches. Each pair has the same contact order. A pair containing the mark belongs to seven or four rectangles. Seven means that the other branch has indices $(1,3)$ below and above the collision. Four means $(2,2)$. The marked branch itself has indices $(0,4)$.

== What the comparison establishes
Arithmetic tensor geometry supplies a scalar measurement with an exact inverse on this family. The statistical conclusion also has a proof using local algebra, affine dependence and the Hessian. The essential structure here is the evaluation order with its labels and one distinguished branch. The order alone cannot encode a choice of real side. No priority claim is made.

#pagebreak()
#tag[02   /   THE GENERAL COMPARISON]
= The lattice behind an action
Let $O$ be a discrete valuation ring with uniformizer $tau$, $v(tau)=1$, and fraction field $K$. Split a finite generically étale algebra over $K$ and label its sheets by $E$. Choose an order in $O^E$ of full rank. Evaluate generators as the rows of $V$ and denote its columns by $v_i$. For $S subset.eq E$ let $M_S$ be the projected row module. Then
$ delta(S) = "length"_O (O^S slash M_S) = min_(abs(I)=abs(S)) v(det V_(I,S)). $
The second equality follows by Smith reduction. These are the lattice entropy coordinates of El Maazouz, equation (5), up to transposition. Changing generators or the uniformizer preserves them. Replacing the order by its normalization can erase all of them.

== The placement and its inverse
Put $C_S = sum_(i in S) v_i ⊗ e_i ⊗ e_i$ at sites $0, 1/2, 1$. Write $Z(S)$ for its exponential placed value at scale $s>0$, using the local collinear rules of the comparison preprint cited on page 6. We use the forward formula of *The information in three sites*, pp. 3–6, as the tensor input. For $m=abs(S)>0$, $r=exp(-2s)$ and a positive probability vector $b$ on $S$, set
$ G_j = max_(A subset.eq S, abs(A)=j) r^(delta(A)) product_(i in S without A) b_i,
quad Z(S)^2 = inf_b sum_(j=1)^m G_j/G_(j-1). $
Here $delta(emptyset)=0$. All denominators are positive in this full rank case. Once the proper subsets are known, set $U=sum_(j=1)^(m-1) G_j/G_(j-1)$ and $B=G_(m-1)$. Then
#band[$ r^(delta(S)) = sup_b B (Z(S)^2 - U). $]
Indeed the last term of the infimum is $r^(delta(S))/B$. Each trial gives a lower bound in the inverse, and a trial within $epsilon$ of the infimum loses at most $B epsilon <= epsilon$. Induction gives equivalence at every size cutoff when all smaller labelled restrictions are available.

== The classical alternative
The sum of the first $j$ Smith orders on $S$ is $min_(A subset.eq S, abs(A)=j) delta(A)$ by the determinantal ideal formula. Thus the restricted Smith lists carry the same information. A pooled list on $E$ can lose the assignment to subsets. The next application needs only a small part of the labelled data and has an explicit inverse with no optimization.

#pagebreak()
#tag[03   /   THE STATISTICAL MODEL]
= A collision of real critical points
Partition the coordinates into $I,J$ of sizes $p,q$. Take $p >= 3$ odd, $q >= 1$, and sample entries $a_i=1$ on $I$, $a_j=T/q$ on $J$. Minimize
$ f(y)=sum_i (log y_i + a_i/y_i), quad y_i>0, quad sum_(i in I)y_i=sum_(j in J)y_j. $
Let $n=p+q$, $T_0=2p+p^2/q$ and $tau=T-T_0$. Study only the germ at $y_I=2$, $y_J=2p/q$, where subscripts denote common values. Put $d_I=1$, $d_J=-1$. With multiplier $lambda$ the equations are $a_i=y_i-lambda d_i y_i^2$. Write $t=4lambda$ and $z_i=1-2lambda d_i y_i$. At the center $t=1$. The constraint gives $sum_i z_i=n$. Near the point the positive square root on $J$ is forced. Thus
$ z_i^2 = 1-t quad (i in I), quad sum_(i in I) z_i + q sqrt(1+T t/q)=n. $

== The order is the local ring of a cone
Eliminate $t=1-z_1^2$ with $1 in I$ and solve
$ T = ((n-sum_(i in I) z_i)^2 - q^2)/(q (1-z_1^2)). $
This retains the chosen square root since its value is positive at the center. The completed germ over $RR$ is the union of lines $z_I=h sigma$ with $sigma in {plus.minus 1}^p$ modulo reversal. Indeed the equations $z_i^2=z_1^2$ give a free module over $RR[[z_1]]$ with squarefree basis on the other variables, split and reduced after inverting $z_1$. It has no torsion, hence no hidden nilpotents. The original coordinates follow from $y_i=2(1-z_i)/(t d_i)$.

On each line, with $M=sum_i sigma_i$ over $I$, one has $tau= -2n M h/q + O(h^2)$. Oddness gives $M != 0$. Each of the $2^(p-1)$ lines contributes one real analytic branch on both sides. The all-positive class $o$ is symmetric.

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
#tag[06   /   RELATION TO OTHER RESULTS]
= Which arguments need placement?
The following distinctions concern logical dependence. A proof using established methods does not establish that its conclusion was previously known.

== Real critical points
*Separated samples.* In *Polar degrees from real covariance critical points*, the real branches are produced by flags of flats, arrangement critical points and deformation. A combinatorial identity identifies the polar coefficients with $2^j m_j$, where $m_j$ counts negative index $j$. The placement enters separately in the inverse from a specially encoded scalar. Knowing the generic complex degree alone gives no such index distribution.

*Varying a positive sample.* In *The real spectrum of a diagonal covariance model*, a finite cover and simple branching give steps of two between real counts for a general model. The local identity for an order $A$ in its normalization $B$,
$ v("disc" A) = v("disc" B) + 2 "length"(B slash A), $
follows from change of basis in the trace pairing. Evaluation on the full splitting set gives half each discriminant valuation with the base normalization. This separates projection coincidences from ramification once both orders are specified.

*Modes.* In *Modes on a variance hyperplane*, the bounds use holomorphic root counting, constrained inertia and a global comparison. Pages 3–5 here explain how to infer local inertia with labels hidden except for one mark. In even dimension balanced signs have $M=0$, and the map to the base then has order two. The proof above does not cover that case.

== Sources and verification
#text(size: 10.6pt)[
The tensor input is the local placement convention of #link("https://github.com/openai/math/tree/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026")[OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry*], together with the forward formula of the accompanying restriction paper. The classical comparison uses #link("https://arxiv.org/abs/2101.00767")[El Maazouz, *The Gaussian entropy map in valued fields*]. For the generic count see #link("https://arxiv.org/abs/2011.14182")[Eur, Fife, Samper and Seynnaeve]. For context on local optima see #link("https://arxiv.org/abs/1909.00566")[Sturmfels, Timme and Zwiernik].

The script #raw("lab/anchored_indices.py") tests permuted labels for $p=3,5,7$, including all 39,711 anchored quadruples for $p=7$. It compares predicted indices with exact restricted Hessians for $q=1,2,5$. The Lean file #raw("CubeRecovery.lean") treats the combinatorial inverse given all four-set defects. The anchored inverse and the analytic argument here are written proofs.
]
