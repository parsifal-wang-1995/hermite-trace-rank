#set document(title: "Evaluation actions and statistical models")
#let ink = rgb("#162e43")
#let teal = rgb("#00665f")
#let mist = rgb("#eaf5f2")
#let rule = 0.6pt + rgb("#bdd5d1")
#let go(part, n, body) = link("https://reader.invalid/" + part + "/" + str(n), body)
#let F(n) = go("F", n, [F#n])
#let S(n) = go("S", n, [S#n])
#let small(body) = text(size: 9pt, weight: "bold", tracking: 0.6pt, fill: teal, body)
#let note(body) = block(width: 100%, fill: mist, inset: 12pt, radius: 3pt, body)
#let subsection(body) = block(above: 15pt, below: 6pt, text(fill: teal, size: 16pt, weight: "bold", body))
#set text(font: "Libertinus Serif", size: 12.3pt, fill: ink)
#set par(leading: 0.65em, justify: true)
#show link: set text(fill: teal)
#show heading: set text(size: 24pt, fill: ink)
#set page(paper: "a4", margin: (x: 22mm, top: 23mm, bottom: 22mm),
  header: [#small[ARITHMETIC TENSOR GEOMETRY #h(1fr) NONLINEAR ALGEBRA]],
  footer: context [
    #line(length: 100%, stroke: rule)
    #text(size: 10pt)[#go("G", 1, [Guide]) #h(12pt) #go("F", 1, [Foundation]) #h(12pt) #go("S", 1, [Statistics]) #h(1fr) Research draft    /    G#counter(page).display()]
  ],
)

#small[READER’S GUIDE    /    01]
#v(8pt)
#text(size: 32pt, weight: "bold")[Evaluation actions and \ statistical models]
#v(6pt)
When solutions of polynomial equations collide, which functions on the separate sheets still come from one regular function? For critical points of a likelihood, can the answer tell a minimum from a saddle?

#note[
  #small[THE OBJECT WE KEEP]
  #v(5pt)
  Take the finite flat algebra $A$ on a splitting disk with parameter ring $O$ and distinct generic sheets $E$. Its normalization is $O^E$. On each sheet a function $f in A$ acts by $e_i mapsto f(i)e_i$. Record this multiplication as
  $ C(A) = sum_(i in E) "ev"_i ⊗ e_i^* ⊗ e_i . $
  The three factors record which function acts, which sheet is read and which sheet receives the result. For a potential we also mark its critical values.
]

#subsection[Start with two calculations]
#grid(columns: (1fr,1fr), gutter: 18pt,
  [#go("G",2,[*G2   /   Three sheets*]) \
  Compute the scalar table. Move one root without changing the table, then recover its position by appending a row.],
  [#go("G",3,[*G3   /   Four critical points*]) \
  Compare two real potentials with the same heights. A single sign detects a change in the number of minima.])
#subsection[Follow the construction]
#grid(columns:(20%,80%),row-gutter:7pt,
 [#go("G",4,[*G4*])],[When can shifted Smith lists reproduce the action?],
 [#go("G",5,[*G5*])  /  #go("G",6,[*G6*])],[Recover a configuration or enumerate the choices at fixed heights.],
 [#go("G",7,[*G7*])  /  #go("G",8,[*G8*])],[Turn the likelihood problem into a question about generators.],
 [#go("G",9,[*G9*])  /  #go("G",10,[*G10*])],[Bound the matrix size and verify a positive rational sample.])
#v(18pt)
#text(size:10.7pt)[Letters refer to page labels. The guide (G) introduces the definitions and gives short arguments. The foundation (F) proves the general statements. The application (S) specializes them to real critical points and linear covariance models.]
#v(1fr)
#line(length:100%,stroke:rule)
#text(size:11pt)[
  #go("F",1,[*F   /   Evaluation actions on finite fibers*]) #h(1fr) #go("F",431,[Foundation index]) \
  #go("S",1,[*S   /   Critical points of linear covariance models*]) #h(1fr) #go("S",374,[Statistics index])
]

#pagebreak()
#small[THE FIRST CALCULATION    /    02]
= Three sheets and one missing coefficient

Over $O=RR[[t]]$ take three roots $0,t,c t$ with $c>1$. Evaluate $1,X,X^2$ at these roots. All integral functions are linear combinations of the resulting rows since the equation $X(X-t)(X-c t)=0$ is monic. The evaluation matrix is
$ V_c=mat(1,1,1; 0,t,c t; 0,0,c^2 t^2). $

#subsection[What does a scalar table determine?]
For a subset $S$ of the columns take the least valuation $delta(S)$ of a maximal minor. This is the length of the cokernel of evaluation onto those coordinates. The placed scalar readings of the action on every labelled subset determine all these lengths and conversely, by #F(7).

#table(columns: (32%, 33%, 35%), stroke: none, inset: 6pt,
  fill:(x,y)=>if calc.even(y){mist},
  [*Labels retained*], [*Smith orders*], [*Colength*],
  [Any one], [0], [0],
  [Any two], [0, 1], [1],
  [All three], [0, 1, 2], [3])

Indeed the two-column differences are nonzero multiples of $t$ and the determinant is #box[$c(c-1)t^3$]. Thus even the entire table forgets $c$. For $c=2$ the middle direction is the midpoint of the others. For $c=3$ none is. These two orders are nonisomorphic by the affine test on #F(9).

#subsection[What if we can append a row?]
#note[Ask when $(0,t,z t)$ belongs to the span over $O$. Its first two coordinates force the coefficients of the first two rows to be zero and one. The last coordinate then requires $(z-c)t$ to be divisible by $t^2$. For $z in RR$ this gives exactly $z=c$.]

Appending this row leaves the reading unchanged precisely when the row already belongs to the lattice, by #F(8). Asking only whether a positive $z$ works gives the same answer for both orders. Retaining the numerical coefficient recovers the position in the affine frame $0,1$. The general two-entry test appears on #F(151).

*What has been lost?* A colength counts how many independent conditions a row must satisfy. A new operation can recover more. Compare equality of labels in different positions of a Cartesian power. Even without an external row, three positions suffice for the action with repeated equality patterns, while a matrix needs four (#F(330)). Across all powers both methods recover exactly the rational polynomial relations of the normalized configuration (#F(327)). There is no uniform bound on the number of matrix positions needed to reproduce one action reading (#F(335)). For the same examples a trace dual restores a two-position calculation (#F(348)).

#v(1fr)
#text(size: 10.7pt)[The line theorem (#F(372)) selects canonical lattices (#F(396)). For multiplication, the optimal lattice is an ideal (#F(406)). The split action reduces to minors (#F(370)).]

#pagebreak()
#small[THE REAL OBSTRUCTION    /    03]
= The same heights and different minima

Let $q=plus.minus sqrt(3)$ and take $t>0$. Consider the two real potentials
$ F_q=x^3/3-x y^2+t q y^2-t^2 x. $
The critical points have the form $(x,y)=t(U,V)$. Their equations are $U^2-V^2=1$ and $(q-U)V=0$. The Hessian divided by $2t$ has rows $(U,-V)$ and $(-V,q-U)$. Its negative rank is the Morse index.

#table(columns: (13%, 30%, 21%, 18%, 18%), stroke: none, inset: 5pt,
  fill:(x,y)=>if calc.even(y){mist},
  [*Label*], [*Position*], [*Height*], [*Index*], [*Index*],
  [], [$(U,V)$], [$F_q slash t^3$], [$q>0$], [$q<0$],
  [1], [$(1,0)$], [$-2/3$], [0], [1],
  [2], [$(-1,0)$], [$2/3$], [1], [2],
  [3], [$(q,sqrt(2))$], [0], [1], [1],
  [4], [$(q,-sqrt(2))$], [0], [1], [1])

Every three positions are affinely independent. On each triple the rows $1,x,y$ therefore generate all values equal modulo $t$. On four labels the scalar tables still agree. Conjugation fixing $sqrt(2)$ and reversing $sqrt(3)$ preserves the valuation of every evaluation minor.

#subsection[One real test]
The affine function $L(U,V)=U+1+(q+1)V slash sqrt(2)$ vanishes on labels 2 and 4. It has values $2$ and $2(1+q)$ on 1 and 3. Up to a scalar it is the only affine function with those zeros. The coefficient of $t$ in any integral evaluation is affine in the scaled positions.

#note[It follows that $(t,0,z t,0)$ is an integral evaluation exactly at the real coefficient #box[$z=1+q$]. The function $t L slash 2$ realizes it. A positive coefficient exists precisely on the side with one minimum.]

The tie in this example can be removed by varying four coefficients, as on #F(188). The construction at #S(267)–#S(271) puts the obstruction inside larger simple singularities while preserving every separate stationary scalar table. The positive realization theorem on #S(17) transfers it to likelihoods.

#v(1fr)
#text(size: 10.7pt)[The sign test asks for existence over the reals. The two successful coefficients above are irrational. Trying rational coefficients one at a time misses both.]

#pagebreak()
#small[WHAT IS INTRINSIC    /    04]
= The action and its scalar readings

#subsection[The full action is the order]
Call the subalgebra $A subset.eq O^E$ the order. Even if the three tensor factors can change bases independently, the full action determines the order up to relabelling (#F(3)). Over the fraction field, the first leg gives the space of diagonal matrices. Its rank-one lines single out the sheets. Integral restriction can scale these lines, but the constant function one in the target forces the multipliers to be units of the source order.

#subsection[The scalar table is classical data]
Put the three factors at $0,a,1$ with $0<a<1$. At scale $s>0$ let $Z_s(S)$ be the exponential of the log functional on a labelled subset $S$. The line theorem (#F(372)) determines this value uniquely. Log values add on products and equal $-s v(c)$ on scalars $c$. Integral restrictions cannot increase them. For direct sums at all sites of width $w>0$ the exponentials of log values divided by $w$ add. For multiplication the optimal intermediate lattice is an ideal (#F(406)). The sheet idempotents make it diagonal, leaving a Smith calculation with column prices (#F(370)).

#note[At any one such placement and scale, the readings on all subsets through size $r$ are equivalent to the corresponding projected colengths $delta(S)$ (#F(7)). If we vary the scale, even a single subset gives
$ delta(S)=lim_(s arrow.r 0^+) frac(abs(S)-Z_s(S),s). $]

Thus Smith reduction also supplies the data on #go("G",2,[G2]). Over $RR[[t]]$ the complete table gives exactly the unsigned valuation vectors of the lattice (#F(145)). The positive feasibility questions of #F(146) refine these to the signed valuation vectors. A numerical test keeps the actual successful coefficient (#F(151)).

#subsection[What if we can only observe whole blocks?]
Repeated action readings recover the multibranch Hilbert function (#F(189)). The example on #F(205) separates two curves whose Smith lists agree on every branch union. Now allow the matrix observer to rescale the branches independently before taking Smith lists. This stronger operation closes the gap for whole branches, by inertia symmetry (#F(290)).

For arbitrary groups of sheets, the shifted lists give an upper bound on every repeated action reading. Equality for all counts is precisely a semistability condition on flags of leading coefficients (#F(288), #F(292)). A failed rank inequality supplies separating counts. Already on three sheets two orders agree under every common shift within each block yet give different action readings (#F(294)). See #F(299) for the sharp classification.

Even the entire inclusion of modules with its Hermite form can lose this information. The cubic trace recovers multiplication (#F(304)). For one polynomial, shifts alone recover the contact tree through pairs (#F(308)). With the Hermite form a single flag suffices even for triples (#F(315)).

#pagebreak()
#small[FROM VALUES TO POSITIONS    /    05]
= Recovering the Hessians

Remove the nonsingular squares of a real analytic potential, keeping their signs. Suppose its central leading form of degree $d>=3$ in $k>=2$ remaining variables defines a smooth complex projective hypersurface. Work on one side of the disk, with all $(d-1)^k$ critical points real and simple. Mark each sheet with its critical height, subtracting the height of one reference sheet.

#subsection[One common separation order]
Assume every pair has colength $s>0$. Translate the reference point to zero. After division of the positions by $t^s$, their limits $u_i$ are the distinct critical points of a degree-$d$ polynomial $P$. Its top part is the central form. The scaling argument in #F(175) uses the Lê–Saito–Teissier criterion.

+ *Find an affine basis.* For $j$ labels the colength is at least $(j-1)s$. Equality means that the limiting positions are affinely independent. Subtract one chosen column from the others in each minor to see why only the constant and linear rows can attain equality.
+ *Recover the remaining positions.* Replace one vertex of the basis by a new point. The associated affine coordinate is zero if the replacement is dependent. Otherwise it is the ratio of two oriented simplex determinants. The affine function vanishing on the shared vertices gives just the two-entry test of #go("G",3,[G3]). The union uses $k+2$ labels (#F(176)).
+ *Interpolate.* Impose $nabla P(u_i)=0$ and $P(u_i)=[t^(d s)] h_i$ for the centered heights $h_i$. The difference of two solutions is an affine vector field applied to $P$, by reduction in the gradient ideal. Its gradient at each $u_i$ forces this field to vanish there because the Hessian is invertible. The positions span, so the solution is unique (#F(177)).

#note[The negative ranks of these Hessians, plus the negative rank split off at the outset, are the Morse indices. The cutoff $k+2$ is sharp even with all heights. Heights modulo $t^((k(d-2)+d-1)s)$ recover the entire labelled order with the same observations (#F(174)).]

#subsection[Why the extra label matters]
In #go("G",3,[G3]) each triple realizes the same lattice. The two possible fourth points give the same colength on four labels, yet a single oriented determinant ratio changes sign. The construction on #F(181)–#F(188) produces the obstruction in every dimension and degree covered above.
#v(1fr)
#text(size:10.7pt)[At unequal rates use #S(273) for the simple types, #S(280) for plane quartics and #S(297) for ternary cubics. In the last family five labels remain necessary and sufficient. The full height germs give analytic right equivalence in the stated models.]

#pagebreak()
#small[THE INVERSE AT FIXED HEIGHTS    /    06]
= Where the ambiguity lives

Now suppose the heights are known first. How many marked actions could have produced them? For simple singularities the Lyashko–Looijenga map sends a normalized deformation to the polynomial of its critical values. Removing the symmetries gives another finite algebra. Its own evaluation action describes how the candidate realizations collide (#F(255)–#F(261)).

#subsection[Four heights give a plane cubic]
Consider a polynomial of degree three in two variables with squarefree binary top, up to affine coordinate change. Let $P(w)$ be the monic quartic whose roots are the four prescribed heights. Solve for $Q=w^2+a w+b$ such that
$ Q(w)^2-P(w)=(c w+d)^3. $
The three equations of #F(245) give a finite free algebra of rank nine, even at repeated heights. For distinct heights there is a simple geometric explanation.

#note[Draw the smooth projective cubic with affine equation $(z-w^2)^2=P(w)$. The line $z+a w+b=0$ cuts it in the zeros of $Q^2-P$, counting infinity. The cube condition means triple contact. Thus the answers are its nine flex tangents. For four distinct real heights exactly three are real (#F(249)).]

#subsection[Eight heights can be the same problem]
For an odd potential in three variables write $F=L+C slash 3$ with $L$ linear and $C$ a smooth projective cubic. At a critical point $p$ of height $h!=0$, Euler’s identity gives $L(p)=3h slash 2$. The direction $p slash L(p)$ is critical for $C$ on the plane $L=1$ and the corresponding value is $-4 slash (9h^2)$. Opposite points give the same direction (#F(234)).

For distinct positive magnitudes on a fixed fiber the three possible residual index lists on the positive sheets are as follows, in increasing height order.
#table(columns:(40%,30%,30%),stroke:none,inset:5pt,fill:(x,y)=>if calc.even(y){mist},
 [*Indices*],[*1 vs. 3*],[*4 vs. 3*],
 [$(1,2,2,2)$],[Different],[Same],
 [$(2,2,2,3)$],[Same],[Different],
 [$(1,2,2,3)$],[Different],[Different])
The signs compare index parity with the third sheet (#S(336)).

#v(1fr)
#text(size:10.7pt)[In the analytic setting of #S(329), height germs alone prepare two binary tests on five labels, including at unequal rates and ties. One suffices if the central cubic is given. Both bounds are sharp. See #S(349)–#S(351) for the exponents and the proof.]

#pagebreak()
#small[WHY LIKELIHOODS    /    07]
= From a sample to an evaluation action

Let $A_1,dots,A_k$ be rational symmetric matrices of order $n$. Near the identity write the covariance as $r M(z)$, where $M(z)=I+sum_i z_i A_i$ and $r>0$ is a scale. Take a positive definite sample $n W$ with $"Tr"(W)=1$. Put
$ S_W(z)="Tr"(W M(z)^(-1)), quad B(z)=det(M(z))^(-1 slash n). $

#subsection[Remove one positive square]
Up to a positive factor the Gaussian negative log likelihood is
$ log r-log B(z)+S_W(z) slash r. $
Its derivative in $r$ is $(r-S_W) slash r^2$. Thus the minimizing scale is $S_W$ and the second derivative there is positive. Analytic splitting gives a positive square and, up to a constant, the profile
$ F_W= log(S_W slash B). $
Prescribing this profile to a given order now amounts to solving *linear* equations in the entries of the sample, namely $S_W=B exp(F_W)$ to that order.

#subsection[The scope of the realization theorem]
#note[Fix $k$ and a Milnor bound $M_0$. One rational linear covariance model of dimension $k+1$ realizes every analytic unfolding $f(x,u)$ of a critical germ in $k$ variables with complex Milnor number at most $M_0$. For suitable positive analytic samples, the likelihood near the identity becomes
$ c(u)+lambda f(x,u)+y^2, quad lambda>0, $
by an analytic coordinate change preserving the parameters (#S(17)).]

This gives an actual statistical interpretation to #go("G",3,[G3]). The chain rule preserves the critical ideal under coordinate change. The extra derivative sets $y=0$. The critical algebra on the disk and hence its action survive. The heights undergo a common translation and a positive rescaling. Every Morse index stays unchanged.

#subsection[What must the sample achieve?]
The central profile must agree with a small positive multiple of the prescribed function in a suitable finite algebra. Its sample derivatives must also span the gradient quotient modulo constants. The next two pages turn both conditions into the same rank calculation.

#v(1fr)
#text(size:10.7pt)[The assertion concerns local critical points. Global optima and global numbers of complex solutions are separate questions. The realization permits a new central sample for each germ. The matrices defining the model are fixed first.]

#pagebreak()
#small[THE FINITE ALGEBRA    /    08]
= How many degrees must we control?

A sample has finitely many entries. To reproduce an analytic germ we need to know how many coefficients suffice. First consider any real local algebra $A$ of length $N$ with real residue field, generated by $k$ elements of the maximal ideal. Let $V_j$ be the span of the monomials of total degree at most $j$ in these generators.

#note[After an invertible local change of coordinates the sharp uniform spanning degree is
$ D_k(N)=max{d:W_k(d)<=N}, quad W_k(d)=sum_(alpha_1+2 sum_(i>1) alpha_i<=d) 1, $
where the exponents are nonnegative integers. In particular $W_2(d)=floor((d+2)^2 slash 4)$ and $D_k(N)$ has order $N^(1 slash k)$ for fixed $k$ (#F(278)).]

#subsection[Why do the weights 1 and 2 appear?]
Choose generators maximizing every $dim V_j$ simultaneously. There are only finitely many rank conditions and each maximum holds on a nonempty open set of invertible jets. Suppose $P(a)=0$ is a relation of degree $j$. Vary one generator by
$ a_i mapsto a_i + t a_p a_q. $
By maximality the rank stays constant near zero, so the relation extends by solving on a maximal minor. Differentiating gives
$ a_p a_q partial_i P(a) in V_j. $

For a degree-compatible term order, the leading monomial of a relation can therefore have any one letter replaced by two and still be a leading monomial. Equivalently, among the standard monomials one may contract any two letters to one arbitrary letter (#F(279)).

If $D$ is the first spanning degree, polarization and a linear change let us choose $X_1^D$ standard, with $X_1$ the smallest variable. Taking divisors and contracting disjoint pairs produces every monomial counted by $W_k(D)$. Thus $W_k(D)<=N$.

#subsection[The obstruction is attained]
Kill all monomials of weight above $D$. A coordinate change tangent to the identity preserves this ideal since each nonlinear term has weight at least two. Linear changes preserve the spans in each ordinary degree. Hence the class of $X_1^D$ cannot be reached earlier. See #F(280)–#F(281) for exact lengths and an algorithm.

*Example.* At length six in two variables take the monomials $1,x,y,x^2,x y,x^3$. Although six monomials have ordinary degree at most two, they span only five dimensions in every chart. The missing class requires degree three.

#pagebreak()
#small[RETURN TO STATISTICS    /    09]
= Why positivity survives

Take a central potential $f$ with zero constant, local ring $R$, maximal ideal $frak(m)$ and gradient ideal $J$. Its Milnor number $mu$ is the length of $R slash J$. The finite algebra used for matching is
$ A=R slash frak(m) J^2, quad dim A <= (k+1) mu+binom(k+1,2). $
Count the generators of $J slash J^2$ over $R slash J$ and the pair products generating $J^2$. If the error belongs to $frak(m) J^2$ its gradient belongs to $frak(m)J$. The gradient ideal stays fixed along the straight line of errors, and integration of a vector field removes the error (#S(127)).

#subsection[Use the degree bound before dilating]
Choose local coordinates $y(x)$ as on #go("G",8,[G8]) with the uniform degree $d$ for the length bound at $mu=M_0$. Use a model with a positive sample $W_0$ for which $S_(W_0)=B$ through degree $d$. Require trace-zero variations $U_alpha$ with $S_(U_alpha)(z)=z^alpha$ through degree $d$ for every $1<=abs(alpha)<=d$.

Select the monomials that give a basis of the maximal ideal of $A$. At $z=epsilon y(x)$ the corresponding functions $epsilon^(-abs(alpha)) S_(U_alpha)(epsilon y)$ tend to that basis. Their inverse coefficient matrix is bounded. Set $lambda=epsilon^(d+1)$. The discrepancy in $A$ is
$ B(epsilon y) exp(lambda f)-S_(W_0)(epsilon y)=O(epsilon^(d+1)). $
Undoing the normalization costs at most $epsilon^(-d)$. Thus a sample change of order $epsilon$ solves the equation exactly in $A$ and preserves strict positivity. The same variations span the gradient quotient modulo constants, which gives the analytic unfolding by #S(21).

#note[The smallest matrix order for this universal problem grows as $Theta_k(M_0)$ with diagonal samples and covariances. For general symmetric matrices and positive definite samples it grows as $Theta_k(sqrt(M_0))$ for $k>=2$. A single shape variable always needs linear growth (#S(368)).]

#v(1fr)
#text(size:10.7pt)[For the required designs see #S(41) and #S(357)–#S(367). For the lower bounds, a versal unfolding needs $M_0-1$ independent directions modulo constants. The normalized sample has dimension at most $n-1$ or #box[$n(n+1) slash 2-1$].]

#pagebreak()
#small[AN EXACT CERTIFICATE    /    10]
= A rational model for both signs of $A_27$

Take two shape variables and the target $sigma x^28+y^2$, with $sigma=plus.minus 1$. The order of the first nonzero pure power is high. A tailored finite algebra makes it accessible with matrices of order nine.

#subsection[Match only what the sign needs]
Work modulo $I=(x^29,x^15 y,x y^2,y^3)$. An error in this ideal moves the critical graph of the $y$ derivative to $y=O(x^15)$. Substitution into the potential leaves the leading power $sigma x^28$ unchanged. Splitting off the positive $y$ square and taking a real analytic unit root gives the prescribed type.

The quotient has basis $1,x,dots,x^28$, $y,x y,dots,x^14 y$ and $y^2$. The 45 monomials through degree eight in
$ u=x, quad v=y+x^2+x^7 $
give another basis. In the ordering of #S(372) the determinant is $-224$. A symmetric sample of order nine has exactly 45 entries before normalization.

#subsection[Check the profile without logarithms]
Use the rational pencil of #S(366) at $epsilon (u,v)$ with $epsilon=2^(-20)$. Write $M$ for the resulting matrix, $D=det M$ and $H=[s] det(M+s W)$. For each sign the sample $9W$ on #S(373) satisfies, in this quotient,
#note[
 $ H^9=(1+9 epsilon^9 (sigma x^28+y^2)) D^8. $
 $ "Tr"(W)=1, quad W_(i i)-sum_(j!=i) abs(W_(i j))>1 slash 100. $
]

Indeed $H slash D="Tr"(W M^(-1))$. Taking the logarithm of the identity gives nine times the desired profile since the target squares to zero in the quotient. The row margins certify positive definiteness. This verifies existence for both signs. Minimality for this individual germ remains a separate question.

#v(1fr)
#text(size:10.7pt)[Run #raw("python3 -B invariants/lab/plane_sample.py --json samples.json") from the repository root for the matrices. For further results select the #go("F",431,[foundation index]) or the #go("S",374,[statistics index]). The two manuscripts are research drafts with written proofs and selected computational checks.]
