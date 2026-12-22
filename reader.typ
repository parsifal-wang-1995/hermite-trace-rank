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

#small[READER'S GUIDE    /    01]
#v(9pt)
#text(size: 33pt, weight: "bold")[Evaluation actions and \ statistical models]
#v(9pt)
A system of equations has a finite set of solutions moving over a disk. When some of them meet, a function that extends through the collision cannot take arbitrary values on the separate sheets. How can we measure this constraint? What does it tell us about a likelihood function whose critical points are those sheets?

#note[
  #small[ONE CONSTRUCTION]
  #v(5pt)
  For the ring $A$ of integral functions, write $O^E$ for its normalization on a splitting disk. A function $f$ acts by $e_i mapsto f(i) e_i$. Keep the input and output of this multiplication at separate sites.
  $ C(A) = sum_(i in E) "ev"_i ⊗ e_i^* ⊗ e_i. $
  The three factors are the function, the input sheet and the output sheet. The critical values, when given, are a separate mark.
]

#subsection[Two examples to work through]
#grid(columns: (1fr,1fr), gutter: 18pt,
  [#go("G",2,[*G2   /   Three sheets*]) \
  Compute an entire scalar table. Change one position without changing the table, then locate the missing coefficient.],
  [#go("G",3,[*G3   /   Four critical points*]) \
  Compare two real cubics with the same critical values. A single sign detects a change in the number of minima.])
#subsection[Two parts of the argument]
#go("F",1,[*F   /   Evaluation actions on finite fibers*]) #h(1fr) #go("F",287,[Topic index]) \
The integral action, the scalar comparison and reconstruction from small labelled subsets. Start at #F(2) for the definitions or #F(174) for the sharp inverse.

#go("S",1,[*S   /   Critical points of linear covariance models*]) #h(1fr) #go("S",374,[Topic index]) \
A fixed statistical model can realize a bounded class of local problems. Start at #S(17) for the construction or #S(273) for the exact measurement cutoffs.

#v(1fr)
#text(size: 10.7pt)[#go("G",4,[*G4   /   From an observation to a theorem*]) gives a route through the proofs. The two papers retain their own numbering. Select the title in a running header to return here.]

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

Appending this row preserves the full reading precisely at membership, by #F(8). Asking only whether a positive $z$ works gives the same answer for both orders. Retaining the numerical coefficient recovers the position in the affine frame $0,1$. The general two-entry test appears on #F(151).

#v(1fr)
#text(size: 10.7pt)[The placement formula uses the local collinear rules on #F(4)–#F(6). All the calculations above can also be performed directly by minors and row reduction.]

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
#small[PATHS THROUGH THE PROOFS    /    04]
= From an observation to a theorem

#subsection[What is intrinsic to the family?]
The order determines multiplication on the normalization. Integral equivalence of these actions recovers the order up to a permutation of the sheets (#F(2)–#F(3)). Over the real disk the scalar table is exactly the set of unsigned valuation vectors. Adding selected sign tests is equivalent to keeping signed valuation vectors (#F(145)–#F(151)). When individual sheets of one branch cannot be separated, repeated whole branches still recover the multibranch Hilbert function (#F(189)). The optimal cost depends on the branch indices (#F(206)).

For a critical scheme, take the kernel of the relative differential on the order (#F(40)). It describes the classes admitting a stationary lift. A determinant decides which lifts generate the given gradient ideal. With a generating height mark and quadratic data the individual Morse indices can be read from the order (#F(44)). The joint comparison on #F(30) addresses analytic equivalence. For simple singularities the inverse order on #F(255) parametrizes all the marked actions at given heights.

#subsection[How much of the action must we observe?]
#note[After removing nonsingular squares let the central leading form have degree $d>=3$ in #box[$k>=2$] variables with smooth projective hypersurface. All $(d-1)^k$ critical sheets are assumed real and simple on one side. With common pair order $s$, the sharp cutoff for the scalar and numerical tests with marked heights is $k+2$ labels (#F(174)).]

The colengths detect affine bases. Ratios of leading simplex determinants recover the scaled positions. Interpolating the leading heights through order $d s$ gives the Hessians. Higher interpolation recovers the labelled order from heights modulo $t^((k(d-2)+d-1)s)$ (#F(176)–#F(180)). Include the ranks of the removed squares when asking for indices.

#subsection[What changes in statistics?]
An analytic change of states preserves the critical order. Adding a positive square preserves all Morse indices. These facts make the positive sample construction on #S(17) applicable to both the proofs and the counterexamples. Combine the optimal degree theorem (#F(278)) with jet control (#S(41), #S(358)). At Milnor bound $M$ the sharp growth is linear in diagonal models and $sqrt(M)$ in general symmetric models with at least two shape variables (#S(368)).

For arbitrary separation orders the simple types admit sharp cutoffs by real form (#S(273)). Four labels suffice for the indices. At $E_8$ reconstruction of the analytic right class can require five. At a plane quartic with distinct complex projective roots, four labels recover even the continuous modulus (#S(280)). The ternary cubic family needs five labels for both questions (#S(297)). See #S(318) for a collision at several rates. For a restricted range of exceptional heights, #S(352) counts every sign test needed to recover the class.

#v(1fr)
#text(size: 10.7pt)[The polar comparison on #F(234) reduces the odd cubic inverse to four heights. The algebra on #F(243) identifies the nine choices with flex tangents. See #S(344) for the three real choices and #S(349) for a decision using two bits.]
