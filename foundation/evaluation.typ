#set document(title: "Evaluation actions on finite fibers", keywords: ("arithmetic tensor geometry", "finite algebras", "Smith normal form"))
#let ink = rgb("#162e43")
#let teal = rgb("#00665f")
#let warm = rgb("#924523")
#set page(paper: "a4", margin: (x: 22mm, top: 23mm, bottom: 22mm),
 header: [#text(size: 9pt, fill: teal)[ARITHMETIC TENSOR GEOMETRY   /   NONLINEAR ALGEBRA #h(1fr) RESEARCH DRAFT]],
 footer: context [#line(length: 100%, stroke: 0.5pt + rgb("#c7d9d6"))
 #text(size: 9pt)[Evaluation actions on finite fibers #h(1fr) 21 December 2026    /    #counter(page).display()]])
#set text(font: "Libertinus Serif", size: 11.8pt, fill: ink)
#set par(leading: 0.61em, justify: true)
#show heading: set text(fill: teal, size: 14pt)
#show heading.where(level: 1): set text(size: 22pt, fill: ink)
#show link: set text(fill: teal)
#let band(body) = block(width: 100%, fill: rgb("#eaf5f2"), inset: 10pt, radius: 3pt, body)
#let tag(body) = text(size: 10pt, weight: "bold", fill: warm, body)
#tag[FOUNDATIONS   /   01]
= Evaluation actions on finite fibers
How much of a degenerating polynomial system survives passage to a tensor? How much survives a second passage from that tensor to a number?

Consider a finite flat family over a discrete valuation ring with split, reduced generic fiber. Its integral functions act on its normalization. Each sheet supplies a one-dimensional eigenline, and multiplication preserves that line. Recording the input and output of this action at separate sites gives a canonical three-legged tensor up to integral changes of basis.

#band[*The distinction.* The tensor determines the order up to relabelling. Its table of readings on labelled subsets at one interior placement determines precisely the colengths of the projected orders. These two answers differ already on three sheets. If we may append a specified row of function values, equality of one scalar before and after tests whether that function belongs to the order.]

== The route through the paper
#table(columns: (10%, 32%, 58%), stroke: none, inset: 5.5pt,
 fill: (x,y) => if calc.even(y) {rgb("#f1f5f6")},
 [2–3], [The action], [Integral restriction between equally large actions is inclusion of orders up to permutation.],
 [4–6], [The functional], [Three local rules force a variational formula. We give the proof to isolate the tensor input.],
 [7], [The comparison], [Inversion at fixed scale and first variation at scale zero recover classical lattice data.],
 [8], [Strict monotonicity], [A uniform inequality for nested lattices makes membership observable.],
 [9], [The first ambiguity], [A family of three-sheet collisions hides affine moduli from every restriction value.],
 [10], [Applications], [Projection, critical points and repeated branches require different extra data.],
 [11], [Scope and sources], [Dependencies, classical results and formal coverage.])

The comparison concerns exact values at fixed sites. It is conditional on the local functional rules. The determinant formulas also make sense over a discrete valuation ring independently of existence of such a functional.

#pagebreak()
#tag[CONSTRUCTION   /   02]
= Why the same label appears twice
Let $O$ be a discrete valuation ring with fraction field $K$, uniformizer $t$ and $v(t)=1$. Let $A$ be a finite flat commutative unital $O$-algebra of rank $n>0$ with $A ⊗_O K ≃ K^E$, where $E$ has size $n$. The primitive factors label the geometric sheets. Each element of $A$ is integral over $O$ and each of its coordinates belongs to $O$. Flatness gives an injection. The integral closure is $B=O^E$, since its elements are integral over $O$ and it is integrally closed in $K^E$.

For polynomial equations, choose the admissible locus and the finite flat model first. When a splitting extension is needed, take the base change of that model before normalizing. The object under study is the resulting order $A subset.eq B$. Normalizing first can change it.

== Restrict the regular representation
Multiplication on the split generic algebra restricts to $A times B arrow.r B$. With a basis $f_1,dots,f_n$ of $A$, let $V_(j i)=f_j (i)$ and let $v_i$ be its $i$th column in the dual basis. Then
#band[$ C(A) in A^* ⊗ B^* ⊗ B, quad C(A)=sum_(i in E) v_i ⊗ e_i^* ⊗ e_i. $]
The evaluation functional selects the eigenvalue. The second leg reads the input on that sheet and the third returns the output there. This construction only uses the algebra map from the order to its normalization.

== Operations before measurement
For $S subset.eq E$ write $A_S$ for the image in $O^S$. Project the two sheet factors onto $S$. The first factor now records generators of $A_S$. A basis and any finite generating list are related by integral maps in both directions. Denote the action of any generating matrix $V$ by $C(V)$.

Disjoint union gives the direct sum of actions. The fiber product of two such families gives their tensor product with corresponding legs grouped, since the product basis evaluates by the Kronecker product on pairs of sheets. These assertions follow entry by entry. Over an extension of ramification index $e$, base change multiplies integer Smith orders by $e$. Dividing the new scale by $e$ preserves the numerical formulas below.

*Example.* For $A=O[x]/(x(x-t^m))$, $m>=1$, evaluation gives the pairs congruent modulo $t^m$. Both abstract fibers stay fixed as $m$ varies. The extension of functions across the collision changes.

#pagebreak()
#tag[INTEGRAL RESTRICTION   /   03]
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
#tag[LOCAL RULES   /   04]
= From the action to a number
Place the three factors at $0,a,1$ on a line, $0<a<1$. Fix $s>0$. Assume a logarithmic functional $Pi$ for the valuation $s v$ with the following rules from [1].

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
#tag[SYMMETRY AND POWERS   /   05]
= Recovering a common label
For a threshold with $r_b>0$, choose $r_b$ columns independent in the reduced matrix. All their translates under the product group $G$ remain independent. With multiplicities, each column occurs in $m=abs(G)r_b/N$ translates by transitivity. Number its occurrences separately from $1$ to $m$.

Supply a wire indexed by $G$ at $0,a$. At site zero discard rows above the threshold and multiply retained rows by $t^(b-H)$. For each $g$, the unscaled columns in the translate are independent modulo $t$. An invertible minor therefore gives an integral decoder taking each such column to the basis vector indexed by its column $j$ and occurrence $l$. At site $a$ discard pairs $(j,g)$ outside the translate and send the rest to $(j,l)$. Site one retains $j$.

The output is $t^b$ times the common diagonal on $N$ labels and a wire of size $m$ at $0,a$. Hence
$ k Pi(C(V)) + a log abs(G) >= log N + a log m - s b. $
Writing $m_b$ for the number of rows of exponent exactly $b$, we have $r_b>=m_b$ and
$ (sum_i exp(-s h_i/a))^k = sum_b m_b exp(-s b/a). $
Take a largest summand. There are at most $1+k max_i h_i$ summands. Substitute $m$ above, divide by $k$ and pass to the limit. The loss tends to zero and proves the lower bound on page 4.

== Removing the symmetry hypothesis
For an arbitrary $V$, partition the columns of its $k$th power by the multiplicities $beta$ of the letters in a word. Each type matrix $V_beta$ admits a transitive action by position permutations, realized also on its rows. Set $b_beta=M(V_beta)$ and $N_beta=k! / product_i beta_i!$. Projection onto one type and subadditivity on recombination give
#band[$ max_beta N_beta^(1-a) exp(b_beta) <= Z(V)^k <= sum_beta N_beta^(1-a) exp(b_beta). $]
There are at most $(k+1)^n$ types. The maximum and sum therefore have the same limiting logarithm per copy. This reduction only needs the three local rules. We next express the limit using ordinary minors.

#pagebreak()
#tag[VARIATIONAL FORMULA   /   06]
= The calculation by minors
For $A subset.eq E$ write $delta(A)$ for the least valuation of a minor on exactly those columns, with $delta(emptyset)=0$ and $+infinity$ for dependence. In this section $A$ denotes a subset. For real column prices $u_i$, define $M(V;u)$ by replacing the scaled orders $s alpha_j$ in the matrix formula by consecutive differences of
$ D_j (u)=min_(abs(A)=j) (s delta(A)-sum_(i in A) u_i), quad D_0=0 $
up to the rank. At rational multiples of $s$ this amounts to scaling columns over a ramified extension, by the determinantal ideal formula. All finite differences used here are continuous in the prices.

Let $P$ be the closed convex hull of all $(beta/k,b_beta/k)$ from page 5. Heights are bounded above by $M(V)$ and below using a nonzero entry per column. Use the entropy $H(p)=-sum_i p_i log p_i$ with $0 log 0=0$. Then
$ log Z(V) &= max_((p,b) in P) (b+(1-a) H(p)), \
  M(V;u) &= max_((p,b) in P) (b+p · u). $
For the first equality apply $log N_beta=k H(beta/k)+O_n (log(k+1))$ to page 5. Concatenating words embeds the tensor product of two type matrices as a column restriction of the combined type. Thus convex combinations can be approximated in frequency with at least the proposed height, repeating each type proportionally to its weight divided by its length. This justifies the convex hull and the limiting maximum.

For the second equality a priced type gains $beta · u$. Recombining the matrices costs at most $a n log(k+1)$ in log value over the largest type. Indeed, for column concatenation the numbers of Smith orders below each threshold are subadditive. After common integral scaling these are minimal generator counts for images modulo powers of the uniformizer, and the images add. Summing the threshold bounds with positive geometric weights proves the estimate. Smith orders add under tensor products. This proves the assertion at rational prices in units of $s$ and then by continuity.

#band[$ log Z(V)=inf_(p_i>0, sum p_i=1) M(V;-(1-a)log p). $]
At a maximizer of the first display involving $P$, all frequencies are positive. Mixing in a missing pure letter gains entropy of order $-epsilon log epsilon$ at linear cost. The directional derivative then gives the supporting price $u_i=-(1-a)log p_i$. Conversely $H(x)<=-sum_i x_i log p_i$ gives the bound for every trial.

#pagebreak()
#tag[COMPARISON   /   07]
= What the scalar table remembers
Return to a full lattice $L subset.eq O^E$ with generating matrix $V$. Write $L_S$ for its projection. Then $delta(S)="length"_O (O^S slash L_S)$ by Smith reduction. Write $Z_s (S)$ for the reading on $S$.

#band[*Theorem B.* At any fixed $a,s$ in the stated ranges and any cutoff $k$, three labelled tables on $abs(S)<=k$ determine each other. They are the readings $Z_s (S)$, the colengths $delta(S)$ and the Smith lists on the projected lattices.]

*Proof.* Let $m=abs(S)>0$, $w(A)=exp(-s delta(A)/a)$ and $d_i=p_i^((1-a)/a)$ for positive probabilities on $S$. Exponentiating the differences on page 6 gives
$ G_j=max_(A subset.eq S, abs(A)=j) w(A) product_(i in S without A)d_i, quad
 F(S)=Z_s (S)^(1/a)=inf_p sum_(j=1)^m G_j/G_(j-1). $
The common product of the $d_i$ cancels in the ratios. For the inverse, assume proper subset weights known. Write $U$ for the sum of the first $m-1$ terms and $B=G_(m-1)$. Then $0<B<=1$ and
$ w(S)=sup_p B(F(S)-U). $
Indeed the last term in the objective is $w(S)/B$. A trial within $epsilon$ of the infimum gives a lower bound missing at most $B epsilon$. This proves inversion by induction from the empty weight one. Finally the sum of the first $j$ Smith orders on $S$ is the minimum of $delta(A)$ over its $j$-subsets. Taking $j=m$ recovers the full colength. #h(1fr) □

== A single subset with variable scale
The full rank assumption also gives a direct differential interpretation. Let $alpha_i$ be the Smith orders on $S$. Then
$ m exp(-s delta(S)/m) <= Z_s (S) <= m^(1-a) (sum_i exp(-s alpha_i/a))^a. $
For the upper bound use uniform probabilities. For the lower bound apply the arithmetic–geometric mean inequality to the $m$ ratios. Their product is $w(S)/product_i d_i$ and $product_i p_i<=m^(-m)$. Both bounds have the same first derivative at zero, so
#band[$ delta(S) = lim_(s arrow.r 0^+) (m-Z_s (S))/s. $]
The limit uses the numerical formula across scales. It requires no common choice of optimizers.

#pagebreak()
#tag[MONOTONICITY   /   08]
= When equality forces membership
The comparison theorem uses many restrictions to invert a scalar table. For two comparable lattices, one scalar gives a strict test.

#band[*Theorem C.* Suppose $t^c O^E subset.eq L subset.eq L' subset.eq O^E$ and $ℓ="length"_O (L' slash L)$. For any one interior site and positive scale,
$ Z_s (L')^(1/a)-Z_s (L)^(1/a) >= (s/a) exp(-s c/a) ℓ. $
Here $Z_s (L)$ denotes the full reading of any generating matrix. The lattices need not be algebras.]

*Proof.* Apply the same nonnegative price vector $u$ to both lattices. Write $x_j$ and $y_j$ for the successive scaled orders of $L$ and $L'$ after pricing. Then
$ y_j <= x_j <= s c, quad sum_j (x_j-y_j) = s ℓ. $
For rational prices in units of $s$, extend the ring and apply the same diagonal column scaling to both lattices. The inclusions persist and the smaller priced lattice still contains $t^c O^E$ over the extended ring because each price is nonnegative. Inclusion decreases every ordered Smith exponent. Indeed, after common integral scaling the image of the smaller lattice modulo any uniformizer power is a submodule of the larger image. Over a discrete valuation ring such a submodule needs at most as many generators, by lifting to a free presentation. The resulting threshold inequalities give the coordinatewise bounds. The sum follows by the top determinant, since the price corrections cancel. Continuity gives the real case.

Now $exp(-y_j/a)-exp(-x_j/a) >= exp(-s c/a)(x_j-y_j)/a$ by the mean value theorem. Sum and take infima on the common probability simplex of page 6. The bound is independent of the probabilities. #h(1fr) □

== Appending a function
For specified values $f in O^E$ append one row $f$ to a generating matrix of $L$. The new row span is $L+O f$. The full reading stays equal exactly when $f in L$. The length gained is the least $h>=0$ with $t^h f in L$, by the annihilator of the class of $f$.

Thus the set of rows that leave the reading unchanged is precisely the lattice. This test requires the ability to supply an external row with identified coordinates. A classical Smith computation also performs it. The next example shows why ordinary subset data cannot replace that input.

#pagebreak()
#tag[SEPARATION   /   09]
= Three sheets already hide a parameter
Take $O=QQ[[t]]$, a list $x$ of $n$ distinct rational numbers and the subalgebra $A_x=O[t x]$ of $O^n$. Equivalently this is the coordinate ring of $product_i (X-t x_i)=0$ over $O$. A basis has rows $t^j x^j$ for $0<=j<n$, with powers coordinatewise. For any $m$ columns the first $m$ rows give a Vandermonde unit times $t^(m(m-1)/2)$. Other row choices contribute at least this order. Therefore
$ delta(S)=binom(abs(S),2), quad (alpha_j)=(0,1,dots,m-1). $

#band[*Theorem D.* All these orders of the same rank have identical readings on labelled subsets with function leg at zero for every positive scale and every interior site, even with repeated sheet labels. Two of the orders have equivalent integral action tensors exactly when their point sets are affinely equivalent over $QQ$.]

*Proof.* For ordinary subsets apply Theorem B. On repeating columns every minor that uses a duplicate vanishes, while the other minima are unchanged. Page 6 applies up to the rank and gives identical readings.

By Theorem A the orders must agree after relabelling for integral equivalence. Modulo $t^2$ every element of $A_x$ has form $c bold(1)+t(d bold(1)+b x)$ with $c,d,b in QQ$. Thus $t y in A_x$ forces $y=d bold(1)+b x$, with $b != 0$ for $n>=2$. Conversely this relation makes the two generators expressible in terms of one another. Rank one is immediate. #h(1fr) □

== The first failure and a distinguishing row
Take $x=(0,1,2)$ and $y=(0,1,3)$. Only the first set contains the midpoint of the other two points. Every rank-two split order consists of pairs congruent modulo a single power of $t$, by subtracting the first coordinate times the unit. Hence rank three is minimal for ambiguity up to isomorphism.

At $a=1/2$, $exp(-2s)=1/2$, both original □d readings are $3(1+1/2+1/4)=21/4$. Appending $t x$ preserves the first. In the second the rows $bold(1),t y,t x$ span $O bold(1)+t O^3$, giving $3(1+1/2+1/2)=6$. For either computation the subset weights depend only on size. Sorting probabilities increasingly gives the objective $sum_j exp(-2s alpha_j)/p_j$, minimized at uniform probabilities by rearrangement and $sum 1/p_j>=n^2$.

#pagebreak()
#tag[APPLICATIONS   /   10]
= Three ways to use the comparison
== Projecting an algebraic curve
Let $A=O[z] subset.eq B$ be two free orders of the same rank in a generically separable algebra, for example the projected and normalized orders of a curve over a sample line. In this paragraph the letter $B$ refers to the larger order before splitting. For a basis inclusion $P$, their trace matrices satisfy $T_A=P T_B P^("T")$. Therefore
$ v("disc" A)=v("disc" B)+2 "length"_O (B slash A). $
After a common splitting extension the trace matrix is the evaluation matrix times its transpose. With valuation normalized on the original base, each order contributes twice its full colength to its discriminant valuation. Page 7 then expresses the excess discriminant as twice the difference of the infinitesimal losses.

For a simple fold $u^2=t$, the two roots differ by order $1/2$ in residue characteristic zero. At a transverse coincidence of projected values of two unramified branches the projected pair instead has order one, while the normalized pair has order zero. This accounts for a square factor in a projected discriminant. The classical basis calculation is independent of placement.

== Real critical points
On a variance hyperplane the symmetric collision for an odd group size has a local ring consisting of sign lines. The base parameter has order one on each line. Truncating the normalization on any collection of these lines identifies its Smith counts with the homogeneous Hilbert function of the corresponding directions.

On four lines the colength is three or four. The second case detects a rectangle. The statistics chapter uses only four-sets containing the marked symmetric sheet to infer the distances in a folded cube. The Hessian then gives the two Morse indices on each sheet. Neither the mark nor the choice of real side is supplied by the valuations.

== Repeating entire branches
Repeating a column leaves its span unchanged. In the action each copy occupies a new coordinate in both sheet legs. Even one primitive column repeated $m$ times has reading $m^(1-a)$ by the identity wire rule. Thus the choice of allowed measurements matters. The branch filtration study uses repeated observations with the same multiplicity on all sheets of one branch to recover a multibranch Hilbert function. It needs the grouping and the branch indices as additional inputs.

#pagebreak()
#tag[DEPENDENCIES   /   11]
= Scope and sources
#band[*What is intrinsic?* The integral tensor class determines the split order. A scalar hierarchy determines projected colengths. Testing external rows recovers membership relative to fixed coordinates. Each assertion specifies the data supplied to the observer.]

== Dependence on arithmetic tensor geometry
Theorem A is linear algebra over a discrete valuation ring. The passage on pages 4–6 from the placed tensor to a variational formula uses the local rules of [1]. Once that formula is obtained, the inverse, strict inequality and examples are statements about lattices and optimization. Existence of functionals for arbitrary fields is not assumed. One may always use the numerical expression on page 6 as a definition.

The three-sheet example concerns passive observations with the function leg at the left endpoint and the two sheet legs at the remaining sites. It makes no assertion about arbitrary preprocessing of the factors or arbitrary placements in the plane. A general nonlinear model can require additional choices of parameter, integral model, labels, and real chamber.

== Sources and prior work
[1] OpenAI, #link("https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L171")[*Simultaneous adelic comparison and arithmetic tensor geometry*], Definitions 1.1–1.2. We use the restriction and direct sum laws on a line. See also #link("https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026")[*Arithmetic tensor geometry*].

[2] Y. El Maazouz, #link("https://arxiv.org/abs/2101.00767")[*The Gaussian entropy map in valued fields*], equation (5). After transposition the colengths here are the lattice entropy coordinates. Compare the module perspective in A. Fink and L. Moci, #link("https://arxiv.org/abs/1209.6571")[*Matroids over a ring*].

[3] Earlier drafts in this repository, *Evaluation tensors at three sites*, pp. 3–6, and *The information in three sites*, pp. 2–6. Pages 4–7 consolidate their transitive estimate and restriction comparison in the full lattice setting. The earlier papers contain additional results on contact orders and computation.

== Evidence
The Lean source #raw("ActionRecovery.lean") treats the midpoint hierarchy under explicit hypotheses. Theorems A, C and D here are written arguments. The companion script #raw("check_orders.py") checks examples over rational power series. These finite checks do not establish the general statements or priority.
