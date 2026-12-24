// One manuscript. The full edition continues after the foundation article.
#let edition = sys.inputs.at("edition", default: "full")
#assert(edition in ("full", "foundation"), message: "Expected full or foundation")
#let foundation = edition == "foundation"
#let title = [Arithmetic tensor geometry and nonlinear algebra]
#let subtitle = [Noncrossing cuts and arithmetic heights on entanglement polytopes]
#set document(
  title: "Arithmetic tensor geometry and nonlinear algebra" + if foundation { " — Foundation article" } else { "" },
  description: "Noncrossing cuts and arithmetic heights on entanglement polytopes.",
  keywords: ("arithmetic tensor geometry", "nonlinear algebra", "entanglement polytopes",
             "partition rank", "matrix semi-invariants", "nonarchimedean valuations"))
#let ink = rgb("#182331")
#let accent = rgb("#075d62")
#let quiet = rgb("#536271")
#let rule = 0.45pt + rgb("#b7c9c7")
#let running(textual,companion:false) = context if counter(page).get().first() > 1 [
  #set text(size:9.3pt,fill:quiet)
  #smallcaps(textual)#h(1fr)#if companion [#link(<guide>)[#smallcaps[Article]] #h(5pt)·#h(5pt) #link(<extended>)[#smallcaps[Contents]]] else [#link(<guide>)[#smallcaps[Contents]]]
  #v(-3.3pt)
  #line(length:100%,stroke:rule)
]
#set page(paper:"a4", margin:(top:24mm, bottom:23mm, x:25.6mm),
  header: running(title),
  footer: context [
    #set text(size:10pt,fill:quiet)
    #align(center,counter(page).display())
  ])
#set text(font:"Libertinus Serif",size:11.1pt,fill:ink,lang:"en",hyphenate:true)
#set par(leading:0.587em,spacing:0.895em,justify:true)
#set heading(numbering:"1.1")
#show heading.where(level:2): set heading(numbering:none)
#show heading.where(level:1): it => block(above:16pt, below:9pt, sticky:true)[
  #set text(size:16pt,fill:accent,hyphenate:false)
  #set par(justify:false)
  #if it.numbering != none { context { counter(heading).display("1") }; h(8pt) }
  #it.body]
#show heading.where(level:2): it => block(above:12pt,below:6pt,sticky:true)[
  #set text(size:12.5pt,fill:ink,hyphenate:false)
  #set par(justify:false)
  #it.body]
#show math.equation.where(block:true): set block(above:0.72em,below:0.72em)
#show link: set text(fill:accent)
#let ref-to(key,body) = context {
  let loc = query(label(key))
  if loc.len()==1 { link(loc.first().location(),body) }
  else { panic("Invalid reference "+key) }
}
#let extra(key,body) = if foundation {body} else {ref-to(key,body)}
#let result(id) = context {
  let loc = query(label("res-" + id))
  if loc.len()==1 {
    link(loc.first().location(), [#loc.first().value.first()~#id])
  } else { panic("Invalid result "+id) }
}
#let page-at(dest) = context {
  let loc = query(dest).first().location()
  link(loc,text(str(loc.page())))
}
#let st(kind,id,name,body) = block(above:12pt,below:9pt,breakable:false)[
  #metadata((kind,id))#label("res-"+id)#strong[#kind~#id]#if name!=none [ (#name)]. #body]
#let theorem(id,name,body) = st("Theorem",id,name,body)
#let lemma(id,name,body) = st("Lemma",id,name,body)
#let prop(id,name,body) = st("Proposition",id,name,body)
#let cor(id,name,body) = st("Corollary",id,name,body)
#let proof(body,of:none) = [
  #emph[Proof#if of != none [ of #of].] #body#h(1fr)#box[$square.stroked$]]
#let citekey(k) = [#if foundation {metadata(("citation",k))}#ref-to("ref-"+k, [\[#k\]])]
#let entry(k,body) = block(above:4.8pt,below:4.8pt,breakable:false)[
  #metadata(k)#label("ref-"+k)#grid(columns:(49pt,1fr),[#strong[\[#k\]]],body)]
#let bib(k,body) = if foundation {
  context if query(metadata.where(value:("citation",k))).len()>0 {entry(k,body)}
} else {entry(k,body)}
#let supplement(i,name) = [
  #pagebreak(weak:true)
  #heading(level:1,numbering:none)[S#i · #name]
]
#let GL = math.op("GL")
#let SL = math.op("SL")
#let Mat = math.op("Mat")
#let disc = math.op("disc")
#let conv = math.op("conv")

// Foundation article. All pages through the conclusion are shared.
// Foundation article
#align(center)[
  #v(5pt)
  #text(size:19.65pt,weight:"bold",hyphenate:false,title)
  #v(3pt)
  #text(size:15pt,fill:accent,subtitle)
  #v(6pt)
  #text(size:10pt,fill:quiet)[Research preprint   ·   24 December 2026]
]
#block(inset:(x:16pt),above:14pt,below:11pt)[
  #set text(size:10.35pt)
  *Abstract.* We compare two ways to measure a tensor from its matrix flattenings. The first interpolates norms on homogeneous polynomials. The second measures how the costs of decomposing tensor powers grow when each summand pays for one cut. We prove that the two agree in every format exactly when the cuts are pairwise noncrossing. Their common value is the largest local functional of arithmetic tensor geometry on a tree. We express it as weighted entropy minus a valuation cost. On a star this cost defines a convex height on the entanglement polytope. We prove a composition law for heights, give an inverse using diagonal filters and identify the information lost at a single scale.
]

= Introduction <intro>

The Smith orders of a matrix record how its image sits in a lattice. For a tensor, each partition of the indices into two groups gives a matrix and hence a list of orders. Can one combine these lists in a way that respects both polynomial evaluation and decomposition into sums?

== Two measurements of a tensor <roadmap>

Let $K$ carry a real-valued nonarchimedean valuation $v$, possibly trivial. Write $abs(x)=exp(-v(x))$. Fix a scale $s>0$. A *cut* $e$ divides the sites into two nonempty sets. It gives a matrix $M_e (T)$ by grouping the indices on each side. For its finite Smith orders $alpha_j$ and a homogeneous form $P$ of degree $N>0$ over $K$, put
$ R_e (T)=sum_j exp(-s alpha_j), quad
 norm(P)_e=sup_(Y!=0) frac(abs(P(Y)),R_e (Y)^(N\/s)). $
The supremum allows valued extensions. With the trivial valuation on $K$, $R_e (T)$ is the rank of the flattening.

Give a finite nonempty family of distinct cuts weights $w_e>0$ of sum one. Write $T_m=T^(⊠ m)$ for the tensor power with corresponding sites grouped. For a vector $a$ of real charges let
$ C(T;a)=inf_(T=sum_e Y_e) sum_e exp(a_e)R_e (Y_e), $
with all summands over $K$. For $T!=0$ define, using natural logarithms,
$ S_w (T)&=sup_(N>=1,P!=0) frac(s,N) log frac(abs(P(T)), product_e norm(P)_e^(w_e)), \
 D_w (T)&=sup_a (limsup_(m arrow.r infinity) frac(1,m)log C(T_m;m a)-w dot a). $ <central-formulas>

In $S_w$ a single polynomial is tested on every cut. In $D_w$ each summand chooses one cut. The term $w dot a$ subtracts the weighted mean charge.

*Noncrossing criterion* (#result("3.6")). The equality $S_w=D_w$ holds in every format exactly when every two cuts are noncrossing, meaning that at least one of the four intersections of their sides is empty. The same condition characterizes additivity under tensor product, closedness of sums of determinantal cones with prescribed ranks, and the existence of integral decompositions with the same rank bounds.

For such a family the cuts are the edges of a tree and the common value is its largest local log functional $Pi_(w,s)$ (#result("A")). The limit in $D_w$ exists and some choice of charges attains the supremum (#result("6.2")).

#pagebreak(weak:true)
== The arithmetic height theorem <height-overview>

What does the common value retain about $T$? Write $q_e$ for a probability list in decreasing order on each edge and $H(q)=-sum_j q_j log q_j$ for entropy. We prove
$ S_w (T)=D_w (T)=Pi_(w,s)(T)
  =max_q (sum_e w_e H(q_e)-s cal(C)_T (q)). $ <height-overview-equation>
For a fixed tree and format, the orders of finitely many integral polynomials determine the convex piecewise linear height $cal(C)_T$. We set it to infinity outside its domain. If $T$ is primitive, so that its least entry order is zero, the height is nonnegative and its zero set is the domain of the reduced tensor.

*On a star* (#result("6.11A")), put the active indices at the leaves and any passive index at the center. A highest weight polynomial $P$ of degree $N$ and shape $lambda$ contributes the point
$ (lambda\/N, nu(P(G T))\/N). $
The entries of the local basis changes $G$ are independent variables and $nu$ takes the least coefficient order. The lower convex hull gives the height $c_T=cal(C)_T$. Over $CC$ with trivial valuation its domain is the entanglement polytope, the set of ordered marginal spectra of unit vectors in the orbit closure.

*On a tree* (#result("6.19")), write $T$ as the contraction of vertex tensors. Assign the same list to the two ends of each edge. Sum the vertex heights and take the supremum over internal changes of basis that preserve $T$. This gives $cal(C)_T$. The domain now records compatibility along the tree and can exceed the convex hull of simultaneous spectra on the physical orbit closure.

== A tripod with two colliding roots <first-example>

Take a unit $lambda$ of the valuation ring $O$. On three binary sites put
$ X_lambda=e_(000)+e_(011)+e_(101)+lambda e_(110)+(lambda-1)e_(111). $
In integral bases this is multiplication in the order $O[u]\/(u(u-(1+lambda)))$. Its hyperdeterminant is $(1+lambda)^2$. The contact order of the roots is $d=v(1+lambda)$.
#block(above:6pt,below:5pt,breakable:false)[
  #grid(columns:(163pt,1fr),gutter:14pt,align:horizon,
    block(height:116pt)[
      #let vertex(p,txt,x,y,color:ink) = {
        place(top+left,dx:p.at(0) - 2pt,dy:p.at(1) - 2pt,circle(radius:2pt,fill:color))
        place(top+left,dx:x - 7pt,dy:y,box(width:15pt,align(center,text(size:9.4pt,fill:color,txt))))
      }
      #let side(p,q,shade,hidden:false) = place(top+left,
        line(start:p,end:q,stroke:(paint:shade,thickness:0.82pt,dash:if hidden {"dashed"} else {"solid"})))
      #let apex=(83pt,9pt)
      #let left-p=(17pt,31pt)
      #let right-p=(145pt,32pt)
      #let front=(87pt,60pt)
      #let zero=(83pt,105pt)
      #place(top+left,polygon(apex,left-p,front,right-p,fill:rgb("#e3f2ef")))
      #place(top+left,polygon(apex,front,right-p,fill:rgb("#c5e3df")))
      #for p in (left-p,right-p,front) {
        side(apex,p,accent)
        side(zero,p,quiet)
      }
      #side(left-p,right-p,quiet,hidden:true)
      #side(left-p,front,accent)
      #side(front,right-p,accent)
      #vertex(apex,[$b$],95pt,0pt,color:accent)
      #vertex(left-p,[$b^1$],7pt,28pt)
      #vertex(right-p,[$b^2$],156pt,29pt)
      #vertex(front,[$b^3$],99pt,58pt)
      #vertex(zero,[$0$],93pt,102pt)
    ],
    [
      Let $x_i$ be the smaller probability on leg $i$. Write $b=(1\/2,1\/2,1\/2)$ and let $b^i$ be $b$ with coordinate $i$ set to zero. The three $b^i$ span the triangle $sum_i x_i=1$ in the half cube $[0,1\/2]^3$. The height is zero at $0$ and the $b^i$. At $b$ it is $d\/2$. Thus
      $ c_(X_lambda)(x)=d (sum_i x_i-1)_+. $
      For $d=+infinity$ the shaded region above the triangle drops out of the domain.
    ])
]

At equal weights symmetry gives
$ Pi_(w,s)(X_lambda)=max_(0<=x<=1\/2) (H(1-x,x)-s d (3x-1)_+), $
with $y_+=max(y,0)$. For infinite $d$ retain only $x<=1\/3$ with cost zero.

Over $QQ_2$ with $v(2)=1$, the cases $lambda=3,7$ have the same reduction. The two matrices on each cut differ only by diagonal unit changes. Thus corresponding minors have the same orders on every power. Yet at $s=log(2)\/8$ the values are $0.923198$ and $0.918296$ bits, respectively. The difference comes from $d=2,3$ (#result("6.13")). We divide log values by $log 2$ to report bits.

The unfiltered values recover the entire height on a binary tripod (#result("6.12")). In dimension three a height can vary while all such values stay fixed (#result("6.15")). Diagonal filters restore recovery (#result("6.11B"), #result("6.20")).

#pagebreak(weak:true)
== Contents and proof guide <guide>

#let guide-row(loc,name,reading)=(link(loc,name),reading,page-at(loc))
#block(above:8pt,below:11pt)[
 #set text(size:10.4pt)
 #set par(justify:false,leading:0.51em)
 #table(columns:(30%,1fr,8%),inset:(x:4.5pt,y:5.3pt),stroke:(x:none,y:rule),align:(left,left,right),
   table.header([*Foundation article*],[*Main question*],[*Page*]),
   ..guide-row(<tree>,[Tree representations],[How do the local rules fix the cost of a matrix?]),
   ..guide-row(<path-proof>,[Path rigidity],[Which measurements reduce to the endpoints?]),
   ..guide-row(<polynomials>,[Invariant polynomials],[How are the internal coordinates eliminated?]),
   ..guide-row(<res-3.6>,[Noncrossing cuts],[When do interpolation and charged ranks agree?]),
   ..guide-row(<optimum>,[Lattices and flags],[How can one verify a minimizing representation?]),
   ..guide-row(<products>,[Tensor products],[Why does the test survive mixed bases?]),
   ..guide-row(<rigidity>,[Rank growth],[Why is the tree value largest?]),
   ..guide-row(<one-edge-cost>,[One matrix],[How do minor orders determine a height?]),
   ..guide-row(<arithmetic-heights>,[Arithmetic heights],[Which valuations are attached to spectra?]),
   ..guide-row(<binary-cubes>,[Binary tripods],[Which five orders suffice?]),
   ..guide-row(<height-loss>,[Information loss],[What can unfiltered values miss?]),
   ..guide-row(<height-transport>,[Transportation],[What information is missing at the vertices?]),
   ..guide-row(<composition>,[Contractions],[When does matching edge spectra suffice?]),
   ..guide-row(<tree-heights>,[Fixed trees],[How are actual pairings taken into account?]),
   ..guide-row(<scale-data>,[Recovery],[Which scales suffice to recover the height?])
 )
]

*The criterion.* Compatible cuts give a tree by the split construction #citekey("Bun"). #result("3.3") turns the lattice minimum into an entropy maximum and #result("3.5") identifies it with $S_w$. The vertex test of #result("4.3") gives the product law by #result("5.1"). The descent argument in #result("6.1") gives maximality. #result("6.3") controls cancellation in a decomposition, yielding the rank formula in #result("6.2"). A product of two binary wires supplies the converse (#result("3.8")).

*The height formula.* On a star we lift a leading coefficient from the residue field. On a forest, matching spectra at the ends of generic pairings gives the output height (#result("6.17")). For fixed pairings, linear programming allows us to optimize over internal bases before taking the minimum under majorization (#result("6.19")). The filtered inverse follows by relative entropy.

*Relation to earlier work.* The local rules come from arithmetic tensor geometry #citekey("ATG"). Over trivially valued $CC$, Vrana and Zuiddam #citekey("VZ"), Theorem 1.9, identify the largest spectral point bounded by the weighted product of ranks for noncrossing cuts. Their Corollary 6.12 charges a geometric mean of ranks on each summand. Our decomposition assigns each summand to one cut. #result("3.6") also gives a converse in all formats.

Yan and Gan #citekey("YG") give the finite-place star formula after normalization. Walter et al. #citekey("WDGC") recover the complex entanglement polytope from covariants. Our height assigns the least normalized order to each mean shape. The #link(<height-majorization>)[cost under majorization] and the entropy maximum can both lose this information, even if we know them for all targets and weights (#result("6.15")).

*Guide to the full edition.* The #extra("extended")[companion proofs and applications] follow the article. The four supplements retain the result numbers of the sections they extend.

#block(above:4pt)[
   #set text(size:10.65pt)
  #set par(justify:false, leading:0.45em)
  #grid(columns:(1fr,1fr),column-gutter:12pt,row-gutter:8pt,
    [#extra("supp-1")[S1] #h(4pt) Fields and specialization],
    [#extra("uniqueness")[§§7–8] #h(3pt) Uniqueness and finite powers],
    [#extra("supp-2")[S2] #h(4pt) Crossing cuts and the dyadic place],
    [#extra("inverse")[§§9–11] #h(3pt) Matrices and finite algebras],
    [#extra("supp-3")[S3] #h(4pt) Attainment and stability],
    [#extra("plane")[§§12–14] #h(3pt) Planar and adelic comparisons],
    [#extra("supp-4")[S4] #h(4pt) Precision and alternative proofs],
    [#extra("energy")[§§15–19] #h(3pt) Marginal spectra and partition rank])
]

#pagebreak(weak: true)
= Local rules and the tree formula <tree>

We first specify the rules that any local measurement must satisfy. On two sites the rules determine the value. On a tree the choice of internal lattices gives an upper bound, and the main point of #result("A") is that the bound itself satisfies all the rules.

== Valuations and matrices

Let $K$ be a field with a real additive nonarchimedean valuation $v$, possibly trivial. Set $v(0)=+infinity$. Denote the valuation ring by $O$ and the residue field by $k$. Write $nu$ for the minimum valuation of the entries of an array or of the coefficients of a polynomial. We fix a scale $s>0$. Scalar extensions preserve the numerical values of $v$. All increasing and decreasing lists in the paper allow ties.

A full lattice in a finite-dimensional space is the $O$-span of a basis. Unless specified otherwise all lattices are full. An integral map has entries in $O$ in the indicated lattice bases. By pivoting at an entry of least valuation, a matrix $M$ of rank $n$ can be diagonalized using invertible integral transformations. Its finite Smith orders $alpha_1<=dots<=alpha_n$ are determined by
$ sigma_h (M)=sum_(j=1)^h alpha_j (M), $
where $sigma_h$ is the least order of an $h$-minor, infinite for $h>n$, and $sigma_0=0$. For two full lattices $P,Q$ in one space, $alpha(P,Q)$ denotes the list for the identity from $P$ to $Q$. If $d(P)$ is the valuation of a basis determinant in fixed ambient coordinates, the sum of this list is $d(P)-d(Q)$.

For $w>0$ define the matrix value
$ L_(w,s)(M)=w log sum_j exp(-s alpha_j (M)\/w). $
We use $L_(w,s)(P,Q)$ for a change of lattice and omit $s$ when fixed. An empty sum gives log value $-infinity$. We sometimes write $z^u$ for a scalar of prescribed order $u$.

*Generic variables.* Independent variables $z_i$ of orders $b_i$ carry the Gauss valuation
$ v(sum_m c_m z^m)=min_m (v(c_m)+m dot b). $ <generic-orders>
We may pass to the fraction field. In particular a generic square matrix has independent entries of order zero and unit determinant. Generic evaluation retains the least coefficient order even over a finite residue field.

== Placed tensors

A finite nonempty set $S$ of sites in a metric tree spans a finite subtree. Its *width* $W(S)$ is the total length of that subtree, zero for a singleton. For three distinct sites with distances $d_(i j)$ the arm at $i$ has length $(d_(i j)+d_(i k)-d_(j k))\/2$, where $i,j,k$ are distinct. A zero arm places that site at the junction.

A placed tensor is a finite array with a site specified for each leg. Legs at one site are grouped in the product basis. A one-dimensional factor may be inserted or deleted. The product $T ⊠ U$ is the tensor product with corresponding sites grouped. A direct sum on $S$ uses disjoint coordinate blocks at *every* site of $S$, inserting trivial legs if necessary. The set $S$ may be any finite nonempty set containing the occupied sites.

#st("Definition", "2.1", [Local functional])[
A local log functional $f$ on all finite formats is finite on nonzero tensors, equals $-infinity$ on zero, and has the following properties.
+ $f(T ⊠ U)=f(T)+f(U)$ and $f(c)=-s v(c)$ on scalars.
+ An integral linear map at one site cannot increase $f$.
+ For a direct sum on $S$ of width $W>0$ the quantities $exp(f\/W)$ add. At width zero the log values combine by maximum.
]
At one site, projecting onto an entry of least order and expanding in the coordinate basis give $f(T)=-s nu(T)$. On two sites at distance $w$, Smith reduction and the sum law force $f(M)=L_w (M)$. In particular an identity matrix of size $m$ between these sites, called a wire, has value $w log m$. Folding the summands at each site proves subadditivity of $exp(f\/W)$ for ordinary addition in a fixed format.

== Minimal representations

Fix a tree spanning the sites, including all junctions. Give each vertex $x$ a physical space $H_x$ with its coordinate lattice. At a vertex with no leg take $H_x=K$. At each incidence $(x,e)$ introduce a separate space $U_(x e)$. A representation of $T$ consists of
$ A_x in H_x ⊗ limits(⨂)_(x in e) U_(x e), quad
 D_e in U_(x e)^* ⊗ U_(y e)^* quad (e=x y), $
whose contraction along all incidences is $T$. Call the representation *integral* when the vertex tensors $A_x$ are integral. The edge pairings $D_e$ may have fractional entries. Cutting $e$ gives a matrix by grouping the physical coordinates on its two sides. The rank $n_e (T)$ of this flattening is a lower bound for both incidence dimensions. A representation is minimal when both equal $n_e (T)$ at every edge.

#theorem("A", [Tree formula and path rigidity])[
For each metric tree and each $s>0$ there is a pointwise largest local functional $Pi_s$. For $T!=0$ on a subtree with positive edge lengths $w_e$ its value is
$ Pi_s (T)=min sum_e L_(w_e,s)(D_e), $ <tree-formula>
over integral minimal representations after valued extension. The minimum is unchanged by further valued extension. In a fixed minimal representation the optimizing incidence lattices are unique up to rescalings whose orders sum to zero at each vertex. On a line every local functional is equal to $Pi_s$.
]

For a tree with no edges use the one-site rule. Maximality holds among all local functionals over the original field. No compatibility with scalar extension is required. We prove the #link(<path-proof>)[path assertion] at the end of this section and the formula in Sections 3–6. The polynomial description in #result("3.3") eliminates the internal coordinates. The rank formula in #result("6.2") returns to decompositions over the original field.

== Smith orders and interpolation

#lemma("2.2", [Order comparison])[
If all the prefix sums of an increasing list $alpha$ dominate the corresponding sums of $beta$, padding with infinity as necessary, the matrix value for $alpha$ is no greater. For finite lists of equal length, equality requires $alpha=beta$. If $S$ is integral and $u,w>0$, then
$ L_(u+w)(M S N)<=L_u (M)+L_w (N). $
]
#proof[
The sum $sum_j (x-alpha_j)_+$ is the maximum over $h$ of $h x-sigma_h$, including $h=0$. Integrate against $lambda^2 exp(-lambda x) dif x$ on $RR$ with $lambda=s\/w$. This yields the exponential sum. The positive-part function determines the list, proving strictness. For a product, Cauchy–Binet gives the comparison with the entrywise sum of the two ordered lists. Apply Hölder with weights $u\/(u+w)$ and $w\/(u+w)$.
]

#lemma("2.3", [Interpolation])[
Over a field with all real values, interpolate lattice exponents affinely in a common diagonalizing basis. This is independent of the basis. The matrix value of a nonsingular pairing on two moving lattices is jointly convex on these segments. With one argument fixed up to homothety, equality at an interior point implies that the two endpoints of the other argument are homothetic.
]
#proof[
In bases diagonalizing the two endpoint lattices of each space, integrality of a fixed multilinear map at the endpoints persists along the segment by the affine entry inequalities. Apply this to the identity in both directions for independence of choices. Duals interpolate by negating exponents.

Each minor order is affine under row and column shifts. Its minimum at fixed size is concave. Thus the intermediate Smith prefixes dominate the linear interpolation of the endpoint prefixes. Apply #result("2.2") and then Hölder. Equality forces all prefixes to be affine and the two Smith lists to differ by a constant.

After removing scalar shifts assume that one lattice is fixed. At the interior point perform Smith elimination using successive least-order pivots. The resulting nested minors of the original matrix have valuations equal to the successive prefix sums, since their determinants are products of the pivots. Each affine minor order majorizes its affine prefix and touches it at the interior point, so they coincide on the segment. Successive differences of the slopes are the individual shifts on the moving side, in pivot order. These are therefore all equal.
]

== Weights of projective metrics

Set $abs(c)=exp(-v(c))$. A homogeneous weight $h$ satisfies $h(c X)=h(X)+log abs(c)$ for nonzero $c$. We use the convention that the section $P$ of degree $r$ has norm $abs(P(X))exp(-r h(X))$ at $[X]$. A Fubini–Study weight on projective space has the form
$ frac(1,r) log max_i a_i abs(P_i (X)), $
with $a_i>0$ and no common projective zero of the forms. Uniform limits give continuous plurisubharmonic metrics on $cal(O)(1)$ in the sense of #citekey("BE"). Indeed one can pass to a subsequence with summable errors and add decreasing constants tending to zero to make it decreasing. A projective analytic point can be evaluated using homogeneous coordinates over a valued extension, for example its completed residue field.

== Why the value is unique on a path <path-proof>

This argument proves the last assertion of #result("A"). It is independent of the noncrossing criterion, whose proof starts in #link(<polynomials>)[Section 3].

We use the exterior algebra interpolation of #citekey("EG"), Section 3.2, and its integral version in #citekey("ATG"). Exterior contractions let us move one leg to the endpoints of a segment. Compare the geodesic determination statement for ordinary ranks in #citekey("MM"), Lemma 5.2.

Let $A,C$ be the ends of a segment of length $D>0$, parametrized by distance $x$ from $A$. Fix all but one leg of a nonzero tensor. Let the remaining leg of dimension $q>=2$ move on this segment and denote the resulting array by $T_x$. Set $h(x)=f(T_x)$ for any local functional. Let $W$ be the width of the fixed sites together with $A,C$. The proof uses only the rules on this configuration and the segment, with width unchanged on inserting points of the segment. It applies also to a plane functional with half-perimeter width.

Fix $m>=1$, set $N=q^m$, $d_k=binom(N,k)$, and write $T^(⊠ m)=sum_(i=1)^N T_i ⊗ e_i$ with the moving leg last. On the exterior algebra of $K^N$ write $L_j$ for multiplication on the left by $e_j$ and $D_i$ for contraction by $e_i^*$. The subscript distinguishes this operator from the length $D$. Define
$ cal(K)_(m,k)(T)=sum_i T_i ⊗ (D_i\: Λ^(k+1) K^N arrow.r Λ^k K^N), quad 0<=k<N, $
putting the input index at $A$ and the output index at $C$. For a three-site tensor with the other sites $A,C$ these are ordinary Koszul flattenings of powers, up to exterior duality #citekey("LM").

Set $Q=log q$ and
$ H_m (x)=max_(0<=k<N) frac(f(cal(K)_(m,k)(T))-x log d_(k+1)-(D-x)log d_k,m). $
We show that $H_m$ converges uniformly to $h$. The values used in $H_m$ involve the two endpoints and the fixed sites only.

#proof(of: [path rigidity in #result("A")])[
Supplying wires of dimensions $d_(k+1),d_k$ from the endpoints to the moving site realizes each contraction by an integral map. Hence $H_m<=h$. At $x=0,D$ equality holds from $k=0,N-1$ respectively, since these maps merely relocate the marked index up to signed permutation. Both functions are $Q$-Lipschitz. For $h$ move the leg by a wire of size $q$. For $H_m$ the slopes are $-r_k$ where
$ r_k=frac(1,m)log frac(d_(k+1),d_k)=frac(1,m)log frac(N-k,k+1), $
decreasing from $Q$ to $-Q$.

For $1<=k<N$ introduce two tensors $Y_+ (x),Y_- (x)$ with coefficients on the new index $j$ at $x$ given by
$ sum_i T_i ⊗ D_i L_j, quad sum_i T_i ⊗ L_j D_i, $
acting on degree $k$ from $A$ to $C$. Write $U_±(x)=(f(Y_±(x))-D log d_k)\/m$ and $epsilon=W log(2)\/m$. In the ordered subset basis
$ D_i L_j+L_j D_i=delta_(i j) I $
over the integers. The sum of the two tensors is therefore $T_x^(⊠ m)$ times a wire. By subadditivity,
$ h(x)<=max(U_+ (x),U_- (x))+epsilon. $ <two-terms>
The two arrays are nonzero, as one sees on diagonal entries indexed by a subset containing or omitting an index with $T_i!=0$. Both $U_±(x)<=h(x)$ since the two operators may be applied together at $x$, with degree-$k$ wires from both ends. More generally for $y>=x$ and $z<=x$,
$ U_+ (x)&<=h(y)+(y-x) r_k, \
 U_- (x)&<=h(z)-(x-z) r_(k-1). $ <move-bounds>
Indeed place the old input $i$ at $y$ and apply $L_j$ at $x$, $D_i$ at $y$. The edge from $x$ to $y$ uses degree $k+1$ instead of $k$. In the second case apply $D_i$ at $z$ first and use degree $k-1$ from $z$ to $x$.

This proves convexity of $h$. Choose $k$ so that $r_k<=(h(0)-h(D))\/D<=r_(k-1)$. Taking $y=D,z=0$ bounds $h(x)$ by its chord plus $epsilon$. Let $m$ tend to infinity and repeat on every subsegment. Since the proof applies to every moving leg, the functions $U_±$ at any fixed $m,k$ are themselves convex.

Put $e=h-H_m$. For $0<l<=min(x,D-x)$ let $s_-$ and $s_+$ be the slopes of $h$ on $[x-l,x]$ and $[x,x+l]$. Grouping the new index at $A$ in the first order of operators and at $C$ in the second gives
$ U_+ (0)<=H_m (x)+x r_k, quad
 U_- (D)<=H_m (x)-(D-x) r_(k-1). $
These follow directly by composing $cal(K)_(m,k)$ or $cal(K)_(m,k-1)$ with exterior multiplication at the grouped endpoint. Interpolate $U_+$ on $[0,x+l]$ and $U_-$ on $[x-l,D]$, using $U_±<=h$ at the other ends. The resulting bounds are
$ h(x)-U_+ (x)&>=frac(l,x+l)(e(x)-x(r_k+s_+)), \
 h(x)-U_- (x)&>=frac(l,D-x+l)(e(x)+(D-x)(r_(k-1)+s_-)). $
Choose $k$ with $r_k<=-(x s_+ +(D-x)s_-)\/D<=r_(k-1)$. At least one left side is at most $epsilon$. Thus
$ e(x)<=frac(D epsilon,l)+frac(x(D-x),D)(s_+-s_-). $ <slope-error>

At every interior point of differentiability of $h$, take $m$ to infinity with $l$ fixed and then let $l$ decrease to zero. The right side of the #link(<slope-error>)[error bound] tends to zero in this order, since the two slopes tend to the same derivative. By convexity these points are dense. The functions $h-H_m$ are uniformly Lipschitz, so convergence is uniform on the segment.

The values at the two extreme sites alone are forced by Smith reduction. For any other site use this limit to eliminate one grouped interior leg. All tensors in the lower approximations have fewer sites. Induction determines the value.
]

#pagebreak(weak:true)
= Polynomial interpolation and the noncrossing criterion <polynomials>

We first replace the infimum in #result("A") by finitely many polynomial inequalities. Their dual is an entropy maximum. This identifies the polynomial value $S_w$ on trees and gives the first half of #result("3.6"). The proof that the minimum is a local functional, and the comparison with $D_w$, follow in Sections 4–6.

== Valuation bounds on an orbit

Let $G$ be a product of general linear groups over $ZZ$, acting on a finite direct sum $X=limits(⊕)_b X_b$ of finite free modules built from standard modules by duals, tensor products and exterior powers. The action preserves the summands. For a multihomogeneous polynomial let $m_b$ denote its degree in summand $b$.

We use the following consequence of power reductivity #citekey("FK"). For universal closedness of the map from the quotient stack to the affine quotient see #citekey("Alp"), Theorems 5.3.1 and 9.1.4. For the metric interpretation of semistable reduction compare #citekey("Mac"), Chapter 3, Theorem 4.9.

#lemma("3.1", [Uniform orbit criterion])[
One can choose finitely many positive-degree multihomogeneous invariants $F_l$ over $ZZ$ of multidegrees $m_(l b)$ so that for $x in X(K)$ and real thresholds $u_b$
$ exists g in G(L) quad forall b quad nu((g x)_b)>=u_b
 quad <==> quad forall l quad sum_b m_(l b) u_b<=v(F_l (x)). $
Here $L$ may be any algebraically closed valued extension of $K$ with value group $RR$.
]
#proof[
Use #citekey("FK"), Theorems 3 and 12 and Proposition 6. The invariant algebra over $ZZ$ is finitely generated. Take multihomogeneous components of a generating set. Necessity follows by evaluating these forms.

One choice of $L$ is the algebraic closure of the fraction field of the finite formal sums $sum_r a_r z^r$ with real exponents and order $min_r (v(a_r)+r)$. The least exponent among minimizing terms shows multiplicativity. On algebraic extension every new finite value has a positive integer multiple in the original group by the minimum-term test.

Scale summand $b$ by order $-u_b$, writing $y$ for the result. The inequalities give $F_l (y) in R$ for the valuation ring $R$ of $L$. In fact every invariant in $R[X]$ is integral at $y$. In characteristic zero this follows by flat base change from $ZZ$, since invariants are the kernel of the coaction difference and $R$ is torsion-free over $ZZ$. In characteristic $p$ use flat base change from $bb(F)_p$. Every invariant over $bb(F)_p$ has a positive power lifting to an integral invariant over $ZZ$, by power reductivity modulo $p$. This proves the assertion also in that case.

Consider the image $S$ of $R[X] arrow.r L[G]$, $P mapsto (g mapsto P(g y))$. Its kernel is stable under $G_R$ by equivariance and flatness of $R[G]$. If $1 in frak(m)_R S$, then $1\/a in S$ for some nonzero $a in frak(m)_R$, by taking a coefficient of least order in a finite expression for one. This constant is invariant. Power reductivity for the quotient $R[X] arrow.r S$ lifts some $a^(-d)$, $d>0$, to an invariant over $R$. Evaluation at $y$ contradicts integrality.

Choose a maximal ideal of $S$ over $frak(m)_R$. A valuation ring of $L(G)$ dominating the corresponding local ring exists by #citekey("Val"). It restricts to $R$ on $L$, since the inverse of each element outside $R$ lies in $frak(m)_R$. The generic group element thus carries $y$ to an integral point. This auxiliary valuation may have higher rank. Extend it to an algebraic closure. Existence of the translate is a formula with parameters in $L$ using field operations and valuation comparisons. By quantifier elimination #citekey("Mar"), Theorem 4.4, it holds already over $L$.
]

*Weight criterion.* Over an algebraically closed field with trivial valuation the $F_l$ detect the null cone. If all vanish, take every threshold equal to one. Factor the resulting matrices by Smith reduction and remove the outer integral invertible factors. Reduce the inner factors. Every surviving coordinate of the resulting tensor has strictly positive weight for the intervening diagonal orders. Preserve these strict inequalities by rational approximation and clear denominators. The same support pattern is realized over the original field by the weak Nullstellensatz. Conversely such integer weights give a one-parameter degeneration to zero, so all the invariants vanish. For a point in the null cone this vanishing follows directly by evaluation at zero.

== Eliminating the internal coordinates

Root the tree. Let $N_e$ be the product of the physical dimensions on the side of $e$ away from the root. Temporarily take both incidence dimensions on $e$ to be $N_e$. Use the group $G=product_(e, x in e) GL(U_(x e))$, with one factor at every incidence. In addition to the independent vertex summands, take the independent summands
$ (⋀^h U_(x e))^* ⊗ (⋀^h U_(y e))^*, quad
 e=x y, quad 1<=h<=N_e. $
Substitute the exterior matrices $⋀^h D_e$ in these summands. This substitution is equivariant. If $F_l$ has degree $d_x$ at vertex $x$ and $m_(l e h)$ at $(e,h)$, scalar matrices imply
$ d_x=sum_h h m_(l e h)=d_y. $
The common positive degree is denoted $d_l$.

#lemma("3.2", [Elimination and compression])[
After the substitution, $F_l$ is a homogeneous integral polynomial $f_l (T)$ of degree $d_l$ in the contracted tensor alone. For real numbers $b_(e h)$ the inequalities
$ sum_(e,h) m_(l e h)b_(e h)<=v(f_l (T)) quad ( "all " l ) $ <minor-constraints>
are necessary and sufficient for an integral representation with $sigma_h (D_e)>=b_(e h)$ after valued extension. Minimal dimensions may be imposed.
]
#proof[
Represent $T$ with identity pairings. At every nonroot vertex the physical index and the child indices together identify the outgoing space, by the definition of $N_e$. Take this identification for the vertex array. The root tensor then consists of the original entries of $T$. Evaluation gives $f_l$. Over $QQ$ a generic representation can be put into this form. First set the pairings to identity, then use the invertible outgoing identifications successively from the leaves, compensating by inverse transpose changes at the parents. These open conditions hold at the representation just constructed. The equality of the two polynomial expressions therefore holds identically over $ZZ$, including at singular matrices.

Apply #result("3.1") to this representation with thresholds zero on vertices and $b_(e h)$ on the exterior matrices. The group action preserves both contraction and exterior substitution. This gives the required representation directly over $L$.

For compression, cut an edge and write its flattening as $U D_e V^"T"$. Use integral invertible column changes on $U,V$ to expose and delete redundant zero columns, deleting the corresponding rows or columns of the pairing. The surviving side matrices have independent columns, so the remaining pairing has rank $n_e$. Use Smith reduction and delete its zero directions. No other pairing changes, and no minor minimum decreases by Cauchy–Binet. Repeat over all edges. This deletion works from arbitrary incidence dimensions. Conversely a minimal representation pads with zeros to the chosen format, so all inequalities are necessary.
]

== The entropy formula

For probability lists $p,q$ use natural logarithms and the conventions
$ H(p)=-sum_j p_j log p_j, quad D(p||q)=sum_(p_j>0) p_j log(p_j\/q_j). $ <entropy-conventions>
A zero summand in the entropy contributes zero. The relative entropy is infinite if $p_j>0=q_j$ for some $j$. We repeatedly use the Gibbs inequality
$ H(p)-p dot u<=log sum_j exp(-u_j), $
with equality exactly when $p_j$ is proportional to $exp(-u_j)$. Substituting this normalized list for $q$ identifies the gap with $D(p||q)$.

We may add to the invariant list all flattening minors of size $h$ at each cut. Before substitution, contract each of the two components of the cut using the size-one pairings elsewhere, take the selected exterior minors on each side and pair them through the independent size-$h$ summand. This is invariant and gives the flattening minor by Cauchy–Binet.

For $T!=0$ retain only indices with $f_l (T)!=0$. Set
$ p^l_(e j)=frac(1,d_l) sum_(h>=j) m_(l e h), quad
 c_l=frac(v(f_l (T)),d_l), quad
 cal(P)_T=conv{(p^l,c_l)}_l. $
The $p^l_e$ are decreasing probability vectors with zeros beyond $n_e$, by evaluating on a padded minimal representation. Every active coordinate occurs by the added flattening minors. Denote the infimum in #result("A") by $F(T)$.

#prop("3.3", [Uniform polynomial formula])[
The infimum is attained after extension, is invariant under further extension, and equals
$ F(T)=max_((p,c) in cal(P)_T)(sum_e w_e H(p_e)-s c), quad
 H(p)=-sum_j p_j log p_j. $ <entropy>
The maximizing pair is unique. In every minimal optimizer,
$ p_(e j)=frac(exp(-s alpha_j (D_e)\/w_e),sum_i exp(-s alpha_i (D_e)\/w_e)). $ <gibbs>
]
#proof[
For real trial lists $d_e$ of lengths $n_e$ impose $sum_e p_e^l dot d_e<=c_l$ for every surviving index. By #result("3.2") with thresholds the corresponding prefix sums, a feasible trial is dominated in all prefixes by actual Smith lists. The bounds at higher sizes may be arbitrary. Sorting a trial increasingly can only decrease its prefixes, so #result("2.2") permits minimizing the sum of matrix costs over these linear inequalities. Actual ordered lists are feasible.

The Gibbs variational inequality gives the displayed entropy expression as a lower bound. At a maximizer every active probability is positive, since mixing in a missing coordinate gains entropy of order $-epsilon log epsilon$ against linear losses. Strict concavity in the probability tuple and $s>0$ give uniqueness. If the maximum is $M$, differentiate towards each generator to obtain
$ -sum_e w_e sum_j p^l_(e j) log p_(e j)-s c_l <= M. $
Consequently $d_(e j)=-(w_e\/s)log p_(e j)+k_e$ is feasible whenever $sum_e k_e=-M\/s$. Its total cost is $M$, proving attainment and equality. Equality in the Gibbs inequalities gives the last assertion. The formula uses only the valuations of fixed integer polynomials, so it is unchanged by extension.
]

== Interpolation of the matrix metrics <matrix-metrics>

Fix a tree with at least one edge and its physical spaces. Let the nonnegative edge lengths $w_e$ vary independently. On the projective space of tensors over a complete nonarchimedean field, possibly trivially valued, use the weight
$ phi_w (T)=F(T)\/s $
from #result("3.3"), evaluated in homogeneous coordinates over valued extensions. Allow zero edge lengths by continuity. Put $cal(H)_w (q)=sum_e (w_e\/s) H(q_e)$ for a tuple of probability vectors. The variation of $phi_w$ with $w$ is uniformly Lipschitz by the entropy formula.

On a segment $0<=t<=1$, a *Fubini–Study segment* has the form of a Fubini–Study weight with each $log a_i$ affine in $t$. A *plurisubharmonic segment* is a decreasing limit of a net of such segments #citekey("Reb"). It is maximal between two endpoints if it joins them and dominates all such segments bounded above by them at the endpoints.

#theorem("3.5", [Geodesic interpolation on a tree])[
For any two nonnegative length vectors $u,v$, the family
$ t mapsto phi_((1-t)u+t v) $
is the maximal plurisubharmonic segment between $phi_u$ and $phi_v$.

In particular for $sum_e w_e=1$ the weight $phi_w$ is obtained by successive geodesic interpolation of the matrix weights
$ T mapsto frac(1,s) log sum_j exp(-s alpha_j (M_e (T))) $
with barycentric coordinates $w_e$. Here $M_e$ is the flattening across $e$. The order of interpolation does not matter.
]

We first compute the sup norms on sections. Use the dimensions $N_e$ of #result("3.2"). In the network contraction $mu(A,z)$ let the vertices $A_x$ have independent entries and each edge pairing be diagonal with independent entries $z_(e j)$. For a form $P$ of degree $N$ write
$ P(mu(A,z))=sum_m C_m (P)(A) z^m, quad sum_j m_(e j)=N. $
Write $abs(C)_G$ for the largest absolute coefficient. Then
$ norm(P)_w &:=sup_(T!=0) abs(P(T)) exp(-N phi_w (T)) \
 &=max_m abs(C_m (P))_G exp(-N cal(H)_w (m\/N)), $ <section-norm>
where the supremum allows arbitrary valued extensions.

#proof(of: [the #link(<section-norm>)[norm formula]])[
For positive lengths put a minimizing representation in Smith coordinates and pad by zeros. The vertices are integral. On an edge divide the values $abs(z_(e j))^(s\/w_e)$ by their sum to obtain probabilities $q_j$. The contribution of a monomial on that edge after normalization is
$ product_j q_j^(w_e m_(e j)\/s)<=exp(-(N w_e\/s) H(m_e\/N)), $
with equality at $q=m_e\/N$. This proves the upper bound. Conversely give the vertex variables order zero and the diagonal variables orders realizing any strictly positive probabilities in the Gauss rule. No monomials cancel there. The network cost bounds $F$ from above by compression. Approximating the desired probabilities gives the reverse bound. Pass to zero lengths by uniform continuity.
]

#proof(of: [#result("3.5")])[
Divide the objective in #result("3.3") by $s$ and write the convex combination with coefficients $theta_l$. The expression to maximize is
$ cal(H)_w (sum_l theta_l p^l)+sum_l frac(theta_l,d_l) log abs(f_l (T)). $
Use zero contribution for an unused polynomial. Restricting the coefficients to multiples of $1\/k$ gives a Fubini–Study segment by clearing denominators and taking products of forms. The included coordinates have no common projective zero.

The approximation is uniform in $T$ and $t$. Indeed round $k theta_l$ to the adjacent integers with total $k$ and expectation $k theta_l$. Such rounding exists since the vertices of the box cut by the sum constraint are integral. No missing polynomial enters. Choose an outcome which does not decrease the linear term. The entropy error tends uniformly to zero by continuity on compact simplices. Passing to a subsequence and adding vanishing constants as in Section 2 makes the approximation decreasing.

By the #link(<section-norm>)[norm formula] $log norm(P)_w$ is convex in $w$. Hence a Fubini–Study segment below the two endpoints is below $phi_((1-t)u+t v)$ throughout, by applying convexity to each section separately. For a decreasing net with limit below the endpoints there, the same bounds hold eventually up to any fixed positive error by compactness of analytic projective space and continuity of the endpoint weights. This proves maximality.

*Contracting zero edges.* As a length decreases to zero its matrix cost decreases to $-s alpha_1$. We may take this limit inside the infimum over all representations, since both operations are infima and compression allows arbitrary incidence sizes. Normalize the pairing on a zero edge by removing a scalar of order $alpha_1$, transfer that scalar to any remaining edge and contract its two vertices integrally. This preserves the cost. Conversely the integral tensor at a merged vertex can be split by a coordinate identity on the inserted edge, by grouping the indices on each side. Thus zero length means contraction of the edge. If no positive length remains, removing the scalars gives the lower bound $-s nu(T)$ and an integral coordinate expansion of a primitive rescaling realizes it.

With one positive edge the value is therefore the matrix value by Smith reduction and #result("2.2"). This proves the last assertion by induction on the support of $w$.
]

== The noncrossing criterion <criterion>

Let $E$ be a nonempty finite family of distinct nontrivial bipartitions of a finite set of sites. Two cuts *cross* if all four intersections of their sides are nonempty. Fix a real-valued nonarchimedean field $K$, possibly trivially valued, $s>0$ and $w_e>0$ with $sum_e w_e=1$. We allow one-dimensional factors. Write $n_e$ for matrix rank on cut $e$ and use $R_e$ and $norm(P)_e$ from the #link(<roadmap>)[introduction]. Put $T_m=T^(⊠ m)$. For nonzero $T$ compare
$ U_w (T)&=sum_e w_e log R_e (T), \
 S_w (T)&=s I_w (T)=sup_(N>=1,P!=0) frac(s,N) log frac(abs(P(T)),product_e norm(P)_e^(w_e)), \
 D_w (T)&=sup_(a in RR^E) (limsup_(m arrow.r infinity) frac(log C(T_m;m a),m)-w dot a), $ <simplex-envelope>
where $P$ is a form of degree $N$ over $K$ and
$ C(T;a)=inf_(T=sum_e Y_e) sum_e exp(a_e) R_e (Y_e). $
All summands are over $K$. Only the section norms use valued extensions. The formula for $I_w$ gives the envelope of Fubini–Study families with affine section constants on the simplex and the matrix metrics as upper bounds at the vertices. Indeed each section satisfies the endpoint conditions, one may add small coordinate terms to avoid common zeros, and the bounds at the vertices determine the affine bound everywhere.

For an integer vector $r>=0$ let
$ X(r)={T:T=sum_e Y_e, space n_e (Y_e)<=r_e " for all " e}. $ <rank-locus>
This is the actual sum of the indicated determinantal cones. Fix independently an algebraically closed field $k$ and a nontrivially valued field $L$ with value group in $RR$.

#theorem("3.6", [The noncrossing criterion])[
For the fixed fields, weights and scale, the following statements are equivalent.
+ The cuts are pairwise noncrossing.
+ $D_w (T)=S_w (T)$ in all formats over $K$.
+ $S_w (T ⊠ T)=2 S_w (T)$ in all formats over $K$.
+ $S_w$ is additive on tensor products over $K$.
+ $D_w$ is additive on tensor products over $K$.
+ Every $X(r)$ in every format over $k$ is Zariski closed.
+ Every integral tensor in every $X(r)$ over $L$ admits integral summands satisfying the same bounds.

When these conditions hold, $D_w=S_w=Pi_(w,s)$ on the tree of the cuts. In the last two tests it suffices to take rank one on two cuts, zero elsewhere, with at most four binary sites and all other dimensions one.
]

The proof has three parts. We establish the geometric assertions for noncrossing cuts here. The #link(<binary-crossing>)[four-site construction] proves the converse for all seven statements. The positive direction for the two values and their product laws concludes after #result("6.2").

*From noncrossing cuts to a tree.* Orient the sides away from one site. They are nested or disjoint. Adjoin the full set as root, attach each side to its smallest strict superset by an edge of length $w_e$ and put each site at the smallest set containing it. Sites never separated are grouped. This is the compatible split construction #citekey("Bun").

The #link(<section-norm>)[norm formula] makes each log section norm convex in the lengths. Thus $I_w<=phi_w$. Conversely the approximations in #result("3.5") have section constants affine in all lengths, with endpoint errors tending uniformly to zero. Subtract these errors to get $I_w>=phi_w$. This argument is algebraic even for incomplete $K$, using the one-cut Gauss formula and the invariant forms over $K$. Hence $S_w=F$ from #result("3.3"). Sections 4–6 prove that $F$ is the largest local functional and equals $D_w$, by #result("6.1") and #result("6.2") with unit exponents. Those arguments are independent of the converse. The product law gives both additivity assertions and the square identity.

*Closedness of the rank locus.* At a leaf with incident edge $e$ choose a subspace of dimension $min(r_e,dim H)$ of its current physical space $H$. Pass to the quotient and merge the leaf with its neighbor. Repeat to the last vertex. Membership in $X(r)$ is equivalent to getting zero for some choices. In the forward direction include the leaf image of its assigned summand in the chosen subspace. Other ranks cannot increase. Conversely lift by linear sections in reverse order. Each discrepancy belongs to the discarded space on its cut and has rank at most its dimension.

The choices form a tower of Grassmann bundles with their universal quotients. Vanishing in the final quotient is closed and projection to tensor space is proper. For the singleton cuts of a star this is the Grassmannian proof for slice rank in #citekey("TS"), Corollary 2.

*Integral lifting.* Put $u=nu(T)$ and pad Smith lists by infinity. We show that the summands can be chosen so that each Smith order is at least the maximum of $u$ and its original value. Take zero summands if $T=0$. At a leaf use the integral row basis from Smith reduction of $Y_e$. Let $P$ project onto its $k'$ rows of orders below $u$. Replace $Y_e$ by
$ P T+(1-P)Y_e. $
All entries have order at least $u$. Beyond the first $k'$ positions no Smith order decreases. Indeed modulo entries of order greater than $b$, retain just the old rows of orders at most $b$ among the unprojected rows and the $k'$ new rows. A rank-$r$ approximation with this error forces at most $r$ orders to be at most $b$, by restricting to the corresponding Smith directions, dividing rows by their pivots and reducing.

The new remainder $(1-P)(T-Y_e)$ has order at least $u$. Its summands $(1-P)Y_f$ on other cuts have no smaller Smith orders by integral projection. Merge the leaf and continue. This proves the lifting assertion over every valued field.

== Two cuts and tensor powers <two-cuts>

For arbitrary $E$ let
$ J_w (T)=inf_(T=sum_i Z_i) sum_i exp U_w (Z_i), $
where the sum is finite with nonzero terms. The entry of least order gives $J_w (T)>=exp(-s nu(T))$. Multiplying decompositions gives submultiplicativity. For the noncrossing complex case see #citekey("VZ"), Corollary 6.12.

#theorem("3.7", [Regularization on two cuts])[
For any family and any nonzero $T$,
$ D_w (T)<=inf_(m>=1) frac(S_w (T_m),m)<=limsup_(m arrow.r infinity) frac(S_w (T_m),m)
 <=lim_(m arrow.r infinity) frac(log J_w (T_m),m)<=U_w (T). $
For two cuts, even if they cross,
$ D_w (T)=lim_(m arrow.r infinity) frac(S_w (T_m),m)=inf_(m>=1) frac(S_w (T_m),m)
 =inf_(m>=1) frac(log J_w (T_m),m). $ <two-cut-identity>
]
#proof[
*The general bounds.* The coefficient argument of #result("6.7") gives $D_w<=S_w$. It uses just the one-cut norm formula and linear algebra. For each fixed shift the limsup is unchanged on restricting to multiples of $m$. Indeed, to extend from the preceding multiple, tensor each term with $T_r$ for $0<=r<m$. The cost is multiplied by at most $max_e exp(r a_e)R_e (T)^r$. The normalized logs are bounded by the entry estimate and a one-cut decomposition. Consequently $D_w (T_m)=m D_w (T)$.

We claim $S_w (T)<=log J_w (T)$. For a fixed sum and a degree-$N$ form $P$ choose a coefficient of $P(sum_i t_i Z_i)$ of absolute value at least $abs(P(T))>0$, with counts $N p_i$. Omit zero counts by setting the corresponding variables to zero. Separately on each cut give the variables independent Gauss values $abs(t_i)^s=p_i\/R_e (Z_i)$. By matrix subadditivity $R_e (sum_i t_i Z_i)<=1$. Reading the chosen coefficient gives
$ frac(s,N) log frac(abs(P(T)),norm(P)_e)<=H(p)+sum_i p_i log R_e (Z_i). $
Average over the cuts and use the Gibbs inequality. Taking the infimum proves the claim. Submultiplicativity gives the limit for $J_w$ and identifies it with the infimum.

*Comparison for two cuts.* Write the weights as $p,1-p$ on $A,B$. Put
$ M(T)=sup_(u in RR) C(T;((1-p)u,-p u)). $
Let $d_A,d_B$ be the smaller side dimensions of the two matrices. We show
$ M(T)<=J_w (T)<=2 exp(1\/4)(1+log(d_A d_B)) M(T). $ <kj-bound>
For the first inequality assign each term to the cheaper cut. For the second use the discrete decomposition in the real interpolation method of Lions and Peetre, cf. #citekey("PS"), Section 5. Here we track the loss in terms of matrix dimensions.

Since $R_A<=d_A R_B$ and $R_B<=d_B R_A$, left of $-log d_A$ it is optimal to use only $A$, and right of $log d_B$ only $B$. Both direct choices give the corresponding endpoint cost as well. Take a grid $u_0=-log d_A<dots<u_k=log d_B$ of mesh at most one with $k<=1+log(d_A d_B)$. If both dimensions are one the estimate is immediate. At each point write $T=Y_i+Z_i$ with charged cost at most $M(T)+delta$, taking $Y_0=T$ and $Y_k=0$. The differences
$ Y_(i-1)-Y_i=Z_i-Z_(i-1) $
sum to $T$. Their $A$ and $B$ costs are bounded respectively by $2(M(T)+delta)$ times $exp(-(1-p)u_(i-1))$ and $exp(p u_i)$. Taking the geometric mean costs at most an extra factor $exp(p(1-p)(u_i-u_(i-1)))<=exp(1\/4)$. Sum and let $delta$ tend to zero.

On $T_m$ the factor in the #link(<kj-bound>)[comparison] grows only linearly. Divide the shift by $m$. It then ranges over a fixed compact interval, and the normalized log costs are $1$-Lipschitz there. Pass to a convergent subsequence of maximizing shifts. The limit of $log M(T_m)\/m$ therefore equals the supremum of the pointwise upper limits, namely $D_w (T)$ since a common shift cancels. The general bounds give the result.
]

This proves a limit after optimizing the shifts. It leaves open the existence of the limit at each prescribed shift for a general crossing pair.

== The obstruction on four sites <binary-crossing>

Choose one site in each intersection of a crossing pair, ordered so the cuts are $A=12 "|" 34$ and $B=13 "|" 24$. Use dimension two at these sites and one elsewhere. Let $a,b$ be the total weights of the cuts restricting to $A,B$ respectively and $c$ the total weight of those restricting to singletons. The wire $E_(i j)=e_0 ⊗ e_0+e_1 ⊗ e_1$ joins sites $i,j$. Put $W=E_14 ⊠ E_23$. Define
$ f(t)=H(1-3t\/4,t\/4,t\/4,t\/4), quad h=(c+2 sqrt(a^2+b^2))log 2. $

#prop("3.8", [Two binary wires])[
For each wire separately $D_w=S_w=U_w$. On their product,
$ D_w (W)&<=limsup_(m arrow.r infinity) frac(S_w (W_m),m)<= h \
 &<c log 2+max_(0<=t<=1)(a f(t)+b f(1-t))<=S_w (W) \
 &<= U_w (W)-min(a,b) log(4\/3), $
where $U_w (W)=(c+2(a+b)) log 2$.
]

#proof[
*A single wire.* At power $m$ view all summands as matrices on its two sites. Use shifts $-log R_e (E_(i j))$. On a separating cut the charged cost is $2^(-m)$ times the matrix cost. On every other cut it is the $s$-th power of the largest entry magnitude, at least as large as this scaled cost. Matrix subadditivity gives total cost at least one. Thus $D_w>=U_w$ and #result("3.7") gives equality.

*The pencil.* For binary words write $U=e_(00)$, $V=e_(11)$ and set
$ T_lambda=e_(1100)+e_(0011)+e_(1010)+lambda e_(0101). $
There is a polynomial identity over $ZZ$,
$ t T_lambda+t^2 (1-lambda)e_(1111)
 = (U+t V)_(12)(U+t V)_(34)-(U-t V)_(13)(U-t lambda V)_(24). $ <pencil>
Flipping the last two bits sends $T_1$ to $W$. Thus at $lambda=t=1$ we get an integral sum $W=Y_A+Y_B$ of rank one on the respective cuts. The same identity at $lambda=0$ will test closedness.

*Upper bound for one copy.* Pick a coefficient of $P(z Y_A+z' Y_B)$ of absolute value at least $abs(P(W))>0$, with relative exponents $x,1-x$. On $A$ give independent Gauss variables $z,z'$ orders $0,u>=0$. All entries are integral and all Smith orders after the first are at least $u$, by the rank-one approximation. Hence
$ frac(s,N) log frac(abs(P(W)),norm(P)_A)
 <=inf_(v>=0)(log(1+3exp(-v))+(1-x)v)
 =log 4-g(x), $
where $v=s u$. Here $g(x)=0$ for $x<=1\/4$, and $g(x)=x log(4x)+(1-x)log(4(1-x)\/3)$ otherwise, with $0 log 0=0$. On $B$ exchange $x$ and $1-x$. Convexity gives $g(x)+g(1-x)>=2g(1\/2)=log(4\/3)$. Use the direct bounds on the remaining cuts. Their ranks are two for singletons and one otherwise, with unit pivots.

*Lower bound for one copy.* Use $P=det_A^j det_B^k$ for the two flattening determinants, with $N=4(j+k)$ and $t=j\/(j+k)$. The value at $W$ is a unit. In the one-cut #link(<section-norm>)[norm formula] on $A$ each of the four diagonal letters occurs at least $j$ times, by the factor $det_A^j$. Thus every occurring entropy is at least $f(t)$ by concavity. On $B$ use $f(1-t)$. On each singleton the two counts are equal. Indeed either determinant transforms by the square of the determinant of a change on that site, applied to the two columns in the one-cut expansion. Coefficients are integral. The remaining scores are nonnegative. Take rational $t$ and then use continuity.

For $0<t<=1\/2$ concavity gives $f(t)>=2t f(1\/2)>3t log 2$, since $2^12>5^5$. Also $f(1-t)>=2log 2-3t^2\/2$ since its second derivative is $-3\/((1-t)(1+3t))>=-3$ and its first derivative vanishes at zero. Hence
$ f(t)^2+f(1-t)^2>4(log 2)^2 $
by $3 log 2>2$, and by symmetry throughout $0<t<1$. Choose the point where $f(t)\/f(1-t)=a\/b$.

*Upper bound on powers.* Retain only $A,B$ and normalize their weights to $p=a\/(a+b),1-p$. Denote the resulting scores by $D',S'$. Bounding all remaining cuts directly gives
$ S_w (W_m)<=m c log 2+(a+b)S'(W_m). $
By #result("3.7") we need only bound $D'(W)$. The integral shifted crossing theorem of #citekey("EG"), Section 4, gives splittings $W_m=Y+Z$ with $A$ and $B$ ranks of $Y,Z$ at exponential rates at most $x,y$ in base two whenever $x,y>0$ and $x^2+y^2=4$. More precisely, take dimension rates $1+eta$ for the two wires and shift $(x^2-2)(1+eta)^2$. Restrict to $2^m$ letters on each wire and then let $eta$ decrease to zero in the rate bound. Integrality bounds each Smith cost by the corresponding rank. See also the sharp ordinary two-cut trade-off in #citekey("ZRL"), Theorem 2.2.

For arbitrary shifts $u,v$ the upper log rate is at most
$ min(u+2 log 2, v+2 log 2, inf_(x,y) max(u+x log 2,v+y log 2)), $
by the two direct choices and the splittings on the open arc. If the two shifted scores agree somewhere on the closed arc, use that point by continuity and take their weighted mean. Otherwise the lower of the two scores stays lower on the entire arc. Use its direct choice at the endpoint where it is largest and bound it by the weighted mean there. In both cases the result is at most
$ p u+(1-p)v+2 sqrt(p^2+(1-p)^2) log 2 $
by Cauchy–Schwarz. This proves the upper bound after subtracting the mean shift.
]

The upper bound suffices for the criterion. In the full edition, #extra("res-12.1A")[Proposition 12.1A] supplies the matching lower bound $D_w (W)=h$ by plane functionals. The upper limit is then a limit by #result("3.7"). For a computation of the one-copy value, including its dependence on $v(2)$, see #extra("supp-2")[Supplement S2].

#proof(of: [the converse in #result("3.6")])[
The strict inequalities in #result("3.8") exclude equality and both product laws, since $U_w$ is additive. If the square identity held in every format we would have $S_w (W_(2^j))=2^j S_w (W)$ for every $j$, also impossible.

In the #link(<pencil>)[pencil] set $lambda=0$ and use rank bounds one on $A,B$, zero on all other cuts. The tensors $T_0+t e_(1111)$ with $t!=0$ belong to $X(r)$. We show that $T_0$ does not, over any field, denoted temporarily by $K$. After the flips its $A$-matrix is the swap $S$ with the column $01$ set to zero, of rank three. A decomposition would give $S=P ⊗ Q+R$ with $op("rank") R<=1$.

On inputs $x ⊗ e_0$ the image of $S$ is $e_0 ⊗ K^2$. If $P$ has rank at most one, the two terms must each contribute a line in this plane. The whole image of $P ⊗ Q$ then lies in the plane, as does that of $R$, a contradiction. Inputs $e_1 ⊗ y$ give the same conclusion for $Q$. Thus both matrices are invertible.

The image of $R$ must now be the line through $P e_0 ⊗ Q e_1$, by the missing column. From the outputs at $00$ and $11$ we get $P e_0 in K e_0$ and $Q e_1 in K e_1$. Thus the line is contained in the image of $S$, again impossible since $P ⊗ Q$ is invertible.

This proves nonclosedness over $k$. Over $L$ take any nonzero $t$ of positive order. An integral decomposition would reduce to the forbidden one over its residue field. This proves the last implication.
]

Keeping the assigned cuts is essential. Baily and Danelon #citekey("BDa"), Theorem 4.6, prove closedness for partition rank at most two in characteristic zero, allowing the choice of cuts to vary. Here $T_0$ has rank at most two on each singleton cut.

= Canonical lattices and the local optimality test <optimum>

To prove the forward direction of #result("3.6"), we must control what happens to minimizers under direct sums and products. We first show that the optimal internal lattices are unique up to scaling. We then give a test at each vertex which can be checked over the residue field.

== Minimal coordinates and uniqueness

Ye and Lim #citekey("YL") identify minimal dimensions in a tree factorization with the flattening ranks of one tensor. The closed loci in #result("3.6") impose a separate bound on each summand of a decomposition. For canonical forms under complex gauge transformations compare the Euclidean norm minimization of #citekey("AMN"). Here the variables are lattices on the incidences and we minimize a sum of costs of the pairings.

Any two minimal representations of the same nonzero tensor over a common field differ by changes of basis at the incidences. Indeed, contracting the component on one side of an edge and leaving the cut index open produces a basis of the image of the corresponding flattening. An incidence change modifies this one basis and cancels in all the others. Match all these bases. The flattenings now force the pairings, and the contractions incident to each vertex have left inverses, forcing its vertex tensor.

Fix such a representation. The variables are lattices $P_(x e) subset U_(x e)$. The constraints and costs are
$ A_x in H_x (O) ⊗ limits(⨂)_(e: x in e) P_(x e),
 quad L_(w_e)(D_e " on " P_(x e) times P_(y e)). $
Here $H_x (O)$ denotes the given coordinate lattice. All minima may be realized over a single algebraically closed extension with value group $RR$ by #result("3.1").

#prop("4.1", [Canonical lattices])[
At a minimum, $P_(x e)$ is the span of the contractions of $A_x$ against the coordinate covectors of $H_x$ and the dual lattices at all other incidences of $x$. Two minimizers in a common field with all real values differ exactly by the rescalings in #result("A").
]
#proof[
The span is full by minimality and free by Smith reduction. It is the smallest feasible choice with the other variables fixed. A proper shrinking weakly increases every Smith prefix of the pairing and strictly increases the determinant order, hence strictly decreases cost by #result("2.2").

Interpolate between minimizers. Feasibility persists entrywise. By #result("2.3") equality in convexity holds on every edge. The lattice at a leaf is fixed by the span assertion. Across an edge, homothety on one side forces homothety on the other. At a vertex, once all but one of the incidences are determined up to scaling, the span assertion fixes the last with the opposite total shift. Proceed from the leaves to a root. The same assertion at the root forces the sum of its shifts to vanish. Conversely such scalings preserve feasibility and total cost.
]

Integral physical restrictions preserve feasibility, followed by compression if a rank drops. Subdivision of an edge with lengths $u,w$ and a trivial physical factor leaves $F$ unchanged. In Smith bases divide each order in the proportion $u:w$ by splitting the scalar into two factors and insert an identity. The converse follows from #result("2.2") by composing through the integral tensor at the new vertex. An unused leaf has rank one on its edge. Delete it by absorbing the leaf's integral scalar into the neighboring vertex and the edge scalar into a remaining incident pairing. Conversely insert a unit leaf and edge. If no edge remains, the minimum is the one-site value by extracting a scalar of least entry order. Thus $F$ is consistent on common refinements.

== The direct sum law

#lemma("4.2", [Summation on a subset])[
The cost $F$ satisfies the direct sum law of #result("2.1") for every allowed summation set.
]
#proof[
Take two nonzero summands and work on the hull of the summation set. The one-site case is immediate. Every edge now separates two nonempty sets of labels, so its rank is the sum of the two ranks. Use the sums of the two vertex arrays in separate incidence blocks, with separate physical blocks only at marked sites, and block diagonal pairings. This is a minimal representation.

Let $W=sum_e w_e$ and $F_i$ be the two minima. In summand $i$ arrange that edge $e$ costs $w_e F_i\/W$. Indeed the rescalings in #result("4.1") transfer arbitrary cost between adjacent edges, and the edge adjacency graph is connected. The matrix sum law gives the upper bound $W log (exp(F_1\/W)+exp(F_2\/W))$.

Consider any optimizer in the fixed block representation. Choose a unit $u$ with $u-1$ a unit, extending the field if necessary. On a path joining two marked vertices, act by $u$ on the first summand at the starting incidence of each oriented edge and by $u^(-1)$ on its ending incidence. Pairings are preserved. The changes cancel on internal vertex tensors and are compensated at the ends by integral changes on the marked physical blocks. The new lattices are therefore optimal. Uniqueness up to homothety and equality of determinant orders imply actual equality. Since every edge is on such a path, subtraction of the identity and division by a unit show that all lattices are stable under the block projections.

Each block is feasible for its own summand. If its edge costs are $b_(i e)$, weighted Hölder gives
$ sum_e w_e log sum_i exp(b_(i e)\/w_e) >= W log sum_i exp((sum_e b_(i e))\/W). $
This gives the reverse bound. Zero summands are immaterial by restriction in both directions. Induction proves the assertion.
]

*Why extend the value group?* Over a trivially valued field take three sites on a path with both lengths $1\/2$. In coordinate bases put
$ T=e_1 ⊗ (f_1 ⊗ g_1+f_2 ⊗ g_2)+e_2 ⊗ f_3 ⊗ g_3. $
By #result("4.2") its cost is $log (1+sqrt(2))$, from a wire and a single term. Over any algebraic extension all finite orders remain zero. The two cut ranks are two and three, so every minimal representation there costs $log sqrt(6)>log (1+sqrt(2))$. To attain the minimum put diagonal orders $(0,d)$ and $(0,0,-d)$ on the two edges with $d=log(2)\/(4s)$. Use reciprocal scalars on the last letters and the indicated coefficients at the middle vertex.

== Filtrations at a vertex

Diagonalize each edge pairing by integral bases and order its Smith entries increasingly. Use the #link(<gibbs>)[Gibbs vector] $p$ of this pairing at both ends. Denote by $F_h$ the span of the first $h$ dual coordinates whenever $Delta p_h=p_h-p_(h+1)>0$, putting the next probability after the last equal to zero. These are flags in the duals of the incidence spaces over the algebraic closure of the residue field.

Consider a vertex reduction $z in H ⊗ limits(⨂)_i V_i$. The factor $H$ is passive and each $V_i$ has the data just defined. Choose arbitrary bases of the $V_i$ and assign real weights $q_(i j)$ to their vectors. Let $nu_q (z)$ be the smallest sum of active weights over the nonzero coefficients of $z$. On one leg put
$ m_h (q)=max_J sum_(j in J) q_j, quad M_p (q)=sum_h Delta p_h m_h (q), $
where $J$ ranges over the nonzero $h$-column minors of a row basis of $F_h$ in test coordinates. Terms of zero gap are omitted.

Both quantities depend only on the descending test filtrations, whose spaces at level $l$ are the spans of vectors of weight at least $l$. For the tensor this follows from the filtration on a tensor product, obtained by adding levels. For $m_h$ the greedy choice of independent columns in decreasing weight order achieves the rank of restriction of $F_h$ to every filtration space. Any two flags on a space admit a common splitting basis, obtained by lifting bases of their successive intersection quotients. Apply this to the test filtration and the annihilators of the prescribed flag. In that basis $M_p (q)=p dot q$ with coordinates in flag order. Thus
$ nu_q (z)<=sum_i M_(p_i)(q_i) quad "for every test" $ <flag-test>
is equivalent to the following support condition. In every system of bases adapted to the prescribed dual flags, the support admits a probability distribution with the specified active marginals. This follows by separating the tuple of marginals from the convex hull of the indicator tuples of support entries.

#prop("4.3", [Local criterion])[
An integral minimal representation in Smith coordinates is minimizing if and only if every vertex reduction is nonzero and passes the displayed test.
]
#proof[
A positive vertex content can be divided out onto an edge, strictly decreasing the total cost. Assume all contents are zero. Lift test bases to integral invertible changes. Apply diagonal scalings of orders $u q_(i j)$ on the active coordinates of the vertex arrays and the inverse scalings on the pairings. The right derivative at $u=0$ of the content at a vertex is $nu_q (z)$. With fractional vertices allowed temporarily, the cost of restoring integrality is accounted for by subtracting $s$ times the sum of the new contents, by transferring each to an incident edge.

At a positive gap the exterior matrix of order $h$ divided by a scalar of its minimum order reduces to a nonzero multiple of the product of the two first $h$-fold dual wedges. This follows from the strict gap in the Smith orders, including the full-size case. Hence in the test bases the derivative of $sigma_h$ is minus the sum of the two maxima $m_h$. The derivatives of the matrix value in the individual orders are $-s p_j$. Summation by parts weights the prefix derivatives by $-s Delta p_h$, so the derivative of the total adjusted cost is
$ s sum_x (sum_(i " at " x) M_(p_i)(q_i)-nu_(q_x)(z_x)). $
Testing one vertex at a time proves necessity.

For sufficiency compare with any other minimal representation after extension. Factor each incidence change by Smith reduction and discard the outer integral invertible factors. Interpolate the orders of the diagonal factors in the remaining test bases. Edge costs are convex by #result("2.3") and negative contents are convex as maxima of affine functions. The initial derivative is nonnegative, and at the endpoint the adjusted cost is at most the competing cost. This proves sufficiency. The test persists on extending the algebraically closed residue field since any violating support and minor pattern would already exist by the weak Nullstellensatz.
]

= Products with prescribed flags <products>

The difficulty in taking a product is that a flag-adapted basis of the result can mix the two factors. To specify the flag on a tensor product of active spaces, sort the pairwise products $p_j p'_k$ in decreasing order. The dual flag down to a level $l$ is the sum of $F_h ⊗ F'_(h')$ over prescribed steps with $p_h p'_(h')>=l$. In adapted bases this is the span of the qualifying coordinate pairs, including all ties.

#theorem("5.1", [Product of the local tests])[
Over an algebraically closed field in any characteristic, if two nonzero tensors satisfy the test of #result("4.3") with strictly positive probabilities, their grouped product satisfies the test with the product flags. The respective active dimensions and the passive spaces may differ.
]

Over $CC$ this follows from Borel scaling #citekey("BFG"), Section 2.5. For rational probabilities the shifted tensor in the proof of #result("5.2") is outside the null cone exactly when the prescribed diagonal marginals occur in a limit of normalized lower triangular translates. Reverse the coordinate order in that reference. Tensor the two sequences of translates. They remain triangular in decreasing product order with lexicographic tie-breaking, and the marginals tensor. For other algebraically closed fields of characteristic zero embed the finitely generated coefficient field in $CC$ and transfer the support patterns by the weak Nullstellensatz.

In arbitrary characteristic Barez #citekey("Ba"), Theorem A and Lemmas 4.1 and 5.2, proves the uniform case and treats block marginals and additional flags for balanced initial tensors. Here we require the support condition in *every* basis adapted to the prescribed dual flags. For example the matrix with rows $(1,1),(1,0)$ admits row and column probabilities $(2\/3,1\/3),(3\/4,1\/4)$ in all singleton block bases. Subtract the first row from the second and the first column from the second. These flag-preserving changes leave diagonal support, which requires equal marginals.

Yan and Gan #citekey("YG"), Section 3, use precisely these flags. Their Lemma 3.1 gives prefix minors with counts $N p_j+O(1)$. Their two-factor argument in Lemma 4.1 applies the column alternations separately. This suffices for the product proof below. Project to the word counts detected by the forms. The dimension bound there gives the required probability mass in #result("5.4") since all those words have the same probability. A passive factor just supplies coefficient vectors and one may take coordinates on its slots. We include the argument with exact counts on divisible powers, giving a direct coefficient proof of the bounded auxiliary construction in #citekey("Ba"), Lemma 2.1.

*Reduction to rational probabilities.* It suffices to prove the assertion for rational lists. In fixed flag-adapted coordinates only finitely many support patterns can occur as the bases vary. By the support formulation the feasible probabilities in the given chambers are cut out by rational polyhedra. Impose the existing ties and approximate by rational feasible tuples preserving the strict gaps. On the products pass to a subsequence with a fixed ordering. The extra flag steps at ties in the limit have coefficients tending to zero in every fixed test. The claimed inequality passes to the limit.

== Multilinear tests

A prefix determinant of height $h$ on $h$ vectors uses their first $h$ coordinates in prescribed flag order.

#lemma("5.2", [Determinant evaluation])[
Let $z$ satisfy the local test at rational probabilities. For all multiples $N$ of a fixed positive integer, $z^(⊗ N)$ has a nonzero evaluation by a product of forms, one for the passive space and one for each active space. Each active form is a product of prefix determinants on disjoint slots and a multilinear form on a bounded number of other slots. In every word used on that leg the count of letter $j$ is exactly $N p_j$. The determinant columns alone use it $N p_j+O(1)$ times.
]

We first prove the lifting step. In the next lemma the action on forms is by substitution $L(g u)$. A diagonal weight $lambda$ means multiplication by the monomial in the diagonal entries with those exponents.

#lemma("5.3", [Lifting with a bounded number of auxiliary vectors])[
Let $G=product_i GL(V_i)$, let $E$ be a rational finite-dimensional $G$-module, and let $R subset.eq E$ be a submodule with invariant linear form $f$. In positive characteristic there are fixed auxiliary vector slots on each leg and a product $B_0$ of prefix determinants on them such that, for every $m>=0$, a multilinear form $B_m$ on $m$ arguments in $E$ and those same slots has the following two properties.
+ It transforms under lower triangular substitutions by the diagonal character of $B_0$.
+ Its restriction to the $m$ arguments in $R$ is $f^(⊗ m) ⊗ B_0$.
]
#proof[
Take a linear extension $L$ of $f$ of weight zero by retaining that diagonal weight component. Let $Q$ be a power of the characteristic so large that every prefix sum on every leg of every weight on forms on $E$ is less than $Q$. In dimension $n$ use $Q-1$ copies of each prefix determinant of height $1,dots,n-1$, on disjoint slots. Their product on all legs is $B_0$. Its character on this leg has $lambda_j=(Q-1)(n-j)$.

Let $U$ be unit lower triangular with independent variables $X_(i j)$ below the diagonal, independently on each leg, and let $w$ reverse each basis. Write $[tau]$ for extraction of the coefficient of the product of all variables to power $Q-1$. We claim
$ [tau] B_0 (w U y)=c B_0 (y), quad c=plus.minus 1. $
Up to row reversal each determinant in the left side is the bottom $h$-row determinant of $U Y$ for an $n times h$ matrix of auxiliary vectors $Y$. Expand it by rows, choosing column $j_i$ of $U$ in row $n-h+i$ for $1<=i<=h$. Its coefficient is the corresponding row determinant of $Y$, so only injections contribute. The total degree required forces every chosen entry of $U$ to be strictly below the diagonal.

The choices $j_i=i$ use every strict lower entry exactly $Q-1$ times. If some choices differ, take a largest such height $h$ on that leg. Some $j_i>i$ by injectivity. Its entry lies on a subdiagonal of gap strictly less than $n-h$, where all required copies have already been used by taller minors. The coefficient is therefore the product of the original top minors up to the row reversal signs.

For a new argument $u$ and all the old arguments $y$ set
$ B_(m+1)(u,y)=c^(-1)[tau] L(w U u) B_m (w U y). $
Restriction to $R$ in all the required arguments gives the asserted value by induction. To verify the character, a diagonal substitution on the right reverses the diagonal at the left and replaces $X_(i j)$ by $X_(i j)t_j\/t_i$. At coordinate $j$ the resulting exponent is
$ lambda_(n+1-j)+(Q-1)((n-j)-(j-1))=lambda_j. $

Substitute a lower shear $I+t E_(i j)$ on the right, $i>j$. This adds $t$ to $X_(i j)$ and $t X_(k i)$ to $X_(k j)$ for $k>i$. Modulo $t^Q$, all $Q$th powers are fixed by Frobenius. A monomial divisible by such a power still cannot contribute. Of the remaining monomials only the target can reach its total degree, and its coefficient is unchanged because the increments are independent of the changed variables. Thus the translated form agrees with the original modulo $t^Q$.

No term of degree $l>=Q$ in $t$ can occur. Such a coefficient would have weight $lambda+l(e_j-e_i)$ in the span of translates of $L ⊗ B_m$. Every weight of the translate span of $B_m$ has prefix sums bounded above by those of $lambda$. Indeed on a dense open set a translating matrix is lower times upper triangular. By diagonal conjugation the degree-$l$ term of an upper shear with indices $i<j$ transfers $l$ units of weight from $i$ to $j$. This holds for rational modules since restriction to a unipotent one-parameter group is polynomial. Coefficients lie in the translate span by interpolation over the infinite field. The choice of $Q$ for the first factor now excludes the required prefix sum at $j$. The form is invariant under every lower shear, completing the induction.
]

#proof(of: [#result("5.2")])[
Let $D$ clear the denominators. Write $f_(i h)$ for the wedge of the first $h$ dual coordinates at a positive gap. Form the single vector
$ x=z^(⊗ D) ⊗ limits(⨂)_(i,h) f_(i h)^(⊗ D Delta p_(i h)) $
in a representation $X$ of $G$. Its minimum weight in any diagonal test after arbitrary basis changes is $D(nu_q (z)-sum_i M_(p_i)(q_i))$. Indeed each dual wedge contributes minus a maximum. The null cone argument of #result("3.1") gives a homogeneous invariant polynomial $P$ of some degree $d>0$ nonzero at $x$.

On $E=X^(⊗ d)$ the polynomial gives an invariant linear form on the span $R$ of $u^(⊗ d)$ by assigning the value $P(u)$. For well-definedness, represent each monomial by one ordering of its factors and restrict the resulting linear form. In characteristic zero symmetrize by averaging over all permutations and take tensor powers. In positive characteristic use #result("5.3"). In either case we have nonzero evaluation on $m$ copies of $x^(⊗ d)$ with suitable auxiliary inputs. In characteristic zero there are no auxiliary slots and $lambda=0$.

Fix all dual wedges but keep the $N=m d D$ original vector slots and all auxiliary vector slots variable. The lower triangular character on each leg is now $mu_j=lambda_j+N p_j$, since each fixed dual wedge removes the inverse character of its prefix. We justify that a multilinear form with this character is spanned by products of prefix determinants with diagram of row lengths $mu_j$.

For a nonzero such form the diagonal weights are its row degrees. They are weakly decreasing. Indeed for adjacent rows $x,y$ of degrees $a,b$ the shear identity gives
$ P(x+t y,y)=P(x+t y,-x\/t)=(-t)^(-b)P(x+t y,x). $
If $a<b$ the last expression has only negative powers, which is impossible. Now filter the space of forms by requiring vanishing on $e_j$ in the last slot for $j>i$. Evaluation there at $e_i$ embeds the successive quotient into forms of character $mu-e_i$ on one fewer slot. Indeed a lower triangular matrix sends $e_i$ to a diagonal multiple plus later coordinates. Induction by removing a corner bounds the dimension by the number of standard tableaux of shape $mu$. Each such tableau gives a product of determinants by placing slots in its columns. The lexicographically first word of row indices has coefficient one and records the row of each entry. It determines the tableau because rows increase. These products therefore give a basis in every characteristic.

Evaluate each auxiliary prefix determinant of $B_0$ on the corresponding first basis vectors. Thus $B_0=1$ and the auxiliary slots use exactly $lambda_j$ occurrences of letter $j$. Expand independently in the determinant bases on each leg and in coordinates on passive slots. Expand also the boundedly many columns meeting auxiliary slots, each of bounded height. Every surviving word now has counts $mu_j-lambda_j=N p_j$. Some product has nonzero evaluation.
]

== A lower bound from permutations

For a probability vector $r$ sorted decreasingly give a subspace $U$ the mass
$ mu_r (U)=sum_h Delta r_h dim "pr"_(<=h) U. $
Here the projection keeps the first $h$ coordinates. This is the largest total probability of a set of coordinates restricting to a basis of $U^*$.

#lemma("5.4", [Permutation bound])[
On $V^(⊗ N) ⊗ V'^(⊗ N)$ use the ordered coordinate probabilities $r=p^(⊗ N) ⊗ p'^(⊗ N)$. Suppose $U$ is invariant under $S_N times S_N$ permuting the two families separately. If a product of the two forms in #result("5.2") on this leg is nonzero on $U$, then $mu_r (U)>=N^(-C)$ for all sufficiently large $N$, with $C$ independent of $N$.
]
#proof[
Fix coordinate words in the exceptional slots on which the remaining evaluation is nonzero. In each family also project to words of counts $l_j$ equal to the row counts of the remaining determinant columns. Only such words contribute. These projections preserve invariance under permutations of the remaining slots. Every selected coordinate has probability $exp(-N(H(p)+H(p'))+O(1))$ since $l_j=N p_j+O(1)$ and the analogous assertion holds in the second family.

Apply the signed sum of permutations in each column, without division. Repeated letters cancel in every characteristic. With the given counts, distinct letters in each column force every column to use $1$, then each column of height at least two to use $2$, and so on. The resulting vector is a nonzero multiple of the product of alternating columns, since its ordered coefficient is the nonzero determinant evaluation.

Permuting the slots gives at least the product of the two standard tableau counts in dimension, by the first-word argument above. For a diagram with $n$ rows and $m=sum l_j$ boxes its tableau count lies between $m! \/ product_j (l_j+n)!$ and $m! \/ product_j l_j!$ by the hook-length formula #citekey("GNW"). For fixed $n$ this is $exp(N H(p)+O(log N))$ by Stirling's formula. Use both estimates and extend independent selected coordinates to a coordinate basis on $U$. This proves the lower bound.
]

#proof(of: [#result("5.1")])[
Suppose the product $Z$ fails the test. In bases splitting the test and prescribed flags there are weights with least support sum nonnegative and with
$ sum_j r_(i j) exp(q_(i j))<=theta<1 $
on every grouped leg, where $r_i$ are the grouped probabilities. Indeed the least support sum exceeds the sum of the means. Shift each mean to a slightly negative number while keeping support sums nonnegative. Multiply all weights by a sufficiently small positive number and differentiate at zero.

On $Z^(⊗ N)$ write $u_i=r_i^(⊗ N)$, ordered with its product flag. In product bases the added weights give nonnegative support sums and mean exponentials at most $theta^N$. Among all filtrations with nonnegative support sums minimize
$ J(q)=sum_i M_(u_i)(exp q_i). $
This has a unique minimizing filtration. Every active flattening has full rank, since weight one on a proper occupied subspace and zero on a complement would violate the original test with positive probabilities. Ranks multiply. On the sublevel $J<=b$ for $b$ active legs, all weights are bounded above by positivity, and bounded below by the support constraints because every coordinate occurs. Finitely many supports in flag-adapted bases suffice for attainment. Split two candidate filtrations simultaneously on each leg. Their midpoint is feasible, and each term of $J$ is a positive combination of maxima of sums of exponentials. The full-size term has positive coefficient and is strictly convex. This proves uniqueness.

The two symmetric groups permuting the copies of the original tensors independently preserve the product flags and the tensor, including its passive slots. Thus on every leg the subspace $U_i$ of minimizing weights at least zero is invariant under both groups. In the greedy calculation of $m_h$, columns of nonnegative weight come first. They contribute $dim "pr"_(<=h) U_i$ independent columns, each of exponential weight at least one. Thus
$ mu_(u_i)(U_i)<= M_(u_i)(exp q_i)<= b theta^N. $
Every support entry has a nonnegative weight on some leg. Hence the tensor is a sum of tensors having at least one leg in the corresponding $U_i$. For arbitrarily large $N$ divisible by both required integers in #result("5.2"), the product of the two determinant evaluations is nonzero. Some active product form must be nonzero on $U_i$. This contradicts #result("5.4").
]

Taking the product of two minimal minimizing representations now preserves optimality. Cut ranks multiply, the Smith orders on each pairing are pairwise sums, and their probabilities and flags are exactly the product ones. Apply #result("5.1") to the reductions and then #result("4.3"). Since matrix costs add under products, this completes the proof that $F$ is a local functional.

== Reduction to one finite place

There is a second proof of #result("5.1") in positive characteristic. It uses only Sections 2–4 and the product theorem of Yan and Gan #citekey("YG"), Theorem 1.1 and Section 4.2.

#prop("5.5", [Squares on stars])[
Fix a prime $ell$. The following are equivalent for the lattice minimum $F$.
+ #result("5.1") holds in characteristic $ell$.
+ $F$ adds on products on all trees in residue characteristic $ell$.
+ $F(X ⊠ X)=2 F(X)$ over $QQ_ell$, $v(ell)=1$, on stars with all indices at the leaves, one or more unit arms and one further arm of length $s^2$, for each scale $s=1\/n$ with $n$ a positive integer.
]
#proof[
By #result("4.3") the first implies the second, which implies the third. Assume the third. By #result("4.2"), $G=exp(F\/W)$ adds on full direct sums. Expand the square of $X ⊕ Y$ to get multiplicativity of $G$ on these stars.

This extends to finite unramified extensions $E$. Indeed the direct sum of all conjugates of $X$ descends integrally. On each leg take the basis on the summand labels with columns $(sigma u_j)_sigma$, over the Galois group, where $u_j$ lift a residue field basis. The matrix is invertible on reduction by separability and the columns are fixed by the semilinear permutation of labels. Apply multiplicativity to the descended sums for $X,Y$. Every term in the expansion satisfies the upper bound by tensoring representations. Equality of the sums forces equality term by term.

A counterexample to #result("5.1") would exist in this characteristic over $overline(bb(F)_ell)$ by quantifier elimination for algebraically closed fields. Indeed with fixed probabilities only finitely many support patterns are tested. Lift both tensors integrally in adapted coordinates to such an $E$ with sufficiently large residue field. Use each lift as center, the passive space at the center, identity leaves and diagonal orders $-n log p_(i j)$ on the unit arms, allowing real orders. These representations have cost zero and are optimal by #result("4.3"). The active ranks are full by positivity.

Along a subsequence all orders in both inputs are within $o(1)$ of integers. Take unbounded differences of indices along a subsequence on which the orders converge modulo one. Round, using powers of $ell$ over $E$. Changing orders by at most $epsilon$ costs at most $s epsilon$ per leg by integral restriction after scalar shifts in both directions. Moving the passive space of dimension $d$ to the extra leaf changes $F$ by at most $s^2 log d$ by #result("3.3") and zero-edge contraction. Apply the product law over $E$ and undo both changes on each input and on the product. Thus the original product has minimum $o(s)$.

But failure gives adapted product coordinates and weights $q$ with nonnegative support sums and $sum_(i j) r_(i j) q_(i j)<0$ for the product probabilities $r$. Lift these changes $C$ over $E$ in block lower triangular form. For the corresponding diagonal $D$, $D C D^(-1)$ is integrally invertible since $C_(i j)!=0$ implies $v(D_i)>=v(D_j)$. Thus we may use the changed center keeping $D$. Coefficients vanishing on reduction have order at least one. Adding orders $u q$ at the center and subtracting them on the edges keeps the center integral for fixed sufficiently small $u>0$. This gives cost
$ sum_i log sum_j r_(i j) exp(s u q_(i j))=s u sum_(i j) r_(i j) q_(i j)+O(s^2), $
contradicting the minimum $o(s)$.
]

To apply #citekey("YG") take $theta=w\/W$, $lambda=s\/W$. On these stars $F=W L_v$ in their notation. Indeed Smith reduction makes the leaves coordinate identities in integral physical bases $B$ after absorbing integral factors into the edges and padding. A center is integral precisely when $sum_i d_(i j_i)<=v((B X)_j)$ for the diagonal orders $d$. For fixed $B$ the infimum of the sum of edge costs is
$ max_P (sum_i w_i H(P_i)-s bb(E)_P v((B X)_j)) $
over laws on the support of $B X$. Indeed in convex duality strict feasibility holds for sufficiently negative orders. The multipliers divided by $s$ must sum to one by translation on one leg, and log-sum-exp gives the marginal entropies. Take the infimum over $B$. Rounding orders down to rationals allows the algebraic closure by quantifier elimination #citekey("Mar"). Thus their product law supplies the third condition.

= Rank growth and arithmetic heights <rigidity>

We have proved the local rules for the lattice minimum $F$. We next show that it dominates every local functional and that the original field suffices for the rank formula. The second half of the section asks what information is retained by the polynomial orders before we maximize entropy.

== Descent of the upper bound

For nonzero $Y$ in a fixed format of positive width $W$ put
$ B(Y)=sum_e w_e log n_e (Y)-s nu(Y), quad
 Z(T)=inf_(T=sum_j Y_j) sum_j exp(B(Y_j)\/W), $
using ordinary sums of nonzero tensors over the original field.

#prop("6.1", [Rank formula])[
For $T!=0$,
$ F(T)=lim_(N arrow.r infinity) frac(W,N) log Z(T^(⊠ N)). $
More precisely, $T^(⊠ N)$ is an ordinary sum of polynomially many $Y$ over the original field with $B(Y)<=N F(T)+O(1)$. The bounds can be taken uniform for bounded total tree length at fixed scale, field and format. In particular $F$ is largest among local functionals. Even if one restricts the available sites to the given list, omitting the junctions, it is largest under the additional bound $f<=B$.
]
#proof[
By #result("3.3"), $F<=B$. The entropy on each edge is at most the log rank, and the order of an integral polynomial divided by its degree is at least the minimum entry order. The product rule and subadditivity under ordinary addition give every functional satisfying $f<=B$ the upper bound $W log Z(T^(⊠ N))\/N$.

When all vertices are available the bound $B$ is automatic. Remove a scalar of order $nu(Y)$. Root the tree and intersect each image of the flattening on the child side with its coordinate lattice. This is a direct summand by Smith reduction. Each parent image lies in the tensor product of the local physical space with the child images, by partial contraction. Use bases of their intersections and integral left inverses to write the parent basis vectors in integral coordinates. At the root do this with the scaled tensor itself. The resulting representation uses identity wires of sizes $n_e$ and integral maps at the vertices.

*Approximating the optimum.* For nontrivial valuation let $K_0$ be the completion. For trivial valuation use $K_0=K((z))$ with $v(z)=1\/N$. Put $P=K_0$, except for nontrivial discrete valuation on $K$, when we adjoin an $N$th root of a uniformizer to obtain $P$. We can approximate any order from below within $O(1\/N)$ in $P$.

Round down the individual orders in an optimum by this amount and use the resulting prefix thresholds in #result("3.2"). Its polynomial inequalities persist. Thus a minimal representation over a valued extension of $P$ meets the thresholds. It has cost at most $F(T)+O(1\/N)$ by #result("2.2"). All the feasibility conditions are polynomial equations and valuation comparisons with parameters in $P$. They hold in an algebraic closure of $P$ by quantifier elimination #citekey("Mar"), Theorem 4.4, since the quantifier-free conditions agree on $P$.

In fixed format the solution can be taken over an extension of $P$ of bounded degree. Otherwise take a sequence with required degrees tending to infinity. In a nonprincipal ultraproduct of the algebraic closures the system is soluble. By the same quantifier elimination it is soluble in the relative algebraic closure of the ultraproduct of the ground fields there. Each coordinate therefore satisfies a monic equation of fixed degree over that ultraproduct. Transfer these finitely many equations together with feasibility back to the sequence, contradicting the required degrees. Both ultraproduct fields in the quantifier elimination step have nontrivial valuation.

*Expansion.* Thus the representation uses a field $L$ of degree $O(N)$ over $K_0$. Diagonalize and take the $N$th power. At each edge group words by letter counts. On a class of size $M_e$ the pairing is a scalar times an identity. For each tuple of classes let $d$ be the product of these scalars. Retaining its term in the expanded exponential sums gives
$ sum_e w_e log M_e-s v(d)<=N F(T)+O(1). $
There are polynomially many tuples.

Choose an integral $K_0$-basis of $L$ containing one such that the coordinates of every $x$ have orders at least $v(x)-C$ for a uniform $C$. Here integral means each basis element has nonnegative order. To see uniformity, start at one. At step $j$ choose a representative of a new nonzero coset modulo the preceding span within $2^(-j)$ of the supremal order. The span is closed by completeness and induction. Rescale by ground scalars to put the order between zero and a fixed positive bound $b$, using a positive ground order at most $b$. Removing the last component of any vector then decreases its order by at most $2^(-j)$, by the choice of representative. This gives $C=b+1$ by back substitution.

Expand each grouped vertex array in this basis and project to the coefficient of one, fixing $T^(⊠ N)$. There are polynomially many resulting terms since the tree is fixed. Each has the same edge sizes, vertex orders at least $-C$ and scalar order at least $v(d)-C$, by integrality of the products of basis elements.

In the nontrivial case approximate the scalars and vertices by elements of $K$ respecting these bounds. For fixed $N$ one error tensor of arbitrarily high order suffices. In the trivial case take the constant coefficient in $z$. Here $F(T)$ is bounded by the rank estimate, so $v(d)$ is bounded below by $-O(N)$ and all negative powers have magnitude $O(N^2)$. Only polynomially many tuples can contribute, and a contribution requires $v(d)<=O(1)$. In both cases this gives the promised rank bounds over $K$. Summing proves the limit.
]

In particular over $CC$ at trivial valuation $exp(F\/W)$ is the upper quantum functional of the weighted tree cuts by #citekey("VZ"), Theorem 1.9. The decomposition bound above uses only ordinary sums and therefore applies also to separate-party spectral points under the rank bound.

== Partition rank along tree cuts

We now give a decomposition problem over the original field equivalent to the family of lattice minima. Keep the tree fixed and vary its positive lengths $w_e$. Write $Pi_(w,s)$ for #result("A") and $M_e (Y)$ for the matrix obtained by flattening $Y$ across edge $e$. Assume there are $m>=1$ edges.

For $xi_e>0$ and real shifts $a_e$ define
$ C_(s,xi)(T;a)=inf_(T=sum_e Y_e) sum_e exp(a_e) (sum_j exp(-s xi_e alpha_j (M_e (Y_e))))^(1\/xi_e). $ <decomposition>
A zero summand costs zero. Each summand is charged on just one cut. With trivial valuation, $xi_e=1$ and $a_e=0$ the minimum is partition rank restricted to these cuts. Indeed a matrix of rank $r$ splits into $r$ terms of rank one across its cut. A star with just the leaves occupied gives ordinary slice rank. The unit-exponent case is $C(T;a)$ from #result("3.6").

#theorem("6.2", [Partition rank and the tree functional])[
Let $T!=0$. Over every valued field the following limit exists and is invariant under valued scalar extension.
$ P_(s,xi)(T;a)&=lim_(N arrow.r infinity) frac(1,N) log C_(s,xi)(T^(⊠ N);N a) \
 &=inf_(w>0, w dot xi=1) (Pi_(w,s)(T)+sum_e w_e xi_e a_e). $
Conversely, at every such $w$,
$ Pi_(w,s)(T)=max_a (P_(s,xi)(T;a)-sum_e w_e xi_e a_e). $
The logarithm of the cost at power $N$ is between $N P-O(sqrt(N))$ and $N P+O(log(N+1))$, uniformly in the shifts at fixed field, format, tree, $s$ and $xi$.
]

For trivial valuation and singleton cuts this recovers the weighted slice rank formula of #citekey("Ba"), Theorem B. For the earlier relation between quantum functionals and partition rank see Botero, Christandl, Fraser, Leigh and Nieuwboer #citekey("BCF"). For general tree cuts the lower estimate must deal with subspaces of entire groups of indices. We prove an inequality for a single decomposition, including an error tensor of prescribed order.

#lemma("6.3", [A bound for one decomposition])[
Use a minimizing representation in Smith coordinates with edge orders $alpha_(e j)$ and probabilities $p_(e j)$ from #result("3.3"). Suppose
$ T=E+sum_e Y_e, quad n_e (Y_e)=r_e, quad nu(E)>sum_e b_e $
for real thresholds $b_e$. Then
$ 1<=sum_e (sum_(j<=r_e) p_(e j)+sum_(alpha_(e j)>b_e) p_(e j)), $
extending each probability list by zeros.
]
#proof[
Work after extension, with scalars of all required orders. At each incidence use the dual flag $F_h$ of Section 4. For a residue subspace $U$ of dual vectors define
$ m(U)=sum_h Delta p_h dim(U inter F_h). $
For a subspace $B$ of primal vectors put
$ m^*(B)=1-m(B^perp)=sum_h Delta p_h dim("pr"_h B), $
where $"pr"_h$ retains the first $h$ coordinates. Only positive gaps occur in the sums.

*At a vertex.* Root the tree. Suppose the incoming dual vectors on the child edges range in residue spaces $U_i$. Contract the reduced vertex tensor with these vectors and arbitrary physical covectors. Let $B$ be the span in the outgoing incidence space. Then
$ 1-m^*(B)<=sum_i (1-m(U_i)). $
Indeed choose dual bases adapted to the prescribed flags and also to the $U_i$ and the outgoing annihilator $B^perp$. Use the support distribution in #result("4.3"). Its probability of an index in each indicated subspace is its mass $m$. No support entry can use all the $U_i$ and $B^perp$ together. Apply the union bound. At the root a sum of incoming deficits less than one guarantees a nonzero contraction.

*Imposing the cut conditions.* For each edge $e$ choose $r_e$ physical vectors on the child side spanning the corresponding column space of $M_e (Y_e)$, with that side taken as rows. We construct integral covectors on the physical spaces of each descendant subtree. Require them to annihilate these vectors on its outgoing cut and to preserve the conditions already imposed below. Tensoring with further covectors and taking sums preserves the earlier annihilations, since a zero partial contraction remains zero.

Track the outputs of these covectors on the network after division by a scalar of order $sum_f b_f$ over the edges already traversed. Retain a finite list of integral normalized outputs lifting a basis of their residue span. Initially there are no incoming conditions. At a vertex use products of the retained child lists and a physical dual basis. Their normalized outputs are integral with residue span $B$ as above. Impose the $r_e$ new equations on the coefficients of their linear combinations. The integral kernel is a direct summand of codimension at most $r_e$ by Smith reduction. Reduce this direct summand and apply the reduced output map. This gives $B' subset.eq B$ of codimension at most $r_e$, since taking images cannot increase the codimension of an inclusion. Write $Lambda$ for the actual output module of the integral kernel, so it reduces to $B'$. Since each prefix dimension drops by at most $min(h,r_e)$,
$ m^*(B')>=m^*(B)-sum_(j<=r_e)p_j. $

*Across the pairing.* Suppress the edge subscript. With $D$ the Smith diagonal use $(z^(-b) D Lambda) inter O^n$ in edge dimension $n$. We take the intersection before reduction. The scaled module itself may contain nonintegral vectors. Let $U$ be its reduction in the parent dual space. We claim
$ m(U)>=m^*(B')-sum_(alpha_j>b) p_j. $
For a flag step $h$ with $alpha_h<=b$ choose lifts in $Lambda$ with independent first $h$ coordinates on reduction spanning $"pr"_h B'$. In a combination of their scaled images with minimum coefficient order $u$, the minimum order in the first $h$ entries is at most $u+alpha_h-b$. Every later entry has strictly larger order since $p_h>p_(h+1)$ gives a strict Smith gap, unless $h$ is last. Thus every integral vector in their field span uses integral coefficients and reduces into $F_h$. The integral part of that span is a direct summand by Smith reduction. Its reduction has the full dimension of the span and lies in $U$ by the coefficient bound. Consequently $dim(U inter F_h)>=dim "pr"_h B'$.

If $l$ orders are at most $b$, the possible shortfall at any later prefix is at most $h-l$, using the inequality at $l$ when $l>0$. Sum against $Delta p_h$ to prove the claim. Choose finitely many realizing covectors lifting a basis of $U$. This completes the recursive step, including the additional division of order $b$.

If the asserted sum were less than one, the root would give an integral physical covector with contraction of order exactly $sum_e b_e$. It kills every $Y_e$ and has contraction with $E$ of strictly larger order. This contradiction proves the lemma.
]

*Cancellation across cuts.* Write $e_(i dots j)$ for a basis word. On a four-site path, for $v(t)>0$ and arbitrarily large $l$,
$ e_1111+e_2222=e_1 ⊗ (e_111+t^(-l) e_122)+(e_22-t^(-l)e_11) ⊗ e_22. $
Each term has rank one on its assigned cut. Both have poles, though #result("3.6") allows their removal. In #result("6.3") take identity pairings, $b_e=0$ and uniform binary lists. The two rank charges add to exactly one. The strict error inequality is also necessary. With one scalar of order zero as the entire error and all thresholds zero, the conclusion would fail at equality.

#proof(of: [#result("6.2")])[
*Upper estimate.* Fix $w>0$ with $w dot xi=1$. Take the polynomially many terms $Y$ from #result("6.1") for the power $N$. For each choose a cut minimizing
$ N a_e+xi_e^(-1) log n_e (Y)-s nu(Y). $
By averaging with weights $w_e xi_e$, the minimum is at most
$ N (Pi_(w,s)(T)+sum_e w_e xi_e a_e)+O(1). $
This bounds the log cost of that term. Group all terms assigned to one cut using subadditivity of $exp(L_(1,s xi_e))$ before raising to $1\/xi_e$. This and summation over cuts add only $O(log(N+1))$ to the log cost. The constants are uniform since $sum_e w_e<=1\/min_e xi_e$. Take the infimum.

*Lower estimate.* Write $h_e=H(p_e)$ and $c=sum_e p_e dot alpha_e$, so $Pi_(w,s)=sum_e w_e h_e-s c$. In the power the same minimizing representation tensored $N$ times has product probabilities by #result("A") and #result("3.3"). The information $-log p_(e j)$ of a random letter of law $p_e$ has variance at most $n_e (T)$ since $x log^2 x<=1$ on $(0,1]$. Hence in $N$ copies all but $1\/(8m)$ of its mass has information within
$ u=sqrt(8m N max_e n_e (T)) $
of $N h_e$, by Chebyshev's inequality. By the Gibbs formula, taking
$ s b_e=N s p_e dot alpha_e+w_e u $
makes the second mass in #result("6.3") at most $1\/(8m)$. The first mass is at most
$ 1\/(8m)+r_e exp(-N h_e+u). $

In any decomposition at power $N$, retain on each cut only the Smith terms with orders at most $sum_e b_e$. The rest form an error satisfying the lemma. Thus on some cut the retained rank is at least $exp(N h_e-u)\/(2m)$. Just this summand gives a lower bound on log cost of
$ N (min_e (a_e+h_e\/xi_e)-s c)-frac(2u+log(2m),min_e xi_e). $

*Choosing the lengths.* Minimize the expression in the proposed infimum subject to $w_e xi_e>=delta>0$, for small $delta$. By #result("3.3") its derivatives in coordinates $w_e xi_e$ are $a_e+h_e\/xi_e$, by uniqueness of the maximizing tuple. Every coordinate above $delta$ has minimum derivative by moving mass to any other coordinate. Thus the weighted mean of these derivatives differs from their minimum by $O(delta)$ for fixed $a$. Send $delta$ to zero in the lower bound. The remaining error is independent of $a$.

For the inverse, take $a_e=-h_e\/xi_e$ at the requested lengths. The maximizing tuple in #result("3.3") gives a supporting affine function showing that these lengths minimize the shifted expression. The opposite bound holds for every shift by definition.
]

*Converse on powers.* An integral minimal representation is optimal exactly when #result("6.3") holds on all its powers with the trial orders and probabilities, even testing only ground-field decompositions. Necessity follows by multiplicativity. For sufficiency repeat the lower estimate with the trial data, $w dot xi=1$ and $a_e=-h_e\/xi_e$. This gives $P_(s,xi)(T;a)>=-s c$. The inverse formula bounds $Pi_(w,s)$ below by the trial cost.

#proof(of: [the forward direction of #result("3.6")])[#metadata("positive-direction")<criterion-proof>
The minimum in #result("3.3") satisfies the local rules by Sections 4–5 and is largest by #result("6.1"), proving the formula in #result("A"). The section argument after #result("3.5") gives $S_w=F$ for the cuts of the tree. The inverse in #result("6.2") with $xi_e=1$ and $sum_e w_e=1$ gives $D_w=F$. This finishes the positive direction of #result("3.6"). Scaling lengths and $s$ by the same positive constant scales every log value by that constant.
]

One can also read off the rank limit directly,
$ P_(s,xi)(T;a)=max_((p,c) in cal(P)_T) ( min_e (a_e+H(p_e)\/xi_e)-s c ). $
Indeed every tuple gives a lower bound on the infimum in #result("6.2") by #result("3.3"). The last minimization argument above gives the reverse inequality. If all cut ranks exceed one the inverse even works without shifts. For prescribed positive $w$ the maximum of $P_(s,xi)(T;0)$ over $xi>0$ with $w dot xi=1$ equals $Pi_(w,s)(T)$. Use $xi_e=h_e\/(w dot h)$ for the maximizing tuple of #result("3.3"), whose $h_e$ are then all positive.

For example, at trivial valuation suppose the optimizer has uniform marginals. Even at one copy #result("6.3") with zero error gives $sum_e r_e\/n_e (T)>=1$ for any cut decomposition. Hence partition rank for these cuts is exactly the least flattening rank. This applies to products of shared labels, since their values are the sum of the log ranks times their respective lengths, attaining the full entropy bound.

== Marginal constraints and majorization <targets>

To pass from polynomial orders to heights, we need to distinguish prescribing a list from imposing a majorization bound on it. The following result extends the finite-place bounds for singleton cuts in Yan and Gan #citekey("YG"), Theorems 1.1–1.2, to tree cuts over arbitrary valued fields.

Fix $T!=0$ on a tree with at least one edge. On each edge let $p_e$ be a decreasing probability vector of length $n_e (T)$. For a probability vector $r_e$ write $r_e ≼ p_e$ if the sum of its largest $j$ entries never exceeds the corresponding prefix sum of $p_e$. Take *all* minimal representations $C=(C_x)$ of $T$ with identity pairings, over valued extensions. The vertex entries may have any orders. A law at $x$ is a probability distribution on the nonzero entries of $C_x$. Require the laws at neighboring vertices to have the same marginal $r_e$ on their common edge. Write $c_C$ for the sum of their expected entry orders.

#theorem("6.4", [Common targets])[
With the minimum of an empty set taken as $+infinity$,
$ Gamma_T (p)&:=sup_C min_(r_e ≼ p_e) c_C \
 &=min{c:(q,c) in cal(P)_T, q_e ≼ p_e " for all " e} \
 &=sup_D sum_e p_e dot alpha(D_e), $ <common-cost>
where the last supremum uses integral minimal representations with arbitrary pairings.

Let $cal(D)_T$ consist of pairs $(h,b)$ such that for *every* $C$ there are matching laws with $H(r_e)>=h_e$ and $c_C<=b$. Then
$ cal(D)_T&={(h,b):exists p, H(p_e)>=h_e " for all " e, Gamma_T (p)<=b}, \
 Pi_(w,s)(T)&=max_((h,b) in cal(D)_T) (w dot h-s b), quad
 cal(D)_(T ⊠ U)=cal(D)_T+cal(D)_U. $
]

#proof[
*Entry orders.* For fixed $C$ minimize over vertex laws and edge marginals. Linear programming duality gives a supremum over real lists $a_(x e)$ on the incidences. On each nonzero entry at $x$, the sum of its incident prices $a_(x e,i_e)$ must be at most the entry order. The objective is
$ sum_(e=x y) min_(r_e ≼ p_e) r_e dot (a_(x e)+a_(y e)). $
Indeed use multipliers for equality of each incidence marginal with $r_e$. The vertex laws are automatically normalized by these equations. Here the vectors majorized by $p_e$ form a polytope by the inequalities on all subsets. The inner minimum pairs $p_e$ with the increasingly sorted price sum, by summation by parts.

Divide out the prices at each vertex by diagonal changes, moving their sums onto the pairings. This produces an integral representation, hence gives the upper bound by the last supremum. Conversely put any such pairings in Smith form and absorb them into the vertices, one end per edge. Assign the orders as prices there and zero on the other end. This proves equality.

*Polynomial description.* By #result("3.2") the last supremum equals the supremum of $sum_e p_e dot d_e$ over increasing trial lists with $sum_e p^l_e dot d_e<=c_l$ for each generator of #result("3.3"). Indeed domination of the trial prefixes suffices by summation by parts. Dualize in the initial entries and the nonnegative successive differences. The initial entries force the multipliers to sum to one. The differences require every tail of the average list $q_e$ to be at least the corresponding tail of $p_e$. This gives the middle minimum, including the infeasible case.

*Entropy.* The claimed description by common $p$ gives a subset of $cal(D)_T$ by Schur concavity. By the middle minimum it is the downward closure in $h$ and upward closure in $b$ of the pairs $((H(q_e))_e,c)$ from $cal(P)_T$. This set is closed and convex and its displayed support numbers are #result("3.3"). Conversely evaluate the defining condition of $cal(D)_T$ after absorbing minimizing Smith pairings. Then $b>=sum_e r_e dot alpha(D_e)$, so Gibbs gives $w dot h-s b<=Pi_(w,s)(T)$. These inequalities cut out the proposed subset by separation. Indeed it is the sum of a compact set and the indicated orthant, so only these signs of coefficients are needed, with zeros allowed by continuity. This proves equality. The same argument and the product rule give the Minkowski sum formula.
]

On a star one may instead take the laws on the entries of $T$ itself after arbitrary integral invertible basis changes on the leaves. Pad the target lists with zeros. Indeed these representations, with identity leaf tensors, give the same upper bound by compression in #result("3.2"). Conversely in any integral minimal representation Smith reduction makes the leaf matrices coordinate inclusions, absorbing their integral factors into the pairings. No Smith prefix decreases. Diagonalize again, compensating the leaf changes on the physical spaces. Absorbing the pairings into the center yields the transformed tensor on its first coordinates. This gives the reverse bound, also for the entropy region by the same Gibbs argument. Over $QQ_l$ one may use just the algebraic closure in the supremum, by approximating the Smith thresholds from below as in #result("6.1").

In #extra("supp-4")[Supplement S4] of the full edition, these common targets also describe the least asymptotic ranks needed to approximate $T$ at a prescribed precision.

== Polynomial bounds for charged ranks

The comparison $D_w<=S_w$ also holds when cuts cross. We prove it directly in the space of homogeneous forms. This supplies the inequality used in #result("3.7") and, on trees, a second route from charged ranks to polynomial interpolation.

Allow any family of cuts as in #result("3.6"), including crossing cuts. Let $S_N$ be the degree-$N$ supremum in the formula for $S_w$, including the factor $s\/N$. Write $T_N=T^(⊠ N)$, let $d$ be the dimension of the original tensor space and put $M=binom(N+d-1,d-1)$. Take unit exponents in the #link(<decomposition>)[charged cost]. For a nonzero tensor set
$ d_(N,s)(a)=max_(P(T)!=0) min_e (N a_e+s log frac(abs(P(T)),norm(P)_e)), $
where $P$ has degree $N$.

#prop("6.7", [From rank bounds to sections])[
Over any valued field,
$ log C_(s,1)(T_N;N a)<=log M+d_(N,s)(a)<=log M+N(S_N (T)+w dot a). $
Consequently the rank duality in #result("6.2") implies the polynomial equality for trees in #result("3.6").
]
#proof[
On one cut, with as many letters as the smaller side dimension, substitute $Y=sum_j z_j u_j ⊗ v_j$ with all entries independent. The coefficients $B$ of $Y^(⊠ N)$ are integral vectors in the space fixed by simultaneous slot permutations. Its dimension is $M$ by the basis of orbit sums. The dual space consists of degree-$N$ forms with $P[T_N]=P(T)$, including in positive characteristic. The vectors $B$ span, since this substitution detects every nonzero polynomial.

For a vector from counts $m$ on cut $e$ write $h_B=N H(m\/N)$ and $e(B)=e$. It has rank at most $exp(h_B)$ on that cut. For each word of the given counts, extraction in the two sets of vector variables factors into one vector on each side. There are at most $exp(h_B)$ such words. By the one-cut #link(<section-norm>)[norm formula], with $g_B=h_B+N a_(e(B))$,
$ max_e exp(-N a_e\/s) norm(P)_e=max_B abs(P[B]) exp(-g_B\/s). $
The single-cut calculation uses only Smith reduction and the Gauss rule.

Choose a basis $B_i$ maximizing its absolute determinant times $product_i exp(-g_(B_i)\/s)$. Write $P_i$ for its dual forms. Cramer's rule makes the maximum unchanged on restricting it to these basis vectors. Thus
$ d_(N,s)(a)=max_i (g_(B_i)-s v(P_i (T))). $ <weighted-rows>
Indeed expand $T_N=sum_i P_i (T) B_i$ and test the dual forms for equality. Charge each term to its indicated cut. Its log cost is at most the corresponding score, proving the first bound by matrix subadditivity. The second follows by averaging with weights $w$.

For a tree the inverse in #result("6.2") now gives $F(T)<=liminf_(N arrow.r infinity) S_N (T)$. The reverse bound follows by evaluating on any network in diagonal coordinates. In the expansion from #result("3.5") each coefficient satisfies
$ abs(C_m (P))_G exp(-N H(m_e\/N)\/s)<=norm(P)_e. $
Indeed give all vertex entries and all other edge variables order zero in the Gauss rule. The physical flattening is obtained from the indicated diagonal by integral maps. Optimize its magnitudes as for the single-cut formula. Now use the term of largest absolute value and Gibbs to bound the score by $F(T)$.
]

== From minor orders to a height <one-edge-cost>

Before passing from the common targets of #result("6.4") to prescribed spectra, consider one matrix $M$ of rank $r>0$ on an edge of length $w$. Write $alpha_1<=dots<=alpha_r$ for its finite Smith orders. For $1<=h<=r$ let $u_h$ be uniform on the first $h$ letters and zero elsewhere. The smallest order of an $h$-minor gives the point
$ (u_h, sigma_h (M)\/h), quad sigma_h (M)=sum_(j=1)^h alpha_j. $

Every decreasing probability list $q$ of length $r$ has a unique expression as a convex combination of the $u_h$. With $q_(r+1)=0$, the coefficients are $theta_h=h(q_h-q_(h+1))$. Summation by parts gives
$ q=sum_h theta_h u_h, quad
 sum_h theta_h sigma_h (M)\/h=sum_j q_j alpha_j. $
Thus the orders of the minors determine an affine cost on the simplex of ordered lists. The #link(<entropy-conventions>)[Gibbs inequality] gives
$ L_(w,s)(M)=max_q (w H(q)-s sum_j q_j alpha_j). $
The maximizer is already decreasing, since its entries are proportional to $exp(-s alpha_j\/w)$.

For $M=op("diag")(1,z)$ with $0<v(z)<infinity$, put $q=(1-x,x)$. The cost is $x v(z)$ on $0<=x<=1\/2$, and the maximizing $x$ is $(1+exp(s v(z)\/w))^(-1)$. The reduced matrix has rank one, so its only list has $x=0$. The slope $v(z)$ of the cost distinguishes matrices with the same reduction.

For a tensor, the separate lists of minor orders determine the cost on each cut. They do not express compatibility across cuts. In the #link(<root-contact>)[two-root example] all the individual costs agree, while the cost at the joint uniform spectrum changes. The next step is to replace the minors by polynomials that record a shape on every active leg at once.

// Section 6, continued. Highest weights, contractions and the inverse.
#set page(header: running([Arithmetic heights and entanglement polytopes]))
#heading(level:1,numbering:none)[Arithmetic heights on entanglement polytopes] <arithmetic-heights>

The polynomials of #result("3.3") compute the value, but their individual weights need not be joint spectra. For instance, a minor can assign a uniform list to one leg and pure lists to all the others. Can we put the cost on the spectra themselves?

We first give an affirmative answer on a star. The key step in #result("6.11A") is to lift a leading coefficient from the residue field without increasing the cost. After the #link(<binary-cubes>)[binary example], we examine the information lost in the entropy maximum. We then pass from stars to #link(<composition>)[generic contractions] and finally to #link(<tree-heights>)[fixed tensors on trees].

Let $A!=0$ in $H ⊗ limits(⨂)_(i=1)^k V_i$. Put the $V_i$ at the leaves and keep $H$ at the center, possibly of dimension one. Write $n_i=dim V_i$. The active group acts only on the $V_i$. Let $G_i$ be independent square matrices of variables of order zero, and write $G A$ for the action. The order $nu$ of a polynomial in these variables is its minimum coefficient order.

Call a homogeneous form $P$ of degree $N>0$ a *highest weight test* of shape $lambda$ if
$ P(L X)=product_(i,j) (L_i)_(j j)^(lambda_(i j)) P(X) $ <highest-test>
as a polynomial identity for lower triangular matrices $L_i$. Each $lambda_i$ is a partition of $N$, padded to $n_i$. For each such test over $ZZ$ with $P(G A)!=0$, record
$ q_i=lambda_i\/N, quad c=nu(P(G A))\/N. $
Let $Delta_A$ be the convex hull of the recorded tuples $q$. Define the *height* $c_A (q)$ by the least average of the recorded costs with mean tuple $q$, and by $+infinity$ off $Delta_A$. The next theorem justifies the minimum. All statements use the given coordinate lattices.

#theorem("6.11A", [Arithmetic entanglement polytopes])[
+ In each format a finite list of integral tests of *one common degree* gives the entire lower convex hull for every tensor over every valued field. The height is unchanged by valued extension and integral invertible changes of bases.
+ The domain is the highest weight polytope of the orbit closure. Over $CC$ this is the entanglement polytope on the active legs. For primitive $A$ the height is nonnegative and its zero set is $Delta_(overline(A))$ for the residue tensor.
+ On a star with positive lengths of sum one,
$ Pi_(w,s)(A)=S_w (A)=D_w (A)=max_(q in Delta_A)(sum_i w_i H(q_i)-s c_A (q)). $ <star-height>
In particular, the arithmetic heights determine the complete family of common values.
]

Here and below $D_w$ uses the cuts of the star, consolidating coincident cuts if necessary. For a general total length normalize as in #result("A"). For the complex correspondence, where the polytope consists of the ordered one-leg spectra of unit vectors in the orbit closure, see #citekey("WDGC"), Theorem 2, and #citekey("BFG"), Theorem 2.4. Over other fields the highest weight description is algebraic. It requires no Hermitian form.

For the highest weight semigroup of a graded algebra see Kaveh and Khovanskii #citekey("KK"), Definition 3.3. For the concave transform of a filtered linear series see Boucksom and Chen #citekey("BoC"), Definition 1.7. Our height retains the least local order at a prescribed mean weight. The definition uses no multiplicities and is independent of the lengths and scale.

#proof[
*Finite generation and lifting.* We recall the ingredients of #citekey("FK"). For the product $J$ of the special linear groups let $U$ be its lower unitriangular subgroup. For a $J$-algebra $R$ the transfer identity is
$ R^U=(R ⊗ O[J\/U])^J, $
over the relevant base ring $O$. Indeed an equivariant function on $J\/U$ is determined by its value at the identity coset. The algebra $O[J\/U]$ is the sum of the costandard modules, is free over the base and commutes with base change by Proposition 16 and Lemma 23 there. Thus a surjection of $J$-algebras lifts a positive power of every $U$-invariant, by Proposition 6 and Theorem 12 there. We may take the appropriate homogeneous and torus components of a lift.

The $U$-invariants in the polynomial ring over $ZZ$ are finitely generated by #citekey("FK"), Lemma 25. Take generators homogeneous in degree and diagonal weights. These are #link(<highest-test>)[our tests]. The weights in the row convention are decreasing by Proposition 19 there. Every integral test over $ZZ$ is a sum of monomials of its degree and weight in these generators. Some term has order at most the order of the test upon generic evaluation. Products add orders. Raising the generators to a common degree preserves their normalized points. This proves the finite assertion and also invariance under extension and integral isomorphisms, by invertible substitution in the generic matrices on the active legs.

Tests over a valuation ring give no lower cost. Indeed in characteristic zero, invariance in any fixed degree and weight is a kernel of integral linear equations and commutes with flat base change. In characteristic $p$ first work over $bb(F)_p$. Each test there has a positive power lifting to a test over $ZZ$ by the preceding transfer. Extend scalars from $bb(F)_p$ using the linear equations. In either case integral combinations cannot lower the least coefficient order. Thus changes of integral basis on the passive space also preserve the height, by substitution in the tests. Conversely a test over the field can be scaled to be integral. This identifies the domain, also after algebraic closure. For primitive $A$ the surviving generators of cost zero are exactly the generators nonzero on the residue orbit, proving the zero-set assertion.

*One inequality.* In an integral representation of the star, absorb the integral leaf maps into the edge matrices. They then act from the center to the leaves. One can pad the active spaces to the physical dimensions, using zeros for unused entries. A rectangular leaf map cannot decrease any minimum minor order. For a nonsingular square matrix $M$, write $M=L B$ by column operations, with $B$ integral invertible and $L$ lower triangular. The product of the first $h$ diagonal entries of $L$ has order equal to the minimum minor order in the first $h$ rows of $M$. This is at least $sigma_h (M)$.

Apply this to the edge matrices after the independent generic changes on the left. The central tensor stays integral under the $B_i$. By #link(<highest-test>)[triangular covariance] and summation by parts,
$ nu(P(G A))>=sum_i lambda_i dot alpha_i, $ <height-bound>
with $alpha_i$ the original increasing edge orders. Singular maps follow by perturbing with entries of arbitrarily large order, taking $0 dot infinity=0$. The Gibbs bound proves that the right side of #link(<star-height>)[the formula] is at most $Pi$.

*Lifting a leading coefficient.* We give a useful form of the reverse argument. Work over an algebraically closed valued extension with all real orders and residue field $k_0$. In degree $N$ consider the lattice
$ M_b={P " integral": nu(P(G A))>=b}. $
Here $b$ is any real number. Smith reduction of the coefficient map in integral monomial bases shows that this is finite free. One can clear an overall denominator first. It is stable under substitution by integral invertible matrices. This defines an action over the valuation ring. In fact the matrix coefficients of the action in a lattice basis are polynomial functions of the substituting matrices and are integral on all integral invertible points. A coefficient of negative order would give after scaling a nonzero residue polynomial vanishing on a dense open set.

Choose a scalar of order $b$ and divide $P(G A)$ by it before reduction. Denote the image of $M_b$ in the polynomial ring $k_0 [G]$ by $E_b$. It is stable under left substitutions in $G$. We use inverse substitution for the action on forms, and use actual row degrees for the weights. If it contains a nonzero polynomial transforming by #link(<highest-test>)[the triangular rule] of weight $lambda$, then
$ c_A (lambda\/N)<= b\/N. $ <leading-test>
Indeed the equivariant algebra map from $op("Sym") M_b$ onto the subalgebra generated by $E_b$ lifts a power of that polynomial to a $U$-invariant of the corresponding weight. For a power $j$ take symmetric degree $j$, since each image has degree $N$ in each matrix. Multiplication of forms gives an integral test of degree $j N$ and shape $j lambda$. Its generic evaluation has order exactly $j b$, since after division by the $j$th power of the chosen scalar it reduces to a nonzero polynomial. This proves the claim.

*From arbitrary cut bounds to actual highest weights.* Use a generator $f$ of degree $N$ in #result("3.3") with $f(A)!=0$, and denote its prescribed lists by $p_i$. Put $b=nu(f(G A))<=v(f(A))$. In each matrix, every monomial in $f(G A)$ has row counts majorized by $N p_i$. Indeed use the identity leaf representation with the changes in the pairings. Each exterior factor of height $h$ uses $h$ distinct rows. The same bounds hold after any further left substitutions by invertible matrices, by absorbing those substitutions into the leaf tensors.

Take the span of the left translates of the normalized reduction in $E_b$. Choose a nonzero torus weight component maximizing a linear functional of the row counts whose coefficients strictly decrease down the rows of each matrix. Such components belong to the span since the residue field is infinite. Adding an earlier row to a later one produces only the original term and terms of strictly larger weight for this functional. The latter must vanish. Thus the component satisfies the triangular rule, and permutation of rows shows that its shape $lambda_i$ is decreasing. We have $lambda_i\/N ≼ p_i$ and #link(<leading-test>)[the cost bound].

Apply this replacement to each term of an optimal mixture in #result("3.3"). The averaged lists are majorized by the original ones and the averaged cost cannot increase. Schur concavity gives the other inequality. Finally use #result("3.6").
]

*The cost of majorization.* For decreasing target lists $p_i$ let $Gamma_A (p)$ be the supremum of $sum_i p_i dot alpha_i$ over all integral representations on the star, with increasing Smith orders $alpha_i$. Then
$ Gamma_A (p)=min_(q_i ≼ p_i " for every " i) c_A (q). $ <height-majorization>
Indeed the #link(<height-bound>)[test inequality] gives $<=$ by summation by parts. The other direction follows from the replacement just proved and #result("6.4"). For common targets at finite places compare #citekey("YG"). This minimization can erase part of the height function.

== Recovering the heights with filters <height-recovery>

For increasing real lists $a_i$, let $D_i$ be diagonal with entries of orders $a_(i j)$. Write $A[a]$ for the tensor obtained by applying $D_i G_i$ on each active leg over the Gauss extension. Such changes use fixed coordinate lattices. A new independent generic change is understood in computing the height of the result.

#cor("6.11B", [Filtered recovery])[
The height of $A[a]$ has the same domain and satisfies
$ c_(A[a])(q)=c_A (q)+sum_i q_i dot a_i. $ <tilted-height>
For any decreasing probability lists $p_i$ and positive weights of sum one, take $a_(i j)=-(w_i\/s)log p_(i j)$, setting a diagonal entry to zero at a missing letter. Denote the result by $Y_A (p;s)$. Then
$ -Pi_(w,s)(Y_A (p;s)) &= min_q (sum_i w_i D(q_i||p_i)+s c_A (q)), \
 c_A (p)&= lim_(s arrow.r 0^+) frac(-Pi_(w,s)(Y_A (p;s)),s). $ <height-inverse>
Only a fixed finite set of tuples $p$ depending on the format is needed to recover the whole height.
]

#proof[
For a test of shape $lambda$ write $G'_i D_i=L_i B_i$ as in the preceding proof. For each prefix of rows the minimum minor order is exactly the sum of the corresponding first entries of $a_i$, by genericity. The $B_i$ are integral isomorphisms independent of the original $G_i$, so their action on the left of $G_i$ preserves coefficient orders. This proves the shift on each test, hence on the lower hull.

The first identity follows by substitution in #result("6.11A"). At zero probabilities take a limit. In the finite test list terms using a missing letter vanish in the limit and the other coefficient orders stabilize. There is always a finite trial at the first letters. After division by $s$ compactness and lower semicontinuity give the second identity, since the relative entropy sum vanishes exactly at $p$. For finite cost take $q=p$ for the reverse bound.

As targets use all normalized shapes on the common-degree list. Taking the lower convex hull of their finite recovered heights gives exactly $c_A$. Each of the finitely many families of filters uses a limit.
]

== Triangular changes and the height

We give a second description of the height using the exterior slots of #result("3.2"). It is useful for joining tensors. Each slot now holds a covector. Use the tensor representation for $product_i GL(V_i)$ together with one copy of $(⋀^h V_i)^*$ for every $i$ and $1<=h<=n_i$. On the exterior summands substitute the wedges $L_(i h)$ of the first $h$ rows of $G_i$.

Take the finite integral invariant list of #result("3.1"). For an invariant $P$ of degree $d>0$ on the tensor and degrees $m_(i h)$ on the exterior summands use
$ q^P_(i j)=frac(1,d) sum_(h>=j) m_(i h), quad c^P=frac(nu(P(A,L)),d). $
Scalar matrices give $sum_h h m_(i h)=d$. Setting $G_i$ to the identity defines a highest weight test by covariance. Its value at $G A$ equals $P(A,L)$. Omit infinite costs.

#prop("6.11C", [Triangular formula])[
The lower convex hull of these points equals $c_A$. Moreover
$ c_A (q)=sup_R (nu(R^(-1) G A)+sum_i q_i dot v(op("diag") R_i)), $ <flag-dual>
where the $R_i$ are invertible lower triangular matrices over valued extensions of the Gauss field. For finite height the supremum is attained.
]
#proof[
Every point from the list is a test, so its lower hull bounds $c_A$ above. Every triangular trial bounds $c_A$ below by #link(<highest-test>)[triangular covariance] and the integrality of the tests.

For the converse put $Delta q_(i h)=q_(i h)-q_(i,h+1)$ with terminal zero. By linear programming duality the listed lower hull at $q$ equals the supremum of
$ b+sum_(i,h) Delta q_(i h) u_(i h) $
subject to $b+sum_(i,h) Delta q^P_(i h) u_(i h)<=c^P$ for all listed points. This supremum is attained when finite. By #result("3.1") these constraints give simultaneous changes $g$ making $g A$ of order at least $b$ and each first-$h$ row wedge of $G_i g_i^(-1)$ of order at least $u_(i h)$. Write $G_i g_i^(-1)=R_i B_i$ by integral column operations, with $R_i$ lower triangular and $B_i$ integral invertible. Then $nu(R^(-1) G A)=nu(g A)$, and the first $h$ diagonal orders of $R_i$ sum to the corresponding wedge order. Summation by parts shows that this trial achieves at least the dual objective. This proves both assertions, including infinite heights by unboundedness of the dual.
]

== Computing the entire height for a binary tripod <binary-cubes>

On a binary tripod five orders determine the height, and the common values without filters recover all five. The proof works in residue characteristic two and in equal characteristic two.

Let $T!=0$ be a two-by-two-by-two cube. Divide it by an entry of minimum order $alpha$ to obtain a primitive cube $X$. For each permutation $i,j,k$ of the three sites contract $X$ at $i$ by a binary covector and take the determinant on $j,k$. Write $Q_i$ for this binary quadratic and $D$ for their common discriminant, Cayley's hyperdeterminant. Put
$ delta_i=nu(Q_i), quad d=v(D)\/2, $
with $nu(0)=v(0)=+infinity$. These are the slicings of Bhargava #citekey("Bha"), Section 2.1. For the ordinary three-qubit polytopes see Walter et al. #citekey("WDGC"), Figure 1 and Table S1. Here the orders give heights to their vertices.

#theorem("6.12", [Binary cubes over a valued field])[
Let $b^i$ be zero at $i$ and $1\/2$ at the other two sites, and $b=(1\/2,1\/2,1\/2)$. Form the convex hull
$ cal(B)=conv{(0,0), (b^1,delta_1\/2), (b^2,delta_2\/2), (b^3,delta_3\/2), (b,d\/2)}, $
omitting points of infinite height. With $p_i$ denoting the smaller probability on site $i$, the lower hull is exactly the graph of $c_X$. For all positive weights of sum one and all $s>0$,
$ Pi_(w,s)(T)=S_w (T)=D_w (T)=-s alpha+max_((p,c) in cal(B)) (sum_i w_i h(p_i)-s c), $ <cube-value>
where $h(z)=H(z,1-z)$. Conversely the values as $w$ and $s$ vary determine $alpha,delta_1,delta_2,delta_3,d$.

If the maximizing probabilities are rational with least common denominator $m$, every degree attaining the polynomial supremum $S_w$ is divisible by $m$, and degree $2m$ suffices. Otherwise no finite degree attains the supremum.
]

#proof[
*Five tests.* For $X$ use its $000$ entry, the three determinants of the first slice and $D$. They are highest weight tests. For the first slice at $i$, the determinant after a generic change is $det(G_j) det(G_k)$ times $Q_i$ evaluated at the first row of $G_i$. Both determinant factors have order zero. Thus its cost is $delta_i\/2$. The corresponding weight is pure on $i$ and uniform on the other sites. The hyperdeterminant has degree four and determinant weight two at each site, giving cost $d\/2$. We must show that no other test lowers the hull.

For a binary tensor with any number of sites and no passive index, the smaller probabilities in the domain satisfy $p_i<=sum_(j!=i)p_j$. Indeed by lower triangular substitutions one can kill the entries whose only one is at site $i$, on the open set where the all-zero entry is nonzero. In a surviving monomial of a test each occurrence of one at $i$ requires a one elsewhere. This proves the inequality on taking row counts and then convex combinations.

*Coordinates.* Pass to an algebraically closed valued extension with all real orders. By integral invertible changes of basis arrange
$ X=e_(000)+a_1 e_(011)+a_2 e_(101)+a_3 e_(110)+z e_(111), quad v(a_i)=delta_i. $
Indeed choose the first row at each site generically on reduction so that the entry and every nonzero quadratic divided by a least-order coefficient have nonvanishing leading value. Complete the bases and rescale by a unit. Subtracting multiples of the first rows from the second rows kills the singleton entries without changing the selected determinant orders. In these coordinates
$ Q_i (u,v)=a_i u^2+z u v-a_j a_k v^2, quad D=z^2+4a_1 a_2 a_3. $
Thus $delta_i<=delta_j+delta_k$, $v(z)>=max_i delta_i$ and $d>=max_i delta_i$. We use the following consequence of the #link(<height-bound>)[height bound]. Suppose after integral isomorphisms the entry with ones at $I$ has order at least $sum_(i in I) k_i-t$ with $k_i>=0$. Factoring out the scalar of order $-t$ and using edge orders $0,k_i$ gives
$ c_X (p)>=sum_i k_i p_i-t. $ <cube-support>
If any quadratic order is infinite, $X$ is a vector times a matrix, possibly of rank one. Each vector factor has second probability zero by assigning its second letter arbitrarily large order. The other two probabilities agree by the preceding inequalities. Put all the matrix orders on one of its two legs to obtain the claimed height.

*The lower hull.* Suppose the $delta_i$ are finite. Set $L=sum_i delta_i\/2$, $ell_i=L-delta_i>=0$ and $P=sum_i p_i$. In a mixture giving $p$, write $u$ for the total mass off the origin. The masses at the pairs and at the top are respectively $u-2p_i$ and $2(P-u)$. Consequently the range and cost are
$ 2 max_i p_i<=u<=min(1,P), quad c=sum_i ell_i p_i+(d-L)(P-u). $ <cube-cost>
For $d=+infinity$ require $u=P$ and interpret the last term as zero. For finite $d$ the interval is nonempty by the three inequalities above.

If $d<L$, take an index $i$ of maximum $p_i$. Put $k_i=2L-delta_i-d$, $k_j=d-delta_j$, $k_k=d-delta_k$. These are nonnegative, sum to $d$ and each pair sums to at most the corresponding quadratic order. Also $v(z)>=d$ by the discriminant identity. Thus #link(<cube-support>)[the bound] applies with $t=0$ and gives the cost at $u=2p_i$, as required.

If $d>=L$, take any finite $t$ in $[0,d-L]$ and set $k_i=ell_i+t$. Remove a factor of order $ell_i$ from the second coordinate at each site, writing $A_i,Z$ for the resulting pair and triple entries. All $A_i$ are units, $Z$ is integral by the discriminant identity, and
$ v(Z^2+4 A_1 A_2 A_3)>=2t. $

Choose a root $x$ of $A_1 x^2+Z x-A_2 A_3=0$. It is a unit. Add to the second rows the first rows multiplied respectively by
$ x, quad -A_3\/x, quad -A_2\/x. $
The triple and the last two pairs vanish. The first pair is $(2 A_1 x+Z)\/x$, of order at least $t$ since the square of its numerator is the discriminant. This works unchanged in characteristic two. Restore the removed factors. The row additions on the original tensor are integral since $ell_i>=0$. Singletons now have orders at least $ell_i$, and the surviving pair has order at least $ell_2+ell_3+t$, as required.

Hence $c_X (p)>=sum ell_i p_i+t(P-1)$. Taking the supremum over $t$ gives the claimed lower hull, including the restriction $P<=1$ when $d$ is infinite. Now apply #result("6.11A").

*Recovery.* The limit of $-Pi_(w,s)(T)\/s$ at infinity gives $alpha$. Remove this contribution. For interior weights the limit at zero is $log 2$ exactly when $d$ is finite, and then the right derivative is $-d\/2$. To recover $delta_i$ let $w_i$ tend to zero first, leaving the other weights positive. The limiting entropy at scale zero is $log 2$ precisely when $delta_i$ is finite. In that case the right derivative is $-delta_i\/2$, since the least height on the face $p_j=p_k=1\/2$ is $delta_i\/2$ by $d>=delta_i$. Both derivatives follow by compactness, taking the least height among maximizers at zero.

*Degree.* In the optimal network a term of maximum magnitude in the evaluation of an attaining form must realize equality in each Gibbs bound, as in #result("3.5"). Its counts are $N p_i$ and $N(1-p_i)$ on each edge. This proves necessity. For sufficiency take the minimizing endpoint in the #link(<cube-cost>)[mass formula], with $m u$ integral. In the vector times matrix case use the surviving segment. In degree $2m$ all required multiplicities are integers. For actual evaluation over the base field choose a unit entry and a coefficient of least order in each quadratic used, together with $D$ when needed. The quadratic coefficients use each letter once at the two determinant sites, and $D$ uses each letter twice at every site. Thus every count at $i$ lies between $2m p_i$ and $2m(1-p_i)$. The norm formula and the evaluation order give attainment.
]

*The uncharged rate.* Suppose all $delta_i$ are finite. We can also identify the orders retained when all exponents are one and the charges are zero. Put $L=(delta_1+delta_2+delta_3)\/2$ and $B=min(L,d)$. Then
$ lim_(N arrow.r infinity) frac(log C(T_N;0),N)=-s alpha+max_(0<=x<=1\/2)
 (h(x)-s B x-s (d-B)(3x-1)_+), $ <cube-unshifted>
restricting to $x<=1\/3$ when $d$ is infinite, with last term zero.

Indeed by #result("6.2") minimize the #link(<cube-value>)[cube formula] over the closed weight simplex by continuity. Compact convex minimax interchanges the minimum and maximum since the objective is affine in the weights and concave in $(p,c)$. Minimizing gives $h(x)$ with $x=min_i p_i$. With $ell_i=L-delta_i>=0$ and top mass $z$,
$ c=sum_i ell_i p_i+(d-L)z\/2, quad (3x-1)_+<=z\/2<=x, $
omitting the last term when the top is absent. The inequalities follow from the mass formula in the degree argument. They give the stated lower bound on cost. For $d<=L$ mix the top and origin with $z=2x$. For $d>L$ take $p_i=x$ with $z=2(3x-1)_+$, using equal masses at the three pairs.

Hence the rate for all scales recovers exactly $alpha,B,d$. The limiting slope at infinity gives $-alpha$ and the initial value and slope then recover $d$. For large $s$ the normalized rate is $h(1\/3)$ if $B=0<d$ and $log(1+exp(-s B))$ otherwise, determining $B$. If some $delta_i$ is infinite the normalized rate is zero throughout.

== Contact of two roots <root-contact>

We return to the #link(<binary-crossing>)[two wires] and the example in the introduction. Write
$ Y_lambda=e_(0000)+e_(0110)+e_(1001)+lambda e_(1111) $ <four-pencil>
for a unit $lambda$. This is the #link(<pencil>)[crossing pencil] with the first and third bits flipped. In particular $Y_1=W$.

#cor("6.13", [A quadratic order from two wires])[
For a unit $lambda$ put
$ X_lambda=e_(000)+e_(011)+e_(101)+lambda e_(110)+(lambda-1)e_(111). $
It is the image of the #link(<four-pencil>)[four-site tensor] $Y_lambda$ under a fixed integral map joining sites 3 and 4, followed by a fixed change of basis. Its common tripod value is
$ S_w (X_lambda)=D_w (X_lambda)=r+sum_i w_i log(1+exp(-r\/w_i)), $
where $r=min(s v(lambda+1),r_*)$ and $sum_i (1+exp(r_* \/ w_i))^(-1)=1$.
]

#proof[
Map $e_(j i)$ on the last two sites to $e_0,e_0+e_1,e_1,e_0+e_1$ in order of $i j=00,01,10,11$, then replace $e_0$ by $e_0-e_1$ on site 2. The three quadratic orders are zero and the discriminant is $(lambda-1)^2+4lambda=(lambda+1)^2$.

Each vertex obeys $s c>=r(sum p_i-1)$. The Gibbs bound gives the displayed answer. At $p_i=(1+exp(r\/w_i))^(-1)$ the sum of the probabilities is at least one. Assign masses $1-2p_i$ to the pairs and the remaining mass to the top. The latter is zero when $r<s d$. This realizes equality. For equal weights this is the #link(<cube-unshifted>)[uncharged rate] by symmetry and convexity.
]

*The quadratic order.* Take $x=1$ in the row additions for #result("6.12"). The singleton coefficients become $1,-lambda,-1$ and the remaining pair coefficient is $1+lambda$. The entry at $000$ is still one. Subtract the second row at site 1 from its first row. This removes just that entry. Scale the second coordinates by $lambda,-1,-lambda$ and divide the tensor by $lambda$. Now the singletons have coefficient one and the remaining pair has coefficient $1+lambda$. Flipping the first bit gives multiplication in $O[u]\/(u(u-(1+lambda)))$, with output first. At $lambda=1$ the original cube is the addition tensor of the group of order two. Its dyadic precision curve is already in #citekey("YG"), Section 6.3.

*What the separate matrices miss.* Every flattening has unit pivots. Its columns are unit multiples of the two coordinate vectors and one column $(a,lambda-1)^t$ with $a$ a unit. For fixed $v(lambda-1)$ the matrices therefore differ only by diagonal unit scalings of rows and columns, chosen separately for each cut. This preserves every labelled minor order on *every power*. For any positive prices the one-copy cost is twice the least price. Indeed either two summands have minimum order at most zero or one summand has rank two on reduction and the others vanish there. A pole requires two such summands.

On $QQ_2$ take $v(2)=1$, $lambda=3,7$ and equal weights. Both reductions and all these matrix data agree. Yet the scale where the common value first reaches $h(1\/3)$ is $log(2)\/(3v(lambda+1))$. At $s=log(2)\/8$ the first tensor has optimal probabilities $1\/(1+2^(3\/4))$ and the second has $1\/3$. Only the second attains its polynomial supremum in finite degree. In bits the uncharged rates are $0.923198$ and $0.918296$ to six decimal places. Thus this order changes even the asymptotic value on a tree. At $lambda=1$ it is precisely $v(2)$.

*Sharp degree bound.* In residue characteristic two and for equal weights, whenever $s v(lambda+1)>=log(2)\/3$ the least degree is six. The product of three quadratic coefficients works, and #result("6.12") leaves only degree three to exclude.

Suppose a cubic attains, and normalize it to have coefficient norm one. For any degree-three count on a binary cut the entropy is at most $h(1\/3)$. The expansion has a unit coefficient, by specializing the binary basis change to the identity. Hence the cubic must evaluate to a unit, and on reduction it vanishes on every rank-one flattening since no single-letter coefficient can be a unit. In the integral bases just obtained, before flipping the first bit, the reduced tensor consists of the three singletons since $v(1+lambda)>0$.

Index the variables $X_I$ by subsets of the three sites, with $X_0$ for the empty set. In the reduced cubic only the monomial $X_1 X_2 X_3$ can contribute there, since each site must occur. Denote its coefficient by $a$, those of $X_0 X_i X_(j k)$ by $b_i$ and that of $X_0^2 X_(123)$ by $c$. Equating the two slices at site $i$ in the part with one occurrence of each site gives $a+b_j+b_k=b_i+c=0$. This part vanishes on rank-one inputs separately by multihomogeneity of the rank condition. Thus $a=2c=0$ in the residue field, a contradiction.

The computations above use the largest local functional. In the full edition #extra("res-6.14")[Theorem 6.14] recovers the same five orders even when each weight and scale is evaluated by a different local functional.

== What unfiltered values forget <height-loss>

How special is the inverse in #result("6.12")? On a star call the common values of the original tensor at all lengths and scales its *unfiltered values*. When $c_A>=0$ and vanishes at the tuple of uniform lists, each such value is the weighted sum of the log dimensions. Even the #link(<height-majorization>)[majorization cost] is then zero everywhere. The following examples determine what can be lost.

#theorem("6.15", [A missing height in every equal dimension above two])[
Let $n>=3$ and $0<v(z)<infinity$. In format $n times n times n$ take
$ A_z=sum_(pi in S_3) op("sgn")(pi) e_(pi(1)pi(2)pi(3))+sum_(j=4)^n e_(j j j)+z e_(111). $
For all such $z$ the generic orbit closures over the algebraic closure coincide and the residue tensors coincide. At positive arm lengths of sum one, every local functional on the tripod has value $log n$ for every scale. Yet
$ c_(A_z)(e_1,u_n,u_n)=v(z)\/n, $
where $e_1$ is the pure list and $u_n$ is uniform.
]

#proof[
Act on all three legs by the same diagonal matrix starting with $t,t^(-1),1$ and otherwise one. This changes $z$ to $t^3 z$ and fixes the other terms. Reduction removes the last term.

The support of $A_0$ is tight. Give the first three letters on each leg the distinct labels $-1,0,1$, and each letter $j>=4$ the respective labels $j,j,-2j$. The three labels sum to zero on the support. A law assigning probability $1\/(2n)$ to each permutation and $1\/n$ to each remaining entry has uniform marginals. Strassen's tight support theorem #citekey("CVZ"), Theorem 4.4, gives coordinate restrictions of the powers to diagonals of size $exp(N log n-o(N))$. Their coefficients are units, so the local rules give value at least $log n$. The product of three wires to the center gives the matching upper bound by integral contraction.

The lower bound persists on $A_z$. Use a different assignment of integer weights, giving the first three letters weights $2,-1,-1$ and all others zero on every leg. The minimum part of $A_z$ is $A_0$. In a power project on each leg to words of fixed total weight. All triples of classes with total zero give identical blocks for the two tensors. Their number is polynomial in the power, so the sum bound and division by the power give the claim.

Finally let $x$ contract the first leg. The determinant of the resulting matrix is
$ z x_1^3 product_(j=4)^n x_j. $
Indeed the three-by-three alternating block has zero determinant and first diagonal cofactor $x_1^2$. A test with the indicated shape uses just the first slice, and on that square matrix transforms by determinant powers on both sides. Hence it is a scalar times a determinant power. Indeed the weights are trivial on the special linear tori. A regular function invariant under the two triangular special linear groups is invariant under both special linear groups, since it is constant on each complete flag variety. Evaluating on the identity sees that the scalar is integral. This gives the stated height.

A single contraction with all $x_i=1$ already exhibits Smith orders $0,dots,0,v(z)$. Thus even at one scale a two-site measurement of this contraction recovers the missing order.
]

Return to the #link(<four-pencil>)[four-site tensor], this time keeping all four legs separate.

#theorem("6.16", [The full height of the four-site family])[
Permute the sites of $Y_lambda$ into the order $1,4,2,3$. For a unit $lambda!=1$ write
$ B_lambda=e_(0000)+e_(0011)+e_(1100)+lambda e_(1111), quad h=v(lambda-1). $
Use the four singleton cuts. In terms of the smaller probabilities $p_i$,
$ Delta_(B_lambda)&={p in [0,1\/2]^4:2 max_i p_i<=sum_i p_i}, \
 c_(B_lambda)(p)&=h max(abs(p_1-p_2),abs(p_3-p_4)) quad (p in Delta_(B_lambda)). $ <four-height>
At $lambda=1$ restrict to $p_1=p_2$ and $p_3=p_4$, with height zero. The unfiltered values are $log 2$ for every unit and all positive weights of sum one.
]

#proof[
The domain inequalities were proved in #result("6.12"). For the lower bound on height write a generic transform as
$ U_(12) V_(34)+(lambda-1) E $
with $U,V$ generic invertible binary matrices and $E$ integral. Over the Gauss field their top left entries and determinants are units. By lower triangular integral isomorphisms on the four legs make $U,V$ identities, preserving orders of highest weight tests.

Consider the diagonal action scaling the second coordinate at sites 1 and 2 by $t,t^(-1)$ respectively. The product of the two identities is fixed. A degree-$N$ test of the prescribed shape has weight $N(p_1-p_2)$ for this action. In its expansion about the product, a term of perturbation degree $k$ can have weight only between $-k$ and $k$. Hence all terms of lower degree than $N abs(p_1-p_2)$ vanish. Apply the same argument to the other pair. This proves the lower bound on all tests and hence on their convex hull.

For the upper bound use $y_i=2p_i$ and identify a binary vertex with its set of ones. There are four points of cost zero. The empty set uses an entry. The pairs $12,34$ use determinants after contracting the complementary sites with first rows. The full set uses the determinant on $13 "|" 24$, a unit at $B_lambda$.

Each pair meeting both blocks has a test of cost $h\/2$. Contract its complement with first rows and take the resulting determinant. On specializing those rows to $(1,1)$ the determinant is $lambda-1$ up to sign. For any triple contract the omitted site and use the three-site hyperdeterminant. With the same row specialization the determinant pencil is a product of two binary linear forms with coefficient determinant $plus.minus(lambda-1)$, so its discriminant is $(lambda-1)^2$. These specializations suffice for upper bounds on Gauss orders.

By symmetry assume $t=y_1-y_2>=y_3-y_4>=0$. For $t=0$ use the zero-cost rectangle. Otherwise subtract mass $t$ at the point
$ (1,0,a,b), quad a=min(1,y_3\/t), quad b=a-(y_3-y_4)\/t. $
Here $0<=b<=a<=1$ and $a+b>=1$ by $y_3+y_4>=t$. This point is a mixture of the three vertices of cost $h\/2$ with first two coordinates $1,0$. The remaining vector has its two pairs equal and all entries between zero and $1-t$. Thus the total cost is at most $t h\/2$. This proves the #link(<four-height>)[formula] and the assertion at $lambda=1$. The uniform tuple gives the unfiltered value.
]

*Two failures of recovery.* Over $QQ_2$ with $v(2)=1$, parameters $5,9$ have the same domain, the same reduction and identical unfiltered values. Their heights differ since $h=2,3$ respectively. Parameters $3,7$ have the *same entire height function*, since $h=1$ in both cases. All filtered star measurements of #result("6.11B") agree. Yet the crossing values in #extra("res-3.8D")[Theorem 3.8D] of the full edition and the tripod values after the fixed map in #result("6.13") can distinguish them. In both comparisons the additional order is $v(lambda+1)$.

== Are heights at the ordinary vertices enough? <height-transport>

A convex piecewise linear function can have a corner in the interior of an edge. We show that such corners really occur for tensors, and that they matter to the common value even if all the ordinary vertices and all individual Smith lists are given.

#prop("6.16A", [A transportation formula])[
Let $E$ be a set of index tuples on $k$ active legs. Use distinct basis vectors $h_I$ at one passive space. For nonzero scalars $a_I$ set
$ A=sum_(I in E) a_I h_I ⊗ e_(I_1) ⊗ dots ⊗ e_(I_k). $
Let $r$ run over probability laws on $E$, with marginal $r_i$ on leg $i$. Then
$ c_A (q)=min_(r_i ≼ q_i " for all " i) sum_I r(I) v(a_I). $ <labelled-height>
In particular full support gives the product of the ordered simplices. The unfiltered value is the maximum of $sum_i w_i H(r_i)-s sum_I r(I) v(a_I)$ over the laws.
]
#proof[
In any surviving monomial in the tensor variables of $P(G X)$, the input counts on leg $i$ are majorized by the shape $lambda_i$ of the test. Indeed give a subset of $j$ input letters order zero and the others order one, leaving all other variables independent. The first-$h$ row wedge bound used for #result("6.11B") gives order at least $sum_(l>j) lambda_(i l)$. Thus at most $sum_(l<=j) lambda_(i l)$ slots use that subset. Apply this to every subset and specialize to $A$. Each contributing monomial gives a feasible law by frequencies. Mixing the tests preserves feasibility. This proves the lower bound.

For rational data take $N r(I)$ slots of type $I$, increasing $N$ as necessary. On leg $i$ group the slots into blocks of $h$ distinct letters, with $N(q_(i h)-q_(i,h+1))$ blocks of size $h$. Indeed $r_i$ is a convex combination of permutations of $q_i$, by the majorization criterion or separation and the rearrangement inequality. Each such permutation is a sum of indicators of nested subsets of size $h$ multiplied by the successive differences of $q_i$. Take rational coefficients and clear denominators. This gives exactly the required inventory of letters on that leg, so the groupings can be chosen independently.

On each slot select its passive coordinate $h_I$. Contract on each block of size $h$ by the determinant on the first $h$ rows. On equal tensor inputs this is a highest weight polynomial of shape $N q$. At $G A$ its evaluation is the product of the selected scalars and minors of the generic matrices with distinct columns. Each minor has coefficient order zero. The product realizes the proposed cost over every field. Rational approximation in the joint feasible polytope gives the general case by lower semicontinuity. The entropy statement follows by Schur concavity, choosing the decreasing rearrangement of each marginal.
]

#theorem("6.16B", [The same vertex heights and different values])[
Use a passive space of dimension six at the center and two active legs of dimensions two and three. In #result("6.16A") take the powers of $t$ with $v(t)=1$ given by the two exponent tables
$ M_A=mat(0,1,2;3,4,2), quad M_B=mat(0,1,2;4,2,3). $
The tensors have the same reduction, the same Smith lists on all three legs, the same polytope and the same heights at all of its vertices. At equal arm lengths their common values in #result("3.6") satisfy $Pi_(w,s)(A)>Pi_(w,s)(B)$ for every $s>0$.
]

#proof[
The rows in each one-site flattening have disjoint supports. The Smith orders are the row minima $0,2$, the column minima $0,1,2$ and the sorted table $0,1,2,2,3,4$. Only the first two entries of the top row survive reduction.

Write $x$ for the smaller binary probability, $q$ for the ordered ternary list and $u_j$ for the uniform list on the first $j$ letters. In fact
$ c_A (x,q)&=q_2+2 q_3+sum_i (x-q_i)_+, \
 c_B (x,q)&=q_2+2 q_3+x+(x+q_1-1)_+. $
To verify this, assign mass $x$ to row two. A larger mass cannot improve the minimum since each column is weakly cheaper in row one. Feasible column sums are precisely triples of total one with each entry in $[q_3,q_1]$.

For $A$ let $y$ be the last column sum. Take the smallest possible middle sum $max(q_3,1-q_1-y)$, and use the last column first for the second row. This gives
$ 2y+max(q_3,1-q_1-y)+3(x-y)_+. $
It decreases up to $y=x$ and increases thereafter. Thus the closest point of the allowed interval to $x$ gives the first formula. For $B$ let $y$ be the first column sum, minimize the last and use the first column last for the second row. This gives
$ 1-y+max(q_3,1-q_1-y)+x+3(x+y-1)_+. $
Its minimum occurs at $min(q_1,1-x)$, giving the second formula. The vertex heights in the order $q=u_1,u_2,u_3$ are $0,1\/2,1$ at $x=0$ and $1,1,3\/2$ at $x=1\/2$ for both tensors.

#block(breakable:false, height:138pt, above:11pt, below:3pt)[
  #let copper=rgb("#964324")
  #let mark(x,y,body,sz:10pt,w:40pt,c:ink)=place(top+left,dx:x - w/2,dy:y,box(width:w,align(center,text(fill:c,size:sz,body))))
  #let path(x,y,u,v,c:quiet,w:.5pt,dash:"solid")=place(top+left,line(start:(x,y),end:(u,v),stroke:(paint:c,thickness:w,dash:dash)))
  #let lo=40pt
  #let hi=289pt
  #let k=206pt
  #for (x,t) in ((lo,[$0$]),(k,[$1\/3$]),(hi,[$1\/2$])) {
    path(x,13pt,x,106pt,c:rgb("#c4cfd2"),dash:"dashed")
    mark(x,111pt,t)
  }
  #for (y,t) in ((16pt,[$3\/2$]),(45pt,[$4\/3$]),(103pt,[$1$])){
    path(lo,y,hi,y,c:rgb("#c4cfd2"))
    mark(17pt,y - 6pt,t)
  }
  #path(lo,16pt,lo,103pt)
  #path(lo,103pt,hi,16pt,c:copper,w:1.6pt)
  #path(lo,103pt,k,103pt,c:accent,w:1.6pt)
  #path(k,103pt,hi,16pt,c:accent,w:1.6pt)
  #for (x,y,c) in ((lo,103pt,ink),(k,103pt,accent),(k,45pt,copper),(hi,16pt,ink)){
    place(top+left,dx:x - 2.3pt,dy:y - 2.3pt,circle(radius:2.3pt,fill:c))
  }
  #mark(126pt,83pt,[$A$],c:accent,sz:11pt)
  #mark(126pt,52pt,[$B$],c:copper,sz:11pt)
  #mark(307pt,111pt,[$x$],w:15pt)
  #place(top+left,dx:322pt,dy:14pt,block(width:118pt)[
    #set text(size:10pt)
    #set par(justify:false,leading:.45em)
    *Height on one edge*\
    $q=(1\/3,1\/3,1\/3)$

    #text(fill:accent)[$c_A=max(1,3x)$] \
    #text(fill:copper)[$c_B=1+x$]

    At $x=1\/3$ the gap is $1\/3$.
  ])
]

*Strictness at every scale.* Normalize the lengths to $1\/2,1\/2$. For $B$ the table is the sum of row costs $0,1$ and column costs $0,1,2$ plus three in position $(2,1)$. Put $r=exp(-2s)$. The separate Gibbs optimizers give
$ x=frac(r,1+r), quad q=frac((1,r,r^2),1+r+r^2). $
Since $x+q_1<1$ there is a coupling avoiding position $(2,1)$. Hence these lists realize the maximum for $B$, with cost $x+q_2+2q_3$.

At these lists $q_2<x<q_2+q_3$. Substitution gives
$ c_B-c_A=min(1-q_1-x,1-2x)>0. $
Thus $A$ does strictly better at the maximizing lists of $B$. Apply #result("6.11A").
]

This example works over $QQ_2$ with $t=2$ and $v(2)=1$. The additional point on the lifted edge is necessary even though it is redundant in the ordinary polytope. Since the placement is a line, #result("A") gives the same strict inequality for every local functional.

== When do local heights determine the result of contraction? <composition>

The arithmetic height of a tensor has a composition rule. The network here is a graph of contractions. It need not be the metric tree on which a functional is evaluated.

At each vertex $x$ put a nonzero tensor $A_x$ with one leg per incident edge end and any number of external legs. Extra passive spaces are allowed. Use equal dimensions at the two ends of any one edge. The pairing on $e$ has increasing finite Smith orders $alpha_e$. Contract to a tensor $Y$ on the external legs, grouping all passive spaces. For a *generic pairing* use independent matrices of Gauss variables of order zero at the two ends and a diagonal of independent variables $z_(e j)$ of orders $alpha_(e j)$ between them. All variables on distinct incidences and edges are independent. Fixed pairings of those orders are specializations after valued extension.

Give each external leg a decreasing probability list. Collect these as $p$, with $p_x$ at vertex $x$. Using a single decreasing probability list $q_e$ at both ends of each internal edge, put
$ M(p)=min_q (sum_x c_(A_x)(p_x,q_(partial x))+sum_e q_e dot alpha_e). $ <matching-height>
The local height treats all displayed legs as active. Give the zero tensor infinite height. If there are no active legs the height is just the minimum entry order.

#theorem("6.17", [Composition of arithmetic heights])[
For any finite graph and any pairings with the prescribed orders,
$ c_Y (p)>=M(p). $
For generic pairings equality holds in every format and for every choice of vertex tensors if and only if the graph is a forest. This criterion holds over each valued field. On a cycle over a nontrivially valued field the inequality can be strict with both sides finite, even when the output is an invertible matrix and all pairing orders are zero.
]

In particular the heights are sufficient to replace a tensor in any tree of generic contractions. Conversely equality of all filtered star values forces equality of heights by #result("6.11B"). Taking projections of the lower hull in the #link(<matching-height>)[rule] gives the corresponding gluing of ordinary polytopes at trivial valuation. For separations of marginal spectra for cycle networks over $CC$ see van den Berg et al. #citekey("BCLNWZ"), Theorem 1.6.

#proof[
*The lower bound on cost.* It suffices to prove the inequality for each highest weight test $P$ on the output, since $M$ is convex by mixing feasible lists. First use generic pairings and independent generic changes on all external legs. Specialization of just the internal variables cannot decrease the minimum coefficient order. Let $N$ be the degree of $P$, with external shapes $N p$. For the moment all edge lists $alpha_e$ are strictly increasing.

Use $G_x$ for the tuple of matrices acting at $x$, including both internal and external legs. Write the polynomial evaluation as
$ F(G,z)=sum_m z^m F_m (G), quad F_m (G)=R_m ((G_x A_x)_x). $
Here $R_m$ is integral of degree $N$ separately in each tensor, by expanding the network. If $F!=0$, choose $m$ attaining the minimum
$ nu(F_m)+sum_e m_e dot alpha_e. $
Write $b=nu(F_m)$ and $H_m$ for the reduction of $F_m$ divided first by a scalar of order $b$.

*The leading shapes match.* At either end of $e$ the row counts in $H_m$ are $m_e$. In fact $H_m$ obeys the #link(<highest-test>)[triangular rule] at every incidence. For the external legs this follows from the test. On an internal leg add a multiple of row $i$ to row $j$ for $i<j$. Moving this operation to the opposite end through the diagonal adds the reverse row multiple times $z_(e j)\/z_(e i)$, of strictly positive order for an independent multiplier of order zero. Thus the leading reduction of $F$ is unchanged. More explicitly, replace each $z_(e i)$ by a scalar of its order times a unit variable and divide $F$ by a scalar of its minimum order. The transferred operation is the identity on reduction in the Laurent polynomial ring. Comparing coefficients of the unit variables gives invariance of $H_m$ under the original row addition. Consequently $m_e$ is decreasing, and it is the same shape at the two ends.

*Separating the vertex costs.* We justify this step even when the leading coefficient is a sum with cancellations. At $x$ apply Smith reduction to the map
$ P' mapsto P'(G_x A_x) $
from the integral monomial lattice of degree-$N$ forms to the coefficient space in $G_x$. Choose an integral basis of the domain in which the nonzero images have orders $gamma_(x l)$ and give linearly independent reductions $B_(x l)$ after division by scalars of those orders. One may clear a common denominator before Smith reduction.

Expand $R_m$ in products of these bases. The coefficients are integral. Products of the normalized reductions are independent since variables at distinct vertices are disjoint. Thus every index tuple occurring in $H_m$ in the product basis has
$ sum_x gamma_(x l_x)<=b. $
Choose one maximizing this sum. Fixing the coefficient indices at all other vertices gives a nonzero slice at $x$. It satisfies the triangular rule since the operations on $G_x$ leave all other factors alone. Every label in this slice has order at most $gamma_(x l_x)$ by maximality. The slice thus belongs to the space $E_(gamma_(x l_x))$ of #result("6.11A"). Indeed multiply each corresponding basis form by an integral scalar to bring its evaluation to this common order, and lift the coefficients of the slice. By the #link(<leading-test>)[lifting argument],
$ N c_(A_x)(p_x,m_(partial x)\/N)<=gamma_(x l_x). $ <local-leading-cost>
For a vertex without active legs this estimate is just the entry bound in degree $N$. Adding proves the lower bound. If some orders coincide, pass to the limit from strictly increasing lists. For each fixed test the minimum over its finitely many terms is continuous, and the minimum on the right is either identically infinite or Lipschitz in the orders, since the lists have mass one.

*Construction on a tree.* We prove the other inequality by constructing an output test. First take the incidence sizes of #result("3.2"), counting the external and passive indices as physical coordinates. Use rational mixtures of the local exterior tests in #result("6.11C"), matching the averaged shapes $q_e$ on both sides of every internal edge. Such mixtures are dense in the joint feasible set with free external lists, by rationality of the matching equations. The height is lower semicontinuous, so it suffices to realize their costs.

Multiply the local tests to a common degree $N$ at each vertex. On the two exterior covectors of height $h$ on $e$ the resulting degrees coincide. Both are $N(q_(e h)-q_(e,h+1))$. The product of all local polynomials therefore comes from the coordinate ring in the vertex tensors, the external covectors and *rank-one* internal exterior pairings. Indeed in each monomial one can pair the individual variables at one end with the same number at the other. This coordinate ring is the image under substitution of a tensor product of two covectors into each formal pairing. The image polynomial is invariant under all incidence groups, including the groups on the external legs.

By power reductivity #citekey("FK"), Proposition 6 and Theorem 12, a positive power, say the $r$th, lifts over $ZZ$ to an invariant on unrestricted formal pairings. Take the corresponding multihomogeneous component. Substitute the exterior powers of the actual pairings. By #result("3.2") the result is an integral polynomial in the contracted tensor and the external covectors. The external covectors are passive parameters in that elimination. Substituting standard first-row wedges on the external legs gives a highest weight test of degree $r N$ and shapes $r N p$. No polarization denominator is needed.

On generic evaluation, the coefficient with internal counts $r N q_e$ is exactly the $r$th power of the product of local generic evaluations. Indeed every prefix sum of counts is maximal there, so each exterior factor of height $h$ must take precisely the first $h$ letters. This restricts each formal pairing to the rank-one value used in the lift. The coefficient is nonzero. Its order, with the diagonal orders included and divided by $r N$, is exactly the proposed cost, giving the reverse bound.

*Dimensions.* Zero padding of passive spaces preserves heights by extension and restriction of tests. On an active leg it pads lists by zeros and keeps their heights. Indeed on generic evaluation the extra rows are integral linear combinations of the first rows, whose square block is invertible on reduction. Lower triangular elimination kills them. A surviving test has zero counts there, restricts to a test in the smaller space and conversely extends by ignoring the extra rows.

Enlarge passive spaces first so that every required incidence size is at least the given one. Pad the incidences to those sizes. In the preceding construction every internal shape is padded with zeros. Hence the selected coefficient uses only the original rows and remains the same on setting all additional diagonal entries to zero and taking the original square blocks of the incidence changes. This gives the construction in the original sizes after restriction of the passive spaces. Components of a forest may be joined by edges of dimension one and order zero.

*The cycle obstruction.* Use dimension three around one cycle and dimension one elsewhere. Place identity matrices at all but one vertex of the cycle. There put the following tensor on two external legs followed by the two cycle incidences,
$ U_z=sum_(pi in S_3) op("sgn")(pi) e_(pi(1)pi(2)pi(3)pi(3))+z e_(1111). $
Take $z=0$ or $0<v(z)<infinity$. All other data are scalar units. At uniform external lists the proposed cost is zero, using uniform internal lists. We check this for $U_z$ on reduction.

The tensor $U_0$ is semistable for $SL_3^4$ in every characteristic. Its stabilizer contains the simultaneous three-cycle and the diagonal actions $(D,D,E,D E^(-1))$ for arbitrary determinant-one diagonal matrices $D,E$. Over an algebraic closure each projection of this subgroup acts irreducibly since it contains the full diagonal torus and the three-cycle. Thus the stabilizer is in no proper parabolic. By Kempf #citekey("Kem"), Theorem 6, the stabilizer of an unstable nonzero vector is contained in its proper instability parabolic. This excludes instability here. A nonvanishing homogeneous invariant is a test of uniform shape at all four sites, so #result("6.11A") gives height zero.

The rest of the cycle pairs the last two legs of $U_z$ by a matrix with diagonal entries $x_1,x_2,x_3$, all units for generic changes. Indeed the unit valuation of each follows by specializing all changes and pairings to identities. The output is the alternating matrix of #result("6.15") with $z x_1$ added to the first diagonal entry. It has determinant $z x_1^3$. By the determinant test and its uniqueness at uniform shape, the height is $v(z)\/3$, including infinity for $z=0$. This proves necessity, also for a loop or parallel edges.
]

== Realizing the generic value over a field <generic-integral>

Can one pairing realize the entire generic height over the ground field? The following bound involves only the output format.

#prop("6.18", [One choice for all output spectra])[
Choose a finite list as in #result("6.11A") for the output, adding coordinate tests if necessary. Write $b=1+sum_P deg P$. Suppose the prescribed pairing orders belong to the value group. If the residue field has more than $b$ elements, the generic height function is realized by a single choice of internal matrices over the valuation ring. For the entries of the basis changes one may use any fixed set of $b+1$ representatives of distinct residues.
]

#proof[
First fix arbitrary nonzero diagonal entries of the prescribed orders. In the expansion of #result("6.17") distinct internal monomials have different row counts in the internal change matrices, so the minimum coefficient order is unchanged. Keep the external matrices as variables. For every surviving test pick one coefficient in the external variables whose polynomial in the internal matrices has the minimum order. Divide that polynomial by a coefficient of minimum order and reduce.

Multiply these nonzero residue polynomials and the determinants of all internal changes. Each variable has degree at most $b$ in the product, since the contraction is linear separately in each change. By interpolation the product is nonzero at some point of the stated grid. Thus all the required coefficient orders survive simultaneously. Tests vanishing identically still vanish. Apply #result("6.11A"). The argument also works without external active legs, using coordinates on the passive space.
]

*An obstruction over the dyadic field.* On a single edge of dimension two take a vertex with matrix pencil
$ op("diag")(u,v,u-v) $
and the vector $e_1$ at the other vertex. Use zero edge orders. Generic pairing gives three unit Smith entries and hence zero height at uniform lists. Over $QQ_2$ every integral pair $u,v$ has $u v(u-v)$ divisible by two. Thus the height at the uniform lists is at least $v(2)\/3$, with equality at $u=1,v=-1$. The generic answer is attained over a residue extension with four elements, by choosing distinct nonzero residues. This loss occurs on a tree. It is independent of the cycle obstruction.

== A height for a fixed tensor on a tree <tree-heights>

The two ends of a cut in a fixed tensor are already paired. Replacing this pairing by a generic one can change the answer. To retain cancellations, we vary the internal bases in opposite ways at the two ends, so that the contraction stays fixed.

Fix a tree $cal(T)$ with at least one edge and a nonzero tensor $T$ in its physical spaces. Take a minimal representation with identity pairings and vertex tensors $A_x$. Choose an orientation. An internal basis change $g$ acts by $g_e$ at the tail and $g_e^(-t)$ at the head of each edge. Write $A_x^g$ for the resulting vertex tensor. These changes leave $T$ fixed. Give each edge one decreasing probability list $q_e$ of length $n_e (T)$. Define
$ cal(C)_(cal(T),T)(q)=sup_g sum_x c_(A_x^g)(q_(partial x)). $ <fixed-height>
Allow valued extensions and arbitrary invertible changes. At each vertex the physical index is passive. By minimality the definition is independent of the starting representation.

#theorem("6.19", [Heights on a fixed tree])[
+ The #link(<fixed-height>)[tree height] is a lower convex hull obtained from finitely many integral polynomials in $T$ alone, depending only on the tree and format. At each point of finite height some choice of bases attains the supremum. On a star it is exactly the height of #result("6.11A").
+ For primitive $T$ it is nonnegative. Its zero set is the domain for the residue tensor, padding lists by zeros at a rank drop.
+ With $cal(C)=cal(C)_(cal(T),T)$, increasing edge orders $alpha_e (D)$ in integral representations $D$, and positive lengths, we have
$ sup_D sum_e p_e dot alpha_e (D)&=min_(q_e ≼ p_e " for all " e) cal(C)(q), \
 Pi_(w,s)(T)&=max_q (sum_e w_e H(q_e)-s cal(C)(q)). $ <fixed-metric>
For total length one this computes both sides of #result("3.6").
]

The domain on a tree is defined by algebraic tests. At the end of this section we compare it with simultaneous spectra on the physical orbit closure.

#proof[
*Feasible orders of the local tests.* First work with the full dimensions $N_e$ of #result("3.2") and any representation with identity pairings. Pad a minimal one if desired. Use the list from #result("6.11A") at every vertex. For its test $j$ of degree $d_(x j)$, with normalized shapes $p^(x j)_e$, write
$ V_(x j)(A_x)=P_(x j)(G_x A_x) $
as a vector of coefficients in the generic matrices $G_x$. Under internal basis changes this vector transforms by right substitution in the variables $G_x$. The resulting modules are finite free over $ZZ$. They are polynomial spaces of fixed row degrees with the action of the edge groups or their inverse transposes. The proof of #result("3.1") applies verbatim to these modules, since it uses only freeness and the algebraic action over $ZZ$.

Apply that lemma to the direct sum of all these modules for the product of the edge groups. It describes a polyhedron $cal(R)$ of simultaneous bounds
$ r_(x j)<=nu(V_(x j)(A_x^g))\/d_(x j) $
for some common $g$. The inequalities are supplied by finitely many multihomogeneous invariants $F_l$ of degrees $m_(l x j)$. The central scalar on each edge gives
$ sum_j m_(l x j) d_(x j)=D_l $
independent of $x$ since the tree is connected. Each nonconstant invariant has $D_l>0$. Put
$ a_(l x j)=m_(l x j)d_(x j)\/D_l, quad b_l=v(F_l ((V_(x j)(A_x))_(x,j)))\/D_l. $
For each $l,x$ the $a_(l x j)$ sum to one in $j$. We have
$ cal(R)={r:a_l dot r<=b_l " for all " l}. $ <basis-prices>
Each $b_l$ is a normalized polynomial order on $T$ alone. Indeed the substituted invariant is unchanged under all internal basis changes. On the dense open set of invertible outgoing identifications, the argument of #result("3.2") moves all vertex tensors but the root to standard identifications, leaving $T$ at the root. This gives an integral polynomial identity, including on the boundary.

*Matching by linear programming.* Let $Q$ be a nonempty polytope of allowed tuples of decreasing edge lists, possibly a single tuple. Write $M(Q)$ for the polytope of vertex mixture weights $u_(x j)$ summing to one at each vertex whose averaged shapes $sum_j u_(x j) p^(x j)_e$ agree at each edge and give some $q in Q$. Then
$ sup_g min_(q in Q) sum_x c_(A_x^g)(q_(partial x))
 &=sup_(r in cal(R)) min_(u in M(Q)) u dot r \
 &=min_(theta_l>=0, sum theta_l=1, sum theta_l a_l in M(Q)) sum_l theta_l b_l. $ <order-minimax>
In the last minimum use only finite $b_l$. The empty minimum is infinite. For the first equality, bounds in #link(<basis-prices>)[the polyhedron] are realized simultaneously. For the reverse, at a fixed $g$ cap the infinite orders by a common real number and send it to infinity. When $M(Q)$ is nonempty the minimum occurs at one of its finitely many vertices. This proves convergence also for infinite cost.

For the second equality maximize a variable $t$ subject to $r in cal(R)$ and $t<=u dot r$ at all vertices of $M(Q)$. Dual multipliers for these last inequalities mix the vertices to a point of $M(Q)$. Those for the first inequalities give the same point as $sum theta_l a_l$, forcing $sum theta_l=1$ by summing at any one vertex of the tree. This proves the formula by linear programming duality, with attainment at finite cost.

For $Q={q}$ the left side is the tree height in the current dimensions. In particular for general $Q$ the answer is the minimum over $Q$ of that height. The admissible $theta$ with matching shapes but unrestricted $q$ form a fixed rational polytope before discarding infinite terms. Discarding them takes a face. At each vertex of this polytope the average cost is the normalized order of a single product of the integral polynomials above, by clearing denominators. Taking the lower hull of the resulting points proves the finite formula. For primitive $T$ all orders are nonnegative, and exactly the products with unit value survive reduction.

*Removing the padding.* In full dimensions the polyhedron and hence the height are identical for every representation of $T$. Start with a padded minimal one. A basis change acts at the two ends of an edge by embeddings $S_x,S_y$ of the active spaces with $S_x^t S_y=I$. By Smith reduction write $S_x=U_x h_x$, $S_y=U_y h_y$, where the $U$ are integral with integral left inverses and the $h$ are square invertible. The $U$ just pad the lists by zeros by #result("6.17"). Replace $h_y$ by
$ h_x^(-t)=(U_x^t U_y) h_y. $
This additional integral map cannot lower the local height. Indeed right substitution by any integral matrix in the generic variables cannot decrease coefficient orders. Carry out these replacements on all edges. Conversely every minimal basis change extends by the identity. Hence the full answer is the minimal answer on the padded lists and infinite elsewhere. This also verifies the zero-set assertion when ranks drop.

*Comparison with the edge orders.* Fix an integral minimal network. Put its pairings in Smith form and absorb each diagonal into one end, leaving identity pairings. The #link(<height-bound>)[height inequality] applied to the integral vertex tensors before absorption gives
$ cal(C)(q)>=sum_e q_e dot alpha_e (D). $
If $q_e ≼ p_e$, the right side is at least the corresponding sum for $p$. This proves one inequality in the first #link(<fixed-metric>)[formula].

For the other direction take $Q$ given by these majorization bounds. Fix any internal basis change and a nonvanishing generator $f$ of #result("3.3"). Evaluate it after replacing the identity pairings by generic pairings of orders zero. The coefficient order can only decrease since the original value is a specialization. Apply the #link(<local-leading-cost>)[local bound] of #result("6.17") to this polynomial, leaving all physical indices passive. It gives common edge lists majorized by the shapes of $f$ and a sum of local heights at most $v(f(T))\/deg f$. Indeed each exterior factor uses distinct letters, so the majorization holds for every internal count tuple. At ties use a fixed leading tuple along a subsequence of strict perturbations.

Mix over generators and use convexity. By #result("6.4") the minimum average cost among generators whose mean lists are majorized by $p$ equals the left side of the first #link(<fixed-metric>)[formula]. Thus for every fixed basis change the minimum over $Q$ is at most that side. By #link(<order-minimax>)[the matching argument] this bound survives interchanging the supremum over basis changes with the minimum over lists. This gives equality.

The second formula now follows from #result("3.3") and Schur concavity. Explicitly the first equality identifies the minima of both costs under every majorization bound. Replacing a tuple by one majorized by it can only increase the entropies. Apply this in both directions.

*Star case.* Start with the physical tensor at the center and identities at the leaves. The identity choice gives $cal(C)(q)>=c_T (q)$. After any internal changes each leaf is a matrix with one active leg. Its height is the expectation of its Smith orders under the assigned list. The lower bound follows from #link(<height-bound>)[the height inequality], and minimum minors of every size realize the uniform prefix lists, whose convex combinations give all decreasing lists. Absorbing the leaf maps back into the center gives $T$. By the #link(<tilted-height>)[filter formula] and specialization of the basis changes, the height of $T$ is at least the changed central height plus these expectations. This proves the reverse inequality.
]

== An inverse for the fixed tree <tree-inverse>

The supremum in #result("6.19") becomes an infimum when we measure the filtered tensor. A simultaneous change of bases leaves the original tensor fixed, but can change its value after insertion of a filter.

In the minimal identity representation replace each pairing, after the internal changes $g$, by a generic pairing of orders $a_e$ as in #result("6.17"). Keep the physical sites at the original vertices. Write $Y_g (a)$ for the result. For these generic pairings one has
$ Pi_(w,s)(Y_g (a))=max_q (sum_e w_e H(q_e)-s sum_e q_e dot a_e-s sum_x c_(A_x^g)(q_(partial x))). $ <local-score>
To see this, first take rational mixtures of vertex tests whose edge lists match. The rank-one construction of #result("6.17") gives a form of degree $N$ on the physical tensor. Its normalized order is at most the sum of the chosen local costs and $sum_e q_e dot a_e$. On an integral representation with Smith orders $beta_e$ its normalized order is at least $sum_e q_e dot beta_e$ by the exterior degrees. Apply Gibbs at the minimum and use density of rational mixtures in the matching polytope. This gives the lower bound.

Conversely, take each nonvanishing generator of #result("3.3") with the physical legs passive. The #link(<local-leading-cost>)[leading coefficient bound] gives matching lists with total cost, including the pairings, at most the normalized order of that generator. Its exterior degrees majorize these lists. At ties take a fixed leading tuple along a subsequence of strictly increasing perturbations. Mixing with the maximizing proportions of #result("3.3") gives the upper bound by convexity of costs and Schur concavity of entropy. See also #extra("res-16.1")[Theorem 16.1] in the full edition for the identification of the maximizing lists.

#theorem("6.20", [Filtered recovery on any tree])[
Let $a_e$ be increasing lists, with final infinite orders allowed by setting the corresponding diagonal entries to zero. Keep at least one letter on each edge. Then
$ inf_g Pi_(w,s)(Y_g (a))=max_q (sum_e w_e H(q_e)-s sum_e q_e dot a_e-s cal(C)_(cal(T),T)(q)). $ <filtered-tree>
At zero orders this infimum equals $Pi_(w,s)(T)$ and is attained. For $a_(e j)=-(w_e\/s)log p_(e j)$ define $L(p;s)$ to be the infimum. Then
$ -L(p;s)&=min_q (sum_e w_e D(q_e||p_e)+s cal(C)_(cal(T),T)(q)), \
 cal(C)_(cal(T),T)(p)&=lim_(s arrow.r 0^+) frac(-L(p;s),s). $
Finitely many choices of $p$, depending only on the tree and dimensions, suffice to recover the full height.
]

#proof[
Use the #link(<basis-prices>)[polyhedron] of #result("6.19") in the minimal dimensions. Let $M$ be the compact polytope of matching mixtures, restricting to lists supported on the retained letters. The tuple of pure first letters is always available. Write $q(u)$ for the lists of $u in M$. The #link(<local-score>)[generic formula] remains valid with deleted letters by taking limits of increasing orders. Indeed its right side converges by compactness, while on the left #result("3.3") uses just finitely many polynomial coefficient orders. The output stays nonzero by genericity.

Put $f(u)=sum_e (s q_e (u) dot a_e-w_e H(q_e (u)))$. Negating the desired infimum gives
$ sup_(r in cal(R)) min_(u in M) (f(u)+s u dot r)
 =min_(u in M) (f(u)+s sup_(r in cal(R)) u dot r). $
The left expression follows as in #link(<order-minimax>)[the matching argument], now using compactness as missing costs tend to infinity. For the interchange use convexity and continuity of $f$. Explicitly, for any number strictly below the right side, finitely many choices of $r$ suffice by compactness to beat it at every $u$. The attainable vectors of the corresponding costs, closed upwards, form a closed convex set. Separating the constant vector at that number gives a convex combination of the chosen $r$ working for every $u$.

By #result("6.19") minimizing the support number $sup_r u dot r$ at fixed lists gives exactly the tree height. This proves the #link(<filtered-tree>)[identity]. At zero orders choose an integral minimizing representation in Smith form and absorb its diagonals into one end on every edge. This is one allowed change of the minimal identity presentation. The local heights then bound the respective expected orders from below, so Gibbs gives attainment at this choice.

The remaining identities follow as in #result("6.11B"). Use the finitely many projected vertex lists of the mixture polytope in #result("6.19") as targets. Rank patterns are finite and one may take the union over them. The optimization over internal bases and the limit in scale remain part of each measurement.
]

*Why the internal optimization matters.* On a two-edge path represent a matrix by outer factors $D=op("diag")(1,t)$ with $v(t)=h>0$. Use either the identity or the swap as central factor. The local heights are the same. For equal lists $(1-x,x)$ on both edges their sum is $2h x$. The actual products have Smith orders $0,2h$ and $h,h$. Their fixed tree heights are $2h x$ and $h$ respectively. Indeed the middle matrix forces the two lists to agree and one can absorb the entire product into a single factor. Thus replacing the prescribed pairings by generic ones in just one presentation can erase a strict difference in height.

*Which spectra on a tree?* Even over trivially valued $CC$, the tree domain in #result("6.19") can exceed the convex hull of the simultaneous cut spectra from the physical orbit closure. Take the four singleton cuts and $12 "|" 34$ on the two wires $E_13 ⊠ E_24$. Every tensor in the nonzero orbit closure under the four physical groups remains a product on $13 "|" 24$. If its spectrum at $12 "|" 34$ is pure, both wires have rank one, so each singleton spectrum is pure. The same implication holds in the convex hull.

In the tree domain, however, the uniform binary singleton lists and the pure middle list have height zero. Use identity leaf maps and at each of the two interior vertices the identification of two binary indices with a four-dimensional middle index. Opposite changes on the four leaf edges cancel in the following upper bound for the sum of local heights. Each leaf contributes half a determinant order, and the determinant of the slice at its neighboring vertex contributes the negative of that amount.

More explicitly, let $g$ be the change on the middle edge at the left vertex. After this cancellation the two slice tests bound the total by
$ (nu(Q(g^t x))+nu(Q(g^(-1) x)))\/2, quad Q(x)=x_1 x_4-x_2 x_3. $
Indeed the determinant of the first slice is a degree-two test with the two uniform lists and the pure list. The determinant of the polar matrix of $Q$ is a unit, so $4nu(Q(g^t x))<=2v(det g)$, and likewise for $g^(-1)$ with opposite determinant order. This gives the claimed upper bound zero for every change, also over extensions. Nonnegativity proves equality. The example concerns the joint lists on a fixed tree. The star assertion in #result("6.11A") uses only the active one-leg spectra.

== How much can one scale detect? <scale-data>

Both inverses take a limit as $s$ tends to zero. We now determine exactly which part of the height can be recovered at a fixed positive scale. Keep the sum of the positive weights equal to one. Allowing arbitrary total length at fixed scale would already vary the effective scale. Use the generic filters of #result("6.11B") on a star or the optimized filters of #result("6.20") on a tree. In either case let $cal(C)$ denote the height and $F_(w,s)(a)$ the filtered log value for increasing orders $a$.

#theorem("6.21", [Recovery at bounded scales])[
1. For fixed $w,s$, the readings for all filters determine, and are determined by, the function
$ J_(w,s)(p)=min_(q_i ≽ p_i " for all " i) (s cal(C)(q)-sum_i w_i H(q_i)). $ <visibility>
Here $q_i$ majorizes $p_i$. This is the reverse direction from the first minimum in #result("6.19").
2. On the binary tripod $X_lambda$ of #result("6.13"), the readings at scale $s$ for *all* weights and filters determine exactly
$ min(v(1+lambda),log(2)\/(3s)). $ <visible-contact>
3. A set of positive scales suffices for universal recovery by these measurements if and only if its infimum is zero. Even adaptive procedures using only finitely many such readings on every input cannot always recover the height of an unknown tensor.
]

#proof[
Write $Psi(q)=s cal(C)(q)-sum_i w_i H(q_i)$. Then $-F_(w,s)(a)=min_q (Psi(q)+s q dot a)$, with the dot product summed over legs or edges. For finite orders one has
$ J_(w,s)(p)=sup_(a " increasing") (-F_(w,s)(a)-s p dot a). $
Indeed write each list in tail coordinates $sum_(j>h) p_j$. Majorization by $q$ says that the tails of $q$ are at most the prescribed tails. The epigraph in these coordinates is the epigraph of $Psi$ enlarged by nonnegative increments in all tails. It is closed and convex by compactness of the lists and lower semicontinuity. Separating a point strictly below it gives a lower support with nonpositive slopes. These slopes are exactly $-s(a_(h+1)-a_h)$. The vertical coefficient can be taken nonzero since the pure first lists are feasible. Conversely minimizing $J_(w,s)(p)+s p dot a$ gives $-F_(w,s)(a)$. Infinite orders follow by limits.

For $X_lambda$ put $d=v(1+lambda)$ and let $x_i$ denote the smaller probabilities. The #link(<cube-cost>)[height formula] becomes
$ cal(C)(x)=d (sum x_i-1)_+ $
on the binary triangle inequalities with $0<=x_i<=1\/2$, restricting to $sum x_i<=1$ at cost zero if $d$ is infinite. Subtracting the first order on each leg leaves nonnegative gaps $a_i$. On the part $sum x_i>=1$ the objective is
$ s d+sum_i (w_i h(x_i)-s(d+a_i)x_i). $
Its unconstrained maximizer has entries $x_i^*=(1+exp(s(d+a_i)\/w_i))^(-1)$. If their sum is at most one, every point strictly above that plane is improved by moving toward $x^*$ up to the plane. The intersection is feasible since each coordinate is at most $1\/2$. Thus the maximum is already attained on the part independent of $d$.

Set $b=log(2)\/3$. We claim $sum_i (1+exp(b\/w_i))^(-1)<=1$. For $f(t)=(1+exp(b\/t))^(-1)$, $f(0)=0$, the tangent at $1\/3$ majorizes $f$. Indeed $f''$ has the sign of $(b\/t) tanh(b\/(2t))-2$, changing once from positive to negative before $1\/3$. The tangent dominates on the concave interval and has positive intercept $1\/3-2 log(2)\/9$, hence dominates on the convex interval too. Sum the three tangent bounds. Consequently no filter or choice of weights distinguishes $s d>=b$ from infinite $d$. Below this threshold the equal-weight unfiltered value in #result("6.13") is strictly decreasing in $d$, proving the #link(<visible-contact>)[claim].

The inverse formulas give sufficiency of scales accumulating at zero. Over $QQ_2$ with $v(2)=1$ compare $lambda=-1$ with $lambda=2^m-1$ for arbitrarily large $m$. The heights even have different domains, but all readings at scales bounded below by any prescribed positive number agree once $m$ is large enough. For an adaptive rule terminating on $lambda=-1$, apply this to its finite transcript. The same answers force the same queries and the same output on a distinct height.
]

== Certifying recovery from finite-scale readings <height-certificate>

Normalize the tensor to be primitive. The filter selecting only the first letters recovers the scalar order removed in this normalization. The pure local heights sum to at most the minimum entry order by contraction, with equality in the standard representation rooted at the tensor.

Use a finite rational set $S$ of candidate lists for the lower hull, as in #result("6.11A") or #result("6.19"), including all candidates before discarding infinite costs. Fix $p in S$. Choose $delta>0$ at most the distance from $p$ to the convex hull of *each* nonempty subset of $S$ whose hull excludes $p$. Such a number exists by finiteness. Distances use the Euclidean norm on the tuple of lists.

#theorem("6.22", [A finite certificate for a height])[
Put $V=-L(p;s)\/s$ using the #link(<height-inverse>)[star inverse] or #result("6.20"), and $B=delta^2 min_i w_i\/(2s)$. If $V<B$, then $p$ belongs to the domain and
$ V<=cal(C)(p)<=frac(2V,1+sqrt(1-V\/B)). $ <height-bracket>
For points in the domain the width tends to zero as $s$ decreases to zero. Given the presentation and a discrete value group, exact recovery by finitely many adaptive readings is equivalent to finite identification of the domain. A tree reading includes the internal optimization.
]

#proof[
For a trial $q$ put $r=norm(q-p)$. The relative entropy term divided by $s$ is at least $B(r\/delta)^2$. Indeed on a probability simplex the Hessian of negative entropy is at least the identity, and one restricts to the support of the target before passing to the boundary. The height is nonnegative, so $V<B$ forces every minimizer to have $r<delta$.

Take such a minimizer $q$ and a simplex of a lower face containing it, with vertices among the finite candidates. By the distance choice it contains $p$ as well. Thus $cal(C)(p)$ is finite. If $q!=p$, continue the ray from $p$ through $q$ to the last point in that simplex. There some barycentric coordinate positive at $p$ vanishes. Hence the last point lies on a face excluding $p$, at distance at least $delta$. Affinity and nonnegativity give
$ cal(C)(q)>=(1-r\/delta) cal(C)(p). $
This holds also at $q=p$, so $V>=min_(0<=u<=1)((1-u) cal(C)(p)+B u^2)$.
The minimum is $B$ if $cal(C)(p)>=2B$, and $cal(C)(p)-cal(C)(p)^2\/(4B)$ otherwise. Solving the latter inequality gives the #link(<height-bracket>)[upper bound]. For the reverse use $q=p$ as a trial. Since $V<=cal(C)(p)$ and $B$ tends to infinity as $s$ decreases, the width tends to zero.

For discrete orders the finite candidate costs lie in a known lattice by their degree denominators. At a rational target a minimizing simplex uses rational barycentric coordinates drawn from a finite list, so all finite $cal(C)(p)$ lie in a common known lattice. Given the domain, apply the bound at each surviving candidate, decreasing the scale until the interval contains just one lattice point. The finite lower hull then gives $cal(C)$. The converse follows since the height determines its domain.
]

If instead all finite candidate costs have a known upper bound, take $B$ above it at every target. Then $V<B$ detects membership. With discrete orders, increasing $B$ further makes all intervals shorter than the lattice spacing. One sufficiently small scale then suffices.

*Binary example.* For #result("6.13") use the five candidate shapes of #result("6.12") and the uniform target. Counting both entries per arm gives $delta^2=1\/6$. Take equal weights, $v(2)=1$, $lambda=7$ and $s=1\/64$. Here $B=16\/9$ and
$ V=64(log 2-3\/64-log(1+exp(-9\/64)))=1.341927 dots $
by #result("6.13"). The #link(<height-bracket>)[upper endpoint] is below $1.796$. Only one half-integer fits, $3\/2$, recovering contact order three over $QQ_2$.

#block(breakable: false, above: 13pt)[
  *What joining the two sites changes.* Over $QQ_2$ with $v(2)=1$, use the tensors $B_lambda$ and $X_lambda$ in #result("6.16") and #result("6.13"). After restoring the original order of sites, one fixed integral map carries the four-site tensor to the three-site tensor. Write $x$ for a smaller binary probability. The vertical coordinate in both plots is the height.

  #let chart(right) = block(height:182pt, above:7pt)[
    #let copper = rgb("#964324")
    #let pine = accent
    #let navy = rgb("#344970")
    #let mark(x,y,body,c:ink,w:36pt,size:9.6pt) = place(top+left,dx:x - w/2,dy:y,box(width:w,align(center,text(size:size,fill:c,body))))
    #let lineat(x,y,u,v,c,width:.55pt,dash:"solid")=place(top+left,line(start:(x,y),end:(u,v),stroke:(paint:c,thickness:width,dash:dash)))
    #let ox=24pt
    #let ex=166pt
    #let xx(t)=ox+(ex - ox)*t
    #let yy(v)=153pt - 72pt*v
    #let start=if right {2/3}else{0}
    #mark(109pt,1pt,if right [*Three leaves*] else [*Four leaves*],w:150pt,size:10.8pt)
    #mark(109pt,16pt,if right [$v(lambda+1) (3x-1)_+$] else [$v(lambda-1) x$],w:188pt)
    #for j in range(4) {
      lineat(ox,yy(j/2),ex,yy(j/2),rgb("#cbd5da"))
      mark(9pt,yy(j/2)-5.3pt,([0],[0.5],[1],[1.5]).at(j),w:18pt,size:9pt,c:quiet)
    }
    #lineat(ox,yy(0),ox,yy(1.5),quiet)
    #lineat(ox,yy(0),ex,yy(0),quiet)
    #lineat(ex,yy(1.5),ex,yy(0),rgb("#b4c2c7"),dash:"dashed")
    #if right {
      lineat(xx(2/3),yy(1.5),xx(2/3),yy(0),rgb("#b4c2c7"),dash:"dashed")
      lineat(ox,yy(0),xx(2/3),yy(0),ink,width:1.65pt)
      mark(xx(2/3),158pt,[$1\/3$])
    }
    #for j in (3,2,1) {
      let col=(navy,pine,copper).at(j - 1)
      let lab=if right {([5, 9],[3],[7]).at(j - 1)} else {([3, 7],[5],[9]).at(j - 1)}
      lineat(xx(start),yy(0),ex,yy(j/2),col,width:1.45pt)
      place(top+left,dx:ex - 2pt,dy:yy(j/2)-2pt,circle(radius:2pt,fill:col))
      mark(190pt,yy(j/2)-5.6pt,lab,w:36pt,c:col,size:10pt)
    }
    #mark(ox,158pt,[$0$])
    #mark(ex,158pt,[$1\/2$])
    #mark(201pt,158pt,[$x$])
  ]
  #grid(columns:(1fr,1fr),gutter:13pt,chart(false),chart(true))
  #set text(size:10.4pt)
  The labels at the right of each curve are the parameters $lambda$. On the ray $(x,0,x,0)$ of the four-site polytope the slope distinguishes $5$ and $9$. On the diagonal $(x,x,x)$ of the tripod the heights separate $3$ and $7$ once $x>1\/3$. The two coincidences in this figure hold on the entire respective polytopes.
]

== What the correspondence recovers <conclusion>

The #link(<criterion>)[noncrossing criterion] identifies the families of cuts for which polynomial interpolation and charged rank growth define one value in every format. The #link(<tree-heights>)[tree height] records a cost at each compatible tuple of spectra before entropy maximization. Its zero set on a primitive tensor gives the domain after reduction. Positive heights distinguish tensors with the same reduction, as the #link(<root-contact>)[two-root example] shows.

*Which measurements suffice?* On a binary tripod the unfiltered values recover all five orders. In larger formats even all unfiltered values can miss part of the height (#result("6.15")). Generic diagonal filters recover it on a star (#result("6.11B")). On a fixed tree one also optimizes over internal bases (#result("6.20")). Finitely many target lists suffice, but the scales must approach zero for universal recovery (#result("6.21")). With discrete orders and known domain, #result("6.22") gives a finite stopping criterion.

*Where uniqueness enters.* These inverses use the largest local functional. Would arbitrary choices of local functional give the same recovery on a star? For a fixed number of leaves this is equivalent to uniqueness on stars, as #extra("res-7.10A")[Corollary 7.10A] in the full edition shows. The unfiltered recovery for binary tripods in #extra("res-6.14")[Theorem 6.14] uses the special form of their five tests.

// Companion. Supplements S1 to S4 retain their original result numbers.
#if not foundation [

#set page(header: running([Companion proofs and applications],companion:true))
#heading(level:1,numbering:none)[Proofs, extensions and applications] <extended>

The #link(<guide>)[foundation article] proves the noncrossing criterion and the height formula. The four supplements below collect refinements of those proofs. Sections 7–19 apply the formulas to questions about uniqueness, algebraic invariants, spectra and rank. The result numbers are shared across both editions. For the dependence of the central identity on earlier product theorems, see the #link(<alternative-route>)[second proof in S4].

#block(above:12pt,below:12pt)[
 #set text(size:10.4pt)
 #set par(justify:false)
 #table(columns:(32%,1fr,8%),inset:(x:4.5pt,y:5.5pt),stroke:(x:none,y:rule),align:(left,left,right),
   table.header([*Companion material*],[*Question*],[*Page*]),
   ..guide-row(<supp-1>,[S1 #h(3pt) Valued extensions],[How do functionals change with the field?]),
   ..guide-row(<supp-2>,[S2 #h(3pt) Four sites],[How does $v(2)$ affect crossing cuts?]),
   ..guide-row(<supp-3>,[S3 #h(3pt) Optimal forms],[When does one polynomial attain the value?]),
   ..guide-row(<supp-4>,[S4 #h(3pt) Precision],[What rank gives a prescribed accuracy?]),
   ..guide-row(<uniqueness>,[§§7–8 #h(3pt) Local rules],[What do the rules force at a junction?]),
   ..guide-row(<inverse>,[§9 #h(3pt) Moving a site],[What does a change in geometry recover?]),
   ..guide-row(<matrices>,[§10 #h(3pt) Matrix families],[How do determinants enter the derivative?]),
   ..guide-row(<algebras>,[§11 #h(3pt) Finite algebras],[What do orders and residue signs detect?]),
   ..guide-row(<plane>,[§§12–14 #h(3pt) Geometry],[How does the answer change in the plane?]),
   ..guide-row(<energy>,[§§15–16 #h(3pt) Measures],[Which spectra describe the metric?]),
   ..guide-row(<unrestricted>,[§§17–19 #h(3pt) Rank],[When does a single tree attain the rate?]),
   ..guide-row(<references>,[References],[Bibliography for both parts]))
]

== Three applications of the same formula

*Multiplication and evaluation.* For the roots $0,2$ take $v(2)=1$ and sites at pairwise distance one. The coefficient of $s$ in $(3\/2) log 2-f_s$ at zero for regular multiplication is $1\/2$ on a tripod and zero in the plane. For the action on the normalization the coefficients are $1\/2$ and $1\/3$. See #result("D"), #result("12.2") and #result("13.8"). The application notes work out this example.

*Real critical points.* Two positive sample paths in a covariance model agree on the projected colengths in every power, yet their absolute alternating Morse counts are two and zero. A residue sign distinguishes them in the #link(<real-application>)[four-sheet family]. The general method for rational semialgebraic tests is given in #result("11.17").

*Marginal spectra.* The tree value gives a relative entropy projection onto the feasible spectra. The associated Monge–Ampère measure records the distribution of those spectra for a Haar-random complex unit tensor (#result("I")). The extension to prescribed vertices begins with #result("16.1").

#supplement("1", [Fields, specialization and polynomial approximation]) <supp-1>

These arguments justify passage between valued fields and the use of independent variables in the later sections.

== Change of valued field

#theorem("2.4", [Scalar extension])[
For every valued extension $L\/K$, each local functional over $K$ extends to one over $L$ at the same scale, simultaneously on all sites. This holds also when the valuation on $K$ is trivial and that on $L$ is nontrivial. The assertion uses only the rules of #result("2.1"), with arbitrary prescribed positive widths on sets of two or more sites.
]

For the ordinary scalar extension argument in the asymptotic spectrum see #citekey("EG"), Lemma 2.3. To incorporate a valuation we first impose the restriction order on integral tensors having at least one unit entry. A second step prescribes the values of arbitrarily small scalars.

#proof[
*The semiring.* Fix a finite set $J$ of at least two sites, of width $W$, and insert trivial legs. Use the direct sum on $J$ throughout. Over $L$ take zero and the integral arrays with a unit entry, modulo mutual restriction by integral maps. These form a commutative semiring with a Strassen preorder. Indeed addition and multiplication preserve restriction. On the natural numbers, represented by diagonals, the order is the usual one by a flattening rank. Every nonzero element dominates one by entry selection and is dominated by a natural number by entry expansion.

The subsemiring theorem #citekey("Zui"), Corollary 2.18, extends a monotone unital homomorphism into $RR_(>=0)$ from any subsemiring equipped with the *induced* order. We prescribe $phi=exp(f_s\/W)$ on the image from $K$. We must prove monotonicity for restrictions available over $L$.

*Nontrivially valued base.* Suppose $X$ is obtained from $Y$ over $L$ by integral maps. The same equations and valuation inequalities with coefficients in $K$ hold in an algebraic closure of the completion of $K$ by quantifier elimination for nontrivially valued algebraically closed fields #citekey("Mar"), Theorem 4.4. Indeed they hold in an algebraic closure of $L$, and the quantifier-free conditions agree on $K$.

The functional extends to the completion by continuity. In fixed format $exp(f_s\/W)$ is subadditive and lies between $exp(-s nu\/W)$ and this bound times the number of entries. Approximation therefore preserves all the rules. The new maps use a finite extension of the complete field. In a fixed basis containing one, coordinates of integral elements have orders bounded below uniformly by finite-dimensional norm equivalence. Take the $N$th power of the restriction and expand each grouped map in that basis. Project to the coefficient of one. This expresses $X^(⊠ N)$ as a bounded number of restrictions of $Y^(⊠ N)$ over the completion with bounded denominators, since $J$ is fixed. Clearing them and adding costs only $O(1)$ in log value. Division by $N$ proves monotonicity. For two trivial valuations the same proof uses a finite extension by specialization at a maximal ideal of the finitely generated coefficient algebra.

*Starting with a trivial valuation.* Now let $K$ have trivial valuation and $L$ nontrivial valuation. Take $z in L$ of order $b>0$. It is transcendental over $K$. It suffices to extend first to $K(z)$, with valuation $b$ times order at zero. This time prescribe the homomorphism on the larger subsemiring of direct sums of $z^j X_j$, $j>=0$, with $X_j$ over $K$ and $X_0!=0$, and on zero. Set
$ Phi(X)=sum_j lambda^j phi(X_j), quad lambda=exp(-s b\/W). $
This rule is additive and multiplicative on presentations. Suppose $X$ is an integral restriction of $Y$ over $K(z)$. Group the summands in their $N$th powers by total exponent $d$, calling the constant arrays in these groups $X_(N,d),Y_(N,d)$. All exponents are $O(N)$. Expand the grouped maps at zero. Comparing coefficients of $z^d$ and folding the ordinary sum gives
$ phi(X_(N,d))<= (1+d)^(abs(J)) sum_(e<=d) phi(Y_(N,e)). $
Indeed the grouped map at each site contributes a nonnegative power at most $d$. Zero padding does not change values. Multiply by $lambda^d$ and sum. Since $lambda<=1$ we get $Phi(X)^N<= "poly"(N) Phi(Y)^N$. Taking roots proves monotonicity and hence independence of presentation.

*Restoring the other arrays.* Write $psi$ for an extension on the semiring with a unit entry. For every integral array put $F(X)=psi(1 ⊕ X)-1$. This is monotone and nonnegative. Expanding $(1 ⊕ X) ⊕ (1 ⊕ Y)$ and $(1 ⊕ X) ⊠ (1 ⊕ Y)$ gives additivity and then multiplicativity. It agrees with $phi$ on integral base arrays. On integral scalars it equals $exp(-s v\/W)$. Indeed units have value one. For positive orders bound powers on both sides by powers of one prescribed scalar of positive order, rounding the exponent ratio up and down. Thus entry selection gives positivity on nonzero arrays. Extend $F$ by clearing scalar denominators. Multiplicativity on scalars makes this independent of the choice and preserves monotonicity.

For a direct sum of two nonzero arrays on $S subset.eq J$, its $N$th power groups by the number $j$ of first summands. Each group is the corresponding product times a shared label on $S$ of size $binom(N,j)$. Its value under $W log F$ is
$ j f(X)+(N-j)f(Y)+W(S)log binom(N,j), quad f=W log F. $
These labels are over the base. The maximum bounds the power from below by projection and from above up to $W log(N+1)$ by ordinary addition. This gives the required rule by the binomial theorem, also at width zero by taking the maximum.

Finally use compactness. The possible values on each nonzero tensor lie in a fixed closed bounded interval by the entry bounds. Every finite list of requirements, including agreement on base arrays, holds on the union of the sites involved. The rules are closed there, so all requirements hold simultaneously. A space with just one site uses the entry rule.
]

== A largest extension for the Gauss valuation

Give $m$ independent variables $U_i$ orders $b_i in RR$. Extend $v$ to $K(U)$ by the Gauss rule
$ v(sum_e a_e U^e)=min_e (v(a_e)+b dot e). $
The following uses the coefficient formula of #citekey("ATG"), Section A4. Scalar extension supplies its hypotheses for arbitrary fields and arbitrary original functionals.

#cor("2.5", [Gauss extension])[
There is a pointwise largest extension $f^G$ of $f_s$ to this field. For a nonzero polynomial array $T(U)$ of total degree at most $d$ on sites of width $W$ put
$ A_N=max_e ( f_s ([U^e] T^(⊠ N))-s b dot e). $
Then
$ abs(N f^G (T)-A_N)<= W log binom(N d+m,m). $
If every entry is a constant times a monomial with exponent vector a sum of weights on its individual indices, all extensions agree on $T$.
]
#proof[
The ordinary sum bound gives $N f'(T)<=A_N+W log M$ for every extension $f'$, with $M=binom(N d+m,m)$. This includes width zero. In the last case group the power at each site by total weight. Each of the polynomially many tuples of classes is a projection and has a single monomial. Its value is forced. Taking the maximum incurs only logarithmic error, which proves agreement.

Use #result("2.4") in a valued extension with infinite residue field and elements $c_i$ of orders $b_i$. One can take an algebraic closure of the Gauss field. Evaluate $U_i=c_i u_i$ at units whose residues range along an ultrafilter containing every nonempty Zariski open condition on residue tuples. These conditions have the finite intersection property. After division by a coefficient of minimal order in the rescaled polynomial, its reduction is nonzero. Thus any fixed rational expression has its Gauss valuation on a large set, where large means belonging to the ultrafilter.

Take the ultralimit of the values on evaluated arrays. Entry bounds give finiteness for nonzero arrays and the rules pass to the limit since each uses finitely many valuation conditions. On a large set $T(c u)$ has value at most this limit plus $epsilon$. The residue tuples there are Zariski dense, so $M$ such evaluations interpolate all monomials of degree at most $N d$ by a matrix invertible on reduction. Apply its integral inverse to the powers to obtain $A_N<=N(f^G (T)+epsilon)+W log M$, denoting the limit by $f^G$. Send $epsilon$ to zero. Division by $N$ and passage to the limit give maximality, also on fractions by clearing denominators.
]

== Specialization at a differentiable point

#theorem("2.6", [Specialization of a polynomial tensor])[
Fix a placement, a local functional $f$ of scale $s>0$ over $K$ and a nonzero polynomial tensor $T(U)$. Let $g(b)$ be its value in the largest Gauss extension of #result("2.5") with variable orders $b in RR^m$. Then $g$ is finite and convex. For *any* extension $f'$ of $f$ and any nonzero scalars $x_i$ of orders $b_i$,
$ f'(T(x))<=g(b), quad "with equality if " g " is differentiable at " b. $
No independence of the scalars or of their initial forms is required.
]
#proof[
Put $A_e=x^e [U^e] T(U)^(⊠ N)$. By #result("2.5") we have
$ max_e (f'(A_e)-s (b'-b) dot e)=N g(b')+O(log(N+1)). $
This proves convexity on taking limits. The coordinate bounds give finiteness. Summing at $b'=b$ and dividing by $N$ proves the inequality.

Assume differentiability and put $a=-nabla g(b)\/s$. Outside any fixed box $norm(e\/N-a)_infinity<=epsilon$ there is a $c>0$ such that, for large $N$,
$ f'(A_e)<=N(g(b)-c). $
Otherwise some sequence outside the box with values divided by $N$ tending to $g(b)$ has $e\/N$ converging to a vector $a'$ different from $a$, by the degree bound. The displayed maximum would give the supporting slope $-s a'$ at $b$.

Suppose $f'(T(x))<g(b)$. Consider the coefficients
$ B_j=[Y^j] T(x_1 (1+Y_1),dots,x_m (1+Y_m))^(⊠ N)
 =sum_e (product_i binom(e_i,j_i)) A_e. $
There exist $delta,c'>0$ such that $f'(B_j)<=N(g(b)-c')$ for $sum j_i<=delta N$. Indeed at most $delta N$ slots use a nonconstant coefficient. The others contribute $f'(T(x))$ each. With $h$ fixed nonconstant coefficients the number of terms is at most $sum_(l<=delta N) binom(N,l) h^l <=(1+h sqrt(delta))^N delta^(-delta N\/2)$ for $delta<1$. Use the sum bound. If $T(x)=0$ the indicated coefficients vanish for $delta<1$.

Take $2m epsilon<delta$. In the formula for $B_j$ subtract the terms outside the box. Their number is polynomial and the binomial coefficients are integral. The remaining sums still have a uniform strict gap after division by $N$. In coordinate $i$ let the interval of nonnegative integer indices in the box run from $l_i$ to $l_i+r_i$. Include missing terms as zeros. Use all $0<=j_i<=r_i$. The resulting square matrix is a tensor product of matrices
$ (binom(l_i+u,j))_(0<=j,u<=r_i). $
Each has determinant one by subtracting successive columns from right to left and using Pascal's identity. Hence inversion is integral in every characteristic. We get the same strict gap up to $O(log(N+1)\/N)$ for every remaining $A_e$, contradicting the maximum at $b$.
]

For the scalar polynomial $1+U$ the Gauss value has a corner at $b=0$, where $x=-1$ gives strict inequality. In #result("7.9") a smooth upper bound from a minimizing network will ensure differentiability.

== Polynomial approximation of local functionals

#theorem("2.7", [Analytic extension])[
Let $K$ be algebraically closed, possibly trivially valued. Every local functional $f$ over $K$ has a pointwise largest extension $f^"an"$ to every valued extension. Its values are compatible under further extension of the field.

On a fixed space of tensors of dimension $d$ and placement of width $W$, there are Fubini–Study weights $h_N$ of degree $N$ over $K$ such that, on nonzero tensors over *all* these extensions,
$ abs(f^"an"(X)\/s-h_N (X))<=frac(log 2+(W\/s) log binom(N+d-1,d-1),N). $
Thus $f^"an"\/s$ gives a continuous plurisubharmonic metric on the projective tensor space over the completion of $K$.
]
#proof[
*Choice of polynomials.* Put $Q(Y)=exp(f(Y)\/s)$. Inside the grouped power space take the subspace invariant under simultaneous slot permutations. Its basis of orbit sums has size $m=binom(N+d-1,d-1)$. The coordinates of $X^(⊠ N)$ in it are all monomials of degree $N$ with coefficient one, also in positive characteristic.

Take a basis $B_1,dots,B_m$ over $K$ for which $abs(det B)\/product_j Q(B_j)$ exceeds half the supremum. The supremum is finite since $Q$ dominates every entry in absolute value. Replacing a single column gives
$ Y=sum_j y_j B_j quad ==> quad max_j abs(y_j) Q(B_j)<=2 Q(Y) $
over $K$. Write $X^(⊠ N)=sum_j P_j (X) B_j$ and put
$ h_N (X)=frac(1,N)log max_j abs(P_j (X)) Q(B_j). $
Over $K$ this is at most $f(X)\/s+(log 2)\/N$. Over any extension and for *any* extension $f'$ of the functional the sum bound gives
$ f'(X)\/s<=h_N (X)+frac(W log m,s N). $ <fs-upper>

*One variable over a trivially valued field.* We need both bounds for the Gauss extension to $K(z)$ with $v(z)>0$. Clear denominators, write $X=X(z)$ polynomial and expand
$ X(z)^(⊠ N)=sum_e z^e C_e. $
Use the powers of $X(a z)$ at sufficiently many distinct $a in K^times$. Their Gauss values are all $N f^G (X)$ by #result("2.5"). Each $z^e C_e$ belongs to their integral span by Vandermonde interpolation. At most $m$ of these arrays generate the same integral span. Indeed choose independent columns using a full-rank minor of greatest absolute value and apply Cramer's rule. Therefore
$ f(C_e)-s e v(z)<=N f^G (X)+W log m. $
Applying the basis bound to each $C_e$ and using the Gauss rule for $P_j (X(z))$ proves the stated estimate on $K(z)$, independently of the degrees in $z$.

*Approximation of extension points.* For a finite tuple over any extension, approximate the absolute values of any finite list of polynomials over $K$ on the tuple. We may keep specified integral entries integral. If $K$ has nontrivial valuation, tuples over $K$ suffice by quantifier elimination #citekey("Mar") and density of its value group in $RR$.

Otherwise adjoin a Gauss parameter $t$ of order one. Compare with rational orders using powers of $t$. Quantifier elimination transfers the finite conditions to an algebraic closure of $K((t))$. The resulting tuple lies in a finite extension with residue field $K$ and discrete value group, since the residue degree and value group index are bounded by the extension degree. For a uniformizer $z$ successive subtraction of leading terms approximates the tuple to arbitrary precision by Laurent polynomials over $K$ in $z$. These need only approximate a zero polynomial value by one of small absolute value. Integral entries stay integral.

Consequently on every extension the $h_N$ are uniformly Cauchy, by transferring their pairwise bounds on the approximating tuples. The estimate for their limit transfers too, by comparison with arbitrarily late terms. Assign value $-infinity$ at zero. The limit times $s$ satisfies the local rules. Indeed each rule involves finitely many arrays, polynomial expressions for their products, sums or images, and possibly integral entries of linear maps. Approximate these data together. The approximating functionals obey the rule and their values converge to the prescribed limits by the uniform estimates. At zero use the entry bounds in fixed format. On $K$ the limit times $s$ is $f$, and #link(<fs-upper>)[the sum bound] gives maximality everywhere.
]

Thus extension from an algebraically closed base is given by evaluation of one metric for each format. The estimate uses only the local rules and involves no choice of a network.

== Extensions over an algebraic closure

#prop("2.8", [Conjugacy])[
On a fixed valued algebraic closure of $K$, two local functionals $f,h$ extending the same functional over $K$ differ by a single valuation-preserving automorphism over $K$.
]
#proof[
For a tensor $T!=0$ over a finite Galois extension $E\/K$ of group $G$ put $X=limits(⊠)_(g in G) g T$. In $X^(⊠ N)$ each local coordinate basis is permuted by $G$, permuting the conjugate factors in each copy. The tensor is fixed under the resulting semilinear action.

On a basis orbit $G\/H$ use the invariant vectors
$ sum_(g H in G\/H) g(u) e_(g H) $
for $u$ in a $K$-basis of the fixed field $E^H$. They form an $E$-basis on this orbit by separability, as is seen using powers of a primitive element. Use one fixed choice for each subgroup. The changes of basis and their inverses have entry orders bounded below independently of $N$, since there are only finitely many orbit types. In these bases the tensor is over $K$. Thus $f$ and $h$ agree there, and changing back costs $O(1)$ in each value by clearing denominators at each of the fixed sites. Dividing by $N$ gives $f(X)=h(X)$.

Take any finite list $T_i$ over $E$, taking a common set of sites of width $W>0$ for a direct sum. Apply the equality just obtained to the sum of a unit and $n_i$ copies of each $T_i$. With $F=exp(f\/W)$ the polynomial
$ product_(g in G) (1+sum_i n_i F(g T_i)) $
is unchanged on replacing $f$ by $h$, since it agrees at all nonnegative integer tuples. Omit zero arrays. Unique factorization and constant terms one give a $g$ with $f(g T_i)=h(T_i)$ simultaneously for the list. We may include arbitrary nonzero scalars. With only one site there is nothing to prove.

Compactness of the absolute Galois group gives a single automorphism working throughout the separable closure, since each finite list imposes a closed condition. It preserves the valuation by the scalar rule. Its unique extension to the purely inseparable part still preserves the valuation, by taking powers. Compose with this automorphism so that the two functions agree on the separable closure.

For a finite purely inseparable extension $P\/E$ of that closure we show uniqueness. Take $T!=0$ over $P$ and write $T^(⊠ N)=sum_j u_j C_(j N)$ in a fixed $E$-basis of $P$. In $P ⊗_E P$ the kernel $I$ of multiplication is nilpotent. Indeed it is generated by the finitely many differences $1 ⊗ u_j-u_j ⊗ 1$, and each such difference has a $p^a$-th power equal to zero in characteristic $p$. Take the $N$th power of $1 ⊗ T=T ⊗ 1+R$, where all entries of $R$ lie in $I$.
Only a bounded number of slots can use $R$. Apply the coefficient map for $u_j$ on the second factor. This writes $C_(j N)$ over $P$ as a sum of polynomially many terms. Each has intact copies of $T$ except for boundedly many slots carrying a tensor from a fixed finite list. Hence
$ f(C_(j N))<=N f(T)+O(log(N+1)). $
Sum with the coefficients $u_j$, using $h(C_(j N))=f(C_(j N))$, to get $N h(T)<=N f(T)+O(log(N+1))$. Divide by $N$ and interchange the functions.
]

If a valued extension contains a fixed algebraic closure, its pointwise maximal extensions of a given functional are exactly the analytic extensions of the conjugate choices there. Indeed every extension is dominated by the analytic extension of its restriction. Comparable conjugate choices coincide since every individual array has a finite orbit.

== Sequence fields and real parameters <sequence-field>

For a family of valued fields and an ultrafilter, take sequences whose orders have ultralimit greater than $-infinity$, modulo those of order tending to $+infinity$ along the ultrafilter. This gives a field with valuation the limiting order. For a nonzero class the termwise inverses exist on a set in the ultrafilter and have finite limiting order. Any common valued subfield embeds by constants.

#cor("3.4", [Specialization on a real parameter line])[
Let $u$ vary on a connected real interval. Consider deterministic experiments whose only answers are scalar values of fixed local functionals on trees or in the plane over $RR((z))$ with $v(z)=1$. Each query specifies a tensor of Laurent series in $z$ over the field of meromorphic functions of $u$, the functional and the placement. These choices may depend on earlier answers. Even countably many queries have a common transcript outside a countable set. A query to the largest tree functional can return the entire function of positive edge lengths and scale.
]
#proof[
Exclude all coefficient poles, a countable set. For a largest tree value #result("3.3") suffices. Exclude also the zeros of the leading coefficients of nonzero polynomial evaluations there. The orders are then constant, including infinite ones. Use the entries themselves for the zero test and single sites.

For an arbitrary fixed functional first truncate to finitely many Laurent terms. If uncountably many parameter values give log value at most $a$, so does every allowed parameter value. Indeed the entries in the $N$th power are linear combinations of polynomially many products of the finitely many coefficient functions, by counting multiplicities. On their span evaluations at the indicated parameters span the dual, by the identity theorem. Interpolate the power using that many specializations. The coefficients are real constants, so the sum bound costs $O(log(N+1))$ before division by $N$. Thus the log value equals its supremum outside a countable set, by testing rational $a$ below that supremum.

Remove the countable exceptions for all truncations and pass to the limit. The omitted tail has value tending to $-infinity$ by the entry bound in fixed format. Finally follow the common branch of answers and take the countable union of exceptions.
]

#supplement("2", [Four sites and crossing cuts]) <supp-2>

We continue the proof of #result("3.8") by computing the crossing value and its arithmetic thresholds. The cut labels and the wire tensor $W$ are as in the #link(<binary-crossing>)[four-site obstruction].

== What the one-copy value detects <bell-score>

Every nonzero Smith pivot of the two-wire tensor $W$ is a unit on every cut. Its charged rate is independent of the valuation. The polynomial interpolation on the very same array of zeros and ones detects the order of the integer two. Even over $QQ$ we can vary the valuation and see the following transition.

#let crossing-graph = block(height: 134pt, above: 9pt, below: 9pt)[
  #let h(x) = -x*calc.ln(x)
  #let cap = 0.03913571715301127
  #let tmax = (1 - 8*cap)/6
  #let stop = calc.ln(3)
  #let point(t) = {
    if t == 0 {return (stop, 2*(h(.75)+h(.25))/calc.ln(2))}
    let lo = cap
    let hi = 1/16
    for _ in range(44) {
      let p = (lo+hi)/2
      let a = .5+p - t
      let b = .25 - p+t/2
      if h(a+t)+2*h(b - t)+h(p+t) > h(a)+2*h(b)+h(p) {lo=p} else {hi=p}
    }
    let p = (lo+hi)/2
    let a = .5+p - t
    let b = .25 - p+t/2
    let u = calc.ln(b*b/(a*p))
    let v = calc.ln((b - t)*(b - t)/((a+t)*(p+t)))
    let cost = (u*calc.ln((b - t)/(p+t)) - v*calc.ln(a/b))/(u - v)
    (cost,(h(a)+2*h(b)+h(p) - cost*t)/calc.ln(2))
  }
  #let x(z) = 50pt + 275pt*z
  #let y(z) = 99pt - (z - 1.62)*790pt
  #let axis(a,b,c,d,dashed:false) = place(top+left, line(start:(a,b),end:(c,d),
    stroke:(paint:rgb("#a3b9b8"), thickness: .5pt, dash: if dashed {"dashed"}else{"solid"})))
  #let mark(a,b,body,width:60pt,col:ink) = place(top+left,dx:a - width/2,dy:b,box(width:width,align(center,text(size:9.6pt,fill:col,body))))
  #let path=range(91).map(i=>point(tmax*(90 - i)/90))
  #let (t1,y1)=path.first()
  #let y0=y1+t1*tmax/calc.ln(2)
  #let y2=path.last().at(1)
  #for (v,label) in ((y0,[1.72603]),(1.67,[1.67]),(y2,[1.62256])) {
     axis(x(0),y(v),x(1.39),y(v))
     mark(22pt,y(v)-5.5pt,label)
  }
  #for (v,label) in ((0,[$0$]),(t1,[$tau_*$]),(stop,[$log 3$])) {
     axis(x(v),y(y0),x(v),104pt,dashed:v!=0)
     mark(x(v),107pt,label)
  }
  #axis(x(0),104pt,x(1.39),104pt)
  #place(top+left,curve(curve.move((x(0),y(y0))),
      ..path.map(((a,b))=>curve.line((x(a),y(b)))),curve.line((x(1.39),y(y2))),stroke:1.7pt+accent))
  #for (a,b) in (path.first(),path.last()) {
    place(top+left,dx:x(a)-2.65pt,dy:y(b)-2.65pt,circle(radius:2.65pt,fill:accent))
  }
  #mark(280pt,23pt,[$sigma(tau)\/log 2$ in bits],width:170pt,col:accent)
  #mark(417pt,106pt,[$tau$],width:20pt)
  #mark(226pt,121pt,[For the two cuts, $tau=s v(2)$. The rank limit stays at $sqrt(2)$ bits.],width:414pt,col:quiet)
]
#crossing-graph

#theorem("3.8A", [The arithmetic dependence of the crossing value])[
In #result("3.8") suppose $a=b>0$. Write $r=a+b$ and let $e$ be the weight restricting to $14 "|" 23$. Put
$ rho=s v(2), quad tau=frac(1-e,r)rho, $
with both parameters infinite in characteristic two. For just $A,B$ we have $tau=rho$. On $p,t>=0$, $8p+6t<=1$, define
$ u_- (p,t)&=(1\/2+p-t, 1\/4-p+t\/2, 1\/4-p+t\/2, p), \
  u_+ (p,t)&=(1\/2+p, 1\/4-p-t\/2, 1\/4-p-t\/2, p+t). $
Then $S_w (W)=c log 2+r sigma(tau)$ with
$ sigma(tau)=max_(p,t) (min(H(u_- (p,t)),H(u_+ (p,t)) )-tau t), $ <dyadic-maximum>
using only $t=0$ for infinite $tau$. The maximum has a unique optimizer.

The function $sigma$ decreases strictly up to $log 3$. It is affine on $[0,tau_*]$ for $tau_* = 0.2122711 dots$, strictly convex on $(tau_*, log 3)$, and constant thereafter. It is continuously differentiable at all positive finite arguments, with
$ frac(sigma(0),log 2)=1.7260288 dots, quad sigma(log 3)=2H(3\/4,1\/4)=(1.6225562 dots)log 2. $
A single homogeneous form attains the supremum *if and only if* $tau>=log 3$. For the pair $A,B$ alone in this range, the attaining degrees are exactly the positive multiples of $16$. For $SL_2^4$-invariant forms they are the positive multiples of $32$.
]

For just $A,B$, one exact measurement recovers $min(s v(2),log 3)$. Even the yes-or-no question of attainment, asked at varying scales, determines the full order. If $s_0$ is the infimum of the scales giving finite attainment, then
$ v(2)=frac(log 3,s_0), $
using the extended conventions $s_0=+infinity$ for the empty set and $s_0=0$ in characteristic two. On $QQ$ at the dyadic place with $abs(2)=1\/2$, $s_0=log(3)\/log(2)$. All odd places agree in this example.

#proof[
The proof has three steps. We construct the forms giving the lower bound, reduce the upper bound to invariant forms without losing their valuations, then evaluate the resulting entropy problem. The parameter $t$ will be the exponent of a sextic divided by the total degree. The last step excludes rational optimization on the nonconstant part of the curve.

*Integral polynomials.* Let $X=M_A (T)$ in lexicographic order, $J=mat(0,1;-1,0)$ and $G=J ⊗ J$. Denote the first three elementary coefficients of $X G X^t G$ by $2F,e_2,e_3$, with the elementary symmetric signs. The trace is even as a polynomial since its terms pair off. Use the four-qubit invariants of Luque and Thibon #citekey("LT"), equations (12)–(19),
$ L=det M_A, quad M=det M_B, quad U=L+M, quad P=L M, quad Delta=D_(x t). $
To define the sextic $Delta$ contract legs 1 and 4 with two binary covectors, take the two-by-two determinant on legs 2 and 3 and form the three-by-three coefficient matrix in the bases $(x_0^2,x_0 x_1,x_1^2)$ and $(t_0^2,t_0 t_1,t_1^2)$. Its determinant is $Delta$. The identities we need are
$ e_2=F^2+2L-4M, quad e_3=4 Delta+2F L. $ <triality>

For clarity, check them first over $CC$. Use the diagonal space $X=C op("diag")(x) C^t\/2$, where the columns of $C$ are the vectorizations of $I_2, op("diag")(1,-1), mat(0,1;1,0), J$. The matrix on cut $B$ uses the same expression with coordinates
$ y=frac(1,2) mat(1,1,1,1;1,1,-1,-1;1,-1,1,-1;1,-1,-1,1)x. $
See #citekey("CD"), p. 18. The elementary functions are now those of $x_i^2$, and $L=product x_i$, $M=product y_i$. Substitution gives the identities. All entries of the identities are invariant under $SL_2^4$. Translates of this space are dense. The two-leg infinitesimal actions give all skew operators for $G$ by injectivity on pairs of traceless matrices and dimension. In the diagonal basis each off-diagonal pair of positions has a two-by-two differential of determinant $plus.minus(x_i^2-x_j^2)$. Including diagonal directions gives surjectivity at a general point. The identities therefore hold over $ZZ$.

Exchange of legs 2 and 3 interchanges $L,M$ and fixes $F,Delta$. Set
$ Z=U Delta^2+F P Delta+P^2. $ <integral-form>
At $W$ the values of $F,L,M,Delta,P,Z$ are $2,-1,-1,2,1,-3$. The value of $Delta$ explains the term $-tau t$. On the initial interval $t$ measures its fixed proportion of the degree up to the factor six. The optimizer then reduces this proportion continuously to zero.

*Counts on one cut.* In the #link(<section-norm>)[norm formula] substitute $X=sum_(i=1)^4 z_i a_i b_i^t$ with independent variables. Write $q_i$ for the product of determinants of the two columns $a_i,b_i$ reshaped as two-by-two matrices, and $B_(i j)=(a_i^t G a_j)(b_i^t G b_j)$. With $beta=sum_(j>1) B_(1j) z_j$, the highest powers of $z_1$ are
$ F&=2q_1 z_1^2+beta z_1+O(1), \
 M&=q_1^2 z_1^4+q_1 beta z_1^3+O(z_1^2), \
 Delta&=-q_1 L z_1^2+O(z_1^2), $
where $O(z_1^k)$ denotes degree at most $k$. The first line follows from the trace. For the second differentiate the determinant of the Kronecker product in the direction of each other term. The last follows from #link(<triality>)[the identities], since $L$ is linear in each letter and $e_3$ uses products of two size-three minors.

Write four digits for a decreasing list of counts. The counts in $P$ are majorized by $5111$, and those in $Delta$ by $3111$ or $2220$. For $Z$ the bound is $8440$. Indeed the largest two counts sum to at most twelve. The powers ten and nine of $z_1$ cancel, as is seen by writing
$ Z&= M(Delta+q_1 L z_1^2)^2+L Delta^2 \
 &quad +M(F-2q_1 z_1^2)L Delta+M(M-q_1^2 z_1^4)L^2. $
The last two terms have opposite coefficients in degree nine. The same bounds hold on $B$.

For $P^i Delta^j Z^k$ of degree $N=8i+6j+16k$ take $p=i\/N$, $t=j\/N$. Each normalized count list is majorized by a point on the segment between $u_- (p,t)$ and $u_+ (p,t)$, since adding decreasing rearrangements majorizes rearranging the sum. Suppose $abs(3)=1$ or $k=0$. By Schur concavity and concavity each score on $A,B$ is at least $min(H(u_-),H(u_+))-rho t$.

On an induced trivial cut the norm is the ordinary coefficient norm. On each singleton the norm of any degree-$N$ invariant is this same norm times $exp(-N log(2)\/s)$. Indeed the two-by-two change on that site acts by its determinant to the power $N\/2$, so the one-cut expansion has equal counts and preserves coefficient norm, as seen by setting the change to the identity. Thus these cuts also lose at most $rho t$ from their direct scores.

On $14 "|" 23$ the score is zero for the products used here. For the factors among $P,Z$ used here this follows from their unit values. We only use $Delta$ when $rho<=log 3$. On a product $Y_14 Y_23$ its restriction is $2(det Y_14 det Y_23)^3$, by the biquadratic formula. Thus every single-letter coefficient is divisible by two, and every other count list has entropy times degree at least $6 H(5\/6,1\/6)>log 3$. The norm of $Delta$ on this cut is exactly $abs(2)$.

Together the scores give the lower bound $c log 2+r(min(H(u_-),H(u_+))-tau t)$. Rational parameters suffice by continuity. We will use $k=0$ at $rho=0$ and $P^2 Z$ when $tau>=log 3$, so the restrictions on the products cause no loss.

*Reduction to invariants.* For the upper bound it suffices to treat homogeneous $SL_2^4$-invariants fixed by the exchange of legs 2 and 3. Averaging over a group would require care in residue characteristic two.

Take a degree-$N$ form nonzero at $W$. Extend the field to an algebraically closed valued field with all real values. This preserves norms by the coefficient formula. Take the lattice $Lambda$ of forms of the same degree bounded on each cut by the corresponding norm of the given form. It is finite free, by choosing a basis of the finite list of weighted coefficient rows with maximal absolute determinant as in #result("6.7").

The lattice is stable under the group scheme $SL_2^4$ over $O$. Integral points preserve these norms. In a lattice basis the matrix coefficients of the action are integral regular functions. Indeed the coordinate ring of the split group has an $O$-basis of monomials by the determinant relations. A nonintegral coefficient would, after scaling, give a nonzero reduction vanishing at every residue point, impossible since the residue field is infinite and residue points lift.

Let $c_0$ generate the image of evaluation at $W$ on $Lambda$. Divide evaluation by $c_0$ and reduce. The resulting nonzero vector of the dual of the reduced lattice is fixed by the two paired groups on $14$ and $23$, acting by $g,g^(-t)$ on a wire. Indeed they fix $W$ and their residue points lift. We claim it is semistable. By Hilbert–Mumford #citekey("BHMR") it suffices to exclude a translate driven to zero by diagonal cocharacters $op("diag")(t^a,t^(-a))$, $a>=0$ on each site. Left multiplication of the translating element by upper triangular matrices preserves such a limit, since conjugation by the cocharacter has a limit there. Right multiplication by the paired groups fixes the vector. For each wire the right cosets are identified with the determinant-one matrices $g_i g_j^t$. By the two Bruhat cells, upper triangular changes on the two sites reduce such a matrix to $I$ or $J$. Simultaneous action of $J$ on all sites now fixes the translated vector and reverses the cocharacter. A nonzero vector with this symmetry cannot have only positive weights.

Thus a homogeneous invariant of positive degree on the residue dual is nonzero there. Lift a power to $op("Sym") Lambda$ by power reductivity #citekey("FK"), Proposition 6 and Theorem 12, taking the homogeneous part of the required degree $m$. Multiplication of forms sends this lift to an invariant of degree $m N$. Its value at $W$ has magnitude $abs(c_0)^m$, and every norm is bounded by the $m$th power of its original bound. Now multiply by its image under the exchange. The exchange fixes $W$, interchanges $A,B$ of equal weight and preserves the other norms, since all singleton norms of an invariant agree. Submultiplicativity of norms shows that no score was lost.

*Integral generators.* In characteristic zero the invariant ring is polynomial in $F,L,M,Delta$ by #citekey("LT"), equation (19), and flat field extension from $QQ$. These generators suffice in every characteristic. At the tensor with entries one on words $0,3,5,14$ in binary and zero elsewhere, the Jacobian on the columns numbered $1,8,9,11$ is
$ mat(-1,0,0,0;0,1,0,-1;0,1,0,0;0,0,-1,0). $
This follows by differentiation of the four determinant and trace expressions. Its determinant is $-1$. Thus the differentials are independent over the function field in all characteristics. In particular the generators are algebraically independent over every prime field, and every integral invariant is a polynomial in them over $ZZ$ by clearing denominators and reducing.

Let $R$ be a homogeneous invariant of positive degree over $bb(F)_p$. Lift a power of $1+R$ by #citekey("FK"). The first positive homogeneous part after reduction is a nonzero scalar times $R^(p^j)$ for some $j>=0$ by the binomial formula. Hence this power belongs to the polynomial ring in the generators. If a $p$th power lies in the ring, differentiation and independence of the differentials force each formal partial derivative in the generators to vanish. The expression is therefore a $p$th power within the ring. Iterate to recover $R$ and extend scalars using the linear invariance equations. Taking exchange invariants gives the ring generated by $F,U,Delta,P$.

*Gauss tests.* Give the four letters orders, multiplied by $s$, of $0,l,l,m$, where $m>=l>=0$. In leading exponent arguments perturb to strictly increasing generic orders and then pass to the limit. All vector variables have order zero. For an invariant $R$ let $omega(R)$ be $s$ times its Gauss order after substitution. By the section norm bound on $A$ and symmetry, the score on each of $A,B$ for such an $R$ of degree $N$ is at most
$ log(1+2exp(-l)+exp(-m))+frac(omega(R)-s v(R(W)),N). $ <dyadic-test>

We detail the leading coefficients used below. For $P$ the power $5111$ has primitive coefficient by the expansions above. In $Delta$ the coefficient of $3111$ is primitive for the same reason. That of $2220$ is the product of the determinants of the two reshaped cofactor vectors of $[a_1,a_2,a_3]$ and $[b_1,b_2,b_3]$. Indeed the coefficient in $e_3$ pairs each size-three exterior vector with itself under the third exterior power of $G$, giving twice each determinant. These determinants are primitive, as the cofactor vectors can be chosen to reshape to identity matrices. When $z_4=0$, $Z=M Delta^2$, so $8440$ also has primitive coefficient. Finally $F^2-4U=e_2-6L$ has leading power $2200$ with primitive coefficient, by the product of the two size-two Gram determinants in $e_2$. For example use the first and last coordinate vectors on each side.

If $rho>=log 3$, take $0<l<log 3$, $m=2l$, approaching from $m>2l$. The leading powers of $F,U,Delta,P$ are $1100,4000,2220,5111$. The columns are independent. No cancellation between distinct monomials affects their least orders. For a monomial with value at $W$ at least that of $R$ in absolute value, the order differences in #link(<dyadic-test>)[the test] are bounded per generator by
$ l-rho, quad -rho, quad 4l-rho, quad 4l $
respectively, omitting generators vanishing at $W$. Each is at most $l\/2$ times the degree. Let $l$ increase to $log 3$. We get $2H(3\/4,1\/4)$, on each of $A,B$. Apply the direct bounds on the other cuts. This matches $P^2 Z$ at $(p,t)=(1\/16,0)$. The tangent plane to either entropy there also bounds the #link(<dyadic-maximum>)[maximum] by $2 H(3\/4,1\/4)$ for $tau>=log 3$.

*Tests with $m>=l>rho$.* Here the field has characteristic different from two. Put
$ h=F\/2, quad g=h^2-U, quad Q=P+h Delta, quad Q^2=Z+g Delta^2. $
Use the following monomials, obtained by eliminating $h Delta$ and $Q^2$ repeatedly,
$ h^i g^j Delta^k P^a Q^b Z^n, quad min(i,k)=0, quad b in {0,1}. $ <arithmetic-basis>
Each substitution decreases the exponent of $h$ or keeps it and decreases the exponent of $Q$. The table lists leading powers after the generic perturbation.

#align(center)[
#table(columns: 7, align: center, inset:(x:5pt,y:4pt), stroke:(x:none,y:rule),
  [Condition],$h$,$g$,$Delta$,$P$,$Q$,$Z$,
  $m>2l$, $2000$, $2200$, $2220$, $5111$, $4220$, $8440$,
  $m<2l$, $2000$, $2200$, $3111$, $5111$, [$4220$ or $4211$], $8440$)
]

The table follows from the primitive coefficients and the two expressions for $Q$ and $Q^2$. In the first row $Q$ leads with $h Delta$ and $Z$ with $h^2 Delta^2$. The first four exponent columns are independent. The minimum of the resulting $h$ and $Delta$ exponents is $b+2n$, so all input exponents are recovered. In the second row $P$ leads with $-h Delta$. The exponent columns of $h,g,Delta,Z$ are independent. If $Q$ leads with $4220$ it contributes half the column of $Z$. Otherwise it contributes the column of $Delta$ plus half that of $g$. Thus parity recovers $b$, then the minimum of the $h$ and $Delta$ exponents recovers $a$. This proves absence of cancellation for the same basis in every test.

Choose once a term of #link(<arithmetic-basis>)[this expansion] of $R$ whose value at $W$ has magnitude at least $abs(R(W))$. Put $p=a\/N$, $t=k\/N$. The order differences for $h,g,Q,Z$ are at most $0,2(l-rho),4l,8l$, each at most $l\/2$ times its degree. Those for $P,Delta$ are $2l+m$ and $min(4l,2l+m)-rho$. For the extra cuts a coefficient estimate is important. In $F,U,Delta,P$ the least coefficient order of $R$ equals $nu(R)$, by independence after reduction. All rewritings into #link(<arithmetic-basis>)[the basis] have integral coefficients, since $F=2h$, $U=h^2-g$. Thus the coefficient of the chosen term has order at least $nu(R)$. Its value at $W$ pays at least $k rho$ in scaled order beyond the coefficient, as $h,g,Q,Z$ have integral values there. Hence every singleton and trivial cut loses at least $rho t$. Use the direct bound on $14 "|" 23$.

Consequently, after subtracting $c log 2$ from the score and dividing by $r=a+b$, we get for all $m>=l>=rho$ by continuity the upper bound
$ log(1+2exp(-l)+exp(-m))+min_(x in {u_- (p,t),u_+ (p,t)}) (2l x_2+m x_4)-tau t. $ <crossing-support>

If $tau>=log 3$ use $l=log 3$, $m=2l$. The right side is then $2 H(3\/4,1\/4)+t(log 3-tau)$, proving the bound. Otherwise we evaluate the bound by two choices of $l,m$.

*Locating the optimum.* On the boundary $p=(1-6t)\/8$ the entropies are those of
$ ((1+7p)\/3,(1-5p)\/3,(1-5p)\/3,p), quad (1\/2+p,1\/6-p\/3,1\/6-p\/3,1\/6-p\/3). $
The first increases up to at least $1\/25$ by concavity and the positive derivative there ($20^10>27 dot 32^7$). The second decreases. Direct substitution gives an intersection at a unique $p_*$ in $(1\/26,1\/25)$. Put $t_*=(1-8p_*)\/6$.

Write $u_-=(a_0,b_0,b_0,p)$, $u_+=(a_0+t,b_0-t,b_0-t,p+t)$. For $0<=t<=t_*$ define $p(t)$ by
$ Phi(p,t)=integral_0^1 log frac((b_0-r t)^2,(a_0+r t)(p+r t)) dif r =0. $
For $t>0$ this is $(H(u_+)-H(u_-))\/t=0$. On the rectangle $p_*<=p<=1\/16$, $0<=t<=t_*$ we have
$ Phi_p<0, quad Phi_p\/2<Phi_t<0. $
Indeed in $Phi_t$ the integral of $(1-2r)\/(b_0-r t)$ is nonpositive by pairing $r$ with $1-r$. The integral of $(1-r)\/(a_0+r t)$ is smaller than that of $r\/(p+r t)$ by the same substitution. The lower bound follows from $1-2r>=-1$ and the weighted mean of $r$ with density proportional to $1\/(p+r t)$ being at most $1\/2$. Since $Phi(1\/16,0)=Phi(p_*,t_*)=0$, the root exists uniquely in the rectangle and varies analytically. Its slope lies in $(-1\/2,0)$, so $8p(t)+6t<=1$.

Write $f(t)=H(u_-)=H(u_+)$ on this curve. At a fixed $t>0$ write the two vectors as $x^-,x^+$ and set
$ l_±=log(x_1^±\/x_2^±), quad m_±=log(x_1^±\/x_4^±), quad A_±=m_±-2l_±. $
The gradients of the two entropies in $(p,t)$ are $(A_-,l_-)$ and $(A_+,m_+-l_+)$. Strict concavity on the segment between $x^-$ and $x^+$ gives $A_->0>A_+$. At this point average the two gradients with positive weights canceling the first coordinate. The second coordinate of the average is $f'(t)$. The same average of the second derivatives along the curve cancels the terms with $p''(t)$, leaving a strictly negative sum of entropy Hessian forms. Hence $f''<0$ and
$ f'(t)=l_-+A_- p'(t)<l_-<=l_+. $
At zero $f'(0)=log 3$. At $t_*$ we have $m_+=l_+$ and
$ tau_*:=f'(t_*)=frac(l_- l_+,A_-+l_+)>0. $ <first-threshold>

*Matching upper bound.* For $tau_*<=tau<log 3$ choose $t_0$ by $f'(t_0)=tau$. Use the two tests $(l_-,m_-),(l_+,m_+)$ at $t_0$ in #link(<crossing-support>)[the score bound]. Both are allowed by the strict derivative inequality. For each test retain the corresponding vector in the minimum. By the Gibbs formula these affine bounds are precisely the two tangent planes to the entropies at $(p(t_0),t_0)$, minus $tau t$. Their weighted mean is the constant $f(t_0)-tau t_0$. This also bounds the #link(<dyadic-maximum>)[entropy maximum] and is attained there.

For $0<=tau<tau_*$ use $t_0=t_*$. For $t<=t_*$ the same averaging gives
$ f(t_*)-tau t_*+(tau_*-tau)(t-t_*)<=f(t_*)-tau t_*. $
For $t>t_*$ use the first tangent alone with $p-p_*<=-3(t-t_*)\/4$. We have $l_-<3A_-\/4$ by the positive derivative on the boundary at $p_*$. This proves the bound in that case too. At $tau=0$ the optimizer has $8p_*+6t_*=1$, as needed in the lower bound.

Both entropies are strictly concave on the triangle, hence so is their minimum, giving uniqueness. Differentiating the answer gives $sigma'(tau)=-t_0$ below $log 3$, proving the claimed regularity and strict decrease. The numerical values follow by bisection of the boundary equation, which gives $0.03913571715<p_*<0.03913571716$.

*Attainment.* For $tau<log 3$ the optimizing test points have $l>tau$. If a form attains equality, use the rational pair from its chosen basis term. For $tau<tau_*$ the preceding inequalities first force $t=t_*$. Both affine bounds in the average must be equalities, since both averaging weights are positive. In either case each selected vector must minimize its Gibbs expression in the test parameters. At the first test $m_- > l_- > tau$, so differentiation in both parameters forces $u_- (p,t)=x^-$. Thus the optimizer has rational coordinates. It remains to exclude rationality for every $tau<log 3$.

*An arithmetic obstruction to attainment.* Suppose the optimizing $p,t$ are rational with $tau<log 3$. Scale $1\/4-p-t\/2,p,t$ to positive integers $b,c,k$ with $gcd(b,c,k)=1$. Then $b>=c+k$ and $k<3c$, since $p>=p_*>1\/26$ and $8p+6t<=1$. Put
$ a=2b+3c, quad d=a+k, quad e=b+k, quad f=c+k. $
The two lists after scaling are $(a,e,e,c)$ and $(d,b,b,f)$. Equality of their entropies requires
$ a^a e^(2e) c^c=d^d b^(2b) f^f. $ <entropy-integers>

Replace $k$ by a real $x$ and take the logarithm of the ratio of the two sides. It vanishes at $0,k$. Its derivative $log((b+x)^2\/((a+x)(c+x)))$ has the sign of $(b-3c)(b+c)-4c x$. Hence $3c<b<5c$, using $k<3c$, and $e^2<d f$.

*Two independent prime orders.* Set
$ X=(a e\/(b d))^2>1, quad Y=(a\/d)^3 c\/f<1, quad Z=e^2\/(d f)<1. $
Then $X^b Y^c Z^k=1$. The rows of prime orders of $(X,Y,Z)$ have rank two. The relation gives rank at most two and $X>1$ excludes rank zero. If the rank were one, every nonzero row would be proportional to $(log X,log Y,log Z)$, since this vector is the sum of the rows weighted by log primes.

Take a prime $q$ dividing $b$. If $q!=3$ and $q$ divides $k$, only $b,e$ are divisible by $q$, so the second coordinate of the row vanishes and the third does not. If $q!=3$ and $q$ does not divide $k$, the #link(<entropy-integers>)[integer identity] forces $q$ to divide $a$ or $c$, hence both. Then only $a,b,c$ are divisible and the third coordinate vanishes while the second is positive. Neither row can be proportional to the log vector. Thus $b=3^beta$ with $beta>=2$, and $3$ cannot divide $c$ by the same $a,b,c$ argument.

Now $a$ has order one at three. If $3$ does not divide $k$, the first coordinate of the row at three is $2(1-beta)<0$ and the third is nonpositive, impossible. Otherwise let $delta$ be the order of $d$ at three. If $delta=1$ the second coordinate vanishes and the third is odd. If $delta>=2$ both $k,e$ have order one, so the first two coordinates $2(2-beta-delta)$ and $3(1-delta)$ are negative. This proves the rank claim.

*Bounding the integers.* All six integers are at most $5b$. For $L=floor(log_2 (5b))$ the last two entries of any row have magnitudes at most $4L,2L$. The cross product of two independent rows is a nonzero integral multiple of $(b,c,k)$. Its first entry gives $b<=16L^2$. Thus $b<4096$ by monotonicity of $log^2 (5b)\/b$ above this point. Substituting twice gives $b<=16 dot 14^2=3136$ and then $b<=16 dot 13^2=2704$.

No prime $q>=5$ can divide any of the six integers. To see this denote their orders at $q$ by $alpha,beta,gamma,delta,epsilon,phi$ in order. Each is at most five since $5b<5^6$. The only possible triples sharing $q$ are $a,b,c$ and, for $q=5$, $a,e,f$. Indeed if $q$ divides $k$ at most one pair among $(a,d),(b,e),(c,f)$ is divisible, by primitivity. Otherwise a triple uses one from each pair. For $i,j,l in {0,1}$ this requires $i-2j-3l equiv 0 (mod q)$ by $a=2b+3c$.

+ For $a,b,c$, the equality $a alpha+c gamma=2b beta$ forces $beta>alpha$, so $gamma=alpha$. Then $b(beta-alpha)=2c alpha$ is impossible at $q$ since $alpha<beta<=q$.
+ For $a,e,f$ at five, $a alpha+2e epsilon=f phi$ is impossible since the left side exceeds $4b$ and $f<=b<5^5$.
+ Otherwise exactly two entries share $q$, on opposite sides. Taking orders in the integer identity, and again in the equality of orders, shows the two positive orders coincide, since $n+op("ord")_q (n)$ increases strictly for $1<=n<=5$. Division now forces a common element of ${a,2e,c}$ and ${d,2b,f}$. These sets are disjoint by $k<3c$, $b>=c+k$.

Thus every odd entry is a power of three. If $k$ is even, either $b,e$ or $a,d$ are odd by primitivity, and the larger is less than twice the smaller. Hence $k$ is odd. Different parities of $b,c$ make the two sides of the integer identity have different parities. If both are odd, $3<b\/c<5$ is impossible for powers of three. If both are even, $d,e$ are odd with $2<d\/e<3$, equally impossible. This excludes rational optimizers, proving the assertion on finite attainment.
]

== Which degrees attain the constant value? <crossing-degrees>

#proof(of: [the degree assertions of #result("3.8A")])[
Assume $tau>=log 3$ and put $l_0=log 3$. The common Gauss test at the end of each upper bound has letter orders $0,l_0,l_0,2 l_0$ in units of $s v$. Its normalized probabilities are
$ lambda=(9,3,3,1)\/16, quad H(lambda)=2H(3\/4,1\/4). $

*Divisibility by sixteen.* If a degree-$N$ form attains the value, all inequalities used to pass to an exchange invariant and apply the test must be equalities. In particular the resulting form realizes its $A$ norm at the Gauss test. This also holds when the test was reached by a limit, by continuity of the finite coefficient maxima.

To see the degree consequence, recall that the invariant lift is a sum with integral coefficients of products of degree-$N$ forms from the bounded lattice. Each factor satisfies the original endpoint bounds. After multiplication by the exchanged lift, the product bounds on $A$ use equal powers of the two original norms. Equality in the test requires at least one product to realize its bound. Thus some degree-$N$ factor realizes its norm there. The equality case of the Gibbs inequality in the #link(<section-norm>)[one-cut calculation] forces its counts to be $N lambda$. Hence $16$ divides $N$.

*An explicit form for two cuts.* Put
$ B(T)=T_(0011)T_(1100)+T_(0101)T_(1010)-T_(0010)T_(1101)-T_(0100)T_(1011). $
This quadratic is zero at $W$. On a rank-one input for $A$ it restricts to the product of the two reshaped determinants. It is unchanged on exchanging legs 2 and 3. Thus the $5111$ term cancels in $P+B Delta$ on both cuts, by the expansions above. Its counts are majorized by $4220$. The degree-sixteen form
$ P(P+B Delta) $ <short-certificate>
has unit value at $W$ and counts majorized by $9331$. It attains the bound for the pair by the one-cut norm formula. Its powers give all positive multiples of sixteen.

*Why invariance costs a factor of two.* Take $rho>=log 3$ and the pair $A,B$ alone. For an $SL_2^4$-invariant we can avoid multiplying by the exchanged form. Approach the test with $l<l_0$ and $m>2l$. On $A$ the leading powers of $F,L,M,Delta$ are
$ 1100, quad 1111, quad 4000, quad 2220. $
They are independent. On $B$ interchange $L,M$. For an expansion term contributing at least the value of the form at $W$, the limiting average of the two order differences per generator is
$ l_0-rho, quad 2l_0, quad 2l_0, quad 4l_0-rho, $
omitting generators of zero value. Again this is at most $l_0\/2$ times the degree. Equality forces the norm on $A$ to be realized on the test. Take a fixed winning exponent on a subsequence of the perturbations. Its first two counts differ by a multiple of four, by the displayed list. It must equal $N lambda$, so $4$ divides $6 N\/16$. Thus $32$ divides $N$. The form $P^2 Z$ gives the converse.
]

#block(above: 9pt, below: 9pt, breakable:false)[*The least degree with extra cuts.*
In #result("3.8A") let $tau>=log 3$. If all four singleton types occur, the attaining degrees are exactly the positive multiples of $32$. If any one is absent, they are the positive multiples of $16$. For invariant forms they are always the positive multiples of $32$.
]
#proof[
*Additional cuts and reduction.* Write $l_0=log 3$ as before. Suppose that singleton or trivial cuts occur. Attainment forces the direct bound on each of them. This is immediate for $rho>=log 3$. Otherwise use the #link(<crossing-support>)[score bound] at $l=l_0,m=2l_0$. When $tau>l_0$ equality requires $t=0$. When $tau=l_0$ both branches give the same value at this test. Each must have a minimum there. The test is interior since $rho<l_0$, so differentiation gives $u_-=u_+=lambda$ and again $t=0$. Thus no loss at a singleton or trivial cut is possible. This equality passes back to the original form since the invariant lift improves each score weakly and the exchange preserves the singleton scores of an invariant.

Normalize the original form to have value one at $W$. Equality on any such cut implies integral coefficients. For a singleton this follows by using equal letter magnitudes in the norm calculation, which gives at least the coefficient norm times $2^(-N\/s)$. Reduction with the trivial valuation cannot decrease any score, by keeping coefficients which survive in the one-cut formula. Thus the reduction attains the optimum in characteristic two. On every singleton present, only equal counts can occur in any basis on that site. The reduced form is therefore invariant under all conjugates of the diagonal torus of $SL_2$ over the algebraic closure, hence under $SL_2$ itself. Indeed the conjugates contain the dense open set of elements with distinct eigenvalues.

This proves divisibility by $32$ if all four singleton types occur, or if the original form was invariant. In either case apply the preceding invariant argument to the residue pair. If there are no singleton or trivial cuts then $tau=rho$ and the only possible extra type has direct score zero, so the two-cut argument applies unchanged. This proves the lower bounds together with the divisibility by sixteen established above.

*When one singleton type is absent.* It remains to give a degree-sixteen form retaining invariance at the other three sites. Relabel so that the missing singleton is 4. The construction uses a binary quartic of the four-qubit system #citekey("LT"). For the classical covariants see #citekey("BLT").

Contract legs 3 and 4 with $z,w$ and take the determinant on $12$. The coefficient matrix in the same quadratic bases as above is $D=(d_(i j))$. Put
$ q(w)=disc_z det T(z,w)=sum_(i=0)^4 q_i w_0^(4-i)w_1^i, quad
  K(w)=frac(det op("Hess")(q),12)+(F^2-4U)q. $
Here $disc_z$ uses the binary quadratic discriminant. The quartic $q$ is the Cayley hyperdeterminant on contraction at site 4, symmetric in the other three sites, also directly by expansion. Let $K_2$ be the coefficient of $w_0^2 w_1^2$ in $K$. Our form is
$ P(P+frac(F Delta,2)+frac(K_2,8)). $ <three-site-certificate>
We first prove integrality so that the formula applies in characteristic two.

Write the rows of $D$ as $(a,b,c),(d,e,f),(g,h,i)$. Thus
$ q=(d x^2+e x y+f y^2)^2-4(a x^2+b x y+c y^2)(g x^2+h x y+i y^2) $
for $w=(x,y)$. Differentiation gives
$ K_2=12 q_0 q_4+frac(3,2)q_1 q_3-q_2^2+(F^2-4U)q_2. $
Both odd-index coefficients are even. Substitution modulo eight gives
$ K_2 equiv 4e(det D+e(d f+b h+(F^2-e^2)\/4-U)) (mod 8). $
Indeed use $q_1\/2=d e-2(a h+b g)$, $q_3\/2=e f-2(b i+c h)$ and $q_2=e^2+2d f-4(a i+b h+c g)$.

For the four columns of $X$ numbered from zero put $r=[0,3]$, $s'=[1,2]$, where brackets are the determinant polar pairing after reshaping. Then $e=r+s'$, $F=r-s'$ and $d f+b h-r s' equiv L (mod 2)$ by the four-column Pfaffian identity for this alternating pairing in characteristic two. Also $det D=Delta+F M$ by #citekey("LT"), equations (15) and (17), with our column order, or by substitution on the diagonal space. Consequently $K_2 equiv 4 F Delta (mod 8)$ as required.

*The count bound.* It suffices to prove over $CC$ that the degree-eight factor has counts majorized by $4220$ on both cuts. In $P+F Delta\/2$ the $5111$ term cancels as before. We check $K$ on $A$, which suffices by symmetry. At rank one, $q$ vanishes to order at least two. Indeed for fixed $w$ the determinant pencil has proportional matrices, and making the second matrix zero shows that its discriminant vanishes to second order. The polynomial $F^2-4U=e_2-6L$ also vanishes to order at least two. Hence $K$ vanishes to order at least four, bounding each count by four.

At a general rank-two matrix the column plane is spanned by two rank-one two-by-two matrices with independent factors on each site, by intersecting the projective line with the determinant quadric. By basis changes at sites 1 and 2 we can write the tensor as
$ e_(00) V_(34)+e_(11) W'_(34). $
Here $q=r(w)^2$ for $r(w)=det[V w,W' w]$, and $F^2-4U=disc(r)$ by expansion. The identity $det op("Hess")(r^2)=-12 disc(r)r^2$ gives $K=0$. Its first derivatives in these diagonal directions vanish by the same identity. The off-diagonal directions have nonzero weights under opposite diagonal actions on sites 1 and 2 fixing the tensor, so the derivatives there also vanish. Thus the two largest counts sum to at most six, as seen by perturbing a general two-letter input. This proves the required majorization.

The #link(<three-site-certificate>)[integral form] therefore has counts majorized by $9331$ on $A,B$. It is invariant at the first three sites and has value three at $W$ since $q$ vanishes identically there. This is a unit whenever $tau>=log 3$. All additional cuts attain their direct bounds. Taking powers completes the degree classification.
]

== When the two summands may change cuts <allowed-pairs>

There is a distinction between the last two tests of #result("3.6") once the assigned cuts may vary. Let $cal(A)$ be any collection of unordered pairs of cuts, allowing repetition. Write $X_e$ for the cone of tensors of rank at most one on $e$, and put
$ Y(cal(A))=union_((e,f) in cal(A)) (X_e+X_f). $
For a crossing pair label the four nonempty intersections, called cells, so that the cuts become $A=12 "|" 34$ and $B=13 "|" 24$. The cut $C_i$ isolates cell $i$.
#block(inset: (x: 14pt), above: 7pt, below: 8pt)[
  #grid(columns: (auto,1fr), gutter: 17pt, align: horizon,
   [#table(columns: 3, align: center, inset:(x: 9pt, y:4pt), stroke: rule, fill:(x,y)=>if x==0 or y==0 {rgb("#edf4f3")},
     [], $B_0$, $B_1$, $A_0$, [*1*], [*2*], $A_1$, [*3*], [*4*])],
   [Rows are the sides of $A$, columns the sides of $B$. The *opposite pairs* $(C_1,C_4)$ and $(C_2,C_3)$ correspond to the two diagonals. Each uses one cell in each row and each column.])
]

#theorem("3.8B", [Closedness and lifting for allowed pairs])[
+ Over any fixed algebraically closed field, $Y(cal(A))$ is Zariski closed in all formats if and only if for every crossing pair in $cal(A)$ at least one of its opposite pairs belongs to $cal(A)$.
+ Over any fixed nontrivially valued field, every integral member of $Y(cal(A))$ in every format is a sum of two integral tensors on some allowed pair if and only if $cal(A)$ contains no crossing pair.
]

In particular, for all pairs drawn from a family $E$, the first condition is *uncrossability* of the family of all sides #citekey("GGW"). For any two sides either their intersection and union or both differences belong to the family. Taking all cuts gives the closedness result for partition rank two of #citekey("BDa"). The second condition is still pairwise noncrossing of $E$.

For example $E={A,B,C_1,C_4}$ has just one crossing pair. Its locus of restricted partition rank at most two is closed in every format. The single sum $X_A+X_B$ can still fail to be closed. Even with all pairs in $E$ available, integral lifting can fail.

#proof[
*The boundary of one sum.* Repeated cuts give a determinantal cone of rank at most two. For two distinct noncrossing cuts apply #result("3.6"). These cases also give integral lifting, using Smith reduction in the repeated case. We now group the factors in each of four cells of a crossing pair. Over an algebraically closed field $K$ we claim
$ overline(X_A+X_B)=(X_A+X_B) union union_p (T_p X_A+T_p X_B), $ <tangent-join>
where $p=v_1 ⊗ v_2 ⊗ v_3 ⊗ v_4!=0$ and $T_p$ denotes the affine tangent space. Writing $v_(i j)=v_i ⊗ v_j$, the tangent sums are the values at $t=0$ of
$ frac((v_12+t U_12)(v_34+t U_34)-(v_13-t U_13)(v_24-t U_24),t), $ <cell-pencil>
with arbitrary $U_(i j)$ on the indicated pairs. Indeed the tangent to a nonzero rank-one matrix varies either factor, as seen in a chart with a nonzero entry. This proves inclusion in the closure.

For the reverse inclusion let $H$ denote the tensor space. Take the reduced closure of
$ (P-Q,[P:Q:1]), quad P in X_A, space Q in X_B $
in $H times bb(P)(H ⊕ H ⊕ K)$. It is irreducible and its projection is proper with image $overline(X_A+X_B)$. At a point at infinity with coordinates $(T,[P:Q:b])$, $b=0$, work in its local ring with one nonzero coordinate normalized. The identity $P-Q=b T$ persists. The ring is a domain and $b$ is nonzero on the dense graph.

Modulo $b$ the two tensors agree. They have a common unit entry since $P,Q$ cannot both vanish. Both sets of two-by-two minors vanish. This gives a product of four vectors even over the quotient ring. Indeed factor across $A$ by the row and column through the unit pivot. Each factor is a slice across $B$ with a unit pivot, so splits again. Lift the four vectors to a product $p$ in the local ring. On its assigned cut each of $P,Q$ factors by pivot slices. Normalize the first factor at the pivot on both the product and its lift. This makes the corresponding factors agree modulo $b$. Therefore $(P-p)\/b$ and $(Q-p)\/b$ specialize to tangent vectors at the same point. Subtraction gives the claim.

At $t=0$ in the #link(<cell-pencil>)[pencil], the terms on $12,13$ share $v_4$ and the other two share $v_1$. Grouping instead by $v_2,v_3$ also works. Thus the extra set in the #link(<tangent-join>)[closure] lies in *both* opposite sums, proving sufficiency for closedness.

*Why an opposite pair is necessary.* First use one site per cell with basis $e_0,e_1,e_2,e_3$. Call the last three coordinates active. In the pencil set $v_i=e_0$ and $U_(i j)=sum_(h=1)^3 e_h ⊗ e_h$ on each marked pair $12,34,13,24$. Write $Z_t$ for the resulting tensor. Projecting to the active coordinates at the ends of any one marked pair and to coordinate zero elsewhere gives an identity of size three. Hence two assigned cuts cannot both separate its ends. On four sites only $(A,B)$ and the two opposite pairs survive this test. Indeed $14 "|" 23$ separates all four marked pairs, each singleton separates the two incident ones and each of $A,B$ separates two disjoint ones.

At zero the assignment $(A,B)$ is impossible. Preserve $e_0$ and map the active spaces to the line through $e_1$ by the respective rows
$ (1,0,0), quad (1,0,0), quad (1,1,0), quad (0,1,0). $
The result is precisely $T_0$ in the proof of #result("3.6"). Hence if both opposite pairs are absent, $Z_0$ witnesses failure of closedness.

*Why changing the cuts cannot lift.* Take $t!=0$ of positive order. Neither opposite assignment works on $Z_t$. On projecting all four sites to the active coordinates we get
$ t(U_12 U_34-U_13 U_24). $
For an assignment to cells $1,4$ choose independent covectors $x,y$ killing the respective one-site vectors. This is possible since each annihilator has dimension at least two. Contracting leaves $t(x ⊗ y-y ⊗ x)$ on $2,3$ in the given bases, which is nonzero. Interchange the roles for the other assignment. Thus only $(A,B)$ is possible, but integral terms would reduce to a forbidden decomposition of $Z_0$.

*Cells with several sites.* Place the example on one representative of each cell. Multiply by identity wires along a spanning tree inside each cell. These are local factors for $A,B$, so the original decompositions persist for $t!=0$. Order all the new wires. Choose dimensions from last to first, each greater than twice the dimension of the entire four-site tensor space times the product of both endpoint dimensions of all later wires.

In any proposed decomposition process the wires from first to last. At one endpoint contract by a covector killing the factor on that side of every summand whose cut separates the endpoints. Each such factor gives at most the number of equations counted by the remaining dimensions, since the opposite endpoint is on the other side. The chosen dimension permits a common nonzero covector. At the other endpoint contract to make the wire equal to one. This argument is over the field. If any term was killed we would have at most one term left. Every remaining cut keeps all cells whole, and the four-site tensor has rank at least three on every nontrivial cut since the marked pairs form a connected graph. Consequently both cuts kept all cells whole. We may now remove the wires by integral coordinate contractions. Both four-site obstructions therefore apply in the original formats.
]

== When does reduction preserve the value? <dyadic-specialization>

We now drop the equality of the two weights. The charged rate on the two wires survives every reduction. Polynomial interpolation has a threshold for agreement with the residue field, and finite attainment imposes a further condition.

#theorem("3.8C", [Specialization at two])[
Suppose the residue field $k$ has characteristic two. Keep the types in #result("3.8"), with $a,b>0$, and let $e$ be the total weight of the cut $14 "|" 23$ after restriction. Put $rho=s v(2)$. Use
$ L(x)=log frac(2-x,x), quad h(x)=H(x,1-x) $
and define $x,y in (0,1)$ uniquely by $x+y=1$ and $a L(x)=b L(y)=eta$. Then
$ S_w^K (W)>=S_w^k (overline(W))=c log 2+2a h(x\/2)+2b h(y\/2), $
with the trivial valuation on $k$. Equality holds if and only if
$ (1-e)rho>=2 eta. $ <reduction-threshold>
Whenever equality holds, a single form attains the value over $K$ if and only if $x$ is rational. For rational $a\/b$ this occurs exactly when $a=b$.
]
For instance, with just two cuts of weights $1\/3,2\/3$ the residue value is about $1.659229$ bits and the threshold in $rho$ is about $1.008410$. Above it the value agrees with the reduction, but every finite degree falls short.

#proof[
*Lower bound.* The function $L$ decreases from infinity to zero, giving existence and uniqueness. Use the generators of #result("3.8A"), writing $L_A,L_B$ for the two determinants. Take products of $L_A,L_B,Z$ with exponents divided by the total degree equal to
$ x^2\/4, quad y^2\/4, quad x y\/8 $
respectively. Use rational approximations if necessary. Their values at $W$ are units. On $A$ the three bounds on counts are $1111,4000,8440$, so the normalized counts are majorized by
$ lambda(x) = (1-x\/2,x\/2)^(⊗ 2). $
On $B$ they are majorized by $lambda(y)$. These probability vectors have entropies $2h(x\/2)$ and $2h(y\/2)$. Singletons are balanced and the other cuts have score zero.

*Upper bound.* Use the reduction to invariants from #result("3.8A"), omitting the exchange of cuts. With $g=F^2-4(L_A+L_B)$ a basis is
$ F^i g^j L_A^m L_B^n Delta^d, quad i in {0,1}. $
Indeed replace $F^2$ by $g+4(L_A+L_B)$. For the Gauss test on $A$ at orders $(0,l,l,2l)$ in units of $s v$, let the last order approach from above after breaking ties. The leading exponents of $g,L_A,L_B,Delta$ are $2200,1111,4000,2220$. They are independent. The exponent of $F$ is half that of $g$ or half that of $L_B$ according as $l<rho$ or $l>rho$. Hence the exponents distinguish the basis monomials by parity. At equality take a limit. The same argument on $B$ interchanges the determinants.

Take $l=L(x)$ on $A$ and $l=L(y)$ on $B$. Choose a term of the expansion with magnitude at least that of the form at $W$. Its coefficient has order at least the minimum coefficient order since the rewriting is integral. Use the direct bound on $14 "|" 23$ and include the evaluation loss on singleton and trivial cuts. The values of $F,g,L_A,L_B,Delta$ at $W$ are $2,12,-1,-1,2$. The weighted Gauss orders on $A,B$ minus $1-e$ times the scaled order at $W$ are bounded per generator by
$ 2 eta, quad 4 eta, quad 4 eta, quad 4 eta, quad 8 eta-(1-e)rho, $
respectively, omitting generators of zero value. Under the #link(<reduction-threshold>)[stated condition] every bound is at most $eta$ times the degree. Thus the score is at most
$ c log 2+2a log(1+exp(-L(x)))+2b log(1+exp(-L(y)))+eta. $
This gives the claimed expression by the binary Gibbs formula. The argument applies in particular over $k$.

*Strictness below the threshold.* Allocate a fraction $6t$ of the degree to $Delta$, scaling the previous exponents by $1-6t$. The evaluation loss is $(1-e)rho t$ since $Delta$ costs nothing on $14 "|" 23$. Indeed here $rho<2 eta\/(1-e)<=2 log 3<6 h(1\/6)$, using $eta=(a+b)\/(1\/L(x)+1\/L(y))$ and $max(x,y)>=1\/2$. The single-letter calculation for #result("3.8A") therefore applies.

On $A$ the new entropy bound is the smaller of the entropies of $(1-6t)lambda(x)+t u$ with $u=2220,3111$. Both derivatives at zero are $(4-6x)L(x)$ since both $u$ have dot product four with $(0,1,1,2)$. On $B$ use $y$. Thus the lower bound has right derivative $2 eta-(1-e)rho>0$. Approximate by rational exponents to get strict improvement.

*Finite attainment.* Equality in the two tests forces the probabilities $lambda(x),lambda(y)$ by the Gibbs argument of #result("3.8A"). This implies rational $x$ by taking a marginal. The displayed products prove sufficiency. Finally, for rational ratio and rational $x$, the numbers $U=(2-x)\/x$ and $V=(2-y)\/y$ are powers $z^m,z^n$ of a positive rational $z>1$, by unique factorization. Since $(U-1)(V-1)=4$, $z$ satisfies a monic integral polynomial of constant term $-3$. Thus $z=3$ and $m=n=1$, forcing $x=y$ and $a=b$. The converse is immediate.
]

*Uniformity in the weights.* For the fixed four-site example equality with the residue value holds for every choice of positive weights precisely when $rho>=log 3$. To see this, $2 eta\/(1-e)$ is at most the harmonic mean of $L(x),L(1-x)$ since $a+b<=1-e$. Even their geometric mean is at most $log 3$. Indeed put $f(t)=(1-t^2)op("arctanh") t$, extended continuously to $1$. Its third derivative is $-4\/(1-t^2)^2$. Hence $f(t)-f(1-t)$ is strictly convex on $(0,1\/2)$ with zero endpoint values. Consequently the logarithmic derivative $1\/f(t)-1\/f(1-t)$ of $L(t)L(1-t)$ is positive there. Symmetry gives the maximum at $1\/2$. The bound is sharp by concentrating total weight arbitrarily close to one equally on $A,B$.

== Two orders on the crossing pencil <opposite-orders>

What arithmetic can be detected while the matrix data stay fixed? Return to the #link(<pencil>)[four-site pencil] of #result("3.6"). Interchanging the basis vectors at sites 1 and 3 gives
$ Y_lambda=e_(0000)+e_(0110)+e_(1001)+lambda e_(1111). $
Here $lambda$ is any unit and $Y_1=W$. Use just the cuts $A,B$, with equal weights. The two signs below come from different parts of the same calculation.

#theorem("3.8D", [Two arithmetic measurements])[
For positive prices $p,q$ the one-copy decomposition cost is
$ C(Y_lambda;(log p,log q))
 = min(4p,4q,p+q+min(p,q)exp(-s v(lambda-1))). $ <minus-contact>
The polynomial interpolation is
$ S_w (Y_lambda)=sigma(s v(lambda+1)), $ <plus-contact>
with $sigma$ as in #result("3.8A"). A form attains this value if and only if $s v(lambda+1)>=log 3$. In that case the attaining degrees are exactly the positive multiples of sixteen.
]

For example, on $QQ$ with $v(2)=1$ and $s=1\/2$, compare $lambda=3,7$. They have the same residue tensor and the same orders of *all minors of all seven flattenings*. The #link(<minus-contact>)[one-copy cost] agrees for all prices and scales. Yet only $7$ admits a finite polynomial certificate at the indicated scale. Conversely $5,9$ give the same polynomial values at every scale but different one-copy costs. We make no assertion here that the charged rates on powers agree for different parameters.

More generally, in characteristic different from two choose $lambda=2x-1$ with $v(x)>0$. The nonzero minors, up to sign, are $1,lambda$ and $lambda-1$, as seen from the permutation supports and the remaining two-by-two block on $14 "|" 23$. Thus their orders are fixed, including $v(lambda-1)=v(2)$. If $s_0$ is the infimum of scales admitting an attaining form, then
$ v(x)=frac(log 3,s_0)-v(2). $
In characteristic two take $lambda=1+x$ to recover $v(x)$ directly. There the two signs coincide and the minor on $14 "|" 23$ also measures $v(x)$.

*Scope of the distinction.* The quadratic $F$ of #result("3.8A") already gives $1+lambda$. The assertion identifies how this valuation enters an optimum over all degrees. For $lambda!=1$ a minor of the squared tensor on $14 "|" 23$ also gives $lambda^2-1$, by choosing the first and last rows and columns in the tensor square of the nonzero block. Thus the comparison of individual minors above is for one copy. The Smith lists still agree on every power since their orders add under tensor product.

At $lambda=1$ the distinction is stronger if we vary the valuation. In the wire bases every flattening of every power has only $0,1,-1$ as minors. Indeed it is a permutation matrix with rows and columns repeated or padded by zeros. The rates for all charges are independent of the valuation by #result("12.1A"). Yet $S_w (W)$ varies with $s v(2)$.

#proof[
*The minus sign.* On $A$ we have the swap matrix $S$ with its last nonzero entry $lambda$. Subtracting the identity, of rank one on $B$, leaves a unit Smith pivot from the $01,10$ block and one more entry $lambda-1$. Exchange sites 2 and 3 or take either direct choice. This proves the upper bound.

If one summand has positive entry order the other has invertible reduction on its cut. Otherwise both have the same minimum order $-h<=0$. Retain the first Smith term of each. Viewed on $A$ the result is
$ S'=P_1 ⊗ P_2+u L, $
where $L$ is a primitive row and $nu(u)=-h$. Put $k=v(lambda-1)$. For finite $k$ we claim $nu(S'-S)<=k+h$.

Suppose the error has larger order. For two binary column variables $x,y$ take the determinant of the two-by-two reshaping of $S'(x ⊗ y)$, divided by $lambda-1$. It differs from $x_0 x_1 y_0 y_1$ by coefficients of order greater than $h$. It is divisible by $L(x ⊗ y)$, since the first term has decomposable output. By the Gauss rule the quotient is integral and primitive. On reduction the linear factors therefore split into two complementary monomials $x_i y_j$ and $x_(1-i)y_(1-j)$, up to scalars.

Set $x_i=0$ for the first monomial. The quotient keeps a unit coefficient, so the restricted $L$ has order greater than $h$. On these two columns $P_1 ⊗ P_2$ thus agrees with the weighted swap on reduction. This is impossible. Its two primitive outputs have a common first factor after normalizing that factor to order zero, whereas the two swapped outputs have independent first factors.

It follows that some second Smith order is at most $k+h$. The cost is at least
$ (p+q)exp(s h)+min(p,q)exp(-s(k+h))>=p+q+min(p,q)exp(-s k). $
The bound holds also when $k$ is infinite by omitting the second pivot. This proves the #link(<minus-contact>)[first formula].

*The plus sign.* Put $u=s v(1+lambda)$ and $rho=s v(2)$. The generator values on $Y_lambda$ are
$ F=1+lambda, quad L=M=-lambda, quad Delta=lambda(1+lambda),
  quad Z=-lambda^3 (1+lambda+lambda^2). $
Thus $Z$ is a unit for $u>0$, and for $u=0$ it is unnecessary in the lower bound. The products in #result("3.8A") give $S_w>=sigma(u)$.

The invariant reduction there still applies. Indeed the normalized residue evaluation is fixed by the two diagonal tori acting inversely on paired sites. It is also fixed by $J$ on all four sites followed at the first two by $op("diag")(t,t^(-1))$ with $t^2=lambda^(-1)$. These integral symmetries project to a group preserving no line at each site. An unstable nonzero vector has its stabilizer in a proper parabolic by Kempf #citekey("Kem"), Theorem 6, since the stabilizer normalizes the unique optimal parabolic. A proper parabolic in $SL_2^4$ preserves a line at some site, proving semistability. The exchange still fixes the tensor.

If $u>=log 3$, the test at $l=log 3$, $m=2l$ works unchanged. When $rho>=l$ the evaluation orders for $F,U,Delta,P$ in units of $s v$ are $u,rho,u,0$. When $rho<l$ the values of $h,g,Q,Z$ are integral and the sextic pays $u$. Equality again forces counts $N lambda_0$ with $lambda_0=(9,3,3,1)\/16$ in the original degree $N$. The #link(<short-certificate>)[degree-sixteen form] has value $lambda^4$ and gives all these multiples.

*The two supporting tests.* Assume $u<log 3$. Use the maximizing point in #result("3.8A") for argument $u$ and its tests $(l_-,m_-),(l_+,m_+)$. Put
$ A_0=m_- -2l_- > 0, quad B_0=2l_+ -m_+>0, quad
  c_±=(2l_±+m_±)\/8, \
  d_-=l_- -3A_0\/4, quad d_+=l_+ -B_0\/4. $
Thus $c_±$ is the order of $P$ per degree and $d_±$ is the order of $Delta$ minus $6c_±$ at the respective tests. There is $0<theta<1$ with
$ theta d_-+(1-theta)d_+=u, quad theta A_0>=(1-theta)B_0. $
Indeed on the curved part take $theta=B_0\/(A_0+B_0)$ by the gradient calculation. On the affine part the same weight gives $tau_*$, and $d_-<0$ by the positive boundary derivative. Increase the weight to give $u$. Also $m_+-l_+<=u<l_- < l_+$ by that calculation, with $m_+=l_+$ on the affine part.

Write $Omega_±(R)=omega_±(R)-N c_±$ for the Gauss orders of an exchange invariant of degree $N$, normalized at these tests. We prove
$ s v(R(Y_lambda))>=theta Omega_- (R)+(1-theta)Omega_+ (R). $ <pencil-geodesic>
This suffices. By Gibbs, the weighted mean of $log(1+2exp(-l_±)+exp(-m_±))+c_±$ is $sigma(u)$. Indeed the determinant product contributes $8c_±$, the sextic $6c_±+d_±$, and $Z$ contributes $8l_±$ whose mean equals that of $16c_±$ whenever $Z$ is needed. Apply the #link(<dyadic-test>)[two norm bounds] and average. Equality requires both tests to realize the section norm. By Gibbs this forces rational optimizing lists, excluded in #result("3.8A").

*If $rho<l_-$.* Use the common #link(<arithmetic-basis>)[monomial basis] of the two tests. The scaled evaluation orders of $h,g,Q,Z$ are at least $-rho,-2rho,-rho,0$. Consequently the order differences per degree for $h,g,Z$ are at most $l_±\/2$ at each test, whose weighted mean is at most that of $c_±$. For $Q$ the same estimate costs at most $rho$ extra in total since its exponent is at most one. The assertions on $P,Delta$ follow from the definitions of $c_±,d_±$. Picking a basis term of magnitude at least that of the evaluation proves the #link(<pencil-geodesic>)[inequality] up to this bounded error. Apply it to arbitrary powers of $R$ and divide, using multiplicativity of the Gauss norm.

*If $rho>=l_-$.* At a test with $l<=rho$ we can use
$ F^i U^j Delta^k P^a Z^b, quad j=0 " or " k<=1, $
by eliminating $U Delta^2$. On the minus side the first four leading powers are $1100,4000,2220,5111$, with $Z$ leading like $U Delta^2$. On the plus side, when $l_+<=rho$, the five powers are $1100,4000,3111,5111,8440$, with the sole primitive relation identifying $P^2$ and $U Delta^2$. Thus the basis has no leading cancellation on either applicable side. At ties use continuity.

We interpolate on the invariant coordinates. Use finite sums of real powers of a variable $w$, with Gauss orders at the two ends given by $s v(w)=-(1-theta),theta$. Minimum coefficient orders are concave functions of this parameter. Write $P_0,Delta_0,F_0,Z_0$ for values at $Y_lambda$. Substitute
$ P&=P_0, quad Delta=Delta_0 w^(d_+ -d_-), quad Z=Z_0 w^(2B_0\/theta), \
  H&=(F_0+2P_0\/Delta_0)w^(B_0\/(4theta)), \
  F&=H-2P\/Delta, quad U=(Z+P^2-H P Delta)\/Delta^2. $
These expressions satisfy the identity defining $Z$ and recover the specified values at $w=1$. They are finite sums since $Delta$ is a nonzero monomial. The prefactor of $H$ is integral since $u<=rho$.

The two orders of $Delta$ are $d_-,d_+$. Those of $H$ are at least $-A_0\/4,B_0\/4$, and those of $Z$ at least $-2A_0,2B_0$. Thus at the first end $F,U$ have orders at least $-A_0\/4,-2l_- -A_0\/2$. These are exactly their normalized test orders. At the second end $F,U$ have orders at least $min(l_+,rho)-l_++B_0\/4,-2l_++B_0\/2$. This suffices when $l_+<=rho$. Otherwise use the #link(<arithmetic-basis>)[original basis] at that end. In addition,
$ 4g=H^2-4Z\/Delta^2, quad 2Q=H Delta $
have orders at least $B_0\/2,l_+$ respectively since $rho>=m_+-l_+$. Thus in both cases all basis terms meet their normalized bounds.

The order of the substituted $R$ at each end is therefore at least $Omega_±(R)$ for its respective sign. By concavity the Gauss order at weight zero is at least the required weighted mean. Specializing $w=1$ can only increase the order. This proves the #link(<pencil-geodesic>)[inequality] and the theorem.
]

#supplement("3", [Attainment, perturbations and supporting measures]) <supp-3>

We compare the degree of an optimal polynomial on a tree with the degree and probability constraints for a crossing pair.

== When does one polynomial suffice?

The lattice minimum is attained, but the supremum over forms in the #link(<central-formulas>)[definition of $S_w$] need not be. Fix positive tree lengths of sum one and $T!=0$. Let $S_N (T)$ be the supremum in degree $N$ alone, including the factor $s\/N$. Let $p$ be the optimal tuple in #result("3.3"). Write
$ D(q||p)=sum_(q_j>0) q_j log(q_j\/p_j) $
for relative entropy. Use the active letters only. A type of size $N$ is a probability vector $q$ with $N q$ integral.

#prop("3.9", [Attainment in finite degree])[
The supremum $S_N$ is a maximum over a finite list of forms over $ZZ$ depending only on the format, cuts and degree. Discard forms that become zero. For each $N$,
$ F(T)-S_N (T)>= min_q sum_e w_e D(q_e||p_e) $
over all tuples of types of size $N$. Equality $F(T)=S_N (T)$ for some $N$ holds exactly when every $p_e$ is rational.

There is an integer $b>0$ depending only on the format and tree such that for $k>=1$
$ F(T)-S_(b k)(T)<=frac(1,k) sum_e w_e (n_e (T)-1). $
For fixed data the left side is $O(k^(-2))$.
]
#proof[
*Fixed degree.* By the #link(<section-norm>)[norm formula] each endpoint norm is a maximum of weighted absolute values of integral linear forms on the coefficients. For a given form $P!=0$ combine the rows for the norm $max_e norm(dot)_e\/norm(P)_e$. Choose a basis of rows $L_i$ maximizing absolute determinant times the product of the new row weights $a_i$. Its dual forms $Q_i$ have combined norms $a_i$ by Cramer's rule. In $P=sum_i L_i (P)Q_i$ every term has each endpoint norm at most that of $P$. Some term has absolute value at $T$ at least that of $P$. Use this $Q_i$ up to scalar. The cofactors of all row bases give the finite list.

*Lower bound.* Take $P(T)!=0$ and evaluate $P$ on an optimal network in Smith coordinates. Pick a nonzero term $C_m (P)(A) z^m$ of largest absolute value in the expansion of #result("3.5"), and set $q=m\/N$. For each cut the norm is at least $abs(C_m (P))_G exp(-N H(q_e)\/s)$. As the vertices are integral, the degree-$N$ score of $P$ is at most
$ sum_e (w_e H(q_e)-s q_e dot alpha_e)=F(T)-sum_e w_e D(q_e||p_e), $
by the Gibbs formula. This proves necessity.

*Products attaining their type bounds.* Write the optimal pair in #result("3.3") as a convex combination of generators, retaining those with positive coefficients. For every retained form,
$ v(f_l (T))=d_l sum_e p^l_e dot alpha_e. $
Indeed each inequality holds with $>=$ by #result("3.2") and equality holds on average. For any product $P$ of retained forms let $N$ be its degree and $q$ their degree-weighted mean tuple. Then
$ norm(P)_e=exp(-N H(q_e)\/s) quad "for every " e. $ <attained-norm>
In the expansion on a network each exterior factor of height $h$ uses $h$ distinct diagonal letters. Thus every count list on edge $e$ is majorized by $N q_e$. All coefficients are integral. This gives $<=$ by Schur concavity. At the optimizer every height used is a positive gap of some retained $p^l_e$, hence of their mean $p_e$. This gives a strict Smith gap, counting the last position. Equality of orders forces the first $h$ letters in each factor. Thus $m=N q$ has a unit coefficient on evaluation at the vertices, giving equality by the norm formula. The score deficit of this product is exactly $sum_e w_e D(q_e||p_e)$.

If $p$ is rational it is a rational convex combination of the retained tuples by linear algebra. Clearing denominators and degrees gives an attaining product. For comparison with rational weights in complex moment polytopes see #citekey("BFG"), Theorem 2.4.

*Error.* Take $b$ a common multiple of the generator degrees. Raise each retained form to degree $b$. Draw $k$ of them independently with the chosen mixing probabilities. Their mean $q$ has expected value $p$ and entry variances at most $p_(e j)(1-p_(e j))\/k$. Apply
$ D(q||p)<=sum_j (q_j-p_j)^2\/p_j $
from $log x<=x-1$ and take expectations. For fixed data instead round the $k$ mixing counts to adjacent integers of sum $k$. This gives $q=p+O(1\/k)$, proving the last bound.
]

For instance the two-edge example after #result("4.2") has first probability $2-sqrt(2)$ on the binary cut. No polynomial in any degree attains the formula, even over a trivially valued field.

== The binary diagonal in every degree

Even when $N p$ is integral, equality in #result("3.9") can fail. Keep the lengths normalized to sum one. On the tree spanned by $m>=2$ labeled sites take
$ T=e_(0 dots 0)+c e_(1 dots 1), quad a=v(c)>=0, quad c!=0. $
For a tuple $eta$ summing to zero in an abelian group, let $eta(e)$ be the sum on one side of cut $e$. Its vanishing is independent of the side. Put
$ tau=min_(eta in bb(F)_2^m, sum eta_i=0) sum_(e:eta(e)=0) w_e, quad h(x)=H(x,1-x). $

#theorem("3.10", [Binary diagonal])[
For $0<=j<=N\/2$ integral put $b_j=h(j\/N)-s a j\/N$. Then $S_N (T)=max_j b_j$ with just one adjustment. When $N=2k$ with $k$ odd, subtract from $b_k$ the quantity
$ tau (log 2-h((k-1)\/N)-s v(2)\/N)_+. $
Use $v(2)=+infinity$ in characteristic two. For $c=1$ the value $log 2$ is exact in degree four. On a tripod $tau=min_e w_e$, so degree two is exact precisely when $s v(2)>=2 log 2$.
]

For the classical quadratic and quartic invariants of binary tensors over $CC$ see Gour and Wallach #citekey("GoW"). Here one form must control every cut, including groups of sites, over the valuation ring.

#proof[
*Upper bound.* Write $P(X)$ for a degree $N$ form in binary word coordinates. Let $c_j$ be its coefficient on $X_(0 dots 0)^(N-j) X_(1 dots 1)^j$. Testing on two independent Gauss diagonal entries as in #result("3.5") gives
$ norm(P)_e>=abs(c_j) exp(-N h(j\/N)\/s). $
Thus each term contributes at most the score $b_j$, using $N-j$ instead for $j>N\/2$.

Suppose $N=2k$ with $k$ odd and $c_k!=0$. For a word $x$ with complement $overline(x)$ let $C_x$ be the coefficient on $X_x^k X_(overline(x))^k$. Write $x+e$ for flipping one side of a cut. We claim
$ abs(C_(x+e)+C_x)<=A_e:=norm(P)_e exp(N h((k-1)\/N)\/s). $

In the flattening take the two rows indexed by the restrictions of $x,overline(x)$ to that side. Call them $Y,Z$, setting other rows to zero. Even after integral invertible row changes, all coefficients of bidegree different from $(k,k)$ have size at most $A_e$ by the #link(<section-norm>)[norm formula] on this cut, since their binary entropy is at most $h((k-1)\/N)$. Modulo coefficients of that size the polynomial is invariant under integral shears. Indeed a shear preserves the balanced component of a balanced form, and contributions from other components are bounded by $A_e$. Negating one row multiplies the balanced part by $-1$. A row swap is a product of shears and one such negation, proving the claim.

The cuts with $A_e<abs(2 c_k)$ have no odd linear dependence among their side indicators modulo the all-ones vector over $bb(F)_2$. Following such flips would give $abs(2 c_k)<abs(2 c_k)$ since complementary words have the same coefficient. Thus a linear functional takes the value one on them all. Its coordinates sum to zero. On the remaining cuts, of total weight at least $tau$, the lower bound from $A_e>=abs(2 c_k)$ gives the stated penalty.

*An integral quartic.* Choose $eta$ over $bb(F)_3$ with sum zero and $eta(e)!=0$ for every edge. Resolve the tree to a trivalent tree with the sites as leaves. Start with opposite nonzero totals across one edge. Split a nonzero total $r$ into $-r,-r$ at each fork.

Sum over ordered quadruples of binary words with two ones at each site. The equal bits at site $i$ give one of the three pairings of the four slots, labeled $t_i in bb(F)_3$ using one fixed labeling. Weight the product of the four coordinates by $2$ if $sum_i eta_i t_i=0$, and by minus one otherwise. Divide the sum by twelve to obtain $Delta$. This is integral. Permuting the slots changes all labels by the same affine permutation. Four distinct words thus give coefficients $4$ or $-2$. Any repetition forces two copies of a word and two of its complement, with coefficient one. In particular $Delta(T)=c^2$. Also $R=frac(1,2) frac(partial Delta,partial X_(1 dots 1))$ is integral with $R(T)=c$. All divisions are performed over $ZZ$ before specialization.

On each cut no diagonal letter occurs more than twice in the expansion of $Delta$. Indeed in the four slots take three equal rank-one matrices. Cycle the indices of just one side among these three slots. The product is unchanged but the labels on that side undergo a common nonzero translation. A three-cycle permutes the pairings cyclically, so the three weights sum to zero since $eta(e)!=0$. This proves vanishing of all coefficients with a count at least three, first over $QQ$ and hence integrally. Differentiation gives the same bound for $R$.

*Attaining the scores.* For $j$ even take $Delta^(j\/2)$. For $j$ odd with $2j<N$ take $R Delta^((j-1)\/2)$. Fill to degree $N$ with $X_(0 dots 0)$. These forms give $c^j$ at $T$. Each count is at most $N-j$, giving entropy at least $h(j\/N)$ and thus the required norms.

For $N=2k$ with $k$ odd choose a binary minimizer $eta$ for $tau$. Use
$ Delta^((k-1)\/2) sum_({x,overline(x)}) (-1)^(eta dot x) X_x X_(overline(x)), $
summing once per complementary pair. On a cut with $eta(e)!=0$ the quadratic is a sum of signed minors by pairing the terms exchanged by a flip. Each count is then at most $k$. Otherwise it is such a sum plus twice an integral quadratic, whose contribution to the product has counts at most $k+1$. The norm formula gives the stated score, including the factor $abs(2)$.
]

== Local constancy at full flattening rank <local-constancy>

The distinction in #result("3.8D") persists when all flattening minors are nonzero. We first give a stability result for any cut family, including crossing cuts. Use the notation of #result("3.6"). Write $d_e$ for the smaller side dimension on cut $e$.

#theorem("6.8", [Stability of the polynomial formula])[
Suppose $M_e (T)$ has rank $d_e$ on each cut of the family. Put $d=sum_e d_e$ and $b=sum_e sigma_(d_e)(M_e (T))$. If
$ s nu(E)>(d-1)S_w (T)+s b, $ <stability-radius>
then $S_w (T+E)=S_w (T)$. A form of any degree attains $S_w$ at one tensor if and only if it attains $S_w$ at the other. One may replace $S_w$ by the explicit upper bound $U_w$ in the hypothesis.
]
#proof[
Choose one maximal minor of minimum order on each cut and let $D$ be their product. For a form $P$ of degree $N$ write $P_j (X)=[z^j] P(X+z E)$. We claim
$ norm(D^j P_j)_e<=exp(-j nu(E)) norm(P)_e. $ <minor-absorption>
Assume $E!=0$ and $j>0$. Normalize the test tensor $X$ by $R_e (X)=1$, allowing scalar extension. Its entries are integral. If the cut matrix is deficient, $D(X)=0$. Otherwise let $alpha$ be its largest Smith order. Then $abs(D(X))<=exp(-alpha)$ since the selected minor on this cut uses all the pivots.

Give $z$ the independent Gauss order $alpha-nu(E)$. In Smith coordinates the perturbation $z E$ is divisible row by row by the pivots, taking the smaller side as rows. Thus $M_e (X+z E)$ is obtained from $M_e (X)$ by an integral map on the column side. Its matrix cost is at most one. The Gauss estimate on the coefficient of $z^j$, multiplied by $abs(D(X))^j$, proves the claim.

Normalize $T$ to have $nu(T)=0$, scaling $E$ with it. Both sides of the #link(<stability-radius>)[hypothesis] shift by the same amount. Now $S_w (T)>=0$ by a coordinate test. Thus $nu(E)>b>=0$ and the chosen minor orders remain minimal and unchanged at $T+E$. Set $delta=s nu(E)-(d-1)S_w (T)-s b$. Apply the polynomial formula at $T$ to $D^j P_j$ of degree $N+(d-1)j$. By the #link(<minor-absorption>)[claim],
$ s log abs(P_j (T))<=N S_w (T)+s sum_e w_e log norm(P)_e-j delta. $
Hence $S_w (T+E)<=S_w (T)$, and any degree-$N$ form with score greater than $S_w (T)-delta\/N$ keeps its score since all terms with $j>0$ are strictly smaller than its constant term. The hypothesis persists in reverse. This proves both assertions.
]

== Perturbations of the two-wire example <open-examples>

Use the two cuts and weights of #result("3.8D"). For any $Y_lambda$ the sufficient bound in #result("6.8") is $s nu(E)>7 log 4$, since both matrices have unit determinants. Two distinct phenomena follow.

#cor("6.9", [A strict gap on a valuation ball])[
For $s nu(E)>7 log 4$,
$ D_w (W+E)<S_w (W+E)=sigma(s v(2)). $
]
#proof[
For two cuts $exp D_w$ is subadditive on sums. Indeed it is the limit of $J_w (X_m)^(1\/m)$ by #result("3.7"). Given $delta>0$, bound $J_w (X_i)$ by a constant times $(exp D_w (X)+delta)^i$ for every $i$, and do the same for $Y$. Expand $(X+Y)_m$ by subsets and use subadditivity and submultiplicativity of $J_w$. Take roots, then send $delta$ to zero. Hence by #result("3.8"),
$ exp D_w (W+E)<=2^sqrt(2)+4exp(-s nu(E))<exp(2H(3\/4,1\/4)). $
Apply #result("3.8A") and #result("6.8").
]

#prop("6.10", [Open sets with identical minor orders])[
Over $QQ_2$ with $v(2)=1$ at scale $s=1\/2$, there are two nonempty open sets of four-site binary tensors with the following properties.
+ Every minor of every flattening is nonzero and its valuation is constant on the union.
+ The residue tensor and all the one-copy charged costs on $A,B$ are constant on the union.
+ The polynomial values on the two sets differ. Only on the second set is the value attained in finite degree.
]
#proof[
*Stability of the costs.* Let $k=v(lambda-1)<infinity$. The #link(<minus-contact>)[one-copy formula] persists at $Y_lambda+E$ if
$ s(nu(E)-k)>=log(3\/2). $
In the lower bound of #result("3.8D") the same argument works if the pole order $h<nu(E)-k$, since $E$ has order greater than $h+k$. Otherwise the leading terms alone cost at least $3(p+q)\/2$.

To attain the upper bound in the infimum, correct the identity used in that proof to $(I+H)⊗ I$ with $nu(H)>=nu(E)$. On the $A$ matrix change both row and column lists to $01,11,00,01+10$, writing words for the corresponding basis vectors. The unperturbed difference $S-I$ now has the single nonzero block $op("diag")(-1,lambda-1)$ at top left. The bottom right block of $H ⊗ I$ is
$ Phi(H)=mat(a,b;c,a+d) quad "for" quad H=mat(a,b;c,d), $
an integral isomorphism on entries.

Write the new difference as $mat(U,V;Z,L)$ in blocks. The inverse of $U$ has entries of order at least $-k$, while $V,Z$ have orders at least $nu(E)$. To kill the Schur complement iterate
$ H mapsto Phi^(-1)(E_22-Z U^(-1) V), $
where $E_22$ denotes the transformed bottom right block. This preserves the ball and improves the order of a difference by at least $nu(E)-k$, by the identity for differences of inverses. The Schur complement tends to zero. Since both elimination maps are integral, the first two Smith orders remain $0,k$ and the rest tend to infinity. The corrected product has unit cost on the other cut. Exchange cuts for the second assignment. The iterates suffice even without completing the field.

*The two sets.* Take $lambda=3,7$ respectively. In each case allow every error tensor with $v(E_j)=2^(j+5)$ in binary coordinate order $j=0,dots,15$. These are nonempty open conditions. In each minor expand in the error entries. Each coefficient is a signed complementary minor of the center, including the empty minor. Corresponding coefficients have the same orders, which when finite are zero or one. Distinct error monomials have distinct orders divisible by $32$, by uniqueness of binary expansions. Each term of the full error determinant has coefficient $plus.minus 1$. Thus each minor has a unique lowest term, of the same order on both sets.

Here $k=1$ for both centers and $s nu(E)=16$. The estimates above give identical one-copy costs. Applying #result("3.8D") and #result("6.8") gives polynomial values $sigma(1)$ and $sigma(3\/2)$, with attainment only in the second case.
]

== How many probability lists does a cut need? <supporting-lists>

There is a variational explanation for the threshold in #result("3.8D"). Can a single choice of diagonal magnitudes on each cut bound all polynomials simultaneously?

For each cut $e$ let $x$ range over the closed simplex of decreasing probability lists of length $d_e$, the smaller side dimension. Write $N_(e,x)(P)$ for the Gauss norm after the one-cut substitution with $abs(z_i)^s=x_i$. Set letters of zero probability to zero. For fixed $P$ this is continuous by the finite coefficient formula. It is multiplicative on forms and $norm(P)_e=max_x N_(e,x)(P)$.

Give each cut a probability measure $mu_e$ on its simplex. Say these measures *support the value* at $T$ if every homogeneous form $P$ of positive degree $n$ with $P(T)!=0$ satisfies
$ frac(s,n) (log abs(P(T))-sum_e w_e integral log N_(e,x)(P) dif mu_e (x))<=S_w (T). $ <measure-bound>
A zero norm gives log value $-infinity$. The supremum of the left side over forms is always at least $S_w (T)$.

#theorem("6.11", [A common test for all forms])[
+ Supporting measures exist for any cut family and any $T!=0$.
+ For noncrossing cuts they are unique. Each is concentrated on the optimal list $p_e$ of #result("3.3"), padded by zeros.
+ For $Y_lambda$ in #result("3.8D") they are also unique. Both cuts use the same measure. For $s v(1+lambda)<log 3$ it has precisely two atoms. For $s v(1+lambda)>=log 3$ it is concentrated on $(9,3,3,1)\/16$.

Consequently a family is noncrossing exactly when a single list per cut suffices for every positive weight vector and every nonzero tensor in every format over trivially valued $QQ$.
]

#proof[
*Existence.* For finitely many forms take the vector of left sides in the #link(<measure-bound>)[test] evaluated at tuples of single strictly positive lists. The closed convex hull of all vectors dominating one of these vectors contains the constant vector $S_w (T)$. Otherwise separation gives a probability-weighted mean of the coordinates uniformly greater than $S_w (T)$. Approximate these weights by the degree proportions in a product of the forms. The strict gap persists. Indeed all coordinates have a common lower bound, and one can keep every new weight at least $1-delta$ times the old one for arbitrarily small $delta>0$.

By multiplicativity, the new mean is the expression for that one product. Its infimum over positive lists is the usual polynomial score, by continuity of the norms and independent maximization on the cuts. This contradicts the gap. Thus finite mixtures, by taking marginals, give simultaneous bounds with arbitrarily small errors. The left sides are lower semicontinuous for weak convergence, being integrals of lower semicontinuous functions bounded below. Compactness and the finite intersection property give simultaneous exact bounds for all forms.

*Tree case.* In the coefficient argument at the end of #result("6.7") prescribe the probabilities $p_e$ instead of optimizing for an individual coefficient. This bounds
$ abs(C_m (P))_G product_j p_(e j)^(m_(e j)\/s)<=N_(e,p_e)(P), $
where unused letters contribute one. Indeed the two side maps are integral after giving the other edge variables and all vertex entries order zero. Pad the minimal pairing with zero entries if necessary. The Gibbs formula for $p_e$ turns the weighted product of these inequalities into the required estimate on each term at a minimizing network. This proves sufficiency.

For uniqueness take a convex combination of the active generators in #result("3.3") giving the optimum. The counts in $f_l$ on cut $e$ are majorized by $d_l p_e^l$, since every exterior factor of height $h$ uses $h$ distinct letters. This applies to the one-cut expansion by choosing identity pairings elsewhere in #result("3.2"). The two side matrices can be arbitrary, using the full coordinate spaces. By decreasing order of $x$,
$ frac(s,d_l) log N_(e,x)(f_l)<=sum_j p_(e j)^l log x_j. $
Average the tests of these forms with the chosen coefficients. Their mean left side is at least
$ S_w (T)+sum_e w_e integral D(p_e || x) dif mu_e (x), $
where $D(p||x)=sum_(p_i>0)p_i log(p_i\/x_i)$ is relative entropy. Thus $x=p_e$ almost surely.

*The crossing pair.* Write $u=s v(1+lambda)$. For $u<log 3$ let $x^-,x^+,theta$ be the lists and mixing weight in the proof of #result("3.8D"). Its #link(<pencil-geodesic>)[weighted estimate] gives the test with
$ mu_A=mu_B=theta delta_(x^-)+(1-theta)delta_(x^+). $
For $u>=log 3$ use just the single test in that proof. These estimates apply to arbitrary forms. In the invariant reduction use the individual bounds $N_(e,x)$ for this finite set of positive lists. These are again finite maxima of weighted coefficient rows defining norms, stable under integral local basis changes. The exchange of cuts preserves the weighted average.

Conversely take the degree proportions of $L,M,Delta,Z$ in the lower bound at the optimizer of #result("3.8A"), omitting unused forms. The proportions may be real. For each cut separately the corresponding mean of the scores at a fixed $x$ is at least
$ min_(y in {x^-,x^+}) (-sum_i y_i log x_i)-u t, $
where $t$ is the optimizing sextic exponent per degree. For infinite $u$ take $u t=0$. Indeed the same count bounds used for the segment between the two lists apply against the decreasing weights $log x_i$. Here the two lists coincide on the constant part. Their entropies agree, so the displayed expression is at least $S_w (Y_lambda)$, with equality only on the indicated lists, by relative entropy. Thus every supporting measure is concentrated there and each used generator attains equality in the #link(<measure-bound>)[integrated test]. This proves uniqueness on the constant part.

For $u<log 3$ compare first the two determinants. For a determinant the $s$th power of the test norm is $product_i x_i$ on its own cut and $x_1^4$ on the other. The latter follows by taking one letter with invertible reshaped factors. Thus the measures have equal expectations of
$ J(x)=log(x_1^4\/(product_i x_i)). $
We check below that $J(x^+)>J(x^-)$. Hence the two measures coincide. For $Delta$ and $P=L M$ the difference of the scores at each list is $(d_±-u)\/6$ by the leading coefficients in #result("3.8A"). Both have equality in the integrated test. Thus the mass at $x^-$ is $(d_+ -u)\/(d_+ -d_-)=theta$, strictly between zero and one.

*Separating the lists.* Write $x^-=(a,b,b,p)$ and $x^+=(a+t,b-t,b-t,p+t)$. First $p>p_0=1\/16-t\/4$. In the integral defining $Phi(p_0,t)$ pair $r$ with $1-r$. The three entries of the midpoint, omitting the duplicate, are $A=9\/16-3t\/4$, $B=3\/16+t\/4$, $C=1\/16+t\/4$. Since $B^2-A C=t^2\/4$, for $z=(r-1\/2)t$ we have
$ (B^2-z^2)^2>(A^2-z^2)(C^2-z^2). $
So $Phi(p_0,t)>0$, and it decreases with $p$. Now
$ J(x^+)-J(x^-)=log frac((a+t)^3 b^2 p,a^3 (b-t)^2 (p+t)). $
At fixed $t$ the derivative in $p$ divided by $t$ is $-3\/(a(a+t))+2\/(b(b-t))+1\/(p(p+t))>0$ on this interval. At $p_0$ multiply each coordinate by sixteen. With $z=4t<1\/2$, the numerator minus the denominator of the ratio becomes
$ 32z^2 (12z^4-137z^3+615z^2-1251z+729)>0. $
This proves the strict comparison.

*Converse for a family.* If two cuts cross, use $W=Y_1$ on four sites with trivial valuation over $QQ$. Let positive weights tend to half on each chosen cut and zero elsewhere. If single lists always sufficed, compactness would give limiting lists. The right side of the #link(<measure-bound>)[test] is Lipschitz in the weights, since differences between endpoint log norms divided by degree are bounded by the log matrix dimensions divided by $s$. Lower semicontinuity on the left gives the test for the pair alone. This contradicts the two-atom conclusion, since $v(2)=0$.
]

Thus on the dyadic example of #result("3.8A") the change in the number of necessary tests occurs at exactly the scale where a finite certificate first exists. Even above that scale #result("3.8") still gives a strict gap between $D_w$ and $S_w$.

#supplement("4", [Precision and alternative rank arguments]) <supp-4>

In the notation of #result("6.2"), one can prescribe an error order in place of a matrix cost.

== Partition rank at prescribed precision

Keep $xi,a$ as in #result("6.2"). Instead of charging for Smith orders, prescribe $b>=nu(T)$ and put
$ A_N (b;a)=min_(T^(⊠ N)=E+sum_e Y_e, nu(E)>N b) sum_e exp(N a_e) n_e (Y_e)^(1\/xi_e). $
For a primitive tensor over $QQ_l$ with $v(l)=1$, this requires agreement modulo $l^(floor(N b)+1)$. The definition allows denominators. By #result("3.6") applied to $T^(⊠ N)-E$, requiring integral summands gives the same minimum for a primitive input.

#theorem("6.5", [Precision curve])[
Over every valued field and for $T!=0$,
$ G_b (a)&:=lim_(N arrow.r infinity) frac(1,N) log A_N (b;a) \
 &=max_((h,b) in cal(D)_T) min_e (a_e+h_e\/xi_e)
 =inf_(s>0) (P_(s,xi)(T;a)+s b). $
The same limit holds for budgets $b_N>=nu(T)$ tending to $b$. For fixed parameters the error in the normalized log cost is $O(1\/sqrt(N))$. The sharper bound $O(log(N+1)\/N)$ holds for all stars. On a general tree it holds in characteristic zero for $b>nu(T)$ and in residue characteristic zero for $b=nu(T)$. Conversely, for $w>0$ with $w dot xi=1$,
$ Pi_(w,s)(T)=max_(a,b) (G_b (a)-sum_e w_e xi_e a_e-s b). $
]

#proof[
Write $g(b)$ for the maximum over $h$. By #result("6.4") this is a maximum over $(p,c) in cal(P)_T$ with $c<=b$, using $h_e=H(p_e)$. It is concave, nondecreasing and eventually constant, with right continuity at the left endpoint by compactness. By #result("6.2") the supremum of $g(b)-s b$ over $b$ is $P_(s,xi)(T;a)$. Supporting lines give the proposed infimum, with zero slope allowed by a limit. The inverse follows by averaging over edges with weights $w_e xi_e$, then taking $b=c$ and $a_e=-H(p_e)\/xi_e$ at the optimum of #result("3.3").

*The endpoint.* Scale to $nu(T)=0$ and take $b=0$. The cost equals the exact rank cost of the reduced tensor over the residue field. One inequality follows by lifting rank-one terms on each cut. Conversely use integral summands as above and reduce. The face $c=0$ in #result("3.3") uses exactly the polynomials surviving reduction, so #result("6.2") and #result("8.6") over the trivially valued residue field give the assertion.

*Upper bound in the interior.* Choose a finite supporting slope $s>=0$ at $b$. If positive, truncate the Smith terms of each summand of #result("6.2") to orders at most $N b$. This gives
$ A_N (b;a)<=exp(s N b) C_(s,xi)(T^(⊠ N);N a). $
If the slope is zero, use the exact rank cost with trivial valuation over the original field. Indeed ignoring $c$ is precisely the polynomial formula for that valuation. Both bounds give $N g(b)+O(log(N+1))$ on taking logs.

*Lower bound in the interior.* For $nu(T)<b'<=b$ and $tau>0$, minimize
$ Pi_(w,s)(T)+sum_e w_e xi_e a_e+s b'-tau log s $
over $s>0$, $w dot xi=1$ and $w_e xi_e>=delta>0$ for small $delta$. A minimum exists since $Pi_(w,s)(T)>=-s nu(T)$ and the logarithmic term excludes zero. For the maximizing pair $(p,c)$ of #result("3.3"), differentiation gives
$ s(b'-c)=tau, quad min_e (a_e+H(p_e)\/xi_e)>=g(b')-tau-O(delta). $
Indeed the weighted mean of the latter scores differs from their minimum by $O(delta)$ as in #result("6.2"), and adding $s(b'-c)$ to that mean gives at least $g(b')$.

First take $b'=b$ and $tau=u\/(N min_e xi_e)$ with $u$ from the #link(<decomposition>)[partition rank proof]. Then $N b>=N c+u sum_e w_e\/s$. In the proof of #result("6.2") the right side is exactly the sum of the thresholds for #result("6.3"). Thus some rank is at least $exp(N H(p_e)-u)\/(2m)$. Letting $delta$ decrease to zero proves the general lower estimate.

For the sharper bound put $b'=b-C log(N+1)\/N$ for large $N$ and take $tau=1\/N$. The #link(<sharp-target>)[finite-power bound] applies because $c<=b'$ and its constants are independent of $s$. Now $g(b)-g(b')=O(log(N+1)\/N)$ by local Lipschitz continuity of a finite concave function in the interior. This proves the stated error for a fixed budget. Finally monotonicity and continuity of $g$ give the varying-budget assertion.
]

*What separate cuts miss.* On a path of three sites use $v(t)=1$, with $i,j in {0,1}$. In the same format take
$ X=sum_i t^i e_i ⊗ e_(i i) ⊗ e_i, quad
  Y=sum_(i,j) t^(i+j) e_i ⊗ e_(i j) ⊗ e_j. $
Each cut has Smith orders $0,1$ for both tensors. With $xi_e=1$, zero shifts and $b=1\/2$, their precision curves give $log 2$ and $H((3\/4,1\/4))$, respectively.

One can check this directly. Write $B_N (r)=sum_(j<=r) binom(N,j)$. For $X$ the cost is $B_N (N\/2)$. Keep the words of weight at most $N\/2$ for the upper bound. For the lower bound sum all middle coordinates to get a diagonal matrix. An error of order greater than $N\/2$ preserves the rank on the indicated words, since dividing each selected row by its diagonal entry gives identity on reduction. Each summand contributes at most its assigned rank after contraction.

For $Y$ the cost is between $B_N (N\/4)$ and $2 B_N (N\/4)$. Contract the middle index by equality of the two words for the lower bound. For the upper bound charge each retained pair to a word of weight at most $N\/4$ on one of its two sides. The rates follow by Stirling's formula.

== The binary precision curve

Recall the notation and unshifted rate of #result("6.12"). For the primitive cube with finite $delta_i$, the precision curve in #result("6.5") at zero shifts and unit exponents is therefore $h(x)$ for the largest $x in [0,1\/2]$ with
$ B x+(d-B)(3x-1)_+<=b, $
for budget $b>=0$ and the same convention at infinite $d$. Indeed this increasing concave curve, including its constant tail, has the #link(<cube-unshifted>)[computed intercepts] at all positive slopes. At $B=0,d=1$ this is $h(min((1+b)\/3,1\/2))$. For addition in the field of two elements, Yan and Gan #citekey("YG"), Section 6.3, give this curve directly with finite-size bounds.

== What a fixed scale retains on binary cubes

*One scale for an arbitrary binary cube.* The same argument gives a classification in the notation of #result("6.12"). The pure first lists recover $alpha$. Make leg $i$ pure and use zero orders elsewhere. Removing the scalar contribution gives
$ (w_j+w_k) log(1+exp(-s delta_i\/(w_j+w_k))). $
Indeed the other two lists must coincide and the cost is $delta_i$ times their smaller probability. Thus every $delta_i$ is determined. If one is infinite so is $d$.

Otherwise put $L=sum_i delta_i\/2$. Once the other four orders are fixed, all readings at this scale determine precisely $min(d,d_*)$, where $d_*$ is the least $D>=L$ such that
$ sum_i (1+exp(s(D-delta_i)\/w_i))^(-1)<=1 $
for all positive weights of sum one. The set is closed and contains $max_i delta_i+log(2)\/(3s)$ by the tangent bound.

To see this, normalize $alpha=0$ and first recover $min(d,L)$. At $p=(x,x,x)$ with $x>0$ sufficiently small, the #link(<visibility>)[minimum] is achieved at $p$ itself. Indeed in the cube formula the cost is piecewise linear with bounded slopes on the feasible region near zero, while $h'(x)$ tends to infinity. Decreasing any collection of the three coordinates from $x$ loses more entropy than the possible saving in cost. Here $c_X (p)=x min(d,L)$ by the #link(<cube-cost>)[mass formula].

For $d>=L$ the height is
$ sum_i (L-delta_i)x_i+(d-L)(sum_i x_i-1)_+. $
The proof of #result("6.21") now has $d-delta_i$ in place of $d$ in each logistic expression. If $L<=d<d_*$ choose weights violating the displayed condition at $d$ and set all gaps to zero. The maximizer for the affine continuation from $sum x_i>=1$ has sum strictly above one and is feasible. The true objective is bounded above by this continuation and coincides there. Increasing $d$ raises the cost at this unique maximizer and cannot lower it elsewhere, so strictly lowers this reading. At and above $d_*$ the same argument as in #result("6.21") proves indistinguishability.

== Recovery with arbitrary local functionals

The inverse in #result("6.12") uses the maximum. The following extension requires both path rigidity and a lower bound for diagonal tensors.

#theorem("6.14", [Recovery without uniqueness])[
For each positive length triple of sum one and each scale choose any local functional on the tripod, independently. Its readings on one binary cube $T!=0$ determine the five orders of #result("6.12"), hence the entire largest value.

In particular for equal weights over $QQ_2$ with $v(2)=1$ and $s=log(2)\/18$, any two local functionals on the tripod satisfy
$ f_s (X_3)>=frac(17,18)log 2>g_s (X_7). $
]
#proof[
The entry and rank bounds recover $alpha$ by taking the negative ratio of value to scale at infinity. Work now with $X$ primitive.

For $delta_i$ let the $i$th arm shrink to zero at fixed scale, keeping the other arms equal. Moving that leg to the junction changes a log value by at most $w_i log 2$ by a wire in either direction. On the resulting line all functionals coincide by #result("A"). Thus the limiting values are precisely the boundary readings used in #result("6.12"), even though the choices can vary.

For $d$ let $s$ tend to zero at fixed interior weights. If $d$ is infinite even the largest value stays bounded away from $log 2$. Otherwise over an extension we have
$ X=(G_1 ⊗ G_2 ⊗ G_3)(e_(000)+e_(111)) $
with each $G_i$ invertible. Indeed the pencil of slices has two distinct projective roots of its determinant. They give independent rank-one matrices with independent factors on both sides since the determinant polynomial is nonzero. By covariance of the discriminant $sum_i v(det G_i)=d$. The diagonal restriction estimate of #result("11.2") therefore gives
$ log 2-s d\/2<=f_s (X)<=Pi_(w,s)(X)=log 2-s d\/2+o(s), $
where the last equality is the recovery calculation in #result("6.12"). This determines $d$ uniformly in the choices.

Finally $d=2$ on $X_3$ gives the lower bound. On $X_7$ the upper bound of #result("6.13") in bits is
$ 1\/6+log_2 (1+1\/sqrt(2))<17\/18, $
since $1+1\/sqrt(2)<12\/7$ and $12^9<2^7 dot 7^9$.
]

== A deduction over trivially valued fields

The regularization in #result("6.1") for trivial valuation also follows from Winters #citekey("Win"), Theorem 1 and equations (4)–(5), as follows. Work on all vertices and normalize $W=1$. Put $V(T)=lim_N Z(T^(⊠ N))^(1\/N)$, which exists by submultiplicativity. It is subadditive by expanding powers of an ordinary sum and using the binomial theorem. Indeed for each $epsilon>0$ bound the costs of the individual powers of $T$ by $C_epsilon (V(T)+epsilon)^j$ in degree $j$, and likewise for the other summand.

Induct on edges to see that $V$ is the largest spectral point bounded by $exp B$. For one edge this is matrix rank. Merge a leaf of length $1-t$ into its neighbor and divide the remaining lengths by $t$. The inductive point $chi$ pulled back by merging remains spectral, since a full direct sum acquires only zero blocks. Write $R$ for the removed rank. Then
$ V<=chi^t R^(1-t). $
Indeed take near-minimal ordinary decompositions of the merged powers. Project the leaf to its flattening image. This fixes the sum and cannot raise any remaining rank. Group terms by the dyadic intervals of all remaining ranks. There are polynomially many groups, and in each, rank subadditivity bounds the merged geometric mean of the sum by twice the sum of the merged means. Each leaf rank is at most $R(T)^N$. Taking $t$th powers before summing over groups costs at most a polynomial factor by concavity. Take roots.

Now apply this bound and subadditivity to any direct decomposition of the leaf slice space, taking a slice basis adapted to the pieces. This bounds $V$ by the cost $B_t$ before equation (4) in #citekey("Win"). Apply equation (5) to powers. Thus $V$ is at most Winters's greatest spectral point under $chi^t R^(1-t)$. Conversely that point is bounded by $exp B$, so is at most $V$ by subadditivity and multiplicativity. This proves the induction. The geometric-mean bound follows from the elementary wire representation for every local functional on the tree. This argument by itself gives no formula for nontrivial valuations.

== A second proof of the limiting rank formula

We show how much of #result("6.2") can be recovered from #result("3.3") and #result("6.1") without #result("6.3"). The key is to use many rank budgets simultaneously.

Let $D$ be the product of the physical dimensions and $m$ the number of edges. For each tuple $b$ of powers of two between one and $D$ on each edge, put
$ J_T (b)=sup_(n_e (Y_e)<b_e " for all " e) nu(T-sum_e Y_e). $
Allow $+infinity$. There are $L=(1+floor(log_2 D))^m$ grid points.

#prop("6.6", [Simultaneous rank budgets])[
For real $R$ and $epsilon>0$ there is a decomposition over the ground field
$ T=sum_b Z_b, quad nu(Z_b)>=min(R,J_T (b)-epsilon), quad n_e (Z_b)<=2 L b_e. $
For the power $T_N=T^(⊠ N)$ use the grid with $D^N$ in place of $D$. Then
$ max_b (sum_e w_e log b_e-s J_(T_N)(b))=N Pi_(w,s)(T)+O(log(N+1)). $
For any choice of maximizers the vectors $((log b_e)_e,J_(T_N)(b))\/N$ converge to $((H(p_e))_e,c)$ from #result("3.3").
]
#proof[
*Splitting by kernels.* Choose one decomposition per grid point with error of order at least the required minimum. Remove a leaf with edge $e$. In its covector space let $K_j$ be the intersection of the kernels of the assigned leaf summands over all chosen decompositions with $b_e<=j$. These subspaces decrease along the grid and $K_1$ is the full space. After the last threshold append zero.

Take an integral basis adapted to this flag. Indeed intersection with the coordinate lattice gives nested direct summands by Smith reduction. Split $K_j$ along $K_(2 j)$ in this basis. The block of the complement has dimension at most $2 j L$, by counting equations for the next threshold, or by the ambient dimension at the last threshold.

Restrict the tensor to this block of covectors and merge it with the parent. Keep the witnesses with $b_e=j$. Their leaf summands vanish, the other ranks do not increase and the error bounds persist. Continue separately on each block. At the root of the tree each resulting tensor is the image of its witness error. Lift back by the integral dual bases to obtain the $Z_b$. They sum to $T$. At each earlier cut the lift factors through the corresponding block, proving the rank bounds.

*Support values.* Apply the splitting to $T_N$ with $epsilon=1$ and $R$ arbitrarily large. The rank bound and subadditivity give the lower estimate on the maximum, since $L$ is polynomial in $N$. Conversely fix $b$ with finite $J=J_(T_N)(b)$. Take the $M$ terms of #result("6.1"). Among the terms of order at most $J$ some term has rank at least $b_e\/M$ on every edge. Otherwise assign each to a cut below this threshold and put all other terms into the error. The ranks would be strictly below $b$ with error of order strictly greater than $J$. Apply the bound of #result("6.1") to that term for the upper estimate.

The normalized maximizers are bounded by the dimension bound, $J>=N nu(T)$ and the support estimate. Every limit gives a supporting linear function of the lengths and scale since the upper estimate applies at all other positive parameters. By uniqueness in #result("3.3") its slopes must be $((H(p_e))_e,-c)$.
]

To recover the lower limit in #result("6.2"), truncate any decomposition at the maximizing $J$. Some retained rank is at least $b_e$ on its own cut. The lower log rate is therefore at least $min_e (a_e+H(p_e)\/xi_e)-s c$. Choose the lengths as in that proof. This argument proves the limit. The direct estimate in #result("6.3") also controls the error at finite powers.

#pagebreak(weak:true)
== A second route to the three formulas <alternative-route>

How much of the numerical identity $Pi_(w,s)=D_w=S_w$ on a tree requires a finite list of integral invariants? There is a proof that starts with the finite-place product theorem of Yan and Gan #citekey("YG") on stars and the lattice minimum $F$ of #result("A"). The transfer in #result("5.5") supplies the product law. The following argument avoids both #result("3.1") and the construction in #result("5.3"), and uses #result("6.6") for the limit in place of #result("6.3").

+ *Common field.* Adjoin independent Gauss variables $z_r$ of orders $r in RR$ to the base and take an algebraic closure. Every feasible Smith list is realized over this field. Indeed adjoin the same independent variables to any field realizing the lists. The common Gauss field has the same valuation, so transfer the minor comparisons by quantifier elimination #citekey("Mar"). The same argument works from any larger base. To realize the lists in any algebraically closed extension with all real values, transfer first with fresh variables, then use elements of the same orders in that extension and descend by quantifier elimination.
+ *Attainment.* For a near optimizer of cost $L$ write $beta=sum_e alpha_(e 1)$. Then $-s beta<=L$ and $beta<=nu(T)$. By incidence rescalings put the total least order on one edge, with least order zero on the others. In Smith bases all coordinates are now bounded in absolute value. Use the #link(<sequence-field>)[sequence field] of Supplement S1. The limit still contracts to $T$, so minimal dimensions force full pairing ranks. It attains the infimum.
+ *Differentiability.* This compactness works locally in positive lengths and scale. Indeed $alpha_(e j)-alpha_(e 1)<=alpha_j (M_e (T))-beta$ by absorbing the other normalized pairings into integral side matrices. By #result("4.1") all minimizers have the same Gibbs vectors $p_e$ and the same $c=sum_e p_e dot alpha_e$. The derivatives of each trial in the lengths and scale are $((H(p_e))_e,-c)$ at that trial. Bound difference quotients using the minimizers at the two endpoints and take limits to get the same derivative for $F$.
+ *Local rules.* Apply the arguments of #link(<optimum>)[Section 4] and #result("5.5"). The bound on adding a short arm follows from the length derivative of any trial and zero-edge contraction. The positive characteristic tests also imply the characteristic-zero test by transfer of the finitely many support patterns to sufficiently large characteristics.
+ *Descent and recovery.* In #result("6.1") use the integral wire construction for $F<=B$. Use the common-field argument above to obtain an optimizer after extending the auxiliary field and then round down its orders. The rest of the descent is unchanged. Apply #result("6.6") with the derivative just proved. The limit of the maxima there is convex in the parameters. Thus the supporting shifts give the inverse as before, and #result("6.7") yields the third description.

*What this recovers.* The three values agree on a tree. The converse uses the four-site example in #result("3.8"). In particular, the product theorem on stars is an input to the numerical comparison through this argument. It does not by itself supply the crossing obstruction.

*What the finite list adds.* The argument here uses coefficient lists of growing degree. The single list over $ZZ$ in #result("3.3") gives a common finite presentation across valued fields and enters the degree bounds of #result("3.9"). The direct argument of #result("6.3") also controls cancellation at a single power. The #link(<arithmetic-heights>)[height formula] asks a different question. It specifies the least cost at a prescribed mean shape, which #result("6.15") shows cannot in general be inferred from the numerical values on the original tensor.

// Sections 7 and 8. Local uniqueness and estimates at finite powers.
#set page(header: running([Uniqueness and finite powers],companion:true))
= Which values are forced by the local rules? <uniqueness>

The #link(<path-proof>)[path argument] shows that a local functional is unique on a line. What changes at a junction? On any finite tree we reduce uniqueness to a test with a common edge dimension and semistable reductions at the vertices. On a star, bounds for asymptotic subrank give partial results on this test. The decay estimate of #result("7.2") also distinguishes the local rules on a tree from those on the plane.

*Related estimates.* The three-site line at trivial valuation gives an edge case of Strassen's upper support functional #citekey("ALP"). For singleton weights the quantum functionals #citekey("CVZ") agree with support functionals over $CC$ #citekey("SDW"). Vrana and Zuiddam identify the largest spectral point under a geometric mean bound for noncrossing cuts with the upper quantum functional #citekey("VZ"). The direct argument in #link(<products>)[Section 5] uses the determinant and permutation method of Barez #citekey("Ba") and the prefix minors of Yan and Gan #citekey("YG"). By #result("5.5"), their product law on stars supplies a second proof in positive characteristic.

== An error bound for endpoint reconstruction

We quantify the convergence proved for #link(<path-proof>)[a moving leg]. Use that notation, with a leg of dimension $q>=2$, $D$ the length of the segment and $W$ the width of the configuration including the endpoints.

#theorem("7.1", [Endpoint reconstruction])[
Set $Q=log q$ and
$ H_m (x)=max_(0<=k<N) frac(f(cal(K)_(m,k)(T))-x log d_(k+1)-(D-x)log d_k,m). $
Then $H_m$ is a uniform lower approximation with
$ 0<=h(x)-H_m (x)<=(16 D^2 Q^2 W log(2)\/m)^(1\/3). $
]
#proof[
Recall $epsilon=W log(2)\/m$ and $e=h-H_m$ from the #link(<slope-error>)[slope estimate]. If $e$ vanishes identically we are done. Otherwise let $E=max e$. Since $e$ vanishes at both ends and is $2Q$-Lipschitz, $E<=D Q$. On the interval of radius $rho=E\/(4 Q)$ centered at a maximizer, $e>=E\/2$ and each endpoint of the segment is at least $rho$ away. For $l<=rho$ the integral of $s_+-s_-$ over this interval is at most $2 Q l$. Indeed $s_+-s_-$ is the average for $0<=u<=l$ of $h'(x+u)-h'(x-u)$, whose integral is bounded by $4 Q u$ by cancellation and Lipschitz continuity. Average the last displayed estimate with $l=rho E\/(D Q)$. This gives $E\/2<=4 D^2 Q^2 epsilon\/E^2+E\/4$, proving the bound.
]

For three sites $f(cal(K)_(m,k)(T))=L_(D,s)(cal(K)_(m,k)(T))$, so the computation involves only Smith orders of explicit matrices. In this case #result("8.11") improves the error to $O(log(m+1)\/m)$ and gives an alternative using generic slices.

== Distance from an integral action

Let $A,B,C$ lie in a metric tree or in the plane. In the plane impose #result("2.1") with half the perimeter of the convex hull as width, counting a segment twice. Write
$ D=d(A,C)>0, quad delta="dist"(B,[A,C])>0, quad W=W({A,B,C}). $
The distinction between $delta$ and $W-D$ will matter.

Take an integral linear family $X:O^r arrow.r Mat_n (O)$ whose image contains the identity $I$. Write $T$ for its tensor with module input at $A$, parameter at $B$ and module output at $C$, using the same module basis. Define
$ h=min_(u in O^r) nu(X(u)-X(u)_(1 1) I). $
Thus $h$ is the largest order up to which every operator is scalar. This condition is invariant under integral changes of module basis.

#theorem("7.2", [Decay and distance])[
For any choice of local functionals $f_s$ on the ambient space let
$ G_s=f_s (T)-D log n. $
For a scalar family $G_s=0$. Otherwise $G_s>0$ and
$ lim_(s arrow.r infinity) frac(-log G_s,s)=frac(h,delta). $
When $h=0$ the gaps have a uniform positive lower bound.
]
#proof[
Choose a basis of parameters giving $I$ and matrices with vanishing first diagonal entry, by splitting off the functional $u mapsto X(u)_(1 1)$. The scalar case follows. Otherwise write the remaining operators as $z^h M_j$ with $M_j$ integral. Use a wire of dimension $n$ along $[A,C]$. At a nearest point to $B$ apply the operators $I,M_j$ after transmitting the parameter from $B$ by a diagonal matrix of orders $0,h,dots,h$. Restricting to $I$ gives the other bound. Hence
$ 0<=G_s<=delta log(1+(r-1)exp(-s h\/delta)). $ <gap-upper>

Some $M=M_j$ has nonscalar reduction. After an integral change of module basis $M_(b a)$ is a unit for some $b!=a$. Indeed a matrix over the residue field preserving every line is scalar, as seen on basis vectors and their pairwise sums.

For $N>=2$ put $M^([i])=I^(⊗(i-1)) ⊗ M ⊗ I^(⊗(N-i))$ and consider
$ Z_N=sum_(i=1)^N e_i ⊗ M^([i]), quad
 g_N=f_s (Z_N)-D N log n, $
with $e_i$ at $B$. Keep just the words in the parameter of $T^(⊠ N)$ using $z^h M$ once and $I$ elsewhere. This gives
$ N G_s >= g_N - s h. $ <one-letter>
We prove $g_N\/log N arrow.r delta$ uniformly in $s$ and the functional. The upper bound $delta$ follows by supplying a wire of size $N$ from $B$ to the nearest point and applying $M^([i])$ there.

*Tree.* Supply an extra wire of size $N$ between $A,C$. Conditional on its label $j$, keep the input words whose $j$th letter is $a$ and the output words whose $j$th letter is $b$. Only $i=j$ survives. Clearing the unit gives a shared label of size $N$ on all three sites times a wire of size $n^(N-1)$ between $A,C$. Consequently
$ g_N >= (W-D)log N-D log n. $
On the tree $W-D=delta$.

*Plane.* Parametrize $[A,C]$ by $P_x$ at distance $x$ from $A$, put $d(x)=d(B,P_x)$ and let $x_0$ minimize $d$. We can assume $x_0<D$ by exchanging the ends and transposing $M$ if necessary. Put $R=E_(a b)$ and define $R^([j])$ as for $M^([i])$. Consider two tensors, with the new index $j$ at $P_x$, of coefficients
$ Y_+ (x)_(i j)=M^([i]) R^([j]), quad Y_- (x)_(i j)=R^([j]) M^([i]). $
Write $U_±(x)=f_s (Y_±(x))-D N log n$. They are finite and convex by #result("7.1"). As in the proof there, applying the two operators in order along the wire gives
$ U_+ (x)<=d(y)log N quad (y>=x), quad
 U_- (x)<=d(z)log N quad (z<=x). $
Indeed apply $M^([i])$ at $P_y$ or $P_z$ using the label supplied from $B$. Also $U_+ (0)<=g_N$ by precomposition at $A$.

Write $C_0=W log(2n^2)$. We claim
$ d(x)log N<=max(U_+ (x),U_- (x))+C_0. $ <commutator>
Subtract the two tensors. Different slots commute, leaving only $i=j$ and the commutator $M R-R M$ in that slot. Its $a a$ entry is a unit. To retain only diagonal entries, project the input and output words to the same fixed sum of letters modulo $n$, then sum over the $n$ residues. Only one letter can change, so the remaining words agree at both ends.

A new index recording the common word may be inserted at $P_x$ at zero cost. In fact placing the copy anywhere along this segment gives a convex value with equal endpoint values, and discarding the copy gives the reverse bound #citekey("ATG"). Use the word and $j$ there to retain just the words with letter $a$ in slot $j$, divide by the unit and discard the copy. Cyclically permute the alphabet at both ends in $n$ ways and sum. The result is the wire of size $n^N$ times the wire of size $N$ between $B$ and $P_x$. The subtraction and the two sums cost at most $C_0$ in all, since inserting $P_x$ leaves the width unchanged. This proves the claim in every characteristic.

For $x_0<x<y<=D$, taking $z=x_0$ gives $U_- (x)<=delta log N$. Thus $U_+ (x)>=d(x)log N-C_0$ for all sufficiently large $N$. Convexity between zero and $y$ gives
$ liminf_(N arrow.r infinity) g_N\/log N >= d(x)-x frac(d(y)-d(x),y-x). $
Send $y$ and then $x$ down to $x_0$. Either $x_0=0$ or $d'(x_0)=0$, proving the uniform limit.

Finally fix $0<eta<delta$. There is $N_0$ independent of $s,f_s$ such that $g_N>=eta log N$ for $N>=N_0$. Taking $N=ceil(N_0 exp((s h+1)\/eta))$ in the one-letter bound gives $G_s>=1\/N$. Together with the upper bound and $eta arrow.r delta$ this proves the theorem.
]

For a noncollinear planar triple the strict triangle inequality gives
$ b=frac(d(A,B)+d(B,C)-D,2)<delta. $
The tripod with the same pairwise distances has distance $b$ from its middle leaf to the segment. The tensors $Z_N$ thus separate the two geometries at every fixed scale, even for trivial valuation. Compare the format capacities in #citekey("Zho"), Theorem 3.24. For a nontrivial valuation one fixed tensor suffices at large scale. Take the order of pairs congruent modulo $z^h$, $h>0$, acting on $O^2$ by coordinate multiplication. Its basis acts by $I,z^h E_(2 2)$. The two decay rates are $h\/b$ on the tree and $h\/delta$ in the plane.

== A shared label with several observations

Place copies of a label $i$ at a set $S$ spanning a subtree of length $w>=0$. Attach $k$ segments of lengths $b_j>0$ to this subtree, disjoint except possibly at their attachment points. At the new endpoints $B_j$ put the columns $u_(j i)!=0$ of matrices $U_j$, indexed by the same label. Thus with $[i]_x$ the $i$th basis vector at $x$ the tensor is
$ T=sum_(i=1)^n (limits(⨂)_(x in S) [i]_x) ⊗ (limits(⨂)_(j=1)^k u_(j i)). $

For a probability vector $p$ on the labels define
$ C_j (p)=inf_(y in RR^n) (L_(b_j,s)(U_j (y))-s p dot y), $
where $U_j (y)$ scales column $i$ by order $-y_i$, after extension. Smith prefixes use just the original minor orders with these shifts.

#theorem("7.3", [Evaluation on a tree])[
Every local functional on the tree gives
$ f_s (T)=max_p (w H(p)+sum_j C_j (p)). $ <observation-price>
For $w>0$ the maximizing distribution is unique. With one observation this is the value on a line with the observation first, followed by two copies of the label at gaps $b_1,w$. If $abs(S)=2$ and $k=1$, this line value is also a lower bound using only the rules on the original triple with its subset widths.
]
#proof[
*Fixing letter counts.* In the $N$th power group the words by their letter counts. For a class $I$ let $U_(j I)$ have columns $u_(j i_1) ⊗ dots ⊗ u_(j i_N)$ on its words. We first prove
$ N f_s (T)=max_I (w log abs(I)+sum_j L_(b_j,s)(U_(j I)))+O(log(N+1)). $ <observation-types>
For the upper bound supply the common word also at the attachments. This costs $w log abs(I)$ in all. Use $U_(j I)$ along each new segment, matching indices at its attachment. There are polynomially many classes.

Fix a class of size $m$. For one observation suppress the subscript $j$. Let $r$ count the Smith orders of $U_I$ at most a chosen finite Smith order $alpha$. On some $r$ columns an integral map sends the columns to distinct basis vectors times a scalar $d$ of order $alpha$. Indeed keep the first $r$ Smith rows, equalize their orders to $alpha$ and select $r$ columns independent on reduction after dividing by $d$. Permutations of the slots act transitively on $I$ and permute rows of $U_I$. Every translate of the selected set has the same property.

Put $l=ceil(m\/r)$. Take $l$ independent uniform translates. Each word is covered with probability $1-(1-r\/m)^l>=1\/2$. Do this independently for all observations. Some choice covers at least $m\/2^k$ words simultaneously. Keep those words on the shared legs and for each observation assign each such word $i$ to a covering group $h=h(i)$, $0<=h<l$.

*Recovering the group at the observation.* Partition $S$ into two nonempty sets whose hulls after adjoining the attachment point meet only there. Group the branches there, using a singleton if the attachment is an endpoint. For $w=0$ use the sole site in both parts. Let the two lengths be $w_1,w_2$, summing to $w$. Supply a common label $0<=a<l$ on the first part and $B$, and another $0<=c<2l$ on the second part and $B$. Their total cost is
$ (b+w_1) log l+(b+w_2) log(2l). $

Keep exactly $c=a+h(i)$. Indeed
$ (c-a-h)^2=(2 a h+h^2)-2 c h+(c-a)^2 $
is a sum of integer weights available on the first part, the second part and $B$, respectively. Extracting the minimum cannot increase value. In each power project at each site to words of fixed total local weight, then sum over the polynomially many tuples with total zero. Each surviving slot must have weight zero. Divide by the power and apply the sum bound.

Now $B$ knows $h=c-a$ and uses the integral map for that group. Each site in the second part recovers $a=c-h(i)$. Thus we have the word at all sites, and for each observation an independent label $a$ on $S union {B}$ of value $(w+b)log l$, with the scalar $d$. Restoring subscripts and deducting the auxiliary costs gives
$ N f_s (T)>=w log m+sum_j (b_j log r_j-s alpha_j)-O(1), $
since $l<=2m\/r$. In the three-site case this bound used only the triple. Maximizing gives the claimed estimate, since for any increasing list of length at most $m$,
$ sum_i exp(-s alpha_i\/b)<=(1+log m)max_i i exp(-s alpha_i\/b). $

*Removing the powers.* For rational $p$ let $g_j (p)$ be the supremum of $L_(b_j,s)(U_(j I))\/N$ over classes of frequencies $p$. It is also the limit along multiples of a denominator by superadditivity. Indeed concatenating two classes supplies their tensor product by column selection in the combined class. The same argument with different frequencies proves concavity on rational points. The functions are bounded by the entry and dimension estimates, so extend continuously and concavely on the relative interior. Explicitly, on each smaller interior ball the slopes between rational points are bounded by extending the chords a fixed distance within the simplex.

Apply the matrix sum bound and projection to any class in the powers. Divide by $N$ to get
$ L_(b_j,s)(U_j (y))=sup_(p " rational") (g_j (p)+s p dot y). $
Thus $g_j<=C_j$, with equality in the interior by a supporting hyperplane. Such a hyperplane also majorizes the rational boundary values by concavity on segments to them. Each $C_j$ is finite, concave and upper semicontinuous. Finiteness follows by testing $y=0$ and by bounding the matrix value below by its largest entry value. For $w>0$ the entropy term makes the maximum unique and interior. Mixing with the uniform law at a missing coordinate gains order $-epsilon log epsilon$ against linear losses. For $w=0$ the same mixing still approximates any boundary maximum from the interior. Stirling's formula in the class estimate gives the upper bound. Taking common multiples at each rational interior $p$, then approximating the maximizer, gives the lower bound.
]

An observation inside the hull can instead use a free copy of the label by #result("7.1"), since copying at an existing site is free and discarding is allowed. With the label available each column is equivalent by integral maps to an entry of minimum order. Its contribution inside the maximum is $-s sum_i p_i nu(u_i)$.

== Adding one slice

A change of the coordinates offered at one site gives another inverse. Root the tree at $x$, and assume it has an edge. For nonzero $T$ write $T[Y]$ for its enlargement by one coordinate at $x$ with slice $Y$ on the other sites. Only the format at $x$ grows.

Orient the edges away from $x$. Let $V_e$ be the image of the flattening of $T$ on the far side of $e$ and $V_e^0$ its intersection with the coordinate lattice. For an edge $e$ ending at $y$ let $f$ range over the edges issuing from $y$. Partial contraction gives
$ V_e subset.eq H_y ⊗ limits(⨂)_f V_f. $
Introduce lattices $P_e$ in $V_e$ and put
$ Q_e (P)=H_y (O) ⊗ limits(⨂)_f P_f, quad Q_x (P)=limits(⨂)_(e " from " x) P_e. $
The second notation omits the physical leg at $x$. A rooted version of #result("A") is
$ Pi_s (T)=min_(T in H_x (O) ⊗ Q_x (P)) sum_e L_(w_e,s)(P_e arrow.r Q_e (P)), $ <rooted>
using the inclusion of vector spaces written in lattice bases. As usual allow valued extension. Indeed each inclusion factors through an integral map by Smith reduction, giving a representation, and the root coordinates are integral. Conversely take $P_e$ spanned by the columns from the far component including its pairing. In child bases its inclusion is the pairing followed by an integral map, so the cost cannot increase. For an upper bound one can also use larger branch spaces with the required inclusions, by compression.

Choose a minimizing family $P^*$ over an extension with all real values. The Smith factorization above can use a square pairing of the branch rank followed by an integral embedding. It recovers $P_e^*$ as the span of the corresponding branch columns. Hence $Q_x (P^*)$ is canonical by #result("4.1"), since the root rescalings cancel.

For $rho>=0$ define lattices in the *full* far spaces recursively by
$ P_e (rho)=V_e^0+z^(rho w_e) Q_e (P(rho)), quad
 D(rho)=Q_x (P(rho)). $
They have a common integral basis with exponents $rho l_i$, $l_i>=0$. Indeed at $y$ combine the bases of the children. Before adding $w_e$ the zero-length block contains $V_e^0$ as a direct summand by Smith reduction. Split it off and add $w_e$ to the lengths on the entire complement. At the root simply add the lengths. Thus each $l_i$ is the length of a connected subtree containing the root. Write $Y_i$ for the coordinates of $Y$ in this basis.

#theorem("7.4", [One additional slice])[
For the largest functional the value of $T[Y]$ equals that of $T$ exactly when $Y in Q_x (P^*)$. At a leaf this is precisely the integral span of the original slices, also over the original field.

For $Delta_s (t)=Pi_s (T[z^t Y])-Pi_s (T)$ put
$ r(t)=min_(l_i>0) frac(t+v(Y_i),l_i), $
with empty minimum infinite. For fixed $s$ as $t arrow.r infinity$,
$ Delta_s (t) asymp exp(-s r(t)). $ <slice-rate>
Here the comparison uses positive constant factors and an infinite exponent means eventual equality of the two values. If $T$ is integral and all cut ranks survive reduction, the same comparison holds with $t=0$ as $s arrow.r infinity$ whenever $nu(Y)>0$.
]
#proof[
*Restriction.* In a rooted optimizer for the enlarged tensor intersect each branch lattice with the corresponding $V_e$. This gives a feasible family for $T$. Indeed the intersections are direct summands, so the root and all child products intersect the old product spaces in precisely the products of the intersections. The smaller inclusion matrices are obtained by integral restrictions. If any rank drops the cost strictly decreases on that edge by #result("2.2"). Thus equality requires unchanged branch spaces and an optimizer for $T$. The root condition on the new slice is then exactly the asserted membership, which also suffices. At a leaf the span assertion in #result("4.1") gives the stated lattice and Smith reduction descends membership.

*Normalization.* We prove both comparisons at once. In the fixed-scale case remove a common scalar so that $nu(T)=0$, changing $r(t)$ by at most a constant for fixed $Y$ with a positive length present. In either regime the tensors are primitive for sufficiently large parameter. Their values are between zero and a fixed $B$ by #result("6.1").

Rescale a minimizing family from the leaves upwards to give every inclusion least order zero. Allow a scalar of order $a$ outside the root, so the value is now the sum of the new edge costs less $s a$. Indeed a rescaling at an internal edge cancels between adjacent costs and at the root is compensated by the scalar. The normalized branch lattices are integral in the ambient coordinates, and $-B\/s<=a<=0$ by the nonnegative edge costs and primitivity.

For $T$ the normalized $P_e$ satisfy, with fixed $C$ in either regime,
$ z^(C\/s) V_e^0 subset.eq P_e subset.eq V_e^0. $
In fact the columns of the cut flattening belong to $z^a P_e$. Their largest finite Smith order is fixed in the first regime and zero in the second, proving the inclusions.

*Upper bound.* Enlarge these normalized lattices recursively to
$ J_e=P_e+z^(u w_e) Q_e (J), quad u>=0. $
The increase of total cost is $O(exp(-s u))$. Indeed the old columns first map to the enlarged target by an integral inclusion. Appending a scalar identity of order $u w_e$ then caps all Smith orders, including infinite ones, at $u w_e$. This adds at most the target dimension times $exp(-s u)$ to the exponential sum, while the original sum is at least one.

Write $m$ for the number of edges and $w_*$ for the least length. Expanding the recursion gives
$ Q_x (J) supset.eq z^(m C\/s) D(u), $
since each term uses at most $m$ old lattices. Take $u=r(t)-m C\/(s w_*)$. For sufficiently large parameter this is nonnegative. The zero-length coefficients of $z^t Y$ have orders at least $m C\/s$ then, and every positive length is at least $w_*$. Thus the new slice belongs to $Q_x (J)$, also after dividing by the root scalar. If $r(t)$ is infinite take $u$ arbitrarily large. This proves the upper bound.

*Lower bound.* Let $J$ now be a normalized optimizer for the enlarged tensor and put $delta=Delta_s (t)>0$. Compare to its intersections as at the start of the proof, keeping the root scalar. On each edge project the inclusion modulo $V_e$ in a basis of $Q_e (J)$ splitting that subspace. Write $beta$ for the minimum order on the remaining rows. If $A$ is the smaller inclusion on that edge, the new exponential sum is at least
$ exp(L_(w_e,s)(A)\/w_e)+exp(-s beta\/w_e). $
Indeed every minimizing minor of $A$ can be retained or bordered by an entry of order $beta$ on the remaining rows, which vanish on the old columns. Apply #result("2.2") to the list with $beta$ adjoined. The old sum is at most the old rank by integrality. As the cost increase on each edge is at most $delta$, we get
$ beta >= w_e u, quad u=frac(log(1\/delta)-C',s) $
for a fixed $C'$. We may assume $u>=0$ by the upper bound.

Hence $J_e subset.eq V_e^0+ z^(u w_e) Q_e (J)$, by separating the integral coordinates lying in $V_e$. Recursion puts $z^t Y$ in $z^a D(u)$. Thus $r(t)>=u-B\/(s w_*)$, proving the other bound. If $r(t)$ is finite the new slice lies outside the old root product space, so the gap is indeed positive.
]

For fixed $s$ the limit of $-log Delta_s (t)\/(s t)$ is the reciprocal of the largest positive length present in $Y$, or infinity if there is none. For example take an identity wire with a trivial leg at $x$. On its segment $Q_x (P^*)$ consists of all integral matrices by the identity representation. Off the segment it consists of the integral scalar matrices by the leaf assertion. Every nonscalar addition then has largest length equal to the distance to the segment, as in #result("7.2").

== Which measurements on the leaves extend?

Let $J$ be a finite set containing the leaves of a finite metric tree, $abs(J)>=2$, and $W$ its length. Use a subdivision containing $J$ and the junctions. A *spectral point on* $J$ is a function $Phi$ on tensors with one leg per site in $J$. It is zero at zero, positive elsewhere, multiplicative, additive for the direct sum on all of $J$, monotone for integral maps, and $Phi(c)=exp(-s v(c)\/W)$ on scalars. There is no prescription here for a diagonal on a proper subset.

#theorem("7.5", [Extension from the leaves])[
The map $f mapsto exp(f|_J \/W)$ is a bijection from local functionals on the whole tree to spectral points on $J$ satisfying
$ W log Phi(T)<=sum_e w_e log n_e (T)-s nu(T) quad (T!=0). $ <leaf-condition>
Equivalently, $W log Phi<=Pi_s$. This is an order isomorphism for pointwise comparison.
]

The proof uses the wire construction of #citekey("EG"), Section 3.1, for adding a party. We add all junctions at once. A common enlargement of the wires makes the bound sharp on each prescribed product separately.

#proof[
Necessity and equivalence follow from #result("6.1"). If two extensions are ordered on $J$, eliminate each occupied site outside $J$ by #result("7.1") along a path between leaves containing it. Every contraction in that formula uses only the other sites and the two leaves. Induction proves the same order everywhere. We prove existence on any finite subdivision $V$ containing the junctions. Compactness as in #result("2.4") then gives the whole tree.

*Prescribing the wires.* On $V$ use the semiring from #result("2.4"), consisting of zero and integral arrays with a unit entry. Consider full direct sums of products
$ M=X ⊠ limits(⊠)_e E_e (2)^(⊠ m_e), quad
 a(M)=Phi(X) 2^(sum_e w_e m_e\/W), $
where $X$ is integral on $J$, $m_e>=0$ are integers and $E_e$ is the wire across edge $e$ in the subdivision. Allow individual products without unit entries as long as the whole sum belongs to the semiring. Sum the targets $a$ on each presentation. Products of presentations multiply targets.

Contract each new site by an integral covector. On a product $M$ the result is $X$ times an integral tree contraction with ranks at most $2^(m_e)$. Its $Phi$ value is at most $a(M)$ by #link(<leaf-condition>)[the rank bound]. On a direct sum, contraction gives a direct sum at the old sites. If all $m_e$ in a product are equal, the bound is attained. At new sites require incident labels to agree. At old sites project the wire indices locally onto equal labels. This gives the full diagonal on $J$. The covectors may be chosen separately on the blocks.

Suppose $Y$ is an integral restriction of $Z$, both presented as above. Take $N$th powers. Among classes of summand words in $Y^(⊠ N)$ with fixed letter counts, retain one with largest total target including multiplicity. Projection is local, and we lose at most a polynomial factor. All words retained have identical edge exponents. Multiply both sides by the same additional wires, raising each exponent in the retained class to the maximum over edges. Contract that class optimally at the new sites. Pull those covectors back through the restriction. The maps at old sites can only decrease $Phi$. On the right, the bound by the sum of targets applies even to covectors mixing the wire factors. Cancel the common positive target of the additional wires. This gives
$ a(Y)^N<= "poly"(N) a(Z)^N. $
Thus the prescription is monotone and independent of presentation. By the subsemiring theorem and the restoration step of #result("2.4") we get a log functional $f$ with the full sum law on $V$. Indeed $1 ⊕_V X$ was prescribed for every integral array on $J$ $X$, fixing the scalar scale and all the old values.

*Distances.* For a nonempty set $S subset.eq V$ the shared label of size $q$ has log value $delta(S) log q$, by comparing powers with powers of two. Pair values of $delta$ satisfy the triangle inequality by composing wires. They therefore do not exceed tree distances. To see equality take a cyclic tour of $J$ of length at most $2W$. Any two specified sites can be made consecutive. Follow their path, visit all remaining branches on the return and omit repeated visits and vertices outside $J$.

Take a size-$q$ wire between every cyclically consecutive pair. For $k=abs(J)$ write their labels as $x_1,dots,x_k in {0,dots,q-1}$. The sum of local weights
$ (k-1)sum_(i=1)^(k-1) (x_(i+1)-x_i)^2-(x_k-x_1)^2 $
is nonnegative. Extract its zero part by the power argument in #result("7.3"). This leaves the arithmetic progressions. There are at least $c_k q^2$ for a constant $c_k>0$ and each vertex sees two labels determining the whole progression. This gives a full diagonal on $J$. Equivalently one can use the #link("https://arxiv.org/pdf/1603.03964#page=3")[graph distillation theorem of Vrana and Christandl]. Let $q$ grow. The sum of the pair distances along the tour is at least $2W$, so every term reaches its tree distance. Every path in $V$ lies on a path between leaves, proving all pair equalities.

*Widths.* A label at $i,j$ may be copied for free at any $p in [i,j]$. For a label $x$ of size $q$ supply wires $a$ of size $L$ on $i,p$ and $b$ of size $L+q$ on $j,p$, counting from zero. Extract $b=a+x$ by the square identity in #result("7.3"). Now $p$ knows $x$, and the three sites share $a$. This last label is worth at least $delta({i,j}) log L$, paying for the wires up to $o(1)$ as $L$ grows.

Thus a shared label may be supplied throughout its hull. Wires on the remaining edges then suffice for the full diagonal on $V$, of width $W$. Conversely wires inside the hull suffice for the label. Hence $delta(S)=W(S)$ on every subset. The binomial argument of #result("2.4") restores the full local rules.
]

== Reduction of star rigidity to ordinary tensors

Call an integral array *primitive* if one entry is a unit. An ordinary functional uses the trivial valuation. In a star we scale positions about its center and in the plane about the origin.

#lemma("7.6", [Weighted reduction])[
On a star or in the plane let $f_s$ be a local functional. There is an ordinary functional $H$ over the residue field such that $H(overline(U))<=f_s (U)$ for all primitive $U$. More generally, let $D$ act diagonally on each leg with nonzero diagonal entries. Replace these entries by monomials of the same orders in a common list of Gauss variables, giving $D'$. Then
$ H^G (D' overline(U))<=f_s (D U), $
where #result("2.5") uses scale $s$.
]
#proof[
The value is convex as the sites move along fixed segments affinely in one parameter. Induct on the number of moving legs. Use the two fixed endpoints of one moving leg in #result("7.1"). Each term involves fewer moving legs and an affine correction. Take a maximum and pass to the limit.

For a list of sites $x$ consider $f_s (U;r x)\/r$ for $0<r<=1$. It is nondecreasing since the value at the collapsed placement is zero. Its limit is finite by the entry bounds. A difference of lifts of minimum order $a>0$ has value at most $-s a+O(r)$. Thus the ordinary sum bound in both directions shows that the limit depends only on the reduction. Lifting linear maps and passing to the limit gives the rules for $H$, since widths scale by $r$. The zero tensor has value $-infinity$.

In the $N$th power project on each leg to words of fixed letter counts. Every tuple of classes contributes one scalar from $D$ and one of equal order from $D'$. Removing these, apply the unweighted comparison on each block with nonzero reduction. The right side bounds the maximum of the projected log values after division by $N$. On the left we can sum these blocks with error $O(log(N+1))$ before division by $N$, since their number is polynomial.
]

For a star with $k>=2$ leaves and lengths $w_i$ put $R(T)=sum_i w_i log n_i (T)$, where $n_i$ is the corresponding flattening rank. Use only tensors on the leaves. Define the discrepancy of a nonzero tensor by
$ frac(Pi_s (T)-f_s (T),R(T)), $
with value zero when $R(T)=0$. It belongs to $[0,1]$ by #result("6.1") and entry projection.

#theorem("7.7", [No additional discrepancy from a valuation])[
Fix the star, a residue characteristic and $s>0$. The supremum of the discrepancy over all nontrivially valued fields of that residue characteristic, all local functionals and all leaf tensors equals the supremum for ordinary functionals over fields of that characteristic.

In particular uniqueness on the star over all those valued fields is equivalent to uniqueness of the ordinary spectral point under the bound
$ Phi(T)<= product_i n_i (T)^(w_i\/W). $
In residue characteristic zero it suffices to test this condition over $CC$.
]
#proof[
An ordinary example persists over the Laurent series field by #result("2.4") and #result("A"). For the other direction write $eta$ for the ordinary supremum. Extend the given functional by #result("2.4") to a field where an optimum in #result("A") is realized. Use Smith coordinates. Each leaf matrix has full column rank on reduction. Otherwise weight its active support by one and its missing direction by zero. The minimum is one while the bound in #result("4.3") is strictly smaller since the last probability is positive. Thus the leaf maps have integral left inverses and may be removed.

We are left with $D U$ for the primitive central array $U$ and the edge diagonal matrices $D$. On the residue field take $H$ from #result("7.6"). The representation $D' overline(U)$ over the Gauss field is still minimizing. The vertex tests see the same reduced tensors and flags, and the pairing orders are unchanged. The central reduction has full rank on each leg by the same weight test, so the representation is minimal.

By #result("7.6") it suffices to compare the largest value on $D' overline(U)$ with $H^G$ there. The former is the Gauss extension of the largest ordinary functional by #result("A") and #result("2.5"). In the coefficient formula at power $N$ each nonzero coefficient is an ordinary tensor with $i$th rank at most $n_i (T)^N$. The two log values on it differ by at most $eta N R(T)$. Maximizing with the same scalar corrections, dividing by $N$ and passing to the limit proves the assertion.

Apply #result("7.5") for the equivalence. In characteristic zero restrict any example to the finitely generated field of its entries. Embed it in $CC$ and extend the functional again. Both values are preserved.
]

== Characterizing the least possible value

Take a tree with at least three leaves and no vertices of degree two, and tensors on its leaves. Use lengths $w_e>=0$ of sum one. Write $cal(X)_w$ for the leaf spectral points under the rank bound of #result("7.5"). This notation includes the boundary of the simplex. Indeed the extension proof still works on a finite subdivision with wires of prescribed value zero. Such wires allow arbitrary transfers between sites of distance zero, so one can contract the zero edges and group the coincident legs.

Write $Pi_(w,s)$ also for the continuous limit on the boundary, given by #result("3.3"). It gives the largest log value there. A limit point of the largest points for positive lengths satisfies the boundary rank bound. Conversely, apply a boundary point to the polynomial-size decomposition in #result("6.1") for positive lengths tending to the boundary. Changing lengths by $delta$ changes each rank bound on the power by at most $N sum_e abs(delta_e) log d$, with $d$ the product of the local dimensions. Pass to rates and then to the boundary.

Let $Delta_r$ be the full diagonal of size $r$. Define
$ Q_s (T)&=sup {r exp(-s v(c)) : c Delta_r " is an integral restriction of " T}, \
 tilde(Q)_s (T)&=lim_(N arrow.r infinity) Q_s (T^(⊠ N))^(1\/N). $
Use positive integers $r$ and nonzero $c$ and assign zero to the empty supremum. The limit exists by supermultiplicativity and the entry and rank bounds. This is ordinary asymptotic subrank at trivial valuation. Put $Z_w=Z$ from #result("6.1") and
$ D_s (A)=max_e sum_j exp(-s alpha_j (M_e (A))). $

#theorem("7.8", [Subrank with an auxiliary tensor])[
Over the original field, with suprema over nonzero leaf tensors $A$ of arbitrary format,
$ min_(Phi in cal(X)_w) Phi(T)&=sup_A frac(tilde(Q)_s (T ⊠ A),Z_w (A)), \
 min_(w, Phi in cal(X)_w) Phi(T)&=sup_A frac(tilde(Q)_s (T ⊠ A),D_s (A)). $
In the first line one may also use $exp(Pi_(w,s)(A))$ in the denominator. In particular all the spaces $cal(X)_w$ are singletons if and only if, for every $T!=0$, the second supremum equals the exponential of the partition rank rate of #result("6.2") with $xi_e=1$ and $a_e=0$.
]
#proof[
*Bounds.* Denote either denominator by $D$. Every point in the corresponding minimum satisfies $Phi(A)<=D(A)$. For the first line use ordinary subadditivity and the rank bound. For the second, $Pi_(w,s)$ is convex in lengths. At a simplex vertex its value is the matrix value across the selected edge by contraction of all other edges. Thus $exp Pi_(w,s)<=D_s$. Each point dominates $tilde(Q)_s$ by multiplicativity. This proves the upper estimates for the suprema.

Use the compact spectrum of the semiring in #result("2.4") on the leaves. It is compact by the entry bounds for primitive tensors. A point $psi$ determines an additive and multiplicative value on all integral arrays by $psi(1 ⊕ X)-1$, as in that proof. Use the same letter for it. Fixing $psi(c)=exp(-s v(c))$ on integral scalars gives a closed subset $cal(S)_s$ consisting precisely of leaf spectral points at scale $s$ by clearing denominators.

*Imposing the rank bounds.* A point of $cal(S)_s$ belongs to some $cal(X)_w$ exactly when $psi(X)<=max_e n_e (X)$ on all primitive $X$. Indeed take the cone generated by the vectors $(log n_e (X)-log psi(X))_e$. It misses the strictly negative orthant by rational approximation and multiplication. A separating nonnegative functional normalized to sum one gives $w$.

For a point violating this test we construct a primitive array $B$ and a number $b$ with
$ D(B)<=b, quad psi(B)>b, quad psi'(B)>=b " for every spectral point on the primitive semiring." $
Take a power of the violating $X$ so that $psi(X)>m d$ with $m$ edges and $d=max_e n_e (X)$. Use its integral representation by identity wires as in #result("6.1"), padding all wires to $d$. We may take the leaf maps to be identities by retaining just their input spaces. Indeed at the leaves the original maps have integral left inverses before padding.

Set $b=m d$. At each internal vertex take the copy tensor on $b$ labels, indexed by a color from the $m$ edges and an index of size $d$. Add the vertex tensor for $X$ supported where each incident wire has its own edge as color. Contract with identity wires, exposing the labels at the leaves, to obtain $B$. Projecting at each leaf to its own edge color gives the padded $X$. In the expansion any connected component of internal copy vertices would have at least two boundary edges of distinct prescribed colors, which is impossible. Also every cut rank of $B$ is at most $b$.

We can extract the full diagonal of size $b$. Root at a leaf. For each color choose a directed path from the root to a leaf passing through the corresponding edge. Along this path put weights $+1,-1$ at the tail and head of each edge on labels of that color, zero elsewhere. At an internal vertex every copy entry has weight zero. Every added entry has weight equal to the degree of the vertex minus two, strictly positive. Therefore the sum of the negatives of the leaf weights is nonnegative on the support and selects exactly the copy contraction at zero. Use the extraction of #result("7.3"), or its power proof on the primitive semiring using the additive extension on integral arrays. In particular $B$ is primitive, as required.

*Selecting the lengths.* Scale $T$ to be primitive, the zero case being immediate. Fix $t>0$ strictly below the proposed minimum. For the first line let $K_e$ be the product of size-two diagonals on the two sides of cut $e$. Its value for every point in $cal(X)_u$ is $2^(1-u_e)$, since the two complementary hulls use all edges except $e$. Its ranks are two on exactly those edges. The function
$ sum_e 2^(w_e) 2^(1-u_e) $
has unique minimum $2m$ at $u=w$ by the arithmetic–geometric mean. Write $g(u)$ for its ratio to this minimum. On the compact set of pairs $(u,psi)$ with $psi in cal(X)_u$ and $psi(T)<=t$, we have $g(u)>=1+delta$ for some $delta>0$, since $u=w$ is excluded. Thus for a sufficiently large integer $l$,
$ psi(T) g(u)^l>t quad "whenever" psi in cal(X)_u. $
By compactness this strict inequality persists after perturbing the coefficients $2^(w_e)$ to positive rationals and dividing the new function by its value at $w$. Clear denominators. The corresponding direct sum of copies of $K_e$ has $Z_w$ equal to its value at $w$, by its displayed summands and the matching lower estimate.

For the first line take the $l$th power of this direct sum as $A$ and its value at $w$ as $a$. In the second line start with $A=1,a=1$. In either case $a>=D(A)$ and $psi(T ⊠ A)>t a$ throughout the union of the $cal(X)_u$. The remaining closed bad set is compact and each point is detected by a $B$ above. Multiply by high powers of finitely many of these covering it. Use the product of the individual bounds for $a$, since both denominators are submultiplicative by the rank formula for products and the matrix product lists, respectively.

*Selecting the scale.* We use Strassen's comparison theorem #citekey("Zui"), Theorem 2.13. If $psi(Y)<=psi(X)$ throughout the primitive spectrum, $Y^(⊠ N)$ is an integral restriction of a direct sum of $exp(o(N))$ copies of $X^(⊠ N)$. With trivial valuation apply ordinary subrank duality to $T ⊠ A ⊠ Delta_2$. Its asymptotic subrank exceeds $2t a$ and the auxiliary denominator is at most $2a$.

Otherwise choose $pi_0$ of positive order. Put $z=psi(pi_0) in [0,1]$ and $z_0=exp(-s v(pi_0))$. The condition $z=z_0$ fixes all scalar values by comparison of powers. Put $L=1 ⊕ pi_0$. Take $j$ nearest to $N z_0\/(1+z_0)$ and set
$ r=floor(2t a (1+z_0)^N z_0^(-j)). $
For all large $N$ we have on the entire spectrum
$ 1+r z^j<=2 psi(T ⊠ A)(1+z)^N. $
Indeed the ratio of $z^j\/(1+z)^N$ to its value at $z_0$ has maximum $1+o(1)$ at $j\/(N-j)$ and tends to zero uniformly outside each neighborhood of $z_0$, by differentiation. Near $z_0$ use compactness and the strict inequality at the prescribed scale. Away from it use $psi(T ⊠ A)>=1$.

Compare $1 ⊕ pi_0^j Delta_r$ to $T ⊠ A ⊠ Delta_2 ⊠ L^(⊠ N)$. The latter supplies a unit diagonal of size two. Thus in the comparison theorem its $o(M)$ additional copies at power $M$ supply the subexponential direct sum factor. Keeping the second block in each slot gives a lower bound $r z_0^j$ for its asymptotic subrank at scale $s$. The auxiliary denominator is at most $2 a(1+z_0)^N$ by expansion of the diagonals. Let $N$ grow and then increase $t$ to the minimum. This proves both formulas and the alternative denominator.

*Testing equality.* The partition rate in the statement is $min_u Pi_(u,s)(T)$. If equality with its exponential holds for all inputs, it holds also after tensoring $T^(⊠ N)$ with the product over $e$ of the two complementary diagonals of sizes $ceil(exp(N h_e))$, where $h_e=H(p_e)$ for a maximizing tuple at $w$ in #result("3.3"). At lengths $u$ these factors add $N sum_e (1-u_e) h_e+O(1)$ to every log value. The supporting inequality of #result("3.3") makes $w$ a minimizer of the shifted largest value up to $O(1)$ before division by $N$. Consequently every $Phi in cal(X)_w$ has $log Phi(T)>=Pi_(w,s)(T)$ after passage to the limit. The converse is immediate.
]

For example take a four-leaf star with trivial valuation. Let $T$ consist of size-$q$ wires on $12$ and $34$. It has asymptotic subrank one by separating $1,2$ from $3,4$. Take $A$ to be the two wires on $13$ and $24$. Now $T ⊠ A$ is a cycle of asymptotic subrank $q^2$ by the progression argument in #result("7.5"). The largest one-leg rank of $A$ is $q$. Thus the second supremum recovers the slice rank rate $q$ in exponential units. The auxiliary tensor can be essential.

== Rigidity and the residue field

#theorem("7.9", [Residue fields and the diagonal test])[
Let $L\/K$ be a valued extension inducing an algebraic extension of residue fields. Fix a metric tree and $s>0$. The largest local functional over $K$ has exactly one extension to $L$. It is the largest functional over $L$. In particular, uniqueness of the local functional is equivalent over these two fields.

In equal characteristic, uniqueness on the tree over a valued field is equivalent to uniqueness over its residue field with the trivial valuation.

Write $k$ for the residue field, $W>0$ for the total length, and put all indices at the leaves. For a local functional $f$ over $K$, consider the inequality
$ f(X)>=H(overline(X)) quad "for every primitive " X $ <residue-comparison>
with an ordinary local functional $H$ on the same tree over $k$.

+ Such an $H$ exists if and only if $f(X)>=W log n$ whenever $X$ reduces to the full diagonal $Delta_n$. It suffices to test powers of two.
+ The #link(<residue-comparison>)[inequality] holds with $H=Pi_k$ if and only if $f=Pi_K$, including in mixed characteristic.
]
#proof(of: [the extension assertions])[
Write $f$ for an extension of the largest functional and $Pi$ for the largest functional over any current field. We have $f<=Pi$ and may extend $f$ further by #result("2.4"). All values of $Pi$ are preserved by #result("A").

On the algebraic closure of $K$ the restrictions of $f$ and $Pi$ agree by #result("2.8"). Indeed #result("3.3") is invariant under every valuation-preserving automorphism.

*Arbitrary value groups.* Enlarge $L$ to an algebraically closed field with value group $RR$ without introducing transcendental residues. First pass to an algebraic closure. The value group is now divisible. Adjoin Gauss variables of orders representing a $QQ$-basis of $RR$ modulo this group and take an algebraic closure again. Each nonzero polynomial in the variables has a unique term of least order. In a quotient of order zero the two least monomials have the same exponent vector, so this step adds no residues. Algebraic extensions add only algebraic residues. Thus the valuation ring of the algebraic closure of $K$ inside the resulting field already maps onto the entire residue field.

Take $T!=0$ over $L$ and realize a minimizing representation over this enlarged field. This is possible by #result("3.3") and quantifier elimination as in #result("6.1"), using parameters of the prescribed orders. In Smith coordinates replace each diagonal edge entry by a separate variable. At each vertex lift the reduction of its integral tensor over the algebraic closure of $K$. For each entry add a separate variable to its lift if the corresponding error is nonzero. The errors have strictly positive orders.

For this polynomial network take the Gauss value $g$ of #result("2.6") over the algebraic closure of $K$. By the first step $f$ restricts there to $Pi$. Its largest Gauss extension is $Pi$ by #result("A"). Write $b$ for the actual variable orders. For $b'$ near $b$ all vertex tensors remain integral, so
$ g(b')<=sum_e w_e log sum_j exp(-s b'_(e j)\/w_e), $
where the displayed variables are the edge orders. By #result("2.6") applied to $Pi$ the value $g(b)$ is at least $Pi(T)$, which is precisely the right side at $b$. A convex function touching a differentiable upper bound at an interior point is differentiable there. Apply #result("2.6") again, now to $f$, to obtain $f(T)=g(b)=Pi(T)$.

*Uniqueness.* If the extension field has only one functional, #result("2.4") gives uniqueness on the base. The converse follows from what we proved. In equal characteristic lift a transcendence basis of the residue field over its prime field. The subfield generated by these lifts over the prime field has trivial valuation and reduces isomorphically onto a subfield over which the residue field is algebraic. Apply the equivalence twice.
]

In mixed characteristic $(0,p)$ the same lifts generate a Gauss extension of $QQ$ with variable orders zero and the prescribed $v(p)$. Indeed, divide a polynomial over $QQ$ by a coefficient of least order before reduction. This reduces the uniqueness question to that valued subfield. For stars #result("7.7") also gives a quantitative comparison across fields.

Thus if the ordinary functional is unique, the only remaining test for uniqueness is stability of the diagonal under changes of strictly positive order. On stars #result("7.6") gives this stability.

#proof(of: [the two tests])[
*Finding a residue functional.* Powers of two suffice. Take large powers of a lift of $Delta_n$ and keep the largest power of two not exceeding $n^N$. The loss in the lower bound before division by $N$ is at most $W log 2$.

Suppose the diagonal bound holds. Put $F=exp(f\/W)$. On the compact ordinary spectrum of the leaves seek a point $psi$ with $psi(overline(X))<=F(X)$ for all primitive $X$. Otherwise finitely many $X_i$ suffice so that at each point at least one ratio $psi(overline(X_i))\/F(X_i)$ exceeds $1+epsilon$ for a fixed $epsilon>0$. For large $N$ take the full sum $Y$ of $ceil(M\/F(X_i)^N)$ copies of $X_i^(⊠ N)$ for every $i$, with $M>=max_i F(X_i)^N$. If there are $l$ tests, then
$ F(Y)<=2l M, quad psi(overline(Y))>M(1+epsilon)^N. $
By the comparison theorem in #result("7.8"), a power of $overline(Y)$ with subexponentially many copies supplies a full diagonal beating the corresponding bound from $F(Y)$. Indeed choose an integer between the two displayed bounds and apply asymptotic comparison to its diagonal. Lift the linear maps integrally. The resulting tensor violates the assumed inequality.

For a point satisfying all tests, the rank bound of #result("7.5") holds. A nonzero residue tensor admits a lift with the same cut ranks by lifting a minimal tree representation. Apply #result("6.1") to this lift. Thus $W log psi$ extends to the required $H$. Necessity follows by testing the diagonal.

*Lifting maximality.* By #result("3.3") the largest functional satisfies the inequality with $H=Pi_k$. All generators surviving on reduction have order zero. Conversely apply the inequality to the networks in #result("7.10") below. Their reductions have full value by #result("4.3"), so the inequality forces all these tests. The proof of #result("7.10") uses only the field construction in the first proof above.
]

For a product of edge wires the analogous lower bound always holds. Suppose an integral array on the vertices reduces to such a product. Root the tree at $r$. For each edge $x y$ directed away from $r$, supply a wire of the same size from $r$ to $x$ and contract its label with the original one at $x$. Leave edges starting at $r$ unchanged. On reduction the result is a product of wires from $r$ to the children. Its flattening at $r$ is invertible modulo the maximal ideal, so an integral map at $r$ gives the exact product. Subtracting the supplied costs leaves precisely the sum of the original edge costs.

== Semistability at the vertices

Take a finite tree with at least three leaves and length $W$. Suppress all vertices of degree two for the test. Over a field call a tensor with specified active legs *semistable* if, over an algebraic closure, the uniform probabilities pass #result("4.3") with one block on each active leg. This is the usual semistability for the product of the special linear groups by the weight criterion. One additional leg can be passive.

Choose a positive integer $n$. At each internal vertex take a tensor with one leg of dimension $n$ per incidence. Contract along the internal edges by identity pairings, leaving one index at each leaf. Equivalently put an identity at each leaf too. Call the result $X$. Require integral vertex entries and semistability of the reduction at *each* internal vertex. Write $k_0$ for the residue field in this section.

#theorem("7.10", [A uniform dimension on the whole tree])[
Over any valued field, a local functional $f$ equals $Pi$ everywhere on the tree if and only if
$ f(X)=W log n $
for all the contractions just described. It suffices to test powers of two for $n$ and one integral lift for each choice of residue tensors.

For an ordinary functional on a star with $k>=3$ leaves it suffices to test on one fixed substar of equal positive arm lengths $b$ centered at the junction. Here the test reads
$ f(T)=k b log n quad "for every semistable " T in (K^n)^(⊗ k). $
]

The distinction between an edge and a physical leg matters in this statement. Projecting an internal edge to a prefix of its coordinates need not be a local operation on the given tensor. We will realize sums of these projections as coefficients of a single polynomial network. The proof uses repetition as in Barez #citekey("Ba"), Lemma 4.1, at both ends of each edge.

*Two constructions over an algebraically closed field.* Here write $K$ for this field.

*Symmetries.* If a tensor fails the uniform test, choose weights with minimum support sum at least zero and sum of normalized traces at most $-1$, minimizing the sum of normalized squared norms. Here a normalized trace is the average of the weights on one leg, and the squared norm uses their squares. Such a witness exists by shifting and scaling a violating test, then using finitely many support patterns. It is unique as a tuple of filtrations. Indeed split two such filtrations simultaneously. The midpoint is feasible since the minimum support sum depends only on the filtrations, and strict convexity forces agreement. Thus any symmetry, including one acting invertibly on the passive space, preserves these filtrations.

*Prefixes.* Let $U$ have positive rational probabilities $p_i$ and pass the flag test in #result("4.3"). For a common denominator $D$ use
$ m_(i h)=D Delta p_(i h), quad M_(i h)=K^(m_(i h)), quad
 A_i=limits(⊕)_h K^h ⊗ M_(i h). $
Omit zero multiplicities. The full prefix occurs. Each $A_i$ has dimension $D$. Write $P_(i h)$ for projection onto the first $h$ coordinates in flag order. For each tuple of heights place
$ (limits(⨂)_i P_(i h_i)) U ⊠ limits(⊠)_i I_(M_(i h_i)) $
in the corresponding blocks, with the dual multiplicity factors at the center. Give the center a separate summand for every tuple. The resulting sum $X$ is semistable.

Indeed a minimizing witness would be invariant under the independent $GL(M_(i h))$, acting dually at the center. Thus it consists of filtrations $r_(i h)$ on $K^h$, repeated on the multiplicity spaces. This follows by applying scalars on the summands and the span of the matrix group on each. On the original $i$th space pull these filtrations back simultaneously by the $P_(i h)$, taking intersections at each level. Denote the resulting filtration by $q_i$. The map into the direct sum of the targets preserves filtration orders, also in tensor products by passing to associated graded spaces where the maps are injective. Hence the minimum support sum on $X$ is $nu_q (U)$. The quotient filtration induced by $q_i$ under $P_(i h)$ has total weight $m_h (q_i)$ in the notation of Section 4, by the greedy basis rule. At each level it is contained in the target filtration. Consequently
$ nu_q (U)<=sum_i M_(p_i)(q_i)<=sum_(i,h) frac(m_(i h),D) "tr"(r_(i h)), $
contradicting the witness.

*Removing a passive space.* Let $X$ be semistable with $k>=3$ active legs and passive dimension $l$. Choose a prime $q$ larger than $k,l$ and different from the characteristic. On $K^q$ use the cyclic shift on indices modulo $q$ and the diagonal map $e_j mapsto zeta^j e_j$ for a primitive $q$th root $zeta$. On the $k$ new factors act by the simultaneous shift and by simultaneous diagonal powers with exponents $1,dots,1,1-k$. There are $q^(k-2)$ independent fixed tensors. Use the orbit sums for translation on tuples with weighted index sum zero modulo $q$. Map the passive space injectively into their span, and group one new factor with each active leg to get $Y$. The orbit sums are defined over the prime field.

The tensor $Y$ is semistable. A minimizing witness would be invariant under both simultaneous operations. On each leg the shift and the indicated diagonal power generate the full matrix algebra, since the eigenvalues are distinct. The filtrations therefore come from the old active spaces, repeated $q$ times. Their minimum support sum is unchanged by the passive injection, contradicting semistability of $X$.

#proof(of: [#result("7.10")])[
*Necessity and padding.* Semistability forces full rank on every active leg, as in #result("5.1"). Contracting from the leaves therefore gives full cut ranks even on reduction. With all pairings equal to the identity, #result("4.3") gives the claimed value for $Pi$.

Pad every internal tensor by the same diagonal summand to reach a power of two. Each padded reduction is semistable. Indeed on a star with that one vertex the sum rule gives the full value for the largest functional, so the identity pairings are minimizing. Apply #result("4.3"). On contracting the padded network the internal block labels must all agree by connectedness. Hence the output is the full direct sum of $X$ and the additional diagonal. Any strict gap persists.

*Changing lifts.* Use #result("2.4") to extend $f$ to an algebraically closed valued extension with all real values and residue field $overline(k_0)$, as in #result("7.9"). Continue to write $f$ for the extension. A test attaining $W log n$ keeps this value under every change of its vertex entries of strictly positive order. Indeed replace the nonzero changes by separate variables of the given orders. For all strictly positive variable orders the largest Gauss extension of $f$ gives value at most $W log n$ by the integral representation. It gives at least this value by the constant coefficient of every power in #result("2.5"). Apply #result("2.6") to specialize. This proves the assertion on choosing one lift, and allows arbitrary lifts in the extension for residue tests over $k_0$.

*Passive factors.* Whenever the tests hold for residue tensors in an intermediate field $l$ between $k_0$ and $overline(k_0)$, they also hold with passive spaces at the internal vertices. In fact choose one prime $q$ large enough for the passive construction at all vertices. The injections there use only zero and one, so are defined over $l$. Lift them and supply one wire of size $q$ on each edge. At each internal vertex contract the passive leg with the new incident indices by this injection. The result is a test of dimension $n q$, since the new vertex reductions are semistable. Its value is at most the old value plus $W log q$. The integral representation gives the matching upper bound $W log n$ for the old value.

*Descent of the residue tests.* For a finite Galois extension $l\/k_0$ take a test over $l$ without passive factors. Form the grouped tensor product of all its conjugate networks. The reductions at the vertices are semistable by #result("5.1"). The product descends to $k_0$. Indeed the Galois group permutes the factors semilinearly. Use invariant bases on each incidence by the orbit argument in #result("2.8"), taking dual bases at opposite ends of each internal edge. At leaves use the corresponding changes on the physical indices. These changes all lift to integral invertible changes, preserving the pairings and the value. Thus the product of arbitrary lifts of the conjugates has full value by the preceding test over $k_0$. Each factor has its own upper bound, so equality holds for each. This proves the tests over the separable closure, including the passive version.

Now let $l$ be finite purely inseparable over the separable closure $k'$ of $k_0$. Fix a lift $X$ of a test over $l$. At each vertex with reduction $Z$ write
$ Z^(⊠ N)=sum_i u_i Z_(i N) $
in a fixed $k'$-basis $(u_i)$ of $l$. Use the list of $Z_(i N)$ as one tensor over $k'$ with a passive index $i$. It is semistable since a passive contraction over $l$ gives the semistable power. By the passive tests over $k'$ the network on these lists has value $N W log n$ for any lift.

There is a lift of value at most $N f(X)+O(log(N+1))$. As in #result("2.8"), write $1⊗Z=Z⊗1+R$ in $l⊗_(k') l$. The entries of $R$ belong to the nilpotent kernel of multiplication. In the $N$th power only a bounded number of slots use $R$. Taking the coefficient of $u_i$ in the second factor expresses $Z_(i N)$ over $l$ by polynomially many terms with copies of $Z$ outside a bounded set of slots. Lift these expressions using the given vertex of $X$ in every untouched slot, lifting the remaining bounded arrays integrally. Expand the contraction. In each term take the union of the exceptional slots over all vertices. Outside it there are intact copies of $X$, while the remaining tensor has bounded format and integral entries. The sum bound proves the estimate. Divide by $N$. We have now proved the tests over $overline(k_0)$ for all lifts, also with passive factors.

*From arbitrary edge probabilities to uniform ones.* It suffices to prove equality on the leaf tensors by #result("7.5"). Take a nonzero one, $T$, and use a minimizing representation over the extension in Smith coordinates as in #result("7.9"). By #result("4.1") the leaf matrices have integral left inverses. Replacing them by identities gives restrictions both ways. Write
$ c_e=w_e log sum_j exp(-s alpha_(e j)\/w_e), quad
 p_(e j)=exp((-s alpha_(e j)-c_e)\/w_e). $
The vertex reductions pass their flag tests with these probabilities. As in #result("5.1") choose rational feasible lists $r_e$ with the same ties, $r_(e j)<=exp(epsilon)p_(e j)$ and common denominator $D$. Choose them simultaneously at both ends by intersecting the finitely many rational polyhedra.

Replace each Smith entry by an independent variable $Z_(e j)$, giving a polynomial network $Y(Z)$. Let $g(b)$ be the value of this array in the largest Gauss extension of $f$ at variable orders $b$. The integral vertices give
$ g(b)<=sum_e w_e log sum_j exp(-s b_(e j)\/w_e). $ <gauss-network-bound>
We show equality at $b=alpha$.

In power $N$ order the words on each edge by the products $r_e^(⊗ N)$, using the same order at both ends. By #result("5.1") these probabilities pass the flag tests. Apply the prefix construction to each internal vertex power with denominator $D^N$, using the same sizes
$ m_(e h)=D^N Delta (r_e^(⊗ N))_h $
at the two ends. Take identity leaves of dimension $D^N$. The new network has value $N W log D$ by the passive tests. On each edge only polynomially many heights occur, since equal letter counts give equal products.

Expand by one choice of height on each edge. The two ends must use the same block. Contracting the multiplicity indices leaves a wire of size $m_(e h)$ between the ends, including on a pendant edge. Apart from these wires and coordinate embeddings the term is the original vertex power contracted with identities on the retained prefixes. This last tensor is a sum of coefficients of $Y(Z)^(⊠ N)$. Indeed a monomial specifies the letter counts on every edge, and each prefix used is a union of whole count classes.

Let $a_e$ be the largest total Smith order in the retained prefix. By #result("2.5") each retained coefficient has value at most $N g(alpha)+s sum_e a_e+O(log(N+1))$. The multiplicity is at most $D^N$ times the smallest retained probability. Comparing with the word attaining $a_e$ gives
$ w_e log m_(e h)<=N w_e log D+N w_e epsilon-s a_e-N c_e. $
Add the wire costs and sum the polynomially many terms. This gives
$ N W log D<=N(g(alpha)+W log D+W epsilon-Pi(T))+O(log(N+1)). $
Sending $N$ to infinity and $epsilon$ to zero proves equality in the #link(<gauss-network-bound>)[Gauss bound]. The upper bound is differentiable and $g$ is convex. Hence #result("2.6") gives $f(T)=g(alpha)=Pi(T)$ on restoring the actual Smith entries.

*Equal arms on a star.* For an ordinary functional suppose the test holds on the equal-arm substar. Shortening arms from $b$ costs at most the total shortening times $log n$ by wires. Thus the test holds for arm lengths $t w_i$ for every sufficiently small $t>0$. Convexity under radial scaling as in #result("7.6") forces equality at $t=1$. Apply the result for the full tree.
]

Consequently uniqueness on all $k$-leaf stars over all valued fields of a given residue characteristic is equivalent to $Phi(T)=n$ in the equal-arm test for every spectral point over algebraically closed fields of that characteristic satisfying
$ Phi(X)<= (product_i n_i (X))^(1\/k). $
In characteristic zero it suffices to take $K=CC$. Use #result("7.5") on the equal-arm star, #result("2.4") for algebraic closure and #result("7.7") for passage to valued fields. The converse uses ordinary fields themselves.

== Does every local functional recover the heights?

The uniqueness question has a formulation using only the domain of the height function. Fix $k>=3$ and a residue characteristic, possibly zero. Use the generic filters of #result("6.11B") at total length one. Their values can be taken over a common Gauss extension with all real orders.

#cor("7.10A", [Recovery and uniqueness])[
The following assertions are equivalent over fields of the specified residue characteristic.
+ On every $k$-leaf star every local functional equals $Pi$.
+ In the #link(<height-inverse>)[limiting inverse] one may replace $Pi_(w,s)$ by arbitrary local functionals $f_s$ on the filtered tensors, chosen independently at each scale.
+ On the equal-arm star, for every semistable tensor $A in (K^n)^(⊗ k)$ over a trivially valued field, $n$ a power of two, and the uniform tuple $u$, one has
$ liminf_(s arrow.r 0^+) frac(-f_s (Y_A (u;s)),s)<+infinity $
for all such choices.
]

#proof[
The first implication is #result("6.11B"). The uniform target is in the domain by semistability and has height zero, giving the second implication.

For the converse take any ordinary functional $f$ on the equal-arm star. Extend it at every scale to the filter field by #result("2.4"). At uniform lists the generic basis changes are integral isomorphisms, and each filter is a scalar of order $(log n)\/(k s)$ times another integral isomorphism. Thus
$ -f_s (Y_A (u;s))=log n-f(A). $
This is nonnegative and independent of $s$. The last assertion forces equality. Use the equal-arm test of #result("7.10"), rescaling the ordinary log value by the total length for a change of length unit, and apply #result("7.7").
]

Hence even the assertion that no point of the domain is lost in these uniform tests would settle uniqueness. The recovery result for arbitrary choices in #result("6.14") concerns the five orders of binary cubes. It uses unfiltered values and makes no assumption of this strength.

== Tests with permutation symmetry

Keep the tree and residue tests of #result("7.10"). Let $k$ be the number of leaves, $m$ the number of edges and $Phi=exp(f\/W)$. Take $d>=2$ a power of two and $V=O^d$. The group $frak(S)_N$ permutes the slots of $V^(⊗ N)$ simultaneously at all leaves. Use lattice bases on direct summands.

#cor("7.11", [Invariant tensors])[
For each $d,N$ fix any decomposition of $V^(⊗ N)$ into indecomposable $frak(S)_N$-stable direct summands over $O$. Then $f=Pi$ if and only if
$ log Phi(U)>=N log d-o_d (N) $ <symmetric-test>
uniformly over integral invariant tensors $U$ in products of $k$ chosen summands, allowing repetitions, with
$ R_"tree"(overline(U))>=d^N\/(N+1)^(k d^2). $
Here $R_"tree"$ is partition rank with the given tree cuts over an algebraic closure of the residue field.

In residue characteristic zero there is an equivalent test. For $d$ dividing $N$ let $lambda$ be the rectangle with $d$ rows of length $N\/d$. Use just the rectangular Specht summand $S_lambda$ at all leaves. Test the #link(<symmetric-test>)[same inequality] on integral invariant tensors for which the reduction has nonzero joint projection onto shape $lambda$ on every internal cut. For a star this just requires nonzero reduction, and one may require $Phi(U)=dim S_lambda$ exactly.

For fixed $d,k$ the invariant space in either test has dimension at most $binom(N+d^k-1,N)$.
]

#proof[
First, for any primitive tensor $U$ on the leaves,
$ R_"tree"(overline(U))<=m exp(Pi(U)\/W). $
Put a minimizing representation in Smith coordinates over an extension. On edge $e$ mark every letter with $p_(e j)>=exp(-Pi(U)\/W)$, using #result("3.3"). In a tuple avoiding the marks the sum of the Smith orders is positive by the Gibbs formula. Remove the terms using marked letters, one edge at a time. Their total rank charged on that edge is at most the number marked, by factoring through the corresponding coordinates. The remaining array has strictly positive order since the vertices are integral. By the endpoint argument of #result("6.5") the same rank bound holds on reduction even if individual summands had denominators. It descends to the algebraic closure of the residue field by the weak Nullstellensatz. This proves necessity in the first test.

For sufficiency take a contraction $X$ of common dimension $d$ as in #result("7.10"). The tree partition rank of $overline(X)^(⊠ N)$ is $d^N$ by the uniform case of #result("6.3"), since the vertex powers remain semistable by #result("5.1"). Project $X^(⊠ N)$ on each leaf independently. There are at most $(N+1)^(d^2)$ summands per leaf, since the projections are linearly independent and equivariant endomorphisms are constant on simultaneous orbits of pairs of words. The projected arrays are invariant, and by subadditivity of partition rank some projection $U$ has the required rank on reduction. Thus
$ N log Phi(X)>=log Phi(U)>=N log d-o_d (N). $
Divide by $N$ to get full value. The dimension bound follows since the ambient invariant space has a basis of orbit sums indexed by counts on $d^k$ letters.

*Rectangles.* In residue characteristic zero take the rational isotypic projector for $lambda$ in the word basis. Its image is one copy of the Specht module. In Schur–Weyl duality #citekey("Kos") the other factor is the one-dimensional determinant power. The projector is self-adjoint and integral since every nonzero rational is a unit. The joint projection uses the same isotypic projector for slot permutations on the sites on one side of each cut. Orient these sides away from a root. The projectors commute by nesting or disjointness.

If the joint projection survives on reduction, #result("8.7") below, applied with $G=frak(S)_N$ and mass one on the all-rectangle assignment, gives
$ Pi(U)>= W log dim S_lambda. $
Only the lower bound is used. On a star the rank bound gives equality. By #result("5.4"), $log dim S_lambda=N log d-O_d (log(N+1))$, proving necessity.

Conversely take the same $X$ as above. For all sufficiently divisible $N$, at each reduced vertex a product of height-$d$ determinant forms is nonzero on the vertex power by #result("5.2") in characteristic zero. These forms belong to the rectangular Specht module by the polytabloid description in Section 14. Thus projecting every incidence at the vertex to shape $lambda$ gives a nonzero invariant tensor. Its flattening on each leg has full rank by irreducibility. The contraction of these projected vertex tensors is therefore nonzero, by induction from the leaves.

This contraction is exactly the joint projection of the reduced leaf projection of $X^(⊠ N)$. Indeed the map from a cut index to its descendant physical indices intertwines slot permutations. Moving the projector through this map inserts it at the cut, where self-adjointness and idempotence allow it on both ends. Repeat from the root outward. Thus the projection $U$ on the leaves alone passes the hypothesis. Apply the #link(<symmetric-test>)[test] to it and use #result("7.10") after division by $N$.
]

The rank hypothesis cannot simply be replaced by large dimensions of the summands. In characteristic two take the binary words of length $2m$ with exactly $m$ ones. Their span is an indecomposable summand by #citekey("Gill"), Theorem 2(b), applied to $(m,m)$. It has dimension $binom(2m,m)>=2^(2m)\/(2m+1)$. Yet the sum of its words is fixed, so taking it on each leg gives a fixed decomposable tensor.

Whether the rectangular test holds for every local functional over $CC$ remains open.

For three leaves we can bound any possible discrepancy directly by the optimizing probabilities. The following estimate applies also at nontrivial valuations.

#prop("7.12", [A bound for a tripod])[
Let $T$ be nonzero on the three leaves of a tripod of arm lengths $w_i>0$. Write $h_i=H(p_i)$ for the entropies in #result("3.3"). For every local functional,
$ 0<=Pi(T)-f(T)<=min_({i,j,k}={1,2,3}) w_i (h_i-abs(h_j-h_k)). $
In particular, if one entropy is the sum of the other two, every functional takes the largest value. In general the loss is at most one third of $sum_i w_i h_i$.
]
#proof[
As in #result("7.7") extend and use Smith coordinates $T=D U$. Normalize by a scalar to have $Pi(T)=0$, rescaling the three edge matrices by scalars of product one so that $abs(D_(i j))=p_(i j)^(w_i\/s)$ for their diagonal entries. The center $U$ is integral.

In the $N$th power partition the words on each leg by letter counts. In one tuple of classes with frequency lists $r_i$, let $V$ be the corresponding projection of $U^(⊠ N)$ and $d_i$ the class sizes. The log value of this piece of the original power is that of $V$ plus
$ a=N sum_i w_i r_i dot log p_i. $
There are polynomially many tuples. Thus one has
$ -O(log(N+1))<=Pi(V)+a<=sum_i w_i log d_i+a<=-N sum_i w_i D(r_i||p_i)<=0, $
by the ordinary sum bound, the rank bound and the multinomial estimate. Here $D(r||p)=sum_j r_j log(r_j\/p_j)$ denotes relative entropy. Hence $r_i arrow.r p_i$ and $log d_i=N h_i+o(N)$.

For this $V$, the optimizer in #result("3.3") has cost $o(N)$ and entropies $log d_i-o(N)$, since its cost and each individual entropy deficit are nonnegative. Use the same trial with arm $i$ collapsed. The resulting line value, forced for $f$ by #result("A"), is at least
$ w_j log d_j+w_k log d_k-o(N). $
With leg $i$ moved all the way to $j$ the value is at most $(w_j+w_k)log d_k$ by integrality. Convexity along the path from $j$ through the center to $i$ by #result("7.1") gives
$ f(V)>=w_j log d_j+w_k log d_k+w_i (log d_j-log d_k)-o(N). $
Interchange $j,k$ and use $N f(T)>=f(V)+a$ by projection. Divide by $N$ to get the claim. For the last bound use $min_i w_i h_i<=sum_i w_i h_i\/3$.
]

== A lower bound for all trilinear spectral points

We can strengthen the equal-arm estimate using ordinary asymptotic subrank $tilde(Q)$ itself. Recall that slice rank is the least total number of coordinates, counted over the legs, whose slices cover the support in some bases. Indeed the vector factors of a slice decomposition can be put into coordinate spans.

#theorem("7.13", [A logarithmic gain for asymptotic subrank])[
Let $T$ be trilinear over any field and $S$ its slice rank over the algebraic closure. Uniformly as $S$ tends to infinity,
$ tilde(Q)(T)^3 >= (1\/2-o(1)) S^2 log S. $
More precisely take a nonempty set $P$ of pairs of positive integers closed under decreasing either index. Let $a,b$ be the numbers of rows and columns and $m=abs(P)$. For every probability law $p$ on $P$ with marginals $p_1,p_2$,
$ m+a+b<=S quad ==> quad
 3 log tilde(Q)(T)>=H(p)+H(p_1)+H(p_2). $ <block-bound>

For semistable $n times n times n$ tensors with $n>=2$ and any ordinary functional on a tripod with unit arms this gives
$ 2 log n+log log n-O(1)<=3 log tilde(Q)(T)<=f(T)<=3 log n. $
Moreover $f(T)-2 log n>= (log 2)\/20$, also for primitive valued lifts of such tensors.
]

Compare Briët, Christandl, Leigh, Shpilka and Zuiddam #citekey("BCL"), Remark 6.11, for a constant times the two-thirds power of slice rank. Here $S$ measures *one copy* after extension to the algebraic closure. The logarithmic gain disappears on taking roots of increasing powers and thus leaves open their Problem 1.2 about equality of the two asymptotic ranks.

#proof[
*Independent entries.* Work over the algebraic closure. Regard $T$ as a bilinear map $U times V arrow.r A$. Take $m$ different pairs of indices using $a$ first and $b$ second indices, with $m+a+b<=S$. We claim that the $m$ values $T(u_i,v_j)$ are independent for generic vectors $u_i,v_j$.

For $r>=1$ consider
$ F(x,y)=sum_(i=1)^r T(x_i,y_i), quad x in U^r, quad y in V^r. $
We show that the zero set has codimension at least $r S\/(r+1)$. Stratify $x$ by the rank $l$ of $F(x,-)$. On a component of codimension $c$ take a smooth point and write $P′$ for the tangent space there, $Q$ for the kernel of $F(x,-)$ and $L$ for its image. Then $F(P′,Q) subset.eq L$ by differentiating the $(l+1)$-minors in adapted bases, as in the tangent argument of Cohen and Moshkovitz #citekey("CM").

Take $P_i$ to be the $i$th coordinates of vectors of $P′$ zero before $i$, and $Q_i$ the analogous spaces for $Q$ with zeros after $i$. Only one coordinate contributes in the pairing, so $T(P_i,Q_i) subset.eq L$. Thus
$ S<= "codim" P_i+"codim" Q_i+l. $
Sum over $i$. The two codimension sums are $c,l$ by elimination. Hence $r S<=c+l+r l<=(r+1)(c+l)$, and $c+l$ is the codimension of this piece of the zero set by the fiber dimension.

A fixed nonzero relation on the $m$ pairs with coefficient matrix of rank $r$ imposes just such a condition after invertible changes of the two vector lists. The projective family of relations of this rank has dimension at most $min(m,r(a+b))-1$, by matrix factorization. This is strictly below $r S\/(r+1)$ since $m+a+b<=S$. The incidence variety therefore cannot dominate the space of vector lists. This proves the claim.

*Three choices of output.* For the pairs in $P$ send the independent values on the output to distinct basis vectors $e_(i j)$. Let $d_i$ be the row lengths. Put weights $-d_i,j$ on the inputs and $d_i-j$ on output coordinate $(i,j)$. All output weights are nonnegative. On the selected pairs the total weight is zero, and on an unselected pair the input weights alone have positive sum. Thus the minimum-weight part is
$ R_P=sum_((i,j) in P) e_i ⊗ e_j ⊗ e_(i j). $

Use this construction in the three cyclic orders on three copies of $T$. For every ordinary spectral point $Psi$ on the three legs, $Psi(T)^3>=Psi(Y)$ where $Y$ is the grouped product of the three cyclic versions of $R_P$. Indeed $Psi$ extends to the algebraic closure by the ordinary scalar extension argument of #result("2.4"), and the extraction in #result("7.3") uses only restriction and ordinary subadditivity. Minimize by subrank duality #citekey("Zui") to get $tilde(Q)(T)^3>=tilde(Q)(Y)$.

The support of $R_P$ is tight. The integer labels $(b+1)i$, $j$, $-(b+1)i-j$ are injective on their respective legs and sum to zero. Products retain tightness by using sufficiently separated digit places. The product law on the support of $Y$ from three copies of $p$ gives entropy $H(p)+H(p_1)+H(p_2)$ at every leg. Apply Strassen's theorem on tight three-tensors #citekey("CVZ"), Theorem 4.4 and Corollary 4.5, to prove the #link(<block-bound>)[finite bound].

*Choice of pairs.* Put $x=log S$, $L=floor(S\/(x+3))$ and take $P$ given by $i j<=L$. Then $m+a+b<=L(log L+3)<=S$ for large $S$. Set $u_i=i-1\/2$ and
$ p_(i j)=u_i u_j\/Z, quad Z=sum_((i,j) in P) u_i u_j
 =frac(1,2) sum_(i=1)^L u_i floor(L\/i)^2 >= frac(L^2,2)(log L-3). $
For the inequality use $floor(t)^2>=t^2-2t$ and $sum_(i>=1) i^(-2)<=2$. Each marginal mass at $i$ is at most $L^2\/(2 Z u_i)$. Thus on the support the product of the joint mass and the two marginal masses is at most $L^4\/(4 Z^3)$. Taking the expected negative logarithm gives
$ tilde(Q)(T)^3>=4 Z^3\/L^4>=frac(L^2,2)(log L-3)^3. $
This proves the claimed rate.

The constant $1\/2$ is optimal for the #link(<block-bound>)[entropy estimate] alone. For any allowed $P$ put $B=sum_(j=1)^b 1\/u_j$. Bound the two marginal entropies by cross entropies against $d_i\/m$ and $1\/(B u_j)$ respectively. By Gibbs,
$ exp(H(p)+H(p_1)+H(p_2))<=sum_((i,j) in P) frac(m B u_j,d_i)=frac(m^2 B,2), $
and $B<=log m+O(1)$.

*Semistability.* Here $S=n$ by the uniform weight test and $exp(f\/3)$ is a spectral point. For the absolute improvement take the $40$th power, still semistable by #result("5.1"). Use $S=n^40$ and $x=log S>27$. Then $L>=S\/(x+4)$, $log L-3>=3x\/4$ and $x+4<=7x\/6$. Our lower bound on cubed subrank therefore exceeds $4 S^2$. Taking logs and dividing by $40$ gives the assertion. Apply #result("7.6") to pass to valued lifts.
]

*More than three legs.* Here we allow all cuts, including crossings. For a nonzero $k$-tensor $T$, $k>=3$, let $R_N$ be the partition rank of $T^(⊠ N)$ over the algebraic closure. Write $g$ for the geometric rank of $T$, the codimension of the zero set of the multilinear map to one leg with the remaining legs as inputs. This is independent of the chosen output by #citekey("KMZ"), Section 3. For a triple $I$ let $q_I$ be the supremum of ordinary asymptotic subrank after contracting each leg outside $I$ by a covector over the algebraic closure.

#cor("7.14", [Contraction to triples])[
One has
$ tilde(Q)(T)^k >= min_I q_I^3 >= (1\/2-o(1)) g^2 log g $
as $g$ grows. The first inequality holds without a size condition. In particular
$ tilde(Q)(T)<= liminf_N R_N^(1\/N)<=limsup_N R_N^(1\/N)<=tilde(Q)(T)^(k\/2). $
]
#proof[
Extend an arbitrary ordinary spectral point $Psi$ to the algebraic closure. For $J$ of size at least two let $delta(J)$ be the exponent of a shared label on $J$, so its value at size $m$ is $m^(delta(J))$, by comparison of powers. For $abs(J)>=3$,
$ sum_(i in J) delta(J without {i}) >= (abs(J)-1) delta(J). $
Indeed use independent labels $x_i in {0,dots,m-1}$ on the indicated subsets. Retain a most frequent sum $l$ by extracting weight zero for $(sum x_i-l)^2$. Each term in this square uses at most two labels, available together somewhere in $J$. Every site in $J$ now recovers the missing letter, giving a shared label of size at least $m^(abs(J))\/(1+abs(J)(m-1))$. Let $m$ grow. This is also a case of the #link("https://arxiv.org/pdf/1603.03964#page=3")[hypergraph distillation theorem].

Starting at $delta({1,dots,k})=1$, delete one index at a time to obtain a triple with $delta(I)>=3\/k$. For each contraction to $I$, extract diagonals on powers of its output. The resulting labels have exponent $delta(I)$. Taking roots and then the supremum gives $Psi(T)>=q_I^(delta(I))$. Minimize over $Psi$ to prove the first bound.

Choose the output inside any specified triple. A generic contraction of the other legs outside the triple gives a trilinear zero locus of codimension at least $g$, by the fiber dimension theorem applied to the original zero locus. Its slice rank is at least this codimension. Indeed, vanishing on the input slices costs at most one linear condition per slice. Each remaining output slice imposes one scalar equation, and the origin is a common zero. Apply #result("7.13").

Finally geometric rank bounds partition rank from below #citekey("KMZ"), and over the algebraic closure partition rank is at most $2^(k-1)-1$ times geometric rank by #citekey("KLP"), Theorem A.1. Apply the estimate to powers and take roots, allowing also bounded subsequences of geometric ranks. The other bound follows since subrank is at most partition rank, by monotonicity under restriction and the geometric rank of a full diagonal.
]

The exponent $3\/k$ in the comparison with triple contractions is sharp. Take a full direct sum over triples of a size-$m$ diagonal on that triple, with trivial legs elsewhere in each summand. Each triple can recover its diagonal. On the equal-arm star the normalized exponential is $binom(k,3)m^(3\/k)$ by the sum rule, bounding the asymptotic subrank from above.

== Recovering tensor values from finite orders

Let a finite tree have $k=q+1>=3$ leaves, total length $W$ and shortest pendant length $delta>0$. Keep a fixed nontrivially valued field and scale. Put $F(T)=exp(f(T)\/W)$ for a local functional $f$. A *split order* is a unital subalgebra $B subset K^d$ which is a full $O$-lattice, with coordinatewise multiplication. It has split étale generic fiber. We use lattice bases in all multiplication tensors, with the output at the last leaf.

#theorem("7.15", [Universality of split orders])[
+ The values of $f$ on the product maps $I_1 times dots times I_q arrow.r B$ for full ideals of split orders determine $f$ on the entire tree. On a tripod even the actions $B times I arrow.r I$ suffice.
+ For equality with the largest functional, the regular products $B^q arrow.r B$ alone suffice. That is, $f=Pi_s$ everywhere if and only if they agree on all these products. On a tripod this tests ordinary multiplication tables.

The tripod action test and the regular product test still suffice if one requires a perfect multiplication pairing. Over a discrete valuation ring these are Gorenstein orders.
]

#proof[
By #result("7.5") it suffices to test leaf arrays. Write such a nonzero array $T$ as a $q$-linear map with input dimensions $d_i$ and output dimension $r$. Normalize so its entries are integral. We construct the orders explicitly.

*The lattice.* Take $m$ copies of the grid $product_i {0,dots,d_i}$, identifying their origins. Add $r$ distinct points to each copy. In each copy, for $a>0$ let $u_(i a)$ indicate that coordinate $i$ is $a$, extended by zero outside the grid of this copy. Denote the indicators of the added points by $y_c$. For $J$ a nonempty subset of $[q]$ take the functions $u_(J,b)=product_(i in J) u_(i b_i)$ with $1<=b_i<=d_i$. Together over the copies these functions, the $y_c$ and the common unit give an integral basis of all functions. After evaluation at the origin, ordering by size of the nonzero support gives a triangular matrix with ones on the diagonal.

Take $z$ of positive order. Keep the unit and in every copy use the following basis vectors, writing $T_(b c)$ for the coefficient of output $c$ on the input tuple $b$,
$ z^(2 abs(J))u_(J,b) quad (abs(J)<q), quad
 z^(2q-1) (u_([q],b)-sum_c T_(b c)y_c), quad z^(2q)y_c. $ <grid-order>

Their span $B$ is a split order. Indeed the unscaled change is integral invertible, and exponents on the basis are at most $2q$. Thus a product of exponent sum greater than $2q$ belongs to $z B$. Products on different copies vanish away from the unit. Two proper monomials multiply to zero for conflicting indices. Repeating a coordinate otherwise lowers the degree and gives a multiple of $z$ in this basis. Disjoint supports give the corresponding monomial, or at full support the linear combination of the last vectors with coefficients $T_(b c)$ plus $z$ times the middle vector.

*Individual readings.* Call the first vectors with $J={i}$ the vectors of color $i$. Let $I_i$ be spanned by this color, all nonunit vectors without a color and $z B$. This is an ideal since any product of nonunit basis vectors has only uncolored components modulo $z B$. Use the basis obtained by multiplying the omitted vectors by $z$. With $m=1$, the product of the $I_i$ into $B$ is $T$ padded with zeros, up to an error in $z O$ entrywise. Indeed a surviving product needs a vector of its prescribed color at every slot by the exponent bound. Projection onto the colors and last outputs gives $T$ exactly. By the sum and entry bounds the values of $F$ converge to $F(T)$ as $v(z)$ tends to infinity.

*Regular readings.* Let $S(T)$ be the map with each input the direct sum of the $q$ input spaces. It evaluates $T$ in its original order on tuples using each color once, and vanishes on the other blocks. Write $M$ for the regular product on $B$. We have
$ 0<=frac(F(M),m)-F(S(T))<=C (m^(-delta\/W)+exp(-s v(z)\/W)), $ <split-estimate>
where $C$ depends only on the format. Indeed project every input onto all colors and the output onto the $y_c$ block. This gives the full direct sum of $m$ copies of $S(T)$. Other terms with no unit input are divisible by $z$ by the same degree calculation. They are also a full sum of $m$ identical tensors of fixed format. For each pattern using at least one unit, the remaining inputs and output, if present, share the copy label. Such a label has width at most $W-delta$, giving a factor at most $m^(1-delta\/W)$ in $F$. The all-unit term is constant. Apply subadditivity.

For $q=2$ take $B times I_2 arrow.r I_2$. The #link(<split-estimate>)[same estimate] holds with $S(T)$ replaced by $T$. Now the second input scales color one and the unit by $z$, and the output uses the same scaling. With no unit input the only contributions modulo $z$ are color one times color two into the last outputs. Indeed any output in color one comes from a repetition with at least two spare powers of $z$ before output scaling. Terms with the unit direction in either input again use only a proper subset of the leaves. This proves the first assertion.

*Removing the permutation ambiguity for the maximum.* Write $T^pi$ for a permutation of the inputs. Projection and the sum bound give
$ max_pi F(T^pi)<=F(S(T))<=q! max_pi F(T^pi). $
Form $U=limits(⊠)_pi T^pi$. Permuting its inputs only reorders the grouped factors at each site by local isomorphisms. Apply these bounds to $U^(⊠ N)$ to obtain
$ sum_pi f(T^pi)=lim_(N arrow.r infinity) frac(W,N) log F(S(U^(⊠ N))). $
The #link(<split-estimate>)[estimate] determines each term on the right from regular products. If $f$ agrees with $Pi_s$ there, the sums on the left agree. Every individual difference has the same sign by #result("A"), so equality holds on $T$.

*A perfect multiplication pairing.* Put $B^∨={y in K^d: sum_i y_i b_i in O " for all "b in B}$. For a nonzero scalar $u$ of sufficiently high order form the amalgamated duplication #citekey("DF")
$ C_u={ (b,b+u y): b in B, y in B^∨ }. $ <duplication>
Indeed $u B^∨ subset B$ is an ideal, so this is a split order. The linear form $ell(b,b+u y)=sum_i y_i$ gives a perfect pairing on $C_u$ by multiplication. In the indicated coordinates the two off-diagonal blocks are the trace dualities, and the first diagonal block is zero. In particular $C_u^∨$ is obtained from $C_u$ by multiplying the first $d$ coordinates by $-1\/u$ and the others by $1\/u$.

For the tripod action use the full ideal $I times I$ after scaling it into $C_u$ by a common scalar. The action on it tends in these bases as $v(u) arrow.r infinity$ to two copies of the $B$-action with a common parameter. This adds exactly the log value of a size-two wire on the module legs. The value converges by the ordinary sum and entry bounds, so the action test needs only these orders.

For the regular product identify the output with the dual by the perfect pairing. The tensor becomes $ell(x_1 dots x_k)$. As $v(u) arrow.r infinity$ it tends to the sum of $k$ copies of the regular product on $B$, placing the output at each site in turn. Indeed only terms using exactly one $y$ survive. The limit projects onto each copy. Hence its $F$ lies between the largest of the $k$ values and $k$ times that largest.

Now take $U=limits(⊠)_(pi in frak(S)_k) T^pi$ using all permutations, including the output. Use $U^(⊠ N)$ in the grid construction, then duplicate. First send $v(u)$ to infinity, then $m,v(z)$ to infinity. After division by $m$, the successive upper limit of $F$ lies between $F(U)^N$ and $k! F(U)^N$, by the #link(<split-estimate>)[estimate] for every output placement and the permutation bound. As before this determines $sum_(pi in frak(S)_k) f(T^pi)$, sufficient to test equality with $Pi_s$.
]

The orders and ranks in this theorem vary. For ordinary fields one can first pass to a nontrivially valued extension using #result("2.4") and #result("A").

= Extension from a subtree and finite powers <extension>

We first ask whether a local functional on a subtree extends to the entire tree. For #result("8.2") we adapt the interpolation argument of Winters #citekey("Win") to valuation rings. We then study how quickly finite tensor powers approach the limit in #result("6.2"). The normalized log cost has error $O(1\/sqrt(N))$ there. In characteristic zero, and on stars in every characteristic, #result("8.6") improves this to $O(log(N+1)\/N)$. The same bound holds for multiplicity-free cuts under the finite group hypothesis of #result("8.7").

== Gluing at a vertex

#theorem("8.1", [Simultaneous extension on a tree])[
Let two metric trees meet at a single point $o$ in their union, equipped with the path metric. Any pair of local functionals on the trees over the same field at the same scale extends to a local functional on the union.

In particular restriction to a subtree is onto. If uniqueness fails on a finite tree, it fails on every tree containing an isometric copy.
]

For trivial valuation this follows from Grenfell's point gluing theorem #citekey("Gr"), Theorem 10.1. In that result the two shared-label prices add after collapsing the opposite space to the junction. For the widths used here these are exactly the lengths of the two parts of the spanning subtree. We give a direct proof that also keeps track of the scalar valuation.

#proof[
Take finite subdivisions with $o$ a vertex and fill in all sites. A side of length zero is immediate. Denote the positive lengths by $a,b$, put $theta=a\/(a+b)$ and write $F=exp(f\/a)$ and $G=exp(g\/b)$ for the two given functionals in exponential form.

At $o$ regard a tensor on either side as a list of slices on the remaining vertices. Its value depends only on their $O$-span $P$, since any two generating lists are related by integral maps in both directions. We use $F(P)$ or $G(P)$ for this value. Inclusion implies monotonicity. The value of a sum of modules is at most the sum of their values, by folding a direct sum at all vertices except $o$.

In the semiring of #result("2.4") prescribe on full direct sums of products of tensors from the two sides the target
$ sum_i F(P_i)^theta G(Q_i)^(1-theta), $
where $P_i,Q_i$ are their slice modules. The target is multiplicative on presentations. To check monotonicity we may extend both functionals to a field with all real orders by #result("2.4").

Suppose a direct sum of products with modules $U_j,V_j$ is an integral restriction of the displayed sum. Apply the maps away from $o$ to obtain images $P'_i,Q'_i$ of the source modules. The map at $o$ gives
$ limits(⊕)_j U_j ⊗ V_j subset.eq sum_i P'_i ⊗ Q'_i subset.eq R ⊗ S, quad
 R=sum_i z^(c_i) P'_i, quad S=sum_i z^(-c_i) Q'_i $
for arbitrary real $c_i$. Discard zero products. For each $j$ there is a real $d_j$ such that
$ z^(d_j) U_j subset.eq R, quad z^(-d_j) V_j subset.eq S. $
Indeed the two spans lie in the respective spans of $R,S$. The least orders of generators in bases of $R,S$ add on products, so their sum is nonnegative. The inclusions hold simultaneously, with direct sums on the left since the target blocks are disjoint on every vertex away from $o$.

By Hölder's inequality and the scalar rule,
$ sum_j F(U_j)^theta G(V_j)^(1-theta)
 &<=F(R)^theta G(S)^(1-theta) \
 &<=(sum_i exp(-s c_i\/a) F(P_i))^theta (sum_i exp(s c_i\/b) G(Q_i))^(1-theta). $
Choose each $c_i$ to make the two corresponding terms equal. The right side is the prescribed target. This proves monotonicity and independence of presentation.

Extend by the subsemiring theorem and restore all arrays as in #result("2.4"). Prescribing $1 ⊕ X$ for integral $X$ on either side fixes its log value. Every edge wire thus has its prescribed cost. Use #result("7.5") with all vertices marked. Its rank bound is automatic by #result("6.1"), so the values extend to the whole tree. They agree with the given functionals on each side by uniqueness from the leaves. For a finite list of prescriptions on a subtree take the hull of its sites. Attach any further finite branches one at a time using #result("A") on each, then apply compactness again.
]

== The largest extension of a prescribed functional

There is also a relative version of the extremal property in #result("A"). Let $S$ be a nonempty closed subtree of a finite metric tree $J$. We give the sets of local functionals the topology of pointwise convergence, keeping $K$ and $s$ fixed.

#theorem("8.2", [Extension from a subtree])[
Every local functional on $S$ has a largest extension to $J$. This extension depends continuously on the functional. The space of extensions of a fixed functional admits a strong deformation retraction to its largest element. The deformation can be chosen pointwise nondecreasing.

In particular the space of local functionals on a tree contracts to $Pi_s$. For any fixed tensor the possible log values fill the closed interval between the minimum and the maximum.
]

Take $S$ to be one point for the last assertions. Compactness follows from the entry bounds. For a nonzero leaf tensor the endpoints are given by #result("7.8") and #result("A"), after normalizing total length. This leaves open whether the interval always has length zero.

For ordinary tensor spectra see #citekey("VZ") on contractibility over $CC$, #citekey("Zho") on paths over arbitrary fields and #citekey("Win") on contractibility over arbitrary fields. We use Winters's codimension formula for a single index, sharpen the dimension estimate for permutations and extend the compression argument to valuation rings. The path above stays at the same scale and has the same values on the prescribed subtree.

*An additional edge.* Start with finitely many vertices spanning a tree of length $W$, including the junctions. Let $f$ be the given log functional on these vertices. Attach an edge of length $b>0$ at $o$, with new endpoint $u$. Regard a tensor $T$ as a linear map on the coordinate lattice $V$ of covectors at $u$. Write $T|_D$ for the array on a basis of a direct summand $D subset.eq V$, moving that index to $o$ and keeping all old legs. With $r$ the rank at $u$, put for $T!=0$
$ q_k (T)&=inf_{"codim" D<k} f(T|_D), quad 1<=k<=r, \
 A(T)&=max_k (q_k (T)+b log k). $ <edge-quantile>
All summands here are over $O$. Every $q_k$ is finite since $D$ contains a vector with a unit among the first $r$ entries in Smith coordinates. In particular $q_k>=-s alpha_r$, with $alpha_r$ the largest finite Smith order of the map.

We will prove that the largest extension on these vertices has log value
$ g(T)=lim_(N arrow.r infinity) A(T^(⊠ N))\/N. $ <edge-extension>
Assign $-infinity$ at zero. For $b=0$ the maximum occurs at $k=1$, giving the original value with the leg at $o$. When $W=0$, Smith reduction gives $q_k=-s alpha_k$. Indeed any allowed $D$ meets the first $k$ directions in a primitive vector, and the last directions starting at $k$ attain the bound. Thus $exp(A\/b)=max_k k exp(-s alpha_k\/b)$. This lies between the sum of the exponentials divided by the harmonic number and the sum itself, so powers recover the matrix formula.

Write $w=W+b$. Define $B(T)$ to be the infimum over direct decompositions $V=limits(⊕)_i D_i$ into nonzero summands of
$ sum_i exp((f(T|_(D_i))+b log "rank" D_i)\/w). $
This upper bounds $exp(g'(T)\/w)$ for every extension $g'$ by supplying wires for the pieces and summing. It is submultiplicative by tensoring decompositions and subadditive for full direct sums by concatenation. As in #citekey("Win"), Section 4,
$ exp(A(T)\/w)<=B(T)<=2(1+floor(log_2 r)) exp(A(T)\/w). $
Indeed fix $k$. For $W>0$, after dividing each term by $exp((q_k+b log k)\/w)$ it dominates the minimum of $exp((f(T|_(D_i))-q_k)\/W)$ and $("rank" D_i)\/k$. Group by which ratio is smaller. If the total were less than one, the terms grouped by the rank ratio would have total rank less than $k$ and the others would have combined old value below $q_k$ by the sum bound. For $W=0$ the terms with value below $q_k$ still have combined value below it by the maximum rule, so the remaining terms have total rank at least $k$. Conversely choose near minimizers for $k=1,2,4,dots$ up to $r$. Take successive intersections starting with $V$ and ending by intersecting with the kernel. Split this flag integrally. The part at $k$ has rank at most $2k$ by the next codimension, and old log value at most $q_k$ up to the chosen error.

Thus the #link(<edge-extension>)[limit] exists by subadditivity of $log B$ on powers and bounds all extensions from above. It is monotone since one can pull back $D$ by the integral map on covectors, without increasing codimension. The upper product inequality holds by $B$. We prove the reverse and continuity next.

*Permutations of words.* Let $V$ have dimension $d$ over a field and let $cal(A)$ be the span of the slot permutations on $V^(⊗ N)$. We need the estimate of #citekey("Win"), Lemma 2. We sharpen its loss from $exp(O_d (sqrt(N) log(N+1)))$ to a polynomial. In particular the same improvement applies to the finite-power estimate in Section 5 of that paper.

#lemma("8.3", [A polynomial loss])[
There is $Lambda=(N+1)^(O_d (1))$ such that
$ (dim L)^2<=Lambda dim(cal(A)|_L) $
for every subspace $L$. The same holds for the dual action.
]

#proof[
First consider a nonzero vector supported on words using distinct letters in each of a given collection of disjoint columns partitioning the slots. If $lambda_i$ columns reach row $i$, the dimension of its permutation span is at least
$ M_lambda\/(N+1)^(O_d (1)), quad M_lambda=N! \/ product_i lambda_i!. $ <word-orbit>
No symmetry of the support is needed.

Fix an internal order on every column. With $m_h$ columns remaining at height $h$, let $c_h$ be the lexicographically least column of that height still occurring in the support. Order the requests $(h,j)$ for $1<=j<=m_h$ by increasing $j\/m_h$, breaking ties arbitrarily. Each requests one column equal to $c_h$. Take the longest initial list simultaneously realizable in one support word. Fix such a word and fix the indicated columns to their requested contents. Keep only the support words respecting these choices. Repeat on the remaining columns.

Each step fixes a nonempty set of columns. If the step leaves any, the least possible column at the height of the first unfulfilled request must strictly increase. Otherwise the list could have been extended. Since the possible columns form a fixed finite set and the minima can only increase, the number of steps is bounded in terms of $d$.

Read the steps in order. Within a step interleave the selected columns arbitrarily, respecting each internal order. The fixed letters always give the lexicographically first support word in this reading order. Indeed at the first disagreement the competing column was available at the start of that step and has the same preceding letters, so its first differing letter must be larger.

Suppose a step uses $l_h$ columns at height $h$ and $M=sum_h h l_h$ slots. Put $a_i=sum_(h>=i) l_h$. For each height use an array of $h$ rows and $l_h$ columns and require the reading order also to respect each row. Interleaving the standard tableaux for these arrays gives at least
$ frac(M!,product_h (l_h !)^h) (N+1)^(-O_d (1)) $
orders by the tableau bound in #result("5.4"). If $b_i$ occurrences of letter $i$ are used, any one resulting word has at most $(product_i b_i!)\/(product_h (l_h !)^h)$ such orders, by assigning occurrences to the constant rows. The sum of the largest $u$ counts is at most $sum_h l_h min(u,h)$ since letters in each column are distinct. Thus $a$ majorizes $b$ and $product_i b_i!<=product_i a_i!$. This step contributes at least $M!\/(product_i a_i!)$ distinct words up to a polynomial factor.

At each step $l_h=t m_h+O(1)$ for one common $t$, by the request order. Thus each row count is the same fraction of the remaining row count up to bounded error. Since the number of steps is bounded, each step uses a common fraction of the original row counts up to bounded errors. Stirling's formula now gives $M_lambda$ up to polynomial factors on multiplying the multinomials. Distinct first words give independent translates by triangularity, proving the #link(<word-orbit>)[orbit bound].

We recall how this changes the conclusion of #citekey("Win"), Lemma 2. Filter $L$ by the common kernels of the column alternators, processing one shape at a time in decreasing lexicographic order of column heights. At some shape the dimension drop is at least $dim L\/(N+1)^d$. On the space just before that drop the two straightening identities in the cited proof, equation (3), give the following facts. The alternators for increasing rows and columns suffice, at most $M_lambda$ maps. Each has rank polynomial in $N$ since its outputs are unchanged by exchanging equal-height columns and alternate internally.

Select maps successively nonzero on the previous joint kernel until obtaining the full drop. Their number $l$ is at least $dim L\/(N+1)^(O_d (1))$ and at most $M_lambda$. At each step evaluate on a vector of the previous kernel with nonzero new image. The earlier maps and all their left translates vanish there. The new translates therefore contribute at least the #link(<word-orbit>)[orbit bound] to the dimension of the restrictions. Summing and using $l M_lambda>=l^2$ proves the estimate. The dual basis is permuted in the same way.
]

*Compression with a valuation.* Choose $pi_0 in O$ of positive order and $H>=1$ integral. Let $R=O\/(pi_0^H)$. For trivial valuation use $R=K$, $H=1$. In this case omit the error term and replace the scaling factors $pi_0$ by one.

Let $X,Y$ be nonzero finite free $O$-modules with $Y=(O^d)^(⊗ N)$. Write $Lambda>=1$ for the polynomial bound of #result("8.3"). Over the residue field, for every subspace $L$ of the dual word space, the dimension of the space of restrictions to $L$ of linear combinations of position permutations is at least $(dim L)^2\/Lambda$.

#lemma("8.4", [Compression])[
For $t>0$ there is a direct summand $Q$ of $Y$ of codimension at most $4H Lambda t$, independent of $D$ for fixed $X,Y,H,t$ and scalar. For any direct summand $D$ of $X ⊗ Y$ of codimension $c$, there is a direct summand $P$ of $X$ of codimension at most $4 H c\/t$, with
$ pi_0^3(P ⊗ Q) subset.eq sum_(i=1)^h sigma_i D + pi_0^H(X ⊗ Y), $
for some permutations of the $N$ slots in $Y$, with $h=ceil(log_2 (4 H "rank"(X ⊗ Y)))$.
]

#proof[
We adapt Lemmas 3 and 4 of #citekey("Win"). Work over $R$, retaining the module names. Use finitely generated submodules throughout. Kernels, images and intersections stay finitely generated by Smith reduction. Use the additive length $ell$ given by sums of Smith lengths in units of $v(pi_0)$, with $ell(R)=H$. A cyclic direction generated by an entry of order $y$ in these units has length $H-y$. For the field case use dimension. Indeed for a submodule of $R^a$ take its preimage lattice in $O^a$. Length is $a H$ minus its determinant order in these units. The difference for nested modules is the sum of the relative Smith lengths and depends only on the quotient, by the minor ideals of a presentation. This gives additivity and the dimension formula. Double annihilators recover the module, again by Smith reduction.

Let $cal(A)$ be the $R$-span of the position permutations on $Y^*$, and let $m(L)$ be the length of its image on restriction to $L subset.eq Y^*$. We have
$ ell(L)^2<=4 H Lambda m(L). $
Indeed for $0<x<=H$ let $l_x$ count Smith lengths of $L$ at least $x$. In a Smith basis reduce the corresponding $l_x$ ambient basis vectors. By the dimension estimate we can choose at least $l_x^2\/Lambda$ actions independent there. Evaluation of their columns in these directions has a unit minor. Thus $m(L)>=x l_x^2\/Lambda$, since a combination vanishing on $L$ has every coefficient of order at least $x$ in the chosen units. Now integrate $l_x<=sqrt(Lambda m(L)\/x)$.

Put $epsilon=1\/"rank"(X ⊗ Y)$. Choose $Z subset.eq Y^*$ within $epsilon$ of the supremum of $t ell(Z)-m(Z)$ and with nonnegative objective. Then $ell(Z)<=4 H Lambda t$. For $cal(A)_0$ the actions vanishing on $Z$ we have for every $L$
$ ell(cal(A)_0|_L)=m(Z+L)-m(Z)>= t ell((Z+L)\/Z)-epsilon. $ <compression-ineq>
By Smith reduction there is a direct summand $Q$ of the stated codimension with $pi_0 Q$ annihilated by $Z$. Discard directions of length at least one.

For $c=0$ the claim is immediate. Otherwise let $L$ run uniformly over translates of the annihilator of $D$ in $X^* ⊗ Y^*$. There is an invariant submodule $B$ of length at most $2H c+1$ such that $pi_0$ times the intersection of $h$ translates lies in $B$. To see this, maximize up to arbitrarily small error
$ J(B)=bold(E) ell(B inter L)-ell(B)\/2. $
This is supermodular by the dimension formula. Summing all group translates of an approximate maximizer multiplies the error by at most the group order, by supermodularity. Thus choose an invariant $B$ within $1\/16$ of the supremum. Comparison with zero gives the length bound. For $d_B (U)=ell((B+U)\/B)$, comparison with $B+U$ gives
$ bold(E) d_B (U inter L)<=d_B (U)\/2+1\/16 $
by injecting into $((B+U) inter L)\/(B inter L)$. Starting at the whole module, choose the translates successively. After $h$ steps the remaining quotient has length less than one, proving the assertion.

View generators $b_i$ of $B$ as maps $X arrow.r Y^*$. Start at $X_0=X$ and intersect successively with $b_i^(-1) Z$, obtaining $X_i$. In the increasing sum of the $cal(A)_0 b_i$ inside $B$, restriction to $X_(i-1)$ kills all earlier terms. Hence by the #link(<compression-ineq>)[inequality] the length increases by at least $t ell(X_(i-1)\/X_i)-epsilon$. Summing gives
$ t ell(X\/X_"last") <= ell(B)+epsilon "rank"(X ⊗ Y), $
using a Smith generating list. A direct summand $P$ with $pi_0 P subset.eq X_"last"$ then has the required codimension. All direct summands chosen by Smith bases lift to $O$ by lifting the bases. Now $pi_0^2(P ⊗ Q)$ annihilates $B$. Taking annihilators of the intersection gives the claim.
]

#proof(of: [#result("8.2")])[
*Product and continuity.* Write $T_N=T^(⊠ N)$, and similarly for $U$. In #result("8.4") take $X,Y$ to be the covector lattices at $u$ of $U_N,T_N$. Put $C_N=32 H^2 Lambda$ with $H$ a sufficiently large constant times $N$ in the nontrivial case. Let $j,k$ realize the maxima for $U_N,T_N$. Apply the lemma with $t=k\/(8H Lambda)$ to any $D$ of codimension less than $ceil(j k\/C_N)$. Then $P,Q$ have codimensions less than $j,k$ respectively.

A permutation on $Y$ is realized on the tensor by permuting the corresponding copies of every other leg of $T_N$. Therefore each translated restriction has the same old value. The inclusion of the lemma supplies the restriction to $P ⊗ Q$, scaled by $pi_0^3$, by an ordinary sum of $h$ such restrictions and an error divisible by $pi_0^H$ in the input maps. Hence
$ q_j (U_N)+q_k (T_N)<= f((U_N ⊠ T_N)|_D)+O(log(N+1)). $ <power-lower>
Indeed the left terms are bounded below by minus $s N$ times the respective last Smith orders. The error has at most exponentially many entries of order at least $H v(pi_0)+N(nu(U)+nu(T))$. Its log value is therefore strictly below the expected lower bound even after the fixed scaling loss and the sum cost $W log(h+1)$, by the choice of $H$. This choice is uniform in $f$ and bounded lengths. There is no error in the trivial case.

Since $log C_N=O(log(N+1))$, we obtain
$ A(U_N ⊠ T_N)>= A(U_N)+ A(T_N)-O(log(N+1)). $
This proves multiplicativity in exponential form. Taking $U=T$ and summing the errors at $N,2N,4N,dots$ after division by the corresponding powers gives
$ abs(g(T)-A(T_N)\/N)=O(log(N+1)\/N). $
The other direction uses the upper bound by $B(T_N)$.

To see joint continuity, replace the infima by finitely many evaluations, following #citekey("Win"), Section 5. Use $X=O$ and for each $2<=l<=r^N$ take $Q_l$ from #result("8.4") for $t=8H l$. Its codimension is at most $C_N l$. For any $D$ of codimension less than $l$ we have $P=X$. Take $Q_1=Y$. Then
$ max_l ( f(T_N|_(Q_l))+b log l ) = A(T_N)+O(log(N+1)). $
Indeed the #link(<power-lower>)[same bound] gives $f(T_N|_(Q_l))<=q_l (T_N)+O(log(N+1))$, ignoring zero restrictions. Here too the error can be taken smaller than the uniform lower bound for $q_l$. In the other direction take $l=max(1,floor(k\/(2C_N)))$. The codimension of $Q_l$ is less than $k$, and $k\/l<=4 C_N$. These finite maxima divided by $N$ converge uniformly for bounded lengths, proving continuity in $f$ and $b$, including $b=0$.

*The sum rule.* For the full diagonal of size $m$ the value is $w log m$. Indeed in power $N$ take $k=ceil(m^N\/2)$. On each allowed summand we have at least $k$ coordinates independent on reduction. Keep just these labels at the old sites and apply an integral inverse at the moved index. This gives the old diagonal of size $k$. Thus $A$ is at least $w log k$ on this power. The opposite rate is immediate.

The upper sum inequality for $exp(g\/w)$ now follows by expanding the power of a full direct sum and using subadditivity and submultiplicativity of $B$. In detail, for every $epsilon>0$ one has $B(T_i)<=C (exp(g(T)\/w)+epsilon)^i$ uniformly in $i$, and similarly for $U$. Apply the binomial formula, take roots and send $epsilon$ to zero. Conversely project onto any one binomial class. The multiplicity is a full diagonal, so multiplicativity gives the largest binomial term as a lower bound, sufficient after taking roots.

Old values are unchanged since the new leg is then trivial. A wire of size $m$ on the new edge costs $b log m$ since after moving the leg every restriction in the #link(<edge-quantile>)[formula] has a unit entry at the single occupied site. The rank bound follows from the edge wires by #result("6.1"). Thus #result("7.5") with all vertices marked gives all local rules. This finishes the proof of the #link(<edge-extension>)[formula].

*The whole tree.* Attach the missing edges successively. The construction preserves order between old functionals by the infimum formula, so each successive largest extension is again largest over the initially prescribed values. Every resulting prescription extends to the whole metric tree, and two extensions agreeing on the original vertices agree everywhere by #result("7.5"). Consequently these largest extensions are compatible with subdivision. They define the largest extension over all sites. The value on each fixed array uses only finitely many steps. For zero lengths group coincident indices. The formula then agrees by the case $b=0$, and the finite evaluation bounds also hold at this boundary.

Finally let $S_t$ consist of points at distance at most $t$ from $S$. Restrict a given extension to $S_t$, then take the largest extension back to $J$. As $t$ decreases from the maximum distance to zero, these maps go from the identity to the constant map at the largest extension. They fix that extension throughout, and are nondecreasing by inclusion of the prescribed subtrees. For a fixed tensor include its sites in a subdivision. Between successive distances of vertices the same edges are involved, with moving endpoints and varying lengths. Evaluations on the prescribed side vary continuously even as the functional varies, since moving an index of size $m$ changes its value by at most the distance times $log m$ by wires. The finite extension formula gives joint continuity on each interval and at its endpoints. The two descriptions at an endpoint coincide by deleting zero edges.
]

== Both endpoints by integral comparisons

Take a finite subdivision with vertex set $V$, including a subdivision of the prescribed subtree $S$ in #result("8.2"). Write $f$ for the prescribed functional, $W>0$ for the total length and $F=exp(g\/W)$ for an extension $g$ in exponential form. Work with the primitive semiring of #result("2.4") on $V$. Write $A prec.eq B$ when $A$ is obtained from $B$ by integral maps.

Use the unital subsemiring $cal(R)$ generated by
+ the size-two wires across the edges outside $S$, valued at $2^(w_e\/W)$,
+ $1 ⊕_V X$ for every integral array on $S$ at the given vertices, valued at $1+exp(f(X)\/W)$.

Write $a$ for these values extended by addition and multiplication. They are well defined by #result("8.2"). If $S$ is a single point we need just the wires and, for nontrivial valuation, one $1 ⊕_V pi_0$ with $v(pi_0)>0$. Indeed the value of this last array determines the scalar rule by comparing powers as in #result("2.4").

#cor("8.5", [Comparison with wires])[
For a primitive tensor $T$ on $V$, the possible $F(T)$ form exactly the interval with endpoints
$ sup_(B prec.eq T^(⊠ N) ⊠ A) (a(B)\/a(A))^(1\/N), quad
 inf_(T^(⊠ N) ⊠ A prec.eq B) (a(B)\/a(A))^(1\/N), $
where $A,B$ run over nonzero elements of $cal(R)$ and $N>=1$. For a general nonzero tensor divide off a scalar of least entry order and restore the scalar factor afterwards.
]
#proof[
The spectral points on the primitive semiring agreeing with $a$ on $cal(R)$ give precisely the extensions on $V$. Indeed restore integral and fractional arrays by #result("2.4"). The prescribed values fix the old functional and all edge wires, hence imply the rank bound of #result("6.1"). Apply #result("7.5") on all vertices. By #result("8.2") the range is an interval. Monotonicity gives one bound on each endpoint.

Let $l$ be positive and strictly below the minimum. On the compact primitive spectrum take a neighborhood of the prescribed fiber where $psi(T)>l$, given by constraints on finitely many coordinates $x_i=psi(X_i)$ for nonzero $X_i in cal(R)$ with targets $u_i=a(X_i)$. The function
$ product_i frac(4 u_i x_i,(u_i+x_i)^2) $
is one on the fiber, at most one everywhere and uniformly below one off that neighborhood. Since $psi(T)>=1$, multiply $l$ by a sufficiently high power of this function to obtain a strict lower bound for $psi(T)$ everywhere. Approximate the positive constants in numerator and denominator by positive rationals and clear denominators. The bound still holds by compactness and has the form $psi(B)\/psi(A)$ with $a(B)\/a(A)$ arbitrarily close to $l$.

By the comparison theorem used in #result("7.8"), $B^(⊠ N)$ restricts from $exp(o(N))$ copies of $(T ⊠ A)^(⊠ N)$ for large $N$. Absorb these copies into $A^(⊠ N)$ by a full direct sum. Taking roots proves the supremum formula. For a number above the maximum divide it by the same high power, using boundedness of $psi(T)$, and reverse the comparison.
]

== Logarithmic error in the partition formula

The averaging step also improves the convergence in #result("6.2"). We give the argument separately since that theorem works for arbitrary trees and residue characteristics without any group representation estimates.

#prop("8.6", [Finite powers])[
The error on both sides of the partition formula in #result("6.2") is $O(log(N+1))$ before division by $N$ if the field has characteristic zero, with arbitrary residue characteristic. The same holds in every characteristic for a star, allowing an index at the center. The constants are uniform in the shifts.
]

#proof[
Use $T_N=T^(⊠ N)$. For $w>0$ with $w dot xi=1$ let $(p,c)$ maximize the #link(<entropy>)[entropy formula]. Write $M_e=exp(N H(p_e))$. We claim that for constants $C,L$ independent of $w$ and $s$,
$ T_N=E+sum_e Y_e, quad nu(E)>N c+C log(N+1) quad ==> quad
 n_e (Y_e)>= M_e\/(N+1)^L " on some edge". $ <sharp-target>
This suffices. In the lower estimate of #result("6.2") truncate the Smith lists at $N c+C log(N+1)$ and use the same choice of lengths. This replaces the square-root error by the stated one.

*Removing summands.* Pass to a valued extension realizing the optimum and containing $pi_0$ of order one, adjoining a Gauss variable if necessary. Use the ring and length of #result("8.4"). The order $c$ is bounded uniformly by the finite list in #result("3.3"). Choose $H$ a sufficiently large integral multiple of $N$ so that $N nu(T)+H>N c+C log(N+1)$.

Work on the covectors, from the leaves toward a root. At each step merge a current leaf into its parent. Its covector module $V$ is free, stable under simultaneous slot permutations, and has rank at most exponential in $N$. The current tensor on the left is the restriction of $T_N$ multiplied by one $pi_0$ per previous step and remains invariant. The remaining ranks are at most the original ranks times a polynomial in $N$, and the error still has order greater than $N c+C log(N+1)$. These conditions hold initially.

Let $D subset.eq V$ be the kernel at this leaf of its assigned summand on the right, of codimension $r$. By the invariant submodule argument of #result("8.4") there is an invariant $B subset.eq V^* \/ pi_0^H V^*$ of length at most $2H r+1$ containing $pi_0$ times the intersection of $O(log(2 H "rank" V))$ translates of the annihilator of $D$ modulo $pi_0^H$. Use $B=0$ when $r=0$. Take $U subset.eq V$ to be the inverse image of $B^perp$. By double annihilation
$ pi_0 U subset.eq sum_j sigma_j D + pi_0^H V. $

Restrict the tensor to $U$ and multiply by $pi_0$. Lift the displayed inclusion to maps on a basis of $U$. For a contribution landing in $sigma_j D$, move $sigma_j$ inversely to all remaining vertices by invariance of the left side, then use the current decomposition. This kills the assigned summand. The other summands have incurred only local maps, so their ranks on the remaining cuts increase at most by the number of translates on summing. The last term of the inclusion contributes an error of the allowed order. Merge $U$ with the parent's covector module. This proves the induction since the number of steps is fixed. At the root the entire restricted and scaled tensor has order greater than $N c+C log(N+1)$.

*Characteristic zero.* Take a product of the forms of #result("3.3") of degree $N$ with average shape $p+O(1\/N)$ and order $N c+O(1)$ at $T$. Round each allocation down to a multiple of its degree and fill the bounded remainder with a nonzero coordinate. Polarization costs $O(log(N+1))$ in order. Indeed the denominators divide multinomial coefficients in a fixed number of letters, so this follows from the factorial digit formula.

On the child side of each edge use the isotypic projections $R_lambda$ for the slot permutations. They commute. By the Schur–Weyl argument of #result("15.1"), a contributing tuple must have each $lambda_e\/N$ majorized by the corresponding average shape. Indeed such a component gives a nonzero network coefficient with those counts, and each exterior factor uses distinct letters. For some contributing tuple the joint projection of $T_N$ has order at most $N c+O(log(N+1))$, by summing the polarized evaluations. By #result("5.4") its irreducible dimensions satisfy
$ f_(lambda_e)>= M_e\/(N+1)^(O(1)), $
using Schur concavity and the $O(log(N+1)\/N)$ modulus of entropy for an $O(1\/N)$ change in the probabilities.

*Matrix units on invariant lattices.* For a full word space of fixed alphabet size $d$, the entries of $R_lambda$ have order at least $-O_d (log(N+1))$ by the unitary average in #result("16.2"), with the valuation fixed. We need this bound in the span of the permutations over $O$, since the lattices change as the leaves are removed.

In fact that span is saturated in the endomorphisms. Use the notation of Section 14. For each shape $lambda$ with at most $d$ rows, take the $f_lambda^2$ two-sided translates of the signed column sum $C_lambda$ indexed by pairs of standard tableaux. On the words of counts $lambda$ their matrices are the outer products of the two corresponding polytabloids. They are independent after reduction by the unit triangular minor. Other shapes can act there only if they dominate $lambda$. Thus the whole list is independent after reduction, by testing the shapes in decreasing dominance order. Its size is the dimension of the permutation span in characteristic zero, by the decomposition into Specht modules. This proves saturation by a unit minor.

Let $P$ have columns the standard polytabloids on the words of counts $lambda$, and let $G=P^"T" P$. On these words $R_lambda=P G^(-1) P^"T"$ by the multiplicity-one assertion in #result("16.2"). An integral left inverse of $P$ therefore gives the same order bound for $G^(-1)$. Project the two-sided translates to the $lambda$ block by $R_lambda$. On the standard basis indexed by tableaux they are the matrix units times $G$ on the right. Taking combinations with $G^(-1)$ gives the matrix units $E_(i j)$ on that block, zero elsewhere. Thus for one integer $b=O(log(N+1))$ all $pi_0^b E_(i j)$ belong to the integral permutation span.

Suppose all ranks violate the #link(<sharp-target>)[claim] for sufficiently large $L$. Since $H$ and the rank increases are polynomially bounded, $ell(B)<f_lambda$ at each removal for the selected shape. The operators $pi_0^b E_(i j)$ act on $V$ since this is an invariant submodule of the full word lattice. For $x in V$ and a lift $y$ of an element of $B$, pair
$ pi_0^b E_(j i) x quad "with" quad pi_0^b E_(i k)^"T" y quad (1<=j,k<=f_lambda). $
For fixed $i$ the pairing matrix is scalar with entry $pi_0^(2b) y(E_(i i) x)$. The second family reduces into $B$ by invariance. If the scalar had order below $H-1$, evaluation on the first family would give an image of $B$ of length at least $f_lambda$, a contradiction. Summing over $i$ gives $pi_0^(2b+1) R_lambda V subset.eq U$.

Apply these scaled projections to arbitrary physical covectors from the leaves inward. All prior restrictions are invariant under the slot permutations used at the next step. At the root the joint projection of $T_N$, including the scaling and one additional $pi_0$ per edge, has order greater than $N c+C log(N+1)$. The total scaling costs only $O(log(N+1))$, contradicting the choice of shapes for sufficiently large $C$.

*Stars in arbitrary residue characteristic.* Root at the center. As in #result("7.7") remove the leaf maps by integral left inverses. The remaining tensor has the form $(limits(⨂)_e D_e) Z$, with a primitive center and Smith diagonals. Write $alpha_e$ for the orders on edge $e$. We give a test of order *at most* $N c$ independent of the scale, even if the individual orders are unbounded.

Fix the flags and ties. The feasible lists of #result("4.3") with those ties, allowing extra ties and zeros, form a rational polytope from finitely many support inequalities. Only finitely many such polytopes occur. At each vertex $r$ of this polytope use #result("5.2") on $overline(Z)$, restricting to the positive prefix on each leg. Indeed every distribution realizing the lists gives zero mass to the omitted letters. The required multiples and exceptional slot bounds depend only on the format and rational lists by #result("3.1") and #result("5.3"). In each allowed degree $D$ lift the test by the same determinants and coordinates. Its evaluation on $T_D$ has order exactly
$ D c_r=D sum_e r_e dot alpha_e, $
since the complete letter counts are exact and the evaluation on the reduction of the center is nonzero. In particular $c_r>=nu(T)$.

Mix the vertices to give $p$. Round each allocation of copies down to the required multiple and use a minimum-order coordinate on each remaining copy. The combined order is at most $N c$ since the average of $c_r$ is $c$. On each leg we used prefix determinants of row counts $N p_(e j)+O(1)$ and boundedly many exceptional letters.

Each resulting leg covector multiplied by $pi_0$ belongs to the corresponding $U$ if the cut ranks violate the claim. Indeed suppose it pairs with a vector of $B$ to order less than $H-1$. As in #result("5.4"), fix the exceptional letters, project to the specified counts and alternate in the columns. The result is the product of alternating columns times that pairing. The projected module is stable under permutations of the ordinary slots. The resulting translates give length at least $M_e\/(N+1)^(O(1))$, a contradiction. Thus the final estimate at the root again contradicts the evaluation, proving the claim.
]

== Finite symmetry on the tree

For a class of tensors we can compute all three variational problems of Section 6 directly from one copy, with logarithmic error in every characteristic. We use the decomposition of symmetric tensors by representations on internal edges, familiar in tensor networks #citekey("SPV").

Let a finite group $G$ act by integral automorphisms on each physical space, fixing $T!=0$ under the diagonal action. Assume $abs(G)$ is a unit and $K$ splits $G$. Root the tree. For a simple representation $rho$ write $d_rho=dim rho$. On the sites below edge $e$ let $P_(e rho)$ project to the $rho$-isotypic part. These projectors commute across edges. Indeed a projector on a smaller set commutes with the diagonal action on a larger set. They are integral, as are the matrix units for every simple block. Choose stable lattices in the simple representations by taking spans of finite orbits of bases. In the split group algebra the coefficient at $g$ of a tuple of matrices $A_rho$ is
$ frac(1,abs(G)) sum_rho d_rho "tr"(rho(g^(-1)) A_rho), $
by the trace in the regular representation. This proves integrality.

For an assignment $lambda=(rho_e)_e$ put $T_lambda=(product_e P_(e rho_e)) T$. Keep just the assignments with nonzero result. Given a law $p$ on them, write $p_e$ for its marginal on edge $e$ and put
$ c(p)=sum_lambda p_lambda nu(T_lambda), quad
 h_e (p)=H(p_e)+sum_rho p_e (rho) log d_rho. $
In particular $min_p c(p)=nu(T)$ by the integral projections.

#theorem("8.7", [Multiplicity-free cuts])[
Suppose on every edge the image of the flattening on the child side is multiplicity-free as a $G$-module. Then
$ Pi_(w,s)(T)&=max_p (sum_e w_e h_e (p)-s c(p)), \
 G_b (a)&=max_(c(p)<=b) min_e (a_e+h_e (p)\/xi_e), \
 P_(s,xi)(T;a)&=max_p (min_e (a_e+h_e (p)\/xi_e)-s c(p)). $
The logarithms of the costs at power $N$ in #result("6.2") and #result("6.5") differ from $N$ times their rates by $O(log(N+1))$, uniformly in the shifts and the admissible budget. Without multiplicity-freeness the right sides are still lower bounds.
]

#proof[
*Upper bound at precision $b$.* At power $N$ the joint assignments are words. For each of empirical law $p$ with $c(p)<=b$ record its word of simple labels on one edge minimizing $a_e+h_e (p)\/xi_e$. Cover the assignments with these records. In any order of the records, take the projection for that word on that edge with all earlier projections removed, by multiplying by their complementary projectors. Apply these products to the tensor power. The residual has order greater than $N b$ since it is a sum of joint components of those orders.

Each resulting term has rank on its assigned edge at most the product of the dimensions in its word. Before the exclusions this follows by multiplicity-freeness. A projector on another edge can act on just one side of this cut. For an ancestor use the projector to the dual representation on the complementary sites, which agrees on invariant tensors by duality. All intermediate tensors are invariant. Thus removing earlier projections does not increase the rank. For one empirical law the sum of these rank bounds on the selected edge is at most $exp(N h_e (p))$, by the multinomial bound. There are polynomially many empirical laws. Grouping terms gives the upper estimate.

*One word forces a large rank.* Fix a word of joint assignments with empirical law $p$. Suppose
$ T^(⊠ N)=E+sum_e Y_e, quad nu(E)>N c(p). $
We claim that some $n_e (Y_e)$ is at least $exp(N h_e (p))\/(N+1)^L$ with $L$ independent of the word. No multiplicity hypothesis is needed here.

Use the removal argument of #result("8.6") with the finite group generated by independent $G$-actions on the $N$ slots and the simultaneous slot permutations. On each edge retain the projector onto *all* words of marginal type $p_e$. This projector is central for that action on the child side. The projectors still commute, and all earlier restrictions are stable under the actions used at subsequent steps.

Here are the precision and dimension details. Pass to a valued extension with a scalar $pi_0$ of order $1+N(c(p)-nu(T))$ and take $H=4$ in #result("8.4"). At a removal, on the current free covector module $V$, form the invariant obstruction $B subset.eq V^* \/ pi_0^4 V^*$ of length at most $8r+1$, where $r$ is the current assigned rank. Use $B=0$ for rank zero. This part of #result("8.4") uses only finiteness of the group. No division by $N!$ is involved. If $U$ is the inverse image of its annihilator, $pi_0 U$ lies in the sum of $O(log(2 "rank" V))$ translates of the kernel of the assigned summand modulo $pi_0^4 V$.

On $V$ use the transpose of the desired type projector. If $pi_0$ times its image is not in $U$, the corresponding component of $B$ has an entry of order less than $3v(pi_0)$. Project further to a single word of that type and one diagonal matrix unit of the product representation with this property. Applying the matrix units that move this diagonal position to each position in its block gives copies of length greater than one, and permuting the slots gives them on every word of that type. These copies are independent by the orthogonal idempotents, and their number is
$ frac(N!,product_rho (N p_e (rho))!) product_rho d_rho^(N p_e (rho))
   >= exp(N h_e (p))\/(N+1)^(O(1)). $
This contradicts the length bound if all original ranks violate the claim for sufficiently large $L$. As in #result("8.6") rank increases at the finitely many earlier steps are at most polynomial.

Thus restrict to the projected module and multiply by $pi_0^2$ at each step. As in the removal argument, each translate kills the assigned summand after moving the inverse action to the remaining sites. After $j$ removals the error has order greater than $N c(p)+2j v(pi_0)$. Indeed a new remainder contributes at order at least $N nu(T)+(2j+4)v(pi_0)$ in going from $j$ to $j+1$. At the end cancel the scalings. The jointly projected tensor has order greater than $N c(p)$. Applying the integral projections to the original specified word gives a component of order exactly $N c(p)$, a contradiction.

*Passing to the rates.* Round the optimizing masses times $N$ down and fill the bounded remainder with a label assignment of least order. The cost does not increase and each entropy changes by $O(log(N+1)\/N)$. This proves the precision lower bound. For the Smith cost truncate each summand at order $N c(p)$ for the rounded law. The same rank estimate for the retained terms gives the third lower bound with logarithmic error.

The inverse formula of #result("6.5") now gives the first assertion. For a fixed law use $b=c(p)$ and $a_e=-h_e (p)\/xi_e$, normalizing $w dot xi=1$. The reverse bound follows by averaging with weights $w_e xi_e$ when the precision formula is exact. Similarly the supremum of $G_b (a)-s b$ over $b$ gives the Smith rate by #result("6.5") and its proof. The upper error for that rate is already in #result("6.2").
]

*Three representations on an internal edge.* Let $6$ be a unit and take the standard two-dimensional representation $V$ of $S_3$, with its sum-zero lattice. Its tensor square is the sum of the trivial, sign and standard representations. Use the invariant pairing, the alternating square and coordinatewise multiplication followed by projection to $V$. These three nonzero equivariant maps give the decomposition by dimensions.

Let a map on $V ⊗ V$ act on these summands by nonzero scalars of orders $a,b,c$. Give the four legs separate leaves, with total pendant length $u$ and with an internal edge of length $w$ separating inputs from outputs. The four outer representations are simple. The integral projectors on the internal edge have minimum entry order zero by idempotence. Hence #result("8.7") gives
$ Pi=u log 2+w log(exp(-s a\/w)+exp(-s b\/w)+2 exp(-s c\/w)). $

*Graded arrays.* Give each physical coordinate a degree in $ZZ^d$ and require every supported entry to have total degree zero. Across each cut separate the rows and columns by opposite degrees. If every such block has rank at most one, use #result("8.7") with the edge labels equal to the degrees on the child sides and $d_rho=1$. Indeed reduce the degrees modulo a prime different from the residue characteristic and large enough to separate all these finite lists. Over an extension use the corresponding diagonal characters of a product of cyclic groups. The projections are just coordinate selections, so the upper bounds work over the ground field itself.

In this case the exact cut ranks also have a description at every power. For stars with injective degrees compare the antichain bound of #citekey("TS"), Proposition 4.

#cor("8.8", [Cover by degrees])[
Under the graded block hypothesis, $T=sum_e Y_e$ with $n_e (Y_e)<=r_e$ is possible exactly when one can cover the supported entries of $T$ by selecting at most $r_e$ degrees on each edge. The assertion holds for every power, using words of degrees.
]
#proof[
Selecting blocks and excluding earlier selections gives the decomposition by the upper-bound argument of #result("8.7"). For the converse root the tree and order the degrees lexicographically. Starting at the leaves, maintain covectors indexed by surviving physical tuples on a subtree. Each is its coordinate covector plus terms of strictly larger total degree on that subtree. It kills all assigned summands below, in the sense of partial contraction.

At the next vertex take products of the child lists with the physical coordinate covectors. Evaluate them on a basis of the child-side image of the new assigned summand. Scan the resulting vectors in decreasing degree order, keeping independent pivots. Select all pivot degrees and discard their tuples. There are at most $r_e$ such degrees. For any remaining tuple subtract a combination of earlier pivots to kill the new image. All corrections have strictly larger degree and the earlier annihilations persist. At the root an uncovered supported tuple would give a covector killing the whole sum but reading the original nonzero entry, since all corrections have strictly positive total degree.
]

The condition on the group order in #result("8.7") cannot simply be dropped for finite gradings. Over $QQ_2$ consider the array on three bits supported on even parity with coefficient one at each such entry. The sign characters of the group of order two give two simple labels per edge. They would predict log rate $log 2$ on the star at budget zero, unit exponents and zero shifts. But on reduction, in the basis $u=e_0+e_1$, $v=e_0$, the tensor is the sum of the three placements of $v ⊗ u ⊗ u$. This has an integer grading by giving $v$ degree one, $u$ degree zero and subtracting one on one whole leg. The endpoint argument of #result("6.5") and the graded formula give $H(1\/3,2\/3)$, by symmetry of the three terms.

== From integral covers to stable rank <stable-rank>

We remove the grading by allowing the internal bases to vary. This gives a finite-power interpretation of the common targets of #result("6.4").

Use a tree with $m>=2$ edges, $T!=0$, prices $l_e>0$ and a budget $b>=nu(T)$. In a minimal representation $C$ with identity pairings, a configuration chooses a physical coordinate at each vertex and one letter per edge, with all selected vertex entries nonzero. Its order is the sum of their orders. Marking a letter on edge $e$ costs $l_e$. A cover meets every configuration of order at most $b$.

#theorem("8.9", [Covers at prescribed precision])[
Over the given field there is a decomposition
$ T=E+sum_e Y_e, quad nu(E)>b, quad n_e (Y_e)<=r_e $
if and only if some $C$ admits a cover with at most $r_e$ marks on each edge. This holds also for exact decomposition by covering all configurations.

Let $R$ be the least total price and $F$ the minimum fractional price, again minimizing over $C$. Fractional marks are nonnegative and must sum to at least one on each required configuration. Then
$ F<=R<=frac(m,2) F. $
At trivial valuation on a star with just the leaves occupied over a perfect field, $F$ is Derksen's weighted $G$-stable rank. The factor $m\/2$ is sharp even on such stars.
]

#proof[
*From marks to ranks.* Group the configurations by the first marked edge they use, in a fixed ordering. Each mark contributes rank at most one on that edge. Excluding earlier marks just deletes letters on one side or the other. The remaining terms give the allowed error.

*Selecting bases.* Root the tree and use any minimal representation over the field. Work from the leaves to the root. At each processed edge keep a list of outgoing basis vectors realized by integral physical covectors on the child subtree killing all assigned summands there, including the outgoing one. We require every nonzero configuration below avoiding the marks to end at a retained letter and to have nonnegative order.

At a vertex other than the root take products of the retained child covectors and the physical coordinate covectors. Their integral combinations still kill the earlier summands. Contraction into the outgoing space has image a free module $L$, possibly of smaller rank. Requiring annihilation also of the column space of the new summand imposes at most $r_e$ linear equations on the coefficients. The integral kernel is a direct summand by Smith reduction. Writing $L'$ for its image, the quotient $L\/L'$ therefore has at most $r_e$ generators.

Choose a Smith basis of $L$ for $L'$ and complete it to a field basis, changing the opposite incidence dually. Mark the basis vectors of $L$ missing from $L'$ and retain all others in $L$, with their realizing covectors. The entries of the vertex on retained child letters lie in $L$, so the requirement holds, including the exclusion of the extra coordinates outside its span. At the root each resulting entry is a contraction of $E$ by an integral covector. This proves the covering assertion and works with $E=0$ for exact decomposition.

*Rounding.* Use the partite cover bound of Lovász, see #citekey("AHK") and #citekey("Der"), Proposition 4.9. Choose random thresholds of sum one, each uniform on $[0,2\/m]$. Before scaling by $2\/m$ take pairs $u,1-u$ with uniform $u$ on $[0,1]$. For odd $m$ use also a randomly permuted triple $v,v+1\/2,1-2v$ with $v$ uniform on $[0,1\/2]$. Mark letters meeting threshold. The expected price is at most $m F\/2$.

*Stars.* In a minimal representation the leaf vectors are independent. Thus one covers precisely the support of the center in arbitrary bases of the leaf images. This gives the stable rank by #citekey("Der"), Sections 2 and 4, and #citekey("Ba"), formula (10), including removal of unused coordinates.

For sharpness let $m>=3$, $n=m d$ and assign to the $n$ letters on each leg the scores $1,dots,2d$ and $n-2d$ zeros. Allow entries of total score at least $n$. Dividing scores by $n$ gives fractional cost $2d+1$ at unit prices. We show that tensors on this support can have slice rank $n-o(n)$ even over an algebraic closure.

Over an algebraically closed field choose $h=o(n)$ integral with $h^m>m n^2$. For any subspaces on the legs of total dimension at most $n-m h$, project to the quotients. On leg $i$ of discarded dimension $r_i$ select $h$ independent images among the first $r_i+h$ letters in decreasing score order. Every selected tuple is allowed since its score is at least $sum_i (2d-r_i-h)>=n$. Thus vanishing on the quotient imposes at least $h^m$ independent linear conditions on the array. The subspaces have at most $m n^2$ parameters, so a generic array avoids vanishing by the dimension bound on this incidence variety. A slice decomposition of the indicated size would give such vanishing. Let $d$ grow. For $m=2$ the bounds coincide.
]

== Two fractional problems

Work over the algebraic closure with extended valuation. In the dual program for $F$ one maximizes mass on configurations of order at most $b$, with load at most $l_e$ at each letter on $e$, then minimizes over $C$. Let $S$ denote the analogous value allowing all configurations with *average* order at most $b$, taking the infimum over $C$.

#cor("8.10", [Common targets and fractional covers])[
With $cal(P)_T$ from #result("3.3"),
$ F<=S=max_((p,c) in cal(P)_T, c<=b) min_e frac(l_e,p_(e 1)). $
At trivial valuation $F=S$. On $T^(⊠ N)$ take prices $exp(N a_e)$ and budget $N b$. For $xi_e=1$ both normalized log prices tend to $G_b (a)$ of #result("6.5"). For either price the limit is also the supremum over $N$.
]
#proof[
At mass $u>0$ divide by $u$ to ask for probability laws with each edge probability bounded by $l_e\/u$. Compatible vertex laws glue to a configuration law by sampling at the root and then conditionally on each incoming letter. The cap on an edge means majorization by the list filled to the cap from the first coordinate on, with a possible final remainder. A cap below the reciprocal dimension is infeasible. Thus #result("6.4") gives the formula provided we may test the laws over the algebraic closure alone.

For nontrivial valuation a failure of feasibility in #result("6.4") gives an integral representation with $sum_e p_e dot alpha(D_e)>b$ for the prescribed cap lists. Approximate the Smith prefixes from below in the divisible hull of the ground value group and use quantifier elimination as in #result("6.1"). This gives the same strict inequality over the algebraic closure.

For trivial valuation start in fixed minimal coordinates over the ground field. Factor the incidence changes giving a violating integral representation into integral invertible, diagonal of orders $q$ and integral invertible factors. Discard the outer factors. Reduce the inner ones, obtaining new vertex tensors and perfect edge pairings over the residue field. At each vertex every supported entry has total $q$-weight nonnegative by integrality after scaling.

On each edge split the two weight filtrations in paired dual bases, using annihilators for the opposite filtration. The vertex inequalities persist by filtration invariance. Write $z_j$ for the sums of paired weights. The sum of the largest $h$ values of $z$ is at most $-sigma_h (D_e)$. Indeed the corresponding paired wedge is nonzero on reduction, so some nonzero minor in the original reduced bases has row and column weight sum at least this large, by expanding the filtered wedges. In the lifted pairing its order after inverse diagonal scaling is the negative of that sum. Thus for any matching laws within the caps the total expected weight is at most $-sum_e p_e dot alpha(D_e)<0$, by summation by parts. This contradicts the vertex inequalities. The same support pattern with identity pairings is realized over the algebraic closure by the weak Nullstellensatz. Here the two fractional problems coincide.

Finally $-log p_(e 1)<=H(p_e)$. Thus #result("6.4") and its sum formula bound $log S$ on the indicated power by $N G_b (a)$. The lower bound follows from #result("8.9") and #result("6.5") over the algebraic closure.

]

The difference at finite precision can be large. For a matrix with orders $0,1,dots,1$ of size $n$, subdivide its edge in two and use unit prices and $b=1-1\/n$. The rank cost is one so $F=1$, whereas the uniform lists give $S=n$.

*Simultaneous min-entropies.* In particular #result("6.4") has the following equivalent formulation. Write $T_N=T^(⊠ N)$. Then $(h,b) in cal(D)_T$ exactly when for every $N$ there is $(p,c) in cal(P)_(T_N)$ with
$ c<=N b, quad -log p_(e 1)>=N h_e-O(sqrt(N)) quad "on every edge". $
Indeed take $a_e=-h_e$. The precision rate is nonnegative, so #result("6.5") and #result("8.9") give $log S>=-O(sqrt(N))$ at these prices on powers. Apply #result("8.10"). Conversely use the entropy upper bound on min-entropy and the sum formula. The same argument gives logarithmic loss whenever #result("6.5") does. Thus replacing all entropies in #result("3.3") by min-entropies and regularizing on powers recovers $Pi$.

== Generic slices and a single Koszul flattening <one-koszul>

In #result("7.1") the maximum ranges over exponentially many exterior degrees. For three sites on a line each degree separately measures a prescribed rank problem. This also gives smaller matrices for computing the line profile.

Use the notation $A,C,D,q,m,N,d_k,h,H_m,r_k$ of #result("7.1"), with all fixed legs at $A,C$. Put $Z=T^(⊠ m)$, $rho(M)=sum_j exp(-s alpha_j (M)\/D)$ and
$ B_lambda (Z)=inf_(Z=Y+Y') (lambda rho(M_A (Y))+rho(M_C (Y'))), $
using the cuts at the two ends. Allow valued extensions in this infimum.

At trivial valuation $B_1$ is the noncommutative rank of the matrix of linear forms defined by the slices of $Z$, while the generic linear combination has the commutative rank. See Christandl, Lysikov and Zuiddam #citekey("CLZ"), Section 1.4, for the classical factor two and the asymptotic comparison. We use unequal prices and measure all Smith orders.

Write the $N$ slices as matrices $Z_i$ from the dual at $A$ to the space at $C$. Over the rational function field in an $N$ by $N$ Gauss matrix $(z_(i j))$ of entry orders zero, use the horizontal concatenation
$ L_l=[sum_i z_(i j) Z_i]_(j=1)^l, quad 1<=l<=N. $ Put
$ P(r)=min_(0<=u<=1)(h(u D)\/D+u r). $

#theorem("8.11", [Two matrix estimates])[
For $1<=l<=N$,
$ frac(1,2) B_l (Z)<=rho(L_l)<=B_l (Z). $

For $0<=k<N$ set $lambda=d_(k+1)\/d_k$, so $r_k=(log lambda)\/m$. Then
$ frac(1,4) B_lambda (Z)<= frac(rho(cal(K)_(m,k)(T)),d_k)<=B_lambda (Z). $
Uniformly in $l,k$ over any valued field,
$ frac(1,m) log rho(L_l)&=P((log l)\/m)+O(log(m+1)\/m), \
frac(1,m) log frac(rho(cal(K)_(m,k)(T)),d_k)&=P(r_k)+O(log(m+1)\/m). $
In particular $0<=h(x)-H_m (x)<=O(log(m+1)\/m)$ uniformly on this segment.
]

#proof[
The upper bounds follow from subadditivity of $rho$ and integral contraction. We may adjoin the Gauss variables over any field of decomposition without changing the Smith orders of $L_l$. For $L_l$, a summand charged at $A$ needs at most $l$ copies of the flattening, and one charged at $C$ needs one. For a Koszul flattening, on the first summand supply the flattening on $A$ and an identity of size $d_(k+1)$, then perform the exterior contraction at $C$. On the second use $d_k$ and contract at $A$. By exterior duality exchanging the two ends transposes the matrix up to signed permutations and replaces $k$ by $N-1-k$, interchanging the two binomial coefficients. Both sides of the comparison scale by $1\/lambda$. Hence take $lambda>=1$.

*Generic columns.* We claim $B_lambda (Z)<=(1+lambda\/l)rho(L_l)$ for every $lambda>0$, giving the lower bound for the slice matrix at $lambda=l$.

Take an integral invertible basis $(v_a)$ of the source of $L_l$ giving Smith columns, of orders $b_a=nu(L_l v_a)$ including infinity. Partition the basis among the $l$ blocks so that in each block the projections of the assigned vectors are an integral basis. This is possible by expanding the unit determinant along the row blocks. Choose a block $j$ whose assigned set $J$ has
$ sum_(a in J) exp(-s b_a\/D)<=rho(L_l)\/l. $
For $a in J$ and projection $P_j$ onto that block,
$ Z_i P_j v_a=partial_(z_(i j))(L_l v_a)-L_l partial_(z_(i j)) v_a. $
Gauss differentiation cannot decrease order, by the quotient rule. The first terms give a tensor whose flattening at $A$ factors through the diagonal of orders $b_a$ for $a in J$, followed by integral maps, using zero at infinity. The second give one whose flattening at $C$ factors through $L_l$ by an integral map. The outer basis change at $A$ is integral invertible, proving the claim.

*Triangular blocks.* Change the slices by the full Gauss matrix. This preserves all Smith orders of the Koszul matrix by functoriality of exterior powers. Index its row blocks by $k$-subsets $J$ of $[N]$ in lexicographic order. Assign each column block to the row obtained by deleting its smallest letter. All other incident rows are earlier. Thus the diagonal block at $J$ is $L_l$ up to signs, with $l=min J-1$ or $l=N$ for the empty set. Allow $L_0$ of cost zero.

The total matrix has $rho$ at least the sum of these block costs. Indeed any collection of minors, one per diagonal block, multiplies to a minor of the full matrix by triangularity. Apply #result("2.2") to the merged Smith lists. For uniform $J$ the gap $l$ is the first part of a uniform weak composition of $N-k$ into $k+1$ parts. Thus
$ bb(E) l=lambda, quad bb(E) l(l-1)=frac(2 (N-k)(N-k-1),(k+1)(k+2))<=2 lambda^2 $
by differentiating the geometric series for the first part. Cauchy–Schwarz gives
$ bb(E) frac(l,l+lambda)>= frac((bb(E) l)^2,bb(E) l^2+lambda bb(E) l)>=frac(1,4). $
The claim on generic columns now gives the lower bound.

*Taking powers.* Apply #result("6.2") and #result("8.6") to the two-edge star at scale $s\/D$ with $xi=(1,1)$ and shifts $(r,0)$ at the indicated values of $r$. For the lower estimate we may use one fixed field with countably many independent Gauss variables, since the constructions above use only such variables. For the upper estimate use the ground field. The rate is the same by scalar extension. The line value at lengths $u,1-u$ at scale $s\/D$ is $h(u D)\/D$.

Finally $h(u D)\/D$ is convex with supporting slopes in $[-log q,log q]$ by #result("7.1"), taking one-sided slopes at the ends. The $r_k$ fill this interval to within $(log 4)\/m$ by the binomial ratios. Choose one approximating the negative of a supporting slope at $u=x\/D$ and use the formula for $H_m$.
]

*Reading the whole profile.* In the same way one may reconstruct
$ h(u D)\/D=max_(abs(r)<=log q) (P(r)-u r) $
using just $L_l$ with $l=1,2,4,dots$ up to $N$, including $N$, in both orientations. Exchanging the ends replaces $P(r)$ by $P(-r)+r$. The mesh is at most $(log 2)\/m$ and $P$ is one-Lipschitz. Thus $O(m)$ matrices suffice for the same uniform accuracy at fixed format. The largest matrix has at most exponentially many rows and columns in $m$. This is a bound on matrix sizes, with no assertion about the complexity of symbolic elimination. By the Gauss rule for minors each $rho(L_l)$ is the maximum over all integral slice combinations in valued extensions.

// Sections 9 to 11. Moving an input, finite algebras and real signs.
#set page(header: running([Matrix families and finite algebras],companion:true))
= Moving one input along an edge <inverse>

The proof of the tree formula minimizes over internal lattices. Can one recover the objective from its minima? We first move a single input. For a representation $X$ of a unital algebra on a space of dimension $n$, let $P$ be a full parameter lattice in the algebra. Keep the two module sites on arms of lengths $a,c>0$ with $w=a+c$, and the same module lattice at both ends. Give the algebra input an arm of length $s t$. We will compute
$ R_X (P;t)=lim_(s arrow.r 0^+)
 frac(Pi_(a,s t,c;s)(X(P))-w log n,s), quad t>0. $ <derivative>
The limit is independent of the common module lattice at the two ends and of $a,c$. It exists also for square linear families of full noncommutative rank.

For a commutative action let $chi_i$ be the distinct characters over a splitting extension and $mu_i$ their relative multiplicities. Write $Gamma$ for the image of $P$ under the joint character map. The formula is
$ R_X (P;t)= min_y ( t log sum_j exp(-frac(alpha_j (Gamma,D(y)),t))-sum_i mu_i y_i ). $
Here $D(y)$ has coordinate orders $y_i$, and $alpha_j$ are relative Smith orders. For commuting operators #result("7.3") and #result("E") force this derivative even without assuming maximality on the tree. The action at finite scale also detects failures of integral splitting. A marked extra slice recovers membership in the character lattice by #result("7.4").

For square linear families #result("C") replaces characters by a determinant with matrix variables. By #result("B") measurements at *one* ratio $t$ recover its normalized valuation on lattices and conversely. For representations this identifies the semisimplification (#result("10.2")). Varying both lattices at one placement and scale reduces the conjugacy test to individual matrices (#result("10.3")).

From now on, when we vary all lattices, we work over an algebraically closed valued field with value group $RR$. One can first extend the original field as in Section 3. Invariance under extension applies separately to each tensor. Allowing lattice changes over that extension enlarges the family of tests.

Fix a nonzero tensor with a distinguished leg in $V^*$, $dim V=r$. Let $T(P)$ be its array on a basis of a full lattice $P subset V$, keeping all other bases fixed. The value is independent of the lattice basis. Write $f(P)=Pi_s (T(P))\/s$. Move this leg to the end of a new edge of length $s t$, $t>0$, issuing from its old site. Write $f_t (P)$ for the new value divided by $s$, and $K_t (P,Q)=L_(t,1)(P,Q)$.

#theorem("B", [Inversion across an edge])[
For every fixed $t>0$,
$ f_t (P)&=inf_Q ( K_t (P,Q)+f(Q)), \
 f(Q)&=sup_P ( f_t (P)-K_t (P,Q)). $
More generally the second identity holds with the first as definition for any finite convex function $f$ on lattice segments satisfying
$ P subset.eq Q => f(P)<=f(Q), quad f(z^u Q)=f(Q)-u. $
Consequently $sup_P (f_t (P)-g_t (P))=sup_Q (f(Q)-g(Q))$ for any two such functions, allowing infinite suprema.
]

#proof(of: [the forward identity])[
Use the edge map from $P$ to $Q$ and contract it against the original tensor at the old site. This gives the upper bound. For the converse use minimal representations approaching the new minimum over the fixed field, by the approximation argument of #result("6.1"). The leaf and its edge give a surjective map $C:V arrow.r K^k$ of rank the distinguished flattening rank. In the basis of $P$ its cost is at most the edge cost by integrality of the leaf.

Split $P$ into its kernel part and a complement by Smith reduction. In the vector space of the complement take the inverse image of the coordinate lattice. Add the kernel part enlarged by order $-M$ to obtain $Q$. As $M$ tends to infinity $K_t (P,Q)$ tends to the cost of $C$ divided by $s$ at width $s t$. The other vertex arrays and pairings realize $T(Q)$ using $C$ as an integral map. Taking limits gives equality.

The order and scaling properties follow from the local rules. For convexity interpolate the incidence lattices of two near optimizers together with the physical dual lattice of the input. The vertex constraints persist entrywise and the costs are jointly convex by #result("2.3"). At a single site use the maximum of the negative entry orders.
]

== Supporting a convex function by a matrix

We give the convex argument explicitly. For broader background on convex functions and slopes in nonpositive curvature see #citekey("Hir"). Fix $Q$ and let $overline(Q)$ be its reduction. In a lattice basis $b_j$ consider the path $Q_x (u)$ with basis $z^(u x_j)b_j$, $u>=0$. Its initial direction is the filtration on $overline(Q)^*$ spanned at level $l$ by $overline(b)_j^*$ with $x_j>=l$.

Two bases specifying the same filtration give the same lattice for all sufficiently small $u$. Indeed after reordering the weights, the basis change entry in row $i$, column $j$ vanishes on reduction if $x_i>x_j$, since the low primal subspaces are preserved. Its order on the path changes by $u(x_j-x_i)$. This preserves integrality in both directions for small $u$. Define
$ h(x)=-frac(d,d u) f(Q_x (u)) |_(u=0^+). $
The order and scaling assumptions bound changes of $f$ in fixed coordinates by the maximum absolute change of the exponents. Thus this derivative exists by convexity and is finite. In each splitting basis $h$ is concave, positively homogeneous and superadditive, with the same Lipschitz bound. It satisfies $min_j x_j<=h(x)<=max_j x_j$ and $h(x+c bold(1))=h(x)+c$.

#lemma("9.1", [Supporting flag])[
There is a unique filtration $p$ maximizing $h(x)-sum_j x_j^2\/2$. In a common splitting with any test $x$ it satisfies $h(x)<=p dot x$, $p_j>=0$, $sum_j p_j=1$.
]
#proof[
Write $D(x)$ for the objective. The upper bound for $h$ makes maximizing sequences bounded. In any common splitting of two of their terms,
$ D((x+y)\/2)>=(D(x)+D(y))\/2+norm(x-y)^2\/8. $
Thus the two lists in any such basis are uniformly close for sufficiently late pairs. The sorted lists are also close, so they converge. Choose one threshold in each strict gap of the limiting list. At every chosen threshold the late filtrations have exactly the same subspace, since in a common splitting the entries above that threshold must coincide as sets of positions. These eventual subspaces and the limiting weights define a filtration. Late terms refine its flag and can be split together with it. The Lipschitz estimate for $h$ gives attainment. The midpoint inequality gives uniqueness.

Use the competitor $p+epsilon x$ in a common splitting. Superadditivity gives $epsilon h(x)<=epsilon p dot x+epsilon^2 norm(x)^2\/2$. Let $epsilon$ decrease to zero. Apply the resulting bound to the two constant directions of opposite sign and to the coordinate directions to obtain the assertions about $p$.
]

#proof(of: [the inverse identity in #result("B")])[
Choose $b_j$ with reduced dual splitting $p$ in decreasing order. Let the positive weights end at $k$. Temporarily allow the rank-$k$ source $P_*$ with basis $z^(-t log p_j)b_j$ for $j<=k$ and use its finite list of orders. Then $K_t (P_*,Q)=0$. We claim
$ K_t (P_*,J)+f(J)>=f(Q) quad "for every full lattice " J. $ <support-inequality>

Follow the segment from $Q$ to $J$ with initial direction $x$. For a positive gap $p_i-p_(i+1)$ write $E_i$ for the corresponding subspace of the dual flag of $p$, and $G_i$ for the span of the first $i$ reduced primal vectors $overline(b)_j$. The pairing between these two spaces is perfect. In the segment basis the first $i$ source columns form the unique minimizing column set for the $i$-minors at $Q$. Their minimizing row sets are precisely the independent coordinate projections of $G_i$. Row orders change by $-u x_j$.

As in #result("4.3"), the right derivative of $K_t$ is the sum over gaps of $p_i-p_(i+1)$ times the maximum $x$-weight of such a row set. For each level $X_l$ of the test filtration on $overline(Q)^*$, its restriction to $G_i$ has rank at least $dim(E_i ∩ X_l)$ by perfect pairing. Greedy selection therefore gives a sum at least the total $x$-weight in $E_i$ in a common splitting. This comparison holds also for negative weights since the two lists have equal size. Summing yields the lower bound $p dot x$ for the derivative. By #result("9.1") this is at least $h(x)$. Convexity now proves the claim. For a rectangular source the convexity proof of #result("2.3") is unchanged through the source rank.

Complete $P_*$ by including the remaining basis directions at order $M$, obtaining $P_M$. Projection to the chosen columns gives $K_t (P_M,J)>=K_t (P_*,J)$, so $f_t (P_M)>=f(Q)$ by the claim. But $K_t (P_M,Q)=t log(1+(r-k)exp(-M\/t))$ tends to zero. This gives the lower bound for the supremum, and the reverse follows from the infimum definition. Both functions are finite since $f(P)<=f_t (P)<=f(P)+t log r$ by the hypotheses. Monotonicity and translation by constants in the two identities give equality of the suprema of differences.
]

Successive moves add lengths. Indeed $K_(u+t)(P,Q)=min_J (K_u (P,J)+K_t (J,Q))$ by #result("2.2"), with equality obtained by dividing the relative orders in the ratio $u:t$ in common bases. Thus $(f_t)_u=f_(u+t)$. In particular the inverse needs only one positive length, provided the source lattice may vary.

= Matrix families and representations <matrices>

The determinant calculations use matrix semi-invariants #citekey("DM1") #citekey("DM2") and are related to lattice optimization for the Dieudonné determinant #citekey("HI"). For the tropical entropy polynomial of #citekey("EM1") and #citekey("EM2"), #result("11.4") gives an exact comparison with tensor measurements over all scales.

Let $X:V arrow.r Mat_n (K)$ be linear, with $r=dim V>0$. For a lattice $P$ in $V$, the array $X(P)$ represents $(x,u) mapsto X(u)x$ on $A times P$ in output coordinates $C$, with $A,C$ any fixed full lattices. Use a tripod in the order input, parameter, output. As in Section 9 the field is algebraically closed with all real values.

== The determinant and the derivative

In a basis $u_1,dots,u_r$ of a parameter lattice $Q$, take independent matrix variables $Z_j$ of size $d$ and put
$ D_d (X;Z)=det(sum_(j=1)^r X(u_j) ⊗ Z_j), quad g=max(1,n-1). $
The family has full noncommutative rank if some $D_d$ is nonzero. From now on assume this. The size $g$ suffices #citekey("DM1"), Theorem 1.8, with the case $n=1$ immediate. Set
$ kappa_X (Q)=frac(nu(D_g (X;Z)),n g). $
Integral invertible basis changes preserve this minimum coefficient order. The matrices use fixed ambient coordinates independently of $A,C$.

#theorem("C", [The mixed derivative])[
For every $a,c,t>0$ the limit
$ R_X (P;t)=lim_(s arrow.r 0^+) frac(Pi_(a,s t,c;s)(X(P))-(a+c)log n,s) $
exists. If $d(A)=d(C)$, it satisfies
$ R_X (P;t)&=inf_Q (K_t (P,Q)-kappa_X (Q)), \
 kappa_X (Q)&=inf_P (K_t (P,Q)-R_X (P;t)). $
For general fixed endpoint lattices one adds $(d(C)-d(A))\/n$ to the first formula and uses the correspondingly centered derivative in the second. In particular the derivative for a representation with identical input and output lattice is independent of that lattice and of $a,c$.
]

#lemma("10.1", [Determinant order])[
For every $d>=g$,
$ frac(nu(D_d (X;Z)),n d)=sup_(X(Q)I subset.eq L) frac(d(L)-d(I),n)=kappa_X (Q), $
where $I,L$ are full lattices in the source and target and $X(Q)I$ denotes the span of the images.
]
#proof[
Changing source and target bases to any feasible pair makes the matrices integral and changes determinant order by $d(d(I)-d(L))$. This gives one bound and finiteness of the supremum. Take an approaching sequence, and reduce the normalized matrices in the #link(<sequence-field>)[sequence field] of Supplement S1. The residue space has no shrunk subspace. Indeed if a subspace of dimension $j$ maps into one of dimension $i<j$, the corresponding block to the complement has positive limiting order. Enlarge the source in those $j$ directions and target in those $i$ directions by the same small fixed order. This preserves feasibility on a set in the ultrafilter and raises the objective by a fixed amount.

By #citekey("IQS") and #citekey("DM1") the normalized determinant polynomial is nonzero on reduction at every size $d>=g$. The minimum coefficient order therefore tends to zero along the ultrafilter. Undoing the change gives equality.
]

#proof(of: [#result("C")])[
The two endpoint ranks are full, since any missing direction would force all the determinants to vanish. For a parameter lattice $Q$ at the junction the line formula is
$ inf_(X(Q)I subset.eq L)(L_(a,s)(A,I)+L_(c,s)(L,C)). $
Indeed the leaf lattices are fixed by #result("4.1") and the middle vertex condition is precisely the inclusion displayed. No injectivity on the parameter space is needed. Now apply the first identity of #result("B") to move the parameter.

For each fixed feasible pair a matrix cost in dimension $n$ has the expansion
$ L_(w,s)(I,L)=w log n-frac(s,n)(d(I)-d(L))+O(s^2). $
Jensen's inequality bounds it from below by the first two terms for every $s>0$. Thus after division by $s$ the two endpoint costs, less their constant terms, are at least $(d(C)-d(A)-d(L)+d(I))\/n$, and converge to that bound for the fixed pair. This gives the lower bound by #result("10.1"). For the upper bound first fix $Q,I,L$, take the upper limit and then the infimum. Finally $-kappa_X$ has the three properties in #result("B"). Inclusion and scaling follow directly from #result("10.1"). Interpolating $Q,I,L$ simultaneously preserves the inclusion entrywise and makes determinant orders affine, proving concavity of $kappa_X$. This gives the inverse.
]

In particular the line itself recovers the determinant. With standard endpoint lattices, the same fixed-trial argument at the junction gives
$ kappa_X (P)=lim_(s arrow.r 0^+) frac((a+c)log n-Pi_(a,0,c;s)(X(P)),s). $
This identity holds on every line in a simultaneous plane functional by #result("7.1"). On a tree the derivative with a moving parameter is the transform of its negative by #result("B").

In what follows use the centered derivative, or take $A=C=O^n$. For a fixed ratio the theorem gives
$ sup_P (R_X (P;t)-R_Y (P;t))=sup_Q (kappa_Y (Q)-kappa_X (Q)). $ <difference>

== Algebra representations

#cor("10.2", [Semisimplification])[
Let $V$ be a fixed finite-dimensional associative algebra with identity and let $X,Y$ be unital representations of dimension $n$. At any fixed $t>0$ the functions $P mapsto R_X (P;t),R_Y (P;t)$ agree on all full lattices if and only if the semisimplifications are isomorphic. Otherwise the difference is unbounded in both directions.
]
#proof[
In bases adapted to composition series the enlarged matrices are block triangular with the enlarged actions of the simple factors on the diagonal. All their determinants thus depend only on the semisimplification.

For the converse keep $u!=0$ as the first generator of a lattice and place the remaining basis vectors at order $M$. As $M$ tends to infinity the normalized determinant order tends to $v(det X(u))\/n$, including infinity. Indeed the surviving polynomial is $(det X(u))^g (det Z_1)^n$.

The action of $V$ on a list of representatives of the distinct simple factors of both modules surjects onto the product of their matrix algebras. To see this, apply $V$ simultaneously to the list of all vectors in a basis of each representative. The image is a submodule of the direct sum of the corresponding copies. If proper it is killed by a simple quotient. By Schur's lemma this gives a nontrivial scalar relation among the basis vectors of one representative by evaluation at the identity. Thus we may prescribe the scalar $z^l$ on a chosen simple type and one on all others. The determinant valuation is $l$ times the dimension of that type times its multiplicity. Varying $l$ proves the claim by the comparison of suprema above.
]

The classical passage from a determinant to a semisimple representation is treated in greater generality in #citekey("Ch"), Theorem 2.12. Here the determinant orders are obtained from one variation of a placed tensor. In particular this inference requires a family of parameter lattices.

== Recovering an integral action

Fix two module sites at distance $D>0$, a parameter site, $s>0$ and any local functional on a tree or in the plane. For a unital representation $X$ of $V$ write $F_X (A,P)$ for the log value with the same module lattice $A$ at both ends and a parameter lattice $P$. Write $L_D^A (X(u))$ for the matrix value of one operator in a basis of $A$. For two representations on the same labelled space put
$ R&=sup_u abs(log "rank" X(u)-log "rank" Y(u)), \
 E&=sup_(u,x,phi: phi x=0) abs(v(phi X(u)x)-v(phi Y(u)x)). $
Take $log 0=-infinity$ and give identical infinities difference zero. For $S in GL_n (K)$ let $sigma_A (S)$ be the spread of its Smith orders in $A$.

#theorem("10.3", [One placement and one scale])[
The full discrepancy reduces to individual matrices,
$ sup_(A,P) abs(F_X (A,P)-F_Y (A,P))
 &=sup_(A,u) abs(L_D^A (X(u))-L_D^A (Y(u))) \
 &=max(D R,s E). $ <one-scale>
The values agree on all lattices if and only if for every $A$ the actions are conjugate by an automorphism of $A$. The conjugacy may depend on $A$. If the semisimplifications agree, the discrepancy divided by $s$ is
$ sup_A inf_(S X S^(-1)=Y) sigma_A (S), $
with empty infimum infinite. When this is finite, the inner infimum is attained and has that value for *every* $A$.
]
#proof[
Let $Delta,M$ be the two suprema. For $u!=0$ complete $u$ to a parameter basis and scale all other vectors by $z^t$. As $t$ tends to infinity the value tends to that of $X(u)$ by projection and the sum bound. Hence $Delta>=M$. Differing kernels give $M=R=infinity$.

For nonzero $x,phi$ with $phi x=0$ take a basis beginning with $x$ whose last dual vector is $phi$. Scale the first vector by $z^(-t)$ and the last by $z^t$, giving $A_t$. Then
$ lim_(t arrow.r infinity) (L_D^(A_t)(X(u))-2s t)=-s v(phi X(u)x). $
Indeed multiplying the matrix by $z^(2t)$ leaves only its bottom left entry in the limit. This gives $M>=s E$, including infinity.

Suppose $R,E$ are finite. Equality of kernels gives an isomorphism of the image algebras. We claim
$ Y(u)=c X(u)+ell(u) I $ <affine-representation>
for $c in K^times$ and linear $ell$. Parametrize $x=(w,1)$ and $phi=(p,-p w)$. The polynomials $phi X(u)x$ and $phi Y(u)x$ in $w,p,u$ have the same zeros and bounded valuation difference elsewhere. If nonzero they are proportional. Restrict to a line through any two points where they survive. Approaching each root over the algebraically closed field forces equal multiplicities, hence the ratio is constant. Thus $Y(u)-c X(u)$ preserves every line in a dense chart and is scalar. If both polynomials vanish identically both actions are scalar, hence equal by their common kernel and unit.

Assume now $X$ nonscalar, so $E=abs(v(c))$. Modulo scalar matrices, multiplicativity gives
$ (1-c) overline(X(u v))=ell(u) overline(X(v))+ell(v) overline(X(u)). $
For $c=1$ either $X=Y$ or the image has dimension two by fixing $u$ with $ell(u)!=0$. For $c!=1$ set $U(u)=X(u)-ell(u)I\/(1-c)$. Every product $U(u)U(v)$ is scalar. A nonzero such product makes $U(u)$ invertible and all $U(v)$ multiples of its inverse, again giving dimension two.

If all these products vanish then $X=chi I+U$, $Y=chi I+c U$ with $chi=ell\/(1-c)$ and $U(V)^2=0$. This covers also a two-dimensional image with a nonscalar generator having only one eigenvalue. Indeed its minimal polynomial is quadratic, and the isomorphism of images fixes the scalars and scales the square-zero line by $c$. In a basis of $A$ adapted to the sum of images of $U(u)$, scale this subspace by $c$ and leave a complement fixed. This subspace lies in the common kernel, giving a conjugacy of spread $E$. For any conjugacy $S$,
$ abs(F_X (A,P)-F_Y (A,P))<=s sigma_A (S) $
by clearing denominators in $S,S^(-1)$ on the module legs. As $S U(u) S^(-1)=c U(u)$, applying the bound to a nonzero $U(u)$ forces $sigma_A (S)>=abs(v(c))$. Here $R=0$ and $s E<=M<=Delta<=s E$.

It remains to treat a two-dimensional image with two distinct characters. The induced automorphism fixes or exchanges them. In the latter case $c=-1$, $E=0$. Write $p>=q$ for their multiplicities in $X$. Then $R=log(p\/q)$ and $M>=D R$ by using a character idempotent in a split basis.

In a basis of $A$ adapted to its image, the projection onto the first summand has matrix $mat(I,H;0,0)$. Diagonalize $H$ by independent integral changes on the two blocks. Each of the $q$ resulting pairs $P_t=mat(1,t;0,0)$ is conjugate to $I-P_t$ by an integral involution,
$ mat(-t,1-t^2;1,t) quad "if " v(t)>=0, quad
  mat(-1,0;1\/t,1) quad "if " v(t)<0. $
Hence the two actions on each pair are integrally equivalent and either character can be selected by projection onto its diagonal entry.

Supply $p$ copies of $Y$ by a wire of size $p$ between the module sites, keeping the parameter shared. Obtain $q$ copies of $X$ by retaining $q^2$ pairs for the paired blocks and using the remaining $q(p-q)$ pairs for the extra single characters. The operations are integral on the module legs. Interchanging $X,Y$ gives the reverse comparison, so $Delta<=D log(p\/q)$. When $p=q$ the block involutions give integral conjugacy on $A$. Otherwise the semisimplifications differ.

In the infinite case the supremum of the infima is infinite by the same denominator bound, which holds for every $A$.
]

Combining #result("10.2") with #result("10.3") gives an alternative using limits,
$ sup_A inf_(S X S^(-1)=Y) sigma_A (S)=max(E,sup_P abs(kappa_X (P)-kappa_Y (P))). $
To measure $E$ use $eta_X (A,u)=max_lambda nu_A (X(u)-lambda I)$, with entry orders in $A$. The pencil $I,z^l X(u)$ made integral has decay rate $(l+eta_X (A,u))\/delta$ in #result("7.2"), with zero gap denoting infinity. We have $E=sup_(A,u) abs(eta_X (A,u)-eta_Y (A,u))$. Indeed $eta_X (A_t,u)+2t arrow.r v(phi X(u)x)$ as above. Conversely $eta_X$ is the minimum of this valuation for $x in A$, $phi in A^*$, $phi x=0$. Test off-diagonal entries and use $x=e_i+e_j$, $phi=e_i^*-e_j^*$ for diagonal differences.

== General linear families

For general $V$ write $X^([d])$ for the linear family on $V ⊗ Mat_d (K)$ defined by
$ X^([d])(sum_j u_j ⊗ Z_j)=sum_j X(u_j) ⊗ Z_j. $
Allow arbitrary lattices on this enlarged space, so all $r d^2$ directions can mix. Keep fixed the parameter labels in comparing two families. Write $X ∼ Y$ when the Zariski orbit closures for the action $(P,Q) X=P X Q^(-1)$ of $SL_n times SL_n$ intersect.

#prop("10.4", [Left-right quotient])[
Let $d>=max(r n^3,3g)+g$. At any one $t>0$, the difference $R_(Y^([d]))(P;t)-R_(X^([d]))(P;t)$ is constantly $-v(a)$ if $Y ∼ a X$ for some $a in K^times$. Otherwise it is unbounded above and below. Thus equality is equivalent to intersection after rescaling by a unit.
]
#proof[
By #citekey("DM2"), Theorems 2.5–2.7, the invariants for this action are spanned degree by degree by the specialized determinants $D_j$, of degree $n j$ in the original matrices. Degrees at most $r n^4$ suffice for generators. Equalities of all invariants characterize intersection of the orbit closures, since the invariant taking the values zero and one on disjoint closed invariant sets lifts after taking a power by #citekey("FK"), Proposition 6.

Suppose the derivative difference is bounded above. The one-vector limit of #result("10.2") for the enlarged parameters gives
$ v(D_d (Y;Z))>=v(D_d (X;Z))-C $
for some constant $C$ whenever both are nonzero. The polynomials are proportional. Indeed for any $Z_0,Z_1$ where both survive, restrict to $Z_0+x Z_1$. The polynomials in $x$ have the same degree $n d$ by homogeneity. At each root of the second the first must have at least the same multiplicity, by approaching that root. Thus the ratio is constant and the leading and constant coefficients give equal ratios at $Z_1,Z_0$. A lower bound gives the same conclusion by exchange.

Use block diagonal variables of sizes $j,d-j$ for $1<=j<=d-g$. The determinant factors in independent variables. The second factor survives on both sides, so the size-$j$ polynomials vanish together or satisfy $D_j (Y)=c_j D_j (X)$ for a nonzero scalar $c_j$. The same factorization gives $c_(i+j)=c_i c_j$ for surviving indices with sum in range. Set $lambda=c_(g+1)\/c_g$. Comparing $c_(j+1)c_g$ and $c_j c_(g+1)$ for $g<=j<2g$ gives $c_(2g)=lambda^g c_g=c_g^2$. Thus $c_j=lambda^j$ for $g<=j<=2g$. Adding $g$ gives the same assertion at all other surviving sizes in range, downwards for smaller indices and upwards by induction for larger ones.

Choose $a$ with $a^n=lambda$. The families $Y$ and $a X$ agree on all determinants through size $r n^3$, hence on the invariant ring. Conversely if $Y ∼ a X$, all determinants agree after this scaling. A further enlargement by size $l$ uses the determinant of size $d l$ after a linear substitution. The normalized orders for $Y^([d])$ and $X^([d])$ differ by $v(a)$ on every lattice. Apply #result("C").
]

The enlargement matters. A family and its pointwise transpose have identical $kappa$ on all original lattices because transposing all auxiliary variables permutes their entries. Yet for $X(u)=u$, $Y(u)=u^"T"$ on $Mat_2 (K)$ and $Z=sum_(i,j=1)^2 E_(i j) ⊗ E_(j i)$, the matrix $X^([2])(Z)$ interchanges the factors, while $Y^([2])(Z)$ has rank one, in every characteristic.

= Finite algebras and the discriminant <algebras>

Which classical invariants can be recovered from the values at specified placements and scales? Conversely, when do the invariants determine the values? The answers differ even for split commutative orders.

A split order $B$ is a full lattice of functions on $n$ points forming a unital algebra. Over a nontrivially valued field its actions on ideals, varying $B$ and $n$, determine every tripod value. Regular multiplication alone tests maximality (#result("7.15")).

Labelled evaluation can miss unbounded gaps in regular multiplication values (#result("11.13")). One finite power recovers the largest regular value at every scale (#result("11.14")). Each first-order question on the split order over an algebraically closed valued extension reduces to comparisons of projected determinant orders in a finite power (#result("11.20")).

Now let $B$ be any commutative order of rank $n$ over a discrete valuation ring. Place the two module sites on arms of lengths $a,c>0$, with $w=a+c$. Move the algebra input out from their junction along a third arm of length $b$. For $T:B times B arrow.r B$ we prove
$ Pi_(a,0,c;s)(T)=w log n, $
whereas for fixed $b>0$ and étale generic fiber,
$ Pi_(a,b,c;s)(T)=(w+b) log n-frac(s,2n) v(disc B)+O(s^2) quad (s arrow.r 0^+). $
On a tree #result("D") forces the linear term for every local functional. For monogenic orders with étale generic fiber #result("12.2") gives zero loss in the plane. For evaluation on the normalization, the planar coefficient is the tripod coefficient times $1-beta\/pi$, where $beta$ is the angle at the parameter. This holds for split monogenic orders with arbitrary contacts (#result("13.8")) and under the group law hypothesis of #result("F").

For real critical points, signs also matter. The #link(<real-application>)[four-sheet example] gives a calculation in a covariance model. The ordered comparison in #result("11.15") and the finite tests of #result("11.17") explain what the sign data recover.

Return to a discrete valuation ring $O$ with fraction field $K$. A commutative order $B$ is a unital subalgebra which is a full lattice in a finite-dimensional commutative $K$-algebra. We use the same notation for the lattices after scalar extension.

== The constraint imposed by multiplication

#prop("11.1", [Stable lattices and products])[
Let $B$ act unitally on a vector space of dimension $n$, with endpoint lattices $A,C$. On a line, in the order $A,B,C$ with gaps $a,c>0$,
$ Pi_(a,0,c;s)(A times B arrow.r C)
 =min_(B I subset.eq I)(L_(a,s)(A,I)+L_(c,s)(I,C)). $
For regular multiplication the intermediate lattice is a fractional ideal. If instead the action has its own positive arm $b$, replace $B$ by its faithful image and write
$ Pi_(a,b,c;s)(A times B arrow.r C)
 =min_(J I subset.eq L)(L_(a,s)(A,I)+L_(b,s)(B,J)+L_(c,s)(L,C)). $
Here $J$ is a full lattice in the acting algebra. At a minimum $L=J I$ and $I=(L:J)={x:J x subset.eq L}$. Both statements allow valued extension.
]
#proof[
All ranks in the respective minimal representations are full by the unit and faithfulness. Removing a kernel on the acting leg gives integral restrictions both ways by Smith reduction. Put the action tensor at the junction and coordinate identifications at the leaves. In the tripod representation the three junction lattices are $I^*,J^*,L$. The central integrality condition is exactly the displayed product inclusion. Leaf lattices are fixed at the minimum by #result("4.1"), giving the costs and both tight equalities by duality. On the line the acting lattice is fixed as $B$. Hence $L=B I$ is stable and $(L:B)=L$ by the unit, so $I=L$. Conversely every stable lattice is feasible.
]

In particular, if $A=C$ is stable, the line value is $(a+c)log n$ by #result("2.2") and the trial $I=A$. We next show why the derivative for three positive arms can be deduced even without uniqueness at a junction.

== A lower bound independent of the choice of functional

Write $Delta_n=sum_(j=1)^n e_j ⊗ e_j ⊗ e_j$. In the next lemma only the local rules on a fixed triple of width $W>0$ are used.

#lemma("11.2", [Diagonal restriction])[
Suppose that over a valued extension of $K$,
$ T=(G_1 ⊗ G_2 ⊗ G_3) Delta_n $
with $G_i$ nonsingular. Every local functional $f_s$ on the triple satisfies
$ f_s (T)>=W log n-frac(s,n) sum_i v(det G_i). $
]
#proof[
By #result("2.4") extend the functional to a field containing the matrices. Write $m_i=v(det G_i)\/n$. For a fixed $epsilon>0$ the fraction of the $N=n^k$ Smith entries of $G_i^(⊗ k)$ with order at most $k(m_i+epsilon)$ tends to one by the law of large numbers for sums of uniform choices from the list. Project to these entries in Smith coordinates and equalize their orders to the largest retained order by integral multiplication. Thus integral maps on the three legs produce a scalar of order at most $k sum_i (m_i+epsilon)$ times
$ (P_1 ⊗ P_2 ⊗ P_3) Delta_N, $
with each $P_i$ integral and of residue rank $N-o(N)$.

Choose a set $S_1$ of $N-o(N)$ columns independent on reduction in $P_1$. In the second output quotient by the saturated span of the columns of $P_2$ outside $S_1$. This is an integral projection killing those columns, losing at most $N-abs(S_1)$ in residue rank. Select $S_2 subset.eq S_1$ of size $N-o(N)$ independent on reduction in that quotient. Restricting $P_3$ to $S_2$ still has residue rank $N-o(N)$, giving an independent subset $S_3$ of this size. Integral left inverses exist on the three selected sets. After applying those inverses project each output to the labels in $S_3$. A column in $S_1$ outside $S_3$ is killed by the first inverse followed by projection. Columns outside $S_1$ were killed on the second leg. This gives the diagonal of size $abs(S_3)$ times the indicated scalar. Apply the three rules, divide by $k$, and let $k$ tend to infinity and $epsilon$ to zero.
]

#theorem("D", [Discriminant of an order])[
Let $B$ have rank $n$ and étale generic fiber. Write $T$ for the regular multiplication on $B$ in an integral basis. For fixed positive arms $a,b,c$, $W=a+b+c$, every choice of local functionals on the tree satisfies
$ f_s (T)=W log n-frac(s,2 n) v(disc B)+O(s^2) quad (s arrow.r 0^+). $
The error is uniform in the choice of functional at each scale.
]
#proof[
Over a splitting field let $M$ have as columns the split coordinates of the chosen basis elements. Multiplication gives the decomposition of #result("11.2") with matrices $M^"T",M^"T",M^(-1)$. The sum of their determinant orders is $v(det M)$. The trace pairing has matrix $M^"T" M$, so twice this sum is $v(disc B)$. For the upper bound use #result("A") and the trial with these three matrices on the arms, the diagonal at the center and integral identities at the leaves. The expansion in the proof of #result("C") agrees with the lower bound to first order.
]

This result concerns all functionals defined on the tree, including its junction. The lower bound uses only the triple. The upper bound uses the tree or the rank bound of #result("6.1"). By #result("7.2") that rank bound fails on some tensors for every simultaneous plane functional at noncollinear sites.

== Evaluation on the separate characters

Use a unital commutative action on a free module $A$ of rank $n$, with the same module at both endpoints. After extension write $chi_1,dots,chi_r$ for the distinct characters occurring in a simultaneous triangularization, $m_i$ for their multiplicities, and $mu_i=m_i\/n$. The character map is surjective over the field by the Chinese remainder theorem. Put
$ Gamma={ (chi_i (u))_i : u in B } subset.eq O^r,
 quad A^0=limits(⊕)_i O^(m_i). $
The coordinates of $Gamma$ are integral by the monic equations for elements of $B$. Each coordinate projection is onto by the unit. On $A^0$ use the scalar action of $chi_i$ on block $i$. Let $D(y)$ be the coordinate lattice of orders $y_i$ in the character space.

#prop("11.3", [Comparison with evaluation])[
For $a,b,c,s>0$, $w=a+c$, the tripod value of the action on $A$ for any tree functional is at least the value on $A^0$ over a splitting extension. Every tree functional there gives the latter action its line value in the order $B times A^0 arrow.r A^0$ with gaps $b,w$, namely
$ min_y (L_(b,s)(Gamma,D(y))+w log sum_i m_i exp(-s y_i\/w)). $
For the largest functional, equality at even one positive placement and scale holds precisely when $A$ splits after extension into lattices with these scalar actions.
]
#proof[
The diagonal action on $A^0$ has a shared label on the two module legs. Apply #result("7.3"). For the original action extend the functional to an algebraically closed valued field by #result("2.4"). A basis of the lattice adapted to a common invariant flag makes the action triangular. Give the module indices opposite weights by their positions in this flag, with sign chosen so the minimum is zero. The diagonal part is the action on $A^0$.

Extract this minimum as in #result("7.3"). This proves the comparison, also for a full parameter lattice in place of $B$ since triangularization uses only commutativity.

To study equality for the largest functional, take a feasible triple $I,J,L$ of #result("11.1"). Let $y_i$ be the least order of $chi_i$ on $J$. Composing $B arrow.r J$ with the integral map from $J$ to $D(y)$ gives $L_b (B,J)>=L_b (Gamma,D(y))$. Next choose $u in J$ attaining the individual orders simultaneously by avoiding finitely many hyperplanes in the infinite residue field. Choose a lattice basis of $I$ adapted to a common invariant flag, by successive saturated intersections. The composite $I arrow.r L arrow.r A arrow.r I$, using $u$ first, is triangular in this basis with diagonal orders $y_i$ repeated $m_i$ times. Its cost is at most $L_a (A,I)+L_c (L,A)$ by #result("2.2") and at least the second term in the minimum by principal minors. This proves the bound.

For the indicated line, if the first target lattice is $J'$ in the character space then its image on the module is the sum of blocks shifted by its coordinate minima $y_i$. Enlarging $J'$ to $D(y)$ preserves the image and cannot increase the first cost. This proves the line formula. This line value is attainable on the tripod for every split module by #result("7.3").

Conversely equality in the first bound forces the faithful acting algebra to have dimension $r$, since a drop of rank loses a finite Smith term strictly. Thus it is the character algebra. The determinant then forces $J=D(y)$. Tightness in #result("11.1") gives
$ I=limits(⊕)_i I_i, quad L=limits(⊕)_i z^(y_i) I_i $
with $I_i$ the projections of $I$, by using the scaled coordinate idempotents. For these fixed $I,L$ the second bound is attained when $A=limits(⊕)_i z^(a y_i\/w) I_i$. By #result("2.3") this intermediate lattice is unique up to homothety. Hence the original $A$ splits.
]

== Recovering the projected minors

Let $U$ over any field of Section 2 have nonzero columns $u_i$ indexed by $E$. Put
$ d_U (S)=nu(limits(⋀)_(i in S) u_i), quad d_U (emptyset)=0. $
This is the least order of a minor using all columns in $S$, infinite for dependent columns. For columns of character evaluations on a basis of $B$ it equals $d(S)=d("pr"_S Gamma)$, the projected colength in uniformizer units.

Let $Z_U (S;b,w,s)$ be the log value with one observation $U$ restricted to $S$ in #result("7.3"), with observation length $b$ and shared length $w$. In its notation put
$ R_p^U (t)=inf_y (L_(t,1)(U(y))-p dot y), quad R_S^U (t)=R_("unif"(S))^(U_S)(t), $
where $U_S$ keeps the columns in $S$. For character evaluations omit the superscript.

#theorem("E", [Character formula and labelled inversion])[
For a commutative action as in #result("11.3"), every choice of tree functionals at successive scales gives the same mixed derivative,
$ R_X (B;t)=R_mu (t)=min_y (K_t (Gamma,D(y))-mu dot y). $
In particular $R_S (t)$ uses one copy of each character in $S$ with any stable module lattice.

For arbitrary $U$ fix $b,w,s,t>0$. On the nonempty subsets of size at most $k$, each of the three labelled tables
$ (Z_U (S;b,w,s))_S, quad (R_S^U (t))_S, quad (d_U (S))_S $
determines the other two. With all subsets they determine every $R_p^U (t')$ for every $t'>0$.
]
#proof[
By #result("11.3") each action value lies between the evaluation value and the largest value of the original action. Both bounds have the same mixed derivative by #result("C") and #result("10.2"), also on varying the full parameter lattice. Thus both inversions in #result("C") hold here.

Triangularization factors the enlarged determinant into determinants for the characters. In a basis of a parameter lattice $J$ the factor for $i$ has coefficient order $g y_i$, where $y_i$ is the least order of $chi_i$ on $J$. Use only one matrix variable attaining this order. Hence $kappa_X (J)=sum_i mu_i y_i$ by the Gauss valuation. Projection to the characters gives the lower bound in the stated minimum from #result("C"). For the upper bound split $B$ into the kernel of evaluation and a lift of $Gamma$. Lift $D(y)$ and enlarge the kernel lattice by order $-M$. The extra Smith terms of order $M$ disappear as $M$ grows. The matrix for $Gamma$ in $D(y)$ is the transpose of $U(y)$ up to redundant source columns. The minimum exists since $K_t (Gamma,D(y))>=max_i y_i$ gives coercivity modulo constants. It is unique modulo constants by #result("2.3").

For $S$ of size $m$ write $y(I)=sum_(i in I)y_i$ and normalize $y(S)=0$. Both readings have the form
$ A=min_y (L_(tau,1)(U_S (y))+B(y)). $
For $R_S^U (t)$ take $tau=t,B=0$. For $Z_U (S;b,w,s)\/s$ take
$ tau=b\/s, quad B(y)=(w\/s)log sum_(i in S) exp(-s y_i\/w). $
Indeed the Gibbs maximum in #result("7.3") at fixed $y$ gives this upper bound. A minimum exists since the matrix term is at least $max_i y_i-max_i nu(u_i)$, and $B>=0$ on the given hyperplane. At a minimizer the Gibbs probabilities give a subgradient of the convex matrix term by cancellation with $nabla B$. Constant shifts leave this second objective unchanged. Thus the same $y$ minimizes at the fixed Gibbs probabilities, proving equality.

The exponentials of the negative Smith prefixes divided by $tau$ are
$ G_j (y)=max_(I subset.eq S,abs(I)=j) exp((y(I)-d_U (I))\/tau), quad G_0=1. $
Consequently $exp(A\/tau)$ is the minimum of $exp(B(y)\/tau) sum_j G_j\/G_(j-1)$, summing through the rank. This computes both tables from the minors. The same prefixes give $R_p^U$ directly.

Conversely if a proper subset is dependent then $d_U (S)=infinity$. Otherwise $G_(m-1)>0$, and
$ exp(-d_U (S)\/tau)=max_y G_(m-1)(y)
 (exp((A-B(y))\/tau)-sum_(j=1)^(m-1) frac(G_j (y),G_(j-1)(y))). $
Indeed the last numerator $G_m$ is constant, possibly zero. The minimum formula bounds the right side above by it and gives equality at a minimizer. Induct on $m$.
]

For a split action with multiplicities $m_i$, #result("7.3") gives the value in #result("11.3") as
$ max_p (w H(p)+w sum_i p_i log m_i+s R_p (b\/s)). $ <reassemble>
The $p_i$ are total probabilities on characters, shared equally by their copies by symmetry. In general, if observation $j$ uses the character $pi_j (i)$ for label $i$, push $p$ forward to $p^j$ by $pi_j$. Then $C_j (p)=s R_(p^j)(b_j\/s)$ for that order. Within identical columns only the largest shift affects any Smith order. Raising all shifts to this maximum minimizes the objective there. Missing coordinates can be sent to minus infinity. Thus the separate labelled tables and the maps $pi_j$ suffice for the joint value.

== The tropical entropy polynomial

For $U$ with $l$ rows let $Lambda=U^"T" O^l$. Use the entropy polynomial of #citekey("EM1") and #citekey("EM2"),
$ Psi_U (y)=max_(I subset.eq E)(y(I)-d_U (I)), quad y in RR^E. $
The following comparison includes rectangular matrices and finite residue fields. We keep the actual valuation vectors, with infinite coordinates allowed.

#prop("11.4", [Valuation vectors and sharp comparison])[
The full tables in #result("E"), $Psi_U$, and the set $ {v(x):x in Lambda}$ of coordinatewise valuations determine one another. Over a nonarchimedean local field with normalized valuation they are also equivalent to the joint law of $v(U^"T" X)$ for $X$ Haar-uniform on $O^l$.

For two matrices on the same labels put $delta=max_(I!=emptyset) abs(d_U (I)-d_V (I))\/abs(I)$, giving identical infinities difference zero. At fixed $b,w>0$,
$ sup_(S!=emptyset,s>0) frac(abs(Z_U (S;b,w,s)-Z_V (S;b,w,s)),s)
 =sup_(S!=emptyset,t>0) abs(R_S^U (t)-R_S^V (t))=delta. $
]
#proof[
*Valuation vectors.* Recover $d_U (I)$ as $sup_y (y(I)-Psi_U (y))$ by taking $y$ large positive on $I$ and large negative elsewhere. Integer arguments suffice. For $y$ in the value group let
$ L_y={a in O^l:v(U^"T" a)>=y}. $
Its determinant order is $Psi_U (y)$ by Smith reduction, the sum of the negative parts of the finite orders of $U(y)$. Thus over a local field with residue size $Q$ and normalized valuation the joint upper tail is $Q^(-Psi_U (y))$ at integral $y$, as in #citekey("EM1"), Theorem 3.5.

To test exact finite values $y$, reduce the forms $z^(-y_i) u_i^"T"$ on $L_y$. For any subset $J$ their residue rank is the right derivative at zero of $Psi_U (y+t bold(1)_J)$. Indeed the added determinant cost is $sum_a (t-alpha_a)_+$ for the orders of the indicated forms on $L_y$. Real shifts may be computed after extension, since the Smith bases still compute $L_y$ there. Exact values occur precisely if all reduced forms can be simultaneously nonzero. For infinite residue field test each separately by finite avoidance. For finite residue size $Q$ the proportion avoiding all zeros is $sum_J (-1)^(abs(J)) Q^(-"rank"_J)$ by inclusion and exclusion.

For prescribed infinite coordinates restrict to their common kernel. Choose an independent subset $J$ spanning their columns. On the kernel the new minor orders on the remaining labels are $d_U (I union J)-d_U (J)$. Indeed split the integral kernel off by Smith reduction. In any nonzero minor containing the columns $J$ all complementary rows must occur, giving the determinant factor of order $d_U (J)$. Conversely compute $d_U (I)$ from valuation vectors by adding labels in order. Each increment is the least valuation at the new label when all preceding coordinates are infinite, by the same kernel identity. Stop at the first infinite increment.

*Comparison.* With $lambda=s\/b$ the integral in #result("2.2") gives
$ exp(L_(b,s)(U(y))\/b)=lambda^2 integral_RR exp(-lambda x) Psi_U (y+x bold(1)) dif x. $ <tropical-transform>
For finite $delta$, $Psi_U (y)$ lies between $Psi_V (y-delta bold(1))$ and $Psi_V (y+delta bold(1))$. Translation in the integral bounds the matrix discrepancy by $s delta$, also on all subsets. Both upper bounds now follow from the infima in #result("E").

On $m$ independent columns, Jensen and the trial $y=0$ give
$ Z_U (S;b,w,s)&=(w+b)log m-s d_U (S)\/m+O(s^2), \
 R_S^U (t)&=t log m-d_U (S)\/m+O(1\/t) $
at zero and infinity respectively. If the other rank is smaller, its matrix contribution at zero shifts is bounded above using that smaller rank, making both suprema infinite. Otherwise these limits give the reverse bounds.
]

== The discriminant from products of ideals

Assume $O$ is a complete discrete valuation ring with uniformizer of order one. Let $B$ be a commutative order of rank $n>=2$ with étale generic algebra $A$. Put $d=v(disc B)\/2$, and let $B^♯={u in A: tr_(A\/K)(u B) subset.eq O}$ be the trace dual. Use a finite Galois splitting field with geometric points $E$. For sets $S subset.eq E$ invariant under the Galois group define
$ I_S={x in B:x|_S=0}, quad J_S={u in B^♯:u|_S=0}. $
Both are saturated submodules. Products denote spans of products. For disjoint invariant $S,R$ the following quotient has finite length since both lattices have the same support after splitting. Define
$ b(B)=max_(S inter R=emptyset) ell_O (J_(S union R)\/(I_S J_R)). $
For Gorenstein $B$ the trace dual is a free $B$-module of rank one since $B$ is semilocal. This property persists under tensor powers by trace duality. Cancelling a generator identifies this quotient with
$ (I_S inter I_R)\/(I_S I_R) ≅ "Tor"_1^B (B\/I_S,B\/I_R). $
The isomorphism follows by tensoring the inclusion $I_S arrow.r B$ with $B\/I_R$ and taking the kernel.

Let $C_s (B)$ be the cost of #result("6.2") on regular multiplication for the three singleton cuts, $xi_i=1$ and zero shifts. Write $B_N=B^(⊗ N)$ over $O$. The two limits below refer to tensor powers and valuation scale.

#theorem("11.5", [Products, slice decompositions and the discriminant])[
The following first loss exists and satisfies
$ delta(B)=lim_(s arrow.r 0^+) frac(log n-log C_s (B),s), quad
 0<=b(B)\/n<=delta(B)<=d\/n. $
Moreover
$ lim_(N arrow.r infinity) frac(b(B_N),N n^N)=lim_(N arrow.r infinity) frac(delta(B_N),N)=d\/n, $
with errors $O(sqrt(log(N+1)\/N))$. In fact there is a joint limit, with arbitrary relative speeds,
$ lim_(N arrow.r infinity, s arrow.r 0^+) frac(N log n-log C_s (B_N),N s)=d\/n. $

If the generic algebra splits over $K$ and $B$ is local, $delta(B)=0$ exactly when the special fiber is monogenic. In that case $C_s (B)=n$ for every $s>0$.
]
#proof[
*An upper bound on the loss.* For a decomposition $T=sum_(i=1)^3 Y_i$ of multiplication, denote the Smith orders of $Y_i$ flattened at leg $i$ by $alpha_(i j)$, padded to length $n$ by infinities. In the three corresponding integral bases each entry of $T$ has order at least the minimum of its three indicated orders. Let $beta$ be the combined increasing list. It has at least $n$ finite entries since the generic tensor splits into a diagonal of slice rank $n$. Indeed after splitting, if the diagonal vanishes on the product of subspaces $W_i$ of codimensions $r_i$, a generic vector of $W_1$ has at least $n-r_1$ nonzero coordinates since its support contains all nonzero coordinate restrictions. Its coordinatewise product with $W_2$ lies in $W_3^perp$, so $sum r_i>=n$. Extend to an infinite field if necessary.

Put $l=beta_n$ and divide each coordinate $j$ on leg $i$, allowing valued extension, by a scalar of order
$ u_(i j)=l\/3-(l-alpha_(i j))_+. $
The result is integral since the sum of the three shifts is at most the minimum of the three orders. In the diagonal representation of #result("D") the total determinant order is now $d-sum_(i,j) u_(i j)$. It must be nonnegative by #result("11.2") and the upper bound $W log n$ for this integral tensor on a tripod. Hence
$ sum_(j<=n) beta_j=sum_(i,j)u_(i j)<=d, quad C_s (B)>=n exp(-s d\/n). $
Here we used the arithmetic–geometric mean. One flattening gives $C_s (B)<=n$.

*The first derivative.* We may restrict to integral decompositions. In the Smith bases above assign each entry of $T$ to one leg attaining the minimum. The row on that leg has order at least $max(0,alpha_(i j))$. The matrix sum bound gives cost no larger than before.

Let $h$ be the largest Smith order of the evaluation matrix of $B$ in split coordinates, keeping the original normalization. Their sum is $d$ by #result("D"). Inverting the three matrices of #result("D") loses at most $2h$ in entry order. Thus $beta_n<=2h$. Otherwise keep the $n-1$ cheapest terms in the Smith decompositions and apply those inverses. The result agrees with the diagonal on reduction. The annihilators of the retained slice directions reduce, after saturation, with unchanged dimensions, contradicting the diagonal argument.

In particular the first $n$ orders in integral decompositions take only finitely many lists. Keep the lists for which $beta_(n+1)$ can be arbitrarily large, including infinity. For each retained list the infimum of cost with that list equals the sum of its first $n$ exponential terms. For each discarded list $n+1$ terms have bounded orders and their sum exceeds $n$ for all sufficiently small $s$. Consequently near zero $C_s (B)$ is the minimum of finitely many analytic functions with common value $n$ at zero. This proves existence of $delta(B)$.

*Producing a loss from a quotient.* Regard the tensor as $(x,u,y) mapsto tr_(A\/K)(x u y)$ on $B,B^♯,B$. Choose integral projections of the first two inputs onto $I_S,J_R$. Expand by first using the complementary projection on the first leg, then on the second with the first already projected, and finally both indicated projections. The first two terms have slice costs at most $abs(S)$ and $abs(R)$, respectively. The last, measured on the third leg, has matrix image $I_S J_R subset B^♯$ with saturation $J_(S union R)$. Its rank is $n-abs(S)-abs(R)$ and its Smith orders sum to the quotient length. This proves $delta(B)>=b(B)\/n$.

*Tensor powers.* Extend to the valuation ring of the splitting field. The vanishing submodules commute with this extension by saturation and descent of the coordinate subspaces. Lengths are computed by determinant differences with the extended valuation, since elementary divisors extend. Write $M=n^N$ and $mu=d\/n$. The full trace dual in split coordinates has determinant order $-M N mu$ by the tensor product rule and is contained in $z^(-N h) O^M$ over the extended ring.

Suppose first that the points are split over the base field. Permute the labels so the evaluation lattice has basis matrix $L "diag"(z^(alpha_j))$ with $L$ integral lower unitriangular and $alpha_j$ increasing. Eliminate at a least-order entry using column operations to clear its row and continue on the remaining square. The trace dual has the inverse transpose basis. In a power of $r$ copies order the words by the sum $a$ of their $r$ orders, breaking ties lexicographically. The first basis remains lower triangular and the second upper triangular.

Use $S={a<r mu-u}$ and $R={a>r mu+u}$ with
$ u=h sqrt(r log(2N)\/2). $
Vanishing on $S$ forces the coefficients of the first columns of the primal basis to vanish, so every coordinate has order at least $r mu-u$. In the dual, vanishing on $R$ gives the lower bound $-r mu-u$. The excluded fraction $abs(S union R)\/n^r$ is at most $1\/N$ by Hoeffding's inequality applied to uniform letters of orders in $[0,h]$. This is immediate when $h=0$. In the split case take $r=N$.

In general take a prefix of length $l=O(log(N+1))$ and put $r=N-l$ for large $N$. Use the splitting field generated by the coordinates, so the action of its group $G$ on the letters is faithful. The fraction of prefixes with nontrivial stabilizer is at most $abs(G)(1-1\/n)^l<=1\/N$ for suitable $l$, by the union bound. Put all words with those prefixes in $S$. On each free orbit choose one prefix and use the preceding two sets on its suffixes. Transport them by the group. This is unambiguous, and the action preserves the valuation by completeness. With a fixed prefix, evaluation on the prefix factors introduces no loss on the primal side and at most $l h$ on the dual side. Hence on every remaining label the product $I_S J_R$ has order at least $-2u-l h$.

In either case, with $l=0$ in the split case, at most $2M\/N$ labels are excluded. The determinant order of $J_(S union R)$ in the remaining coordinates is at most $-M N mu+2 M h$. Indeed subtract the determinant order of projection onto the excluded coordinates, bounded below by $-N h$ times their number. We obtain
$ b(B_N)\/M >= N mu-2 u-l h-2 h. $
This gives both individual limits since $v(disc B_N)\/2=M N mu$.

If $d=0$ the two bounds for $C_s$ already coincide, also on all powers. For $d>0$ we prove the joint limit with a sharper error estimate in #result("11.11"). Its proof below uses only the preceding bounds, independently of that limit.

*One local collision.* Suppose the points are split and the special fiber is local with maximal ideal $frak(m)$. For two distinct singleton sets, $I_S,I_R$ both reduce to $frak(m)$. Thus
$ dim_k ((I_(S union R)\/(I_S I_R)) ⊗ k) = dim_k (frak(m)\/frak(m)^2)-1. $
Indeed the saturated intersection reduces with dimension $n-2$ and the product maps onto $frak(m)^2$. Projecting both inputs onto these ideals as above, measuring the last term at the output, shows that a positive right side gives positive loss.

Otherwise the special fiber is $k[X]\/X^n$ by Nakayama's lemma, since its residue field is $k$. Its slice rank is $n$. In the diagonal argument above replace the generic vector by a polynomial of order at most $r_1$ in the first subspace, whose multiplication has rank at least $n-r_1$. This proves the same dimension bound. In an integral decomposition the zero Smith orders alone cover the reduction, proving $C_s (B)>=n$.
]

== The second term and the distance to diagonal lattices

Keep the notation of #result("11.5"). In split coordinates the evaluation lattice is denoted by $B$ again. For real $x=(x_i)_(i in E)$ with $sum x_i=d$ let $P(x)$ be this lattice with orders lowered by $x_i$ on the respective coordinates. We allow valued extension for these shifts. Define
$ sigma^2=min_(sum x_i=d) frac(1,n) sum_j alpha_j (P(x))^2. $
Here the Smith orders are relative to the coordinate lattice. Equivalently, $sqrt(n) sigma$ is the Euclidean building distance from $B$ to the set of diagonal lattices. Subtracting the mean of any list of relative orders reduces its squared norm, giving the stated normalization. Here and below the distance is computed after extension to real value group. The minimum exists because the first Smith order is $-max x_i$ by the unit, and the prefix orders are continuous minima of affine functions.

#theorem("11.6", [Second term for products of ideals])[
For the regular action the mixed derivative in #result("E") satisfies
$ R_E (t)=t log n-mu+frac(sigma^2,2 t)+O(t^(-2)), quad mu=d\/n, quad t arrow.r infinity. $
In every residue characteristic,
$ b(B_N)\/n^N=N mu-2 sigma sqrt(N log N)+o(sqrt(N log N)). $
For Gorenstein orders this computes the second term in the maximum length of the Tor groups from the preceding section.
]

*The mixed derivative.* The minimum in #result("E") is unchanged by common translation of the shifts. Impose $sum x_i=d$, so the relative orders sum to zero. Comparing to fixed shifts shows that on a minimizer
$ sum_j (exp(-alpha_j\/t)-1+alpha_j\/t)=O(t^(-2)). $
Each summand is nonnegative. Thus the lists are uniformly bounded as $t$ grows. Taylor expansion on bounded sets and comparison with a minimizer of the squared norm prove the first formula. If $sigma=0$, evaluation is diagonal as a lattice, hence surjective by the unit. Then $mu=0$ and the assertion follows from #result("11.5").

For Gorenstein $B$ write $B^♯=u B$ in split coordinates. A minimizing shift is $x_i=-v(u_i)\/2$. The determinant gives $sum x_i=d$. The dual of $P(x)$ equals $P(x)$ up to diagonal units. Thus the squared norm at $x+y$ equals that at $x-y$. This norm squared is convex by the prefix comparison in #result("2.3") and convexity of the sum of squares under majorization. Hence $y=0$ minimizes it.

For the second formula assume $sigma>0$. In particular $mu>0$. Write $M=n^N$ and $L=sqrt(N log N)$. Fix a minimizing lattice $P=P(x)$, with ordered Smith list $a$. Its dual $P^∨$ uses the opposite shifts on $B^♯$. On powers these shifts cancel in the product of the two vanishing submodules, since the shifts are opposite on every coordinate. Thus their use leaves $I_S J_R$ unchanged over the extension.

== A diagonal tensor with prescribed flags

We prove a sufficient condition for the local test. It will give both the estimate needed for #result("11.6") and a formula for the largest value of a diagonal tensor after arbitrary basis changes at small scale.

On each of $k>=3$ copies of the argument space of
$ (x_1,dots,x_k) mapsto sum_(a=1)^n product_i x_(i a) $
take a decreasing probability list $p_i$ and a flag as in Section 4. Write $cal(I)_(i h)$ for the index sets of nonzero Plücker coordinates at step $h$. Define a polytope in the probability simplex by the weighted Minkowski sum
$ cal(B)_i=sum_h Delta p_(i h) conv{bold(1)_S:S in cal(I)_(i h)}. $

#lemma("11.7", [A common distribution])[
If $q in inter.big_i cal(B)_i$ and $sum_i p_(i n)>=2 max_a q_a$, then the diagonal form passes the test of #result("4.3").
]
#proof[
Choose flag-adapted bases with columns $X_i$ and assign costs $u_(i j)$ to their vectors. Normalize so every support entry has nonnegative total cost and the minimum is zero. Let $l_(i a)$ be the least cost of a column of $X_i$ nonzero in row $a$. Over a Gauss field scale each column by order $u_(i j)$ and each row by order $-l_(i a)$. The resulting matrix $A_i$ is integral with a unit in each row. Put
$ c_i=v(det A_i)=sum_j u_(i j)-sum_a l_(i a), quad z_a=sum_i l_(i a). $

The diagonal of orders $z_a$ composed with the $A_i$ is integral by the support hypothesis. Keep any two arguments $i,j$ and contract all others against generic integral vectors. The resulting integral matrix is $A_i^"T" D A_j$ with $D$ diagonal of orders $z_a$, since the other rows have unit entries. We may use independent variables of order zero. Applying the two inverses and Cauchy–Binet to the prefix comprising the negative orders yields
$ U=sum_a (-z_a)_+ <= c_i+c_j. $
Indeed every minor of $A_i^(-1)$ has order at least $-c_i$ by complementary minors.

For $S in cal(I)_(i h)$ a permutation term of the corresponding minor gives $sum_(j<=h) u_(i j)>=sum_(a in S) l_(i a)$. At $h=n$ the excess is $c_i$. Therefore
$ sum_i p_i dot u_i >= q dot z+sum_i p_(i n)c_i. $
Put $Q=max_a q_a$. Each $p_(i n)<=Q$, so choose $0<=b_i<=p_(i n)$ of sum $2 Q$. The vector $b\/Q$ is a convex combination of indicators of pairs, since all vertices of the unit cube section of sum two are integral. Thus $sum_i b_i c_i>=Q U$, proving the claim.
]

For a lattice $Q$ write $V_b (Q)$ for the reduction of $(z^(-b) Q) inter O^M$, in the relevant coordinate space. Its dimension counts Smith orders at most $b$. Imposing vanishing on $s$ coordinates before reduction costs at most $s$ dimensions by saturation of the kernel. Coordinatewise products of two such reduced spaces at level $b$ lie in the space at level $2b$ for the product lattice.

#lemma("11.8", [Products of filtered spaces])[
Fix $0<epsilon<1$ and put $b=-(1-epsilon)sigma L$. In each of
$ V_b (P^(⊗ N)), quad V_b ((P^∨)^(⊗ N)) $
take an arbitrary subspace of codimension $O(M L\/N)$. The coordinatewise products span a space of dimension $M-o(M)$.
]
#proof[
*One copy.* Use the residue flag $F_j$ of normalized Smith columns of $P$ on the coordinate side, at the jumps $g_j=a_(j+1)-a_j>0$. Its filtered spaces are spanned by basis vectors of weights at most the specified level. Let $cal(I)_j$ be the sets of $j$ rows giving nonzero Plücker coordinates of $F_j$. For every $z in RR^n$,
$ sum_j g_j max_(S in cal(I)_j) z(S)>=a_n sum_i z_i, quad z(S)=sum_(i in S)z_i. $ <balance-flag>
Indeed the index sets attaining the prefix order of size $j$ at $x$ are exactly $cal(I)_j$, by the rank-one leading exterior matrix at that gap. Varying $x$ along $z$ of sum zero differentiates that prefix from the right to $-max_S z(S)$. Apply this to half the squared norm and sum by parts, using minimality. Translation gives the general assertion since $sum_j j g_j=n a_n$. It also holds for the dual lattice with its own ordered weights, since dualizing negates and reverses the Smith list and reverses coordinate shifts.

Use the flags for $P$ and $P^∨$ on the first two arguments of the diagonal trilinear form. Write $a'_j=-a_(n+1-j)$ for the ordered dual weights. For sufficiently small $lambda>0$ set
$ p_j=(1-lambda a_j)\/n, quad p'_j=(1-lambda a'_j)\/n, quad p''_j=1\/n. $
The uniform distribution belongs to the three polytopes of #result("11.7"). On the first leg its supporting inequality is precisely the #link(<balance-flag>)[shift inequality] multiplied by $lambda\/n$ and augmented by $p_n sum_i z_i$. The dual argument is the same and the third polytope is a singleton. The sum of the three smallest probabilities is at least $2\/n$ for $lambda(a_n-a_1)<=1$, so the test holds.

*Powers.* Use #result("5.1") with
$ lambda=frac(1-epsilon\/2,sigma) sqrt(log N\/N). $
For the first leg, under $N$ independent letters of law $p$ the expected sum of the $a_j$ is $-(1-epsilon\/2)sigma L$, with variance $O(N)$. Consequently $V_b (P^(⊗ N))$ has mass $1-o(1)$ in the sense of #result("6.3"). Indeed it is a coordinate span in the tensor product of the adapted bases, selected by total weight at most $b$. Its mass is the probability of those words, even if their order by probability differs from the order by total weight.

Passing to a subspace of codimension $r$ loses at most the sum of the $r$ largest word probabilities. This is $o(1)$ for $r=O(M L\/N)$. To see this, the log of $M$ times the word probability is a sum of independent variables $log(1-lambda a_j)$ sampled under $p$. Its expectation and variance satisfy
$ bb(E)=N lambda^2 sigma^2\/2 + O(N lambda^3), quad "Var"=O(N lambda^2). $
Take $(1-epsilon\/2)^2\/2<theta<1\/2$. By Chebyshev's inequality words of probability above $N^theta\/M$ have total probability $o(1)$, and $r N^theta\/M$ tends to zero. The dual leg has the same estimates.

At the third leg the mass is normalized dimension. The vertex argument of #result("6.3") applied to these two incoming spaces now gives dimension $M-o(M)$ for their products.
]

#proof(of: [the second assertion of #result("11.6")])[
*Lower estimate.* Repeat the suffix construction of #result("11.5") with the triangular basis of $P$ and the inverse transpose basis of its dual. Now the letter orders have mean zero and variance $sigma^2$. Use thresholds $plus.minus (1+epsilon)sigma L$ for their sums. For a uniform letter $A$ of the centered list, $log bb(E) exp(t A)=t^2 sigma^2\/2+O(abs(t)^3)$. Applying the exponential moment bound with $t=plus.minus(1+epsilon)L\/(N sigma)$ gives an excluded fraction at most $2N^(-(1+epsilon)^2\/2+o(1))$ on the suffixes. The prefix exceptions still have fraction at most $1\/N$. Although the shifts may depend on the labels, they cancel on each suffix coordinate in the product before transporting the sets by Galois conjugacy. Thus the product has orders at least $-2(1+epsilon)sigma L-O(log N)$ on all remaining coordinates. The excluded labels contribute $o(M L)$ to the determinant estimate. Hence
$ b(B_N)\/M>=N mu-2(1+epsilon)sigma L-o(L). $

*Upper estimate.* For maximizing $S,R$ write $C$ for the remaining labels, $c=abs(C)$ and $Y=I_S J_R$. The negative of the determinant order of $J_(S union R)$ on $C$ equals the determinant order of the projection of $B_N$ to $C$, by duality. It is at most
$ c N mu+O(M sqrt(N)). $
Indeed it is at most the sum of the largest $c$ original Smith orders, by a unit minor of the projected Smith basis. Their total absolute deviation from $N mu$ is $O(M sqrt(N))$ by the variance of the sum of independent uniform letters.

At level $A L$ for a large fixed constant $A$, the two full filtered spaces have codimension $O(M\/N^2)$ by the exponential bound. Impose the two vanishing conditions. Their products have dimension at least $c-O(M\/N^2)$. In fact two spaces of dimensions $p,q$ in $M$ coordinates have product dimension at least $p+q-M$ by the generic vector argument of #result("11.5"). Thus all but $O(M\/N^2)$ Smith orders of $Y$ on $C$ are at most $2 A L$. Every order is at most $N h$, since the primal lattice contains all coordinate vectors times a scalar of that order and the dual contains the coordinate vectors.

Comparing to the lower estimate forces $M-c=O(M L\/N)$, since $mu>0$. Now apply #result("11.8") at its stated level. At least $M-o(M)$ Smith orders of $Y$ are at most $-2(1-epsilon)sigma L$. Of the remaining $o(M)$ orders, use $2 A L$ as a bound for all but $O(M\/N^2)$ and $N h$ for the exceptions. Adding the determinant estimate for the projection gives
$ b(B_N)\/M<=N mu-2(1-epsilon)sigma L+o(L). $
Let $epsilon$ decrease to zero.
]

== When the label at the junction is free

On a star with $k>=3$ leaves and positive lengths $w_i$ take a tensor
$ T=sum_(a=1)^n limits(⨂)_i G_i e_a $
with $G_i$ nonsingular, allowing valued extension. For a vector $y$ let $G_i (y)$ scale column $a$ by order $-y_a$. We compare $T$ with the tensor $T^+$ obtained by inserting one extra copy of the summand label $a$ at the center.

#theorem("11.9", [A formula near zero scale])[
For all sufficiently small $s>0$,
$ Pi_(w,s)(T)=Pi_(w,s)(T^+)=min_(sum_i y_i=0) sum_i L_(w_i,s)(G_i (y_i)). $ <tap-formula>
The second equality holds at every scale. At a given scale, choose a minimizer and use the Gibbs probabilities $p_i$ of the shifted matrices. A sufficient condition for the first equality is
$ sum_i p_(i n)>=2 max_a q_a $
for some common $q$ in the polytopes of #result("11.7"), using as index sets at step $h$ the $h$-column sets attaining the least minor order at that size.
]
#proof[
Use the shifted matrices as the edge pairings, with the shared label tensor at the center. Choose scalars with product one on each label. This realizes either tensor with the stated cost. For the tapped tensor equality follows from #result("7.3") by convex duality, as we detail below.

Common shifts within the individual lists change their costs by constants that cancel. After imposing zero mean on each list the objective is coercive by the largest entry bound on each matrix. Each cost is convex by #result("7.3") and its matrix duality formula. At a minimizer the directional derivative in directions $z_i$ is
$ s sum_i max_(q_i in cal(B)_i) q_i dot z_i. $
Indeed each prefix derivative is minus the largest $z_i (S)$ over its minimizing column sets, and the cost derivative in the individual Smith orders is $-s p_i$. Nonnegativity for $sum_i z_i=0$ implies that the product of the polytopes meets the diagonal, by separation. Any common $q$ makes each $y_i$ minimize the corresponding $L_(w_i,s)(G_i (y_i))-s q dot y_i$. This proves the second equality by #result("7.3").

Write $G_i (y_i)=U_i D_i V_i$ in Smith form with integral invertible outer factors. Absorbing $V_i$ at the center pulls each step of the dual flag back to the span of its first rows in the label space. Its nonzero Plücker coordinates at each jump are precisely the minimizing column sets, by Cauchy–Binet. Thus #result("11.7") gives the central test under the stated condition. Each leaf has full residue rank, so #result("4.3") gives equality for $T$.

To see that the condition holds near zero, subtract from the cost
$ sum_i (w_i log n-s v(det G_i)\/n). $
The difference is $sum_i w_i sum_j (1\/n) log(1\/(n p_(i j)))$ by the Gibbs formula and cancellation of the shifts. At zero shifts it is $O(s^2)$. Each summand indexed by $i$ is nonnegative and vanishes only at uniform probability. Thus at the minimum every $p_i$ tends to uniform, and so does every common $q$, since its entries lie between the extreme entries of each $p_i$. Use $k>=3$.
]

In particular the entire germ of the largest value for regular multiplication in #result("D") is determined by the labelled projected colengths of evaluation. Indeed the two input matrices are transposed evaluations. For the output, complementary minors give the order on column set $S$ as the colength on its complement minus the total colength.

#cor("11.10", [The one-third shift])[
Suppose $B$ in #result("11.5") is Gorenstein and $B^♯=u B$. In split coordinates let $gamma_j$ be the Smith orders of evaluation with coordinate $a$ shifted by adding $v(u_a)\/3$. Then, for every $s>0$ with $3s(gamma_n-gamma_1)<=log(3\/2)$,
$ lim_(N arrow.r infinity) C_s (B_N)^(1\/N)=sum_j exp(-3s gamma_j). $
Thus the rate on any interval immediately to the right of zero determines this list.
]
#proof[
Pair the output by $tr_(A\/K)(u x y)$, a perfect integral pairing. The resulting tensor is symmetric, so the infimum of #result("6.2") is at equal lengths $1\/3$ by convexity. Distribute each $u_a$ equally among the three evaluation columns after extension. The convex minimum in #result("11.9") then has a zero-shift minimizer by permutation symmetry. The ratio of largest to smallest probability is $exp(3s(gamma_n-gamma_1))$. Thus three times the smallest is at least twice the largest, which bounds $2 max_a q_a$ from above. This gives the formula. The exponential sum determines the multiset by linear independence.
]

== Two rates of convergence to the discriminant

Retain the setting of #result("11.5") and put $M=n^N$, $mu=d\/n$. For the three matrices $G_i$ in the diagonal representation of #result("D") let $r_i (y)$ be the standard deviation of the Smith orders of $G_i (y)$ from #result("11.9"), with equal mass on all $n$ orders. Define
$ kappa=inf_(sum_i y_i=0) sum_i r_i (y_i), quad
 E_N (s)=log C_s (B_N)-N(log n-s mu). $

#theorem("11.11", [Uniform estimate in the two parameters])[
Suppose $d>0$. There are constants $c,C>0$ depending only on the order such that, for all sufficiently large $N$ and all sufficiently small $s>0$,
$ c(s sqrt(N)+N s^2)<= E_N (s)<= C(s sqrt(N)+N s^2). $
Thus $E_N (s)\/(N s)=O(1\/sqrt(N)+s)$, giving the joint limit in #result("11.5"). In particular $N mu-delta(B_N)$ is of order $sqrt(N)$, whereas $N mu-b(B_N)\/M$ is asymptotic to $2 sigma sqrt(N log N)$. If $s arrow.r 0$ and $s sqrt(N) arrow.r infinity$, then
$ E_N (s)\/(N s^2) arrow.r kappa^2\/2. $
In the Gorenstein case $kappa$ is three times the standard deviation of the list in #result("11.10").
]

We first prepare two facts about the centered lattice $P$ of #result("11.6"). Choose the shift $x$ invariant under the Galois group by averaging minimizers. This is possible by convexity of the squared norm and invariance of the valuation. Write $a$ for the centered Smith list as before.

#lemma("11.12", [Coordinate projections])[
For $Q=P$ or $P^∨$, the following assertions hold over a splitting extension, allowing real orders.
+ Independently rescale the $M$ coordinates of $Q^(⊗ N)$ by arbitrary nonzero scalars. At most $(1-rho+o(1))M$ of the resulting Smith orders lie in any open interval of radius $sigma sqrt(N)\/5$, where $rho=bb(P)(Z<=-1\/5)>1\/3$ for a standard normal variable $Z$. The estimate is uniform in the scalars and interval.
+ Take three spaces at level $-K sqrt(N)$ from #result("11.8"), two from $P$ and one from $P^∨$, for a sufficiently large fixed $K$. There are three pairwise disjoint sets of coordinates such that projection onto the respective set is injective on each space.
]
#proof[
*Random pivot sets.* For $P$ assign the weights $a_j$ bijectively to coordinates so that at every jump the coordinates assigned the first $j$ weights form a row basis for the flag step $F_j$. There is a probability distribution on these assignments under which the weight at every coordinate has mean zero. Indeed, for any vector $z$, process the rows by decreasing $z_i$, selecting an independent set greedily at each step of the flag. These sets are nested because independence of a row from preceding rows persists on the larger space. Thus all the maxima in the #link(<balance-flag>)[shift inequality] are realized simultaneously. Summation by parts gives an assignment whose scalar product with $z$ is nonpositive. Apply separation. The same argument applies to the dual.

Take independent assignments in the $N$ slots. At each level $b$ the words of assigned sum at most $b$ give an invertible coordinate projection of $V_b (Q^(⊗ N))$. In one slot take an adapted basis triangular in the assigned row order, by clearing each successive set of pivot rows using earlier columns. In the power this is still triangular after ordering by total weight, breaking ties lexicographically.

*The interval bound.* At level $-sigma sqrt(N)\/5$ each word with all letter counts within $N^(3\/4)$ of $N\/n$ is selected with probability $rho+o(1)$ uniformly. Its independent bounded weights have mean zero and total variance $N(sigma^2+o(1))$, so the central limit theorem applies along every sequence of such words. Only $o(M)$ words are exceptional. On any set $S$ of coordinates the projected rank is therefore at least $rho abs(S)-o(M)$ by averaging pivot counts.

For an interval centered at $q$ use $S$ consisting of the coordinates whose rescalings have orders at most $q$. Projecting to $S$ gives at least this many Smith orders at most $-sigma sqrt(N)\/5$ before rescaling, by the definition of $V_b$. On $S$ rescaling can increase each order by at most $q$, by applying the inverse scalings. Projection itself cannot decrease orders. On the complement apply the same argument to the dual with inverse scalings to count orders above the interval. Addition gives the bound.

*Three projections.* At level $-K sqrt(N)$ each word is selected with probability at most $1\/3$ for large $K$ by Chebyshev's inequality, since even the individual variances are bounded. In each space the subspace supported on any set $S$ has dimension at most $abs(S)\/3$, by averaging over invertible projections. The sum of these dimensions for the three spaces is at most $abs(S)$.

This is the #link("https://www.maths.nottingham.ac.uk/plp/pmadw/PG/matroid.ch3.pdf#page=8")[Rado–Hall condition]. In the direct sum of the three duals, of dimension $l$, give each coordinate a choice of its three evaluations in separate summands, or one of $M-l$ extra basis vectors in a complementary space. The union of the choices at any nonempty set of coordinates has rank at least its size, by applying the supported dimension bound to the complement. Independent representatives therefore exist. The chosen evaluations in each dual form a basis.
]

#proof(of: [#result("11.11")])[
*Lower bound of order $s sqrt(N)$.* Apply the first step of #result("11.5") to a decomposition in the power, using the first $M$ orders $beta_j$ and shifts $u_(i j)$ there. After the three divisions the tensor is integral. Its diagonal representation matrices $A_i$ have total determinant order
$ D=M N mu-sum_(j<=M) beta_j. $
Let $l_i$ list the minimum column orders of $A_i$. Then
$ c_i=v(det A_i)-sum_j l_(i j)<=D, $
by contracting leg $i$ with a generic integral covector and taking the determinant of the resulting integral matrix. The generic contraction attains all the column minima simultaneously.

The matrix obtained by normalizing these columns to order zero has determinant order $c_i$. Restore the row factors of orders $u_(i j)$ after this normalization. Its Smith list dominates the sorted shifts entrywise, with total excess $c_i$. On transposing, this matrix represents an independent coordinate rescaling of either $P^(⊗ N)$ or its dual, since the initial changes at the leaves were integral isomorphisms.

On some leg at least $2M\/3$ shifts are equal to $beta_M\/3$, since at most $M$ orders are strictly below $beta_M$ across all three legs. By #result("11.12"), at least $(rho-1\/3-o(1))M$ of those entries increase by at least $sigma sqrt(N)\/5$. Here use the interval of the lemma starting just below the common shift so that it contains the entire first increment of length $sigma sqrt(N)\/5$. Thus $D>=c M sqrt(N)$ for some $c>0$. The arithmetic–geometric mean on the first $M$ terms gives the desired lower bound.

*Upper bound for bounded $s sqrt(N)$.* Fix $H>0$ and suppose $s sqrt(N)<=H$. We construct a decomposition using exactly $M$ slices with controlled entry orders. Work with the three integral input lattices $B_N,B_N,B_N^♯$ in the trace form, with signs $epsilon_i=1,1,-1$ respectively. At a word $j$ let $x(j)$ be the sum of its shifts $x_a$. The centered coordinate order of a vector $v$ on leg $i$ is its order at $j$ minus $epsilon_i x(j)$.

We partition the labels into invariant sets $S_i$ so that any integral input on leg $i$ vanishing on $S_i$ has centered orders at least $-C_0 sqrt(N)$ on all but a common exceptional set of size at most $M exp(-A sqrt(N))$. Here $A$ may be chosen as large as needed, and $C_0$ may depend on it. On split points use #result("11.12") and distribute the leftover labels arbitrarily. Otherwise take a prefix of length $O_A (sqrt(N))$ as in #result("11.5"), so prefixes with nontrivial stabilizer give at most the indicated exceptional count. Put those words in $S_1$. On each free orbit use the three disjoint projections on the suffixes at a representative, distribute leftovers and transport equivariantly. A vector vanishing on the assigned suffixes cannot have a centered order below the chosen level, since scaling to minimum order zero would give a nonzero residue vector killed by the indicated projection. Both the prefix evaluation costs and its centering shifts are $O_A (sqrt(N))$.

Start the following increasing filtration at $t_0=C_0 sqrt(N)$. On each input lattice require centered orders at least $-t$ at all nonexceptional words and require vanishing on those words in $S_i$ with $x(j)<N mu-t$, and on the exceptional words in $S_i$. Stop at $C_1 N$ by taking the full lattice there. Choose $C_1>mu$ independently of $A$. These spaces contain the entire vanishing submodule on $S_i$.

The codimension of the reduction inside the original lattice modulo its uniformizer is bounded by
$ C M (exp(-c t^2\/N)+exp(-A sqrt(N))) quad (t_0<=t<C_1 N). $
For the coordinate equations this follows by counting excluded words using the exponential tail bound for sums of bounded uniform letters, since $x$ has mean $mu$. Each equation over the splitting field costs at most its degree in ground field equations. For the centered order conditions work in a fixed integral input basis and round each required shift $epsilon_i x(j)$ upwards to an integer. Over the splitting field, the resulting evaluation matrix has Smith orders within one of the sums of $N$ letters from the list $a$ or its reverse negative. Kill the input coordinates in Smith bases whose orders are below $-t$. Their number satisfies the same exponential estimate by mean zero. These equations too cost at most the fixed extension degree per coordinate. The joint kernel is saturated over the ground ring, proving the claimed bound.

Choose an integral basis beginning with a basis of the vanishing submodule, called the inactive vectors. Lift the remaining vectors from a basis adapted to the nested reductions, giving each its first level $t$. Give the inactive vectors level $t_0$. There are exactly $M$ active vectors over the three legs. In each nonzero entry of the form on these bases at least one leg is active. Let $t$ be the largest active level in that entry. If a word contributes to the entry, its assigned leg must be active. At a nonexceptional word the three orders sum to at least
$ x(j)-3t>=N mu-4t $
unless the last level has been reached. A nonzero contribution on an exceptional word requires the last level. Whenever that level occurs the bound on the entry follows from integrality.

Assign each entry to a largest active level. By row addition the cost is at most $exp(-s N mu) sum_"active" exp(4s t)$. Divide the sum by $M$. Above $t_0$ the fraction of levels exceeding $t$ is bounded by the three codimension estimates. Integrating these bounds against $4s exp(4s t)$ gives
$ frac(1,M) sum_"active" exp(4s t)<= exp(4s t_0)+O_H (s sqrt(N)). $
Indeed substitute $t=u sqrt(N)$ in the Gaussian integral and take $A>4 H C_1+1$ in the exceptional term. This proves $E_N (s)=O_H (s sqrt(N))$.

*The range $s sqrt(N) arrow.r infinity$.* Put $P(s)=inf_w Pi_(w,s)(T)$ over positive lengths of sum one. At fixed such lengths, #result("11.9") gives
$ lim_(s arrow.r 0^+) frac(Pi_(w,s)(T)-log n+s mu,s^2)
   =min_(sum_i y_i=0) sum_i frac(r_i (y_i)^2,2 w_i). $
Indeed compare to zero shifts and subtract the means of the individual Smith lists. The remaining log sums above their uniform bounds are nonnegative and total $O(s^2)$. As in #result("11.6") the centered lists are bounded, giving uniform Taylor expansion there. We can normalize each shift vector to mean zero. Bounded centered lists then bound all shifts by the minimum entry orders, since the matrices have no zero columns.

The infima over $w$ converge to the infimum of this limit. To see this, the functions on the left before passage to the limit are convex and nonnegative. They converge locally uniformly on the open simplex by convexity. Mix any sequence of near minimizers with a fixed interior point in a fixed positive proportion to stay in a compact interior set. Convexity gives the lower limit inequality on sending this proportion to zero. The upper limit inequality follows by fixed trials. Optimizing the lengths for fixed shifts by Cauchy–Schwarz now gives
$ P(s)=log n-s mu+s^2 kappa^2\/2+o(s^2). $
Here $kappa>=3 sigma>0$ by the definition of $sigma$ on the primal and dual lattices. Comparison with #result("11.10") gives the stated Gorenstein formula.

The lower estimate of #result("6.2") sharpens here to
$ log C_s (B_N)>=N P(s)-O(1+s sqrt(N)). $
Indeed use the minimizing lengths with each coordinate at least $epsilon$ as in that proof. With $h=min_i H(p_i)$, we have $h-s c>=P(s)-O(epsilon)$ and $h-2s c<=P(2s)$ by the entropy formula. Thus $log n-h=O(s^2+epsilon)$. For $epsilon<=s^2$ all probabilities differ from uniform by $O(s)$ by the entropy Hessian at its strict maximum. The information variances are $O(s^2)$. Use $u=C s sqrt(N)$ in the same proof and send $epsilon$ to zero.

Finally fix positive lengths of sum one and any fixed shifts of sum zero with rational entries. All scalars may be realized in a fixed finite extension. In Smith bases of the shifted matrices the entries of the form have orders at least the sums of the corresponding orders. Write $D_i$ for the matrix value on leg $i$. In the power, for each entry the three numbers
$ (N D_i+s alpha_i)\/w_i, $
where $alpha_i$ denotes the row order in the matrix power, have weighted mean $N sum_i D_i+s sum_i alpha_i$. Assign the entry to a least number. Each row assigned to leg $i$ therefore contributes at most
$ exp(N sum_j D_j) exp(-(N D_i+s alpha_i)\/w_i). $
The last factors sum to one over the rows on that leg. Descend each rank-one slice in the original coordinates by expanding its two factors in a fixed extension basis as in #result("6.1"). The number of terms per slice and all losses in order are bounded independently of $N$, so
$ log C_s (B_N)<= N sum_i D_i+O(1) $
for bounded $s$. Divide after centering by $N s^2$, pass to the limit and take the infimum over these fixed trials, using continuity in the shifts. This proves the limit in the remaining range. Together with the bounded range it gives the uniform two-sided estimate, since any sequence with $N$ growing and $s$ decreasing to zero has a subsequence in one of these two regimes.
]

== How far multiplication can depart from evaluation

At fixed positive arm lengths $w_1,w_2,w_3$ put $W=sum_i w_i$. Use the third leaf for the output. The following comparison keeps the entire labelled table in #result("E") fixed within each pair. The ranks of the orders may grow.

#theorem("11.13", [Unbounded separation])[
Over $QQ[[t]]$, $v(t)=1$, at any prescribed scale $s>0$ there are pairs of split orders of the same rank with identical projected colengths on every subset, for which the difference of the regular multiplication log values is arbitrarily large, uniformly over all local functionals. The orders in each pair have identical Smith orders and discriminant valuation. For each pair the *largest* regular values agree at all sufficiently small scales. The orders may both be chosen Gorenstein.
]
#proof[
Use the #link(<grid-order>)[orders] of #result("7.15") with two inputs of dimension $n$, one output coordinate and $z=t^l$. Choose the bilinear forms $T$ once of rank one and once of rank $n$. We can make the orders of *all* square minors of the two evaluation matrices identical, simultaneously for every $m,l$.

Indeed, remove the fixed column powers of $z$. The entries depending on $T$ occur only in the row of the added point in each copy. In a square minor without the unit column the copies separate into blocks. For a nonzero determinant each block must be square. With the unit column included there must be exactly one block with one extra row, counting the common origin separately. Expansion in that column again factors the determinant, with the unit column assigned to that block. Every factor is therefore one of finitely many affine linear forms in the entries of $T$. None of the nonzero forms vanishes identically on rank-one matrices, by varying one entry at a time. Choose rational rank-one and invertible matrices avoiding all those zeros. This proves the assertion.

In particular all projected colengths agree. The regular tensor has the diagonal decomposition of #result("11.9") with the transpose of the evaluation matrix on both inputs and its inverse on the output. Complementary minors of the inverse give identical orders there as well. Thus the minima in the #link(<tap-formula>)[formula near zero] agree, proving the small-scale assertion.

The symmetrized map in #result("7.15") is the scalar form with matrix
$ mat(0,T; T^"T",0). $
Its rank is twice the rank of $T$ and all finite Smith orders are zero. As $m,l$ tend to infinity the #link(<split-estimate>)[estimate] gives the regular log values
$ W log m+(w_1+w_2) log (2 "rank" T)+o(1). $
Their difference tends to $(w_1+w_2)log n$, uniformly as claimed.

To impose the Gorenstein condition apply the #link(<duplication>)[duplication] of #result("7.15") with the same $u$ for both orders. Let $E$ be the old label set. Write $d_B (S)$ for the projected colength and $d_(C_u)(P,Q)$ for the projection on $P$ in the first copy and $Q$ in the second. For sufficiently large $v(u)$, with $R=P inter Q$,
$ d_(C_u)(P,Q)=d_B (P union Q)+abs(R) v(u)+d_B (E without R)-d_B (E). $
Indeed take differences on the overlaps and retain one of each remaining coordinate. The projected lattice becomes the product of the projection of $B$ on $P union Q$ and the projection of $u B^∨$ on $R$. Corrections on $Q without P$ can be subtracted independently since all coordinate truncations of $u B^∨$ lie in $B$ for large $v(u)$. Complementary minors give the last two terms. Thus the small-scale argument still works. The column minima use projected colengths on the inputs and complementary ones less the full colength on the output.

On duplication the limiting log value as $v(u) arrow.r infinity$ lies between the largest of the three output placements and that number plus $W log 3$. By the preceding estimate the difference of the two maxima tends as $m,l$ grow to $(max_(i<j)(w_i+w_j)) log n$. Thus the separation remains unbounded. All approximations are uniform in the functional at the fixed scale by the entry bounds.
]

By #result("11.4") the valuation vector sets also agree. For each fixed pair the same construction works over $QQ_p$ for all sufficiently large primes by keeping the nonzero rational minors of the unscaled matrices units. In that case even the laws of the coordinate valuations agree.

== What the tensor powers restore

Fix a valued field $K$ and $n$ labels $E$. For a split order $B subset O^E$ write $M$ for its evaluation matrix in a lattice basis, with rows indexed by $E$, and $g=M^(-1)$. For $r>=1$ let $B_r=B^(⊗ r)$ and $d_r (S)$ be the least order of a maximal minor of the rows $S subset.eq E^r$ of $M^(⊗ r)$. Use order zero on the empty set.

#theorem("11.14", [Recovery from the powers])[
The following three sets of data determine one another.
+ The projected determinant orders $d_r (S)$ for all $r,S$.
+ The numbers $h_r (y)=nu(g^(⊗ r) y)$ for all $r$ and all vectors $y$ on $E^r$ with entries in the prime field.
+ All largest tree values obtained as follows. Use tensors with entries in the prime field in the labelled coordinates. At each site use finite direct sums of tensor products of $K^E$ and its dual. Compute the value in the bases induced by a lattice basis of $B$ and its dual basis.

Two orders in $O^E$ have identical data exactly when two isometric embeddings of $K$ into a common valued field make their extended labelled orders coincide. The embeddings may differ on $K$.

Thus evaluation at one tripod and scale recovers the largest regular multiplication values for a fixed tree shape at all lengths and scales. A *single finite power table* suffices, with exponent depending only on rank and tree shape. Over $QQ_p$ the tables determine the labelled lattice $B$ itself.
]

The field is given. Even all tables of $O^E$ cannot identify the characteristic. By #result("E") and #result("11.4") we may use either labelled evaluations on the normalization or valuation vector sets. No additional vector as in #result("7.4") is needed.

*Increasing a contact.* For any full lattice $L$ of functions on a finite set write $d_L (P)$ for its projected determinant order on $P$ and $d(L)$ for the order on the entire set. If all pairs of labels in $E$ have projected order zero then $B=O^E$. Indeed for any label one can separate it from each other label by a function taking values one and zero on that pair, then multiply these functions. Otherwise let $b>0$ be the largest pair order. The projection on a maximizing pair is
$ D_1=O(1,1)+O(0,z), quad v(z)=b. $
This follows by subtracting constants. Write $D_a$ for the analogous lattice with $z^a$, $a>=1$ integral. We have $z^(n-1) O^E subset.eq B$. For each $i$, multiply $n-1$ functions taking value $z$ at $i$ and zero at one of the other labels in turn. The pair projections supply these functions.

We can read the tables of $B_r$ tensored with arbitrary copies of $D_1$ by restricting labels in the extra factors to the chosen pair. In fact we can use arbitrary $D_a$ in their place. For a subset $S$ of the labels of $L ⊗ D_a$, let $P$ denote the labels where the zero bit is selected. Pull $S$ back to $S'$ by sending a bit string of length $a$ to one exactly when all its bits are one. Then
$ d_(L ⊗ D_1^(⊗ a))(S') = d_(L ⊗ D_a)(S)+(2^a-2)d_L (P)+a(2^(a-1)-1)b abs(P). $ <increase-contact>
Indeed at the bit string indexed by $U subset.eq [a]$ the values have the form
$ sum_(J subset.eq U) z^(abs(J)) X_J, quad X_J in L " independently". $
At each label in $P$ we observe all proper subsets. By inclusion and exclusion we obtain the individual terms for proper $J$. Replace the empty term by the sum of those terms. This also amounts to replacing $X_emptyset$ on the source by itself plus a combination of the other variables, preserving independence. The new sum and the value on the all-one string give the $D_a$ part. The nonempty proper terms on $P$ contribute the two remaining summands. This proves the #link(<increase-contact>)[identity], which can be applied successively.

*Testing sums of lattices.* Put $L=B_r$, $N=n^r$, $a=r(n-1)$. For any finite list of integer vectors $y_1,dots,y_j$ on these $N$ labels, read in $K$, we can recover
$ d(L+sum_(u=1)^j "diag"(y_u)L). $ <membership-cost>
Start with variables $Y_1,dots,Y_j$. Introduce $Z_1,dots,Z_l$ in order, with each equation setting $Z_v$ plus a sum of distinct earlier variables equal to zero. Arrange that for each label $i$ a sum of distinct variables represents $sum_u y_(u i)Y_u$. This is possible by negation, copying by two negations and addition.

Take one more variable $X$. Tensor $L$ with $D_a$ for each of the $1+j+l$ variables. At every label $i$ select the zero string, the indicator strings of the variables on the left of each equation, and the string selecting $X$ and the sum for $i$. The strings are distinct since each equation introduces a variable and only the last string uses $X$.

Subtract the zero-string values and divide the other rows by $z^a$. In the subset expansion the singleton variables are independent vectors in $L$. The linear terms give the $l$ equation values followed by $X$ plus the selected sums. Eliminate the equation values by triangular integral operations on the source and target. The linear image becomes
$ L^l ⊕ (L+sum_u "diag"(y_u)L). $
This contains $z^a O^(N(l+1))$ by the choice of $a$. The higher terms land in this sublattice and have independent source variables, so the image is unchanged. The observed determinant order is therefore the #link(<membership-cost>)[desired number] plus $(l+1)(d(L)+a b N)$, restoring the constant and the row divisions.

*Recovering an entry order with finitely many tests.* For nonzero $y$ over the prime field, clear denominators and remove the common divisor to assume it comes from a primitive integer vector. Thus $nu(y)=0$. In a common Smith basis for $L$ and
$ L'=L+"diag"(y)L $
let $alpha_1<=dots<=alpha_N<=0$ be the exponents for $L'$ relative to $L$. Then $alpha_1=h_r (y)$. Indeed $h_r (y)<=0$ by integrality of $M$, and a scalar multiple of $L'$ by an integral scalar is contained in $L$ exactly when the same multiple of $y$ belongs to $L$, since $L$ is a unital order.

For $1<=j<=N$ sum the $j$ lattices obtained by replacing just one factor in $L^(⊗ j)$ by $L'$. The #link(<membership-cost>)[preceding construction] gives the determinant order of the sum by using the $j$ vectors $y_(i_1),dots,y_(i_j)$ on tuples $(i_1,dots,i_j)$. Relative to $L^(⊗ j)$ the exponent at a basis word is the minimum of the corresponding $j$ exponents. Thus the order of the sum less $d(L^(⊗ j))$ is
$ e_j=sum_(i=1)^N ((N-i+1)^j-(N-i)^j) alpha_i. $
Write $binom(x,N)=sum_(j=1)^N c_j x^j$. Since this polynomial vanishes at $0,dots,N-1$ and takes value one at $N$, we obtain the exact formula $h_r (y)=sum_(j=1)^N c_j e_j$.

If the integer coordinates use at most $b_0$ binary digits in absolute value, with $b_0>=1$, at most $3b_0-1$ variables per $Y_u$, including itself, suffice. Start with both signs. To double, make a copy by negating the negative, add the two positive copies with negative sign and negate once more. Select the required signed powers of two in the final row. By the #link(<increase-contact>)[contact formula] we need at most
$ r N (n+(n-1)(3b_0-1)N) $ <power-count>
copies of $B$, using $r j$ for the main lattice and $r j(n-1)$ for each binary factor. Any shorter power table is obtained by fixing the extra labels, since evaluation at each label maps $B$ onto $O$. Over $QQ_p$ even $h_1$ on rational vectors determines the lattice by density.

*The reverse direction.* For $A=M^(⊗ r)$ complementary minors give
$ d_r (S)=v(det A)+nu(limits(⋀)_(i in E^r without S) A^(-1) e_i). $
Use $S=emptyset$ to recover the determinant term first. Exterior powers embed in tensor powers by alternating sums with no division. This preserves minimum orders since distinct basis wedges have disjoint word supports. Hence the $h_r$ give all the displayed quantities.

*Polynomial measurements.* The second data occur at a single site by #result("2.1"). We prove that they suffice for the third. They already give the entry orders of prime-field arrays transformed by mixed tensor products of $g$ and $g^(-"T")$. Indeed the latter matrix is the exterior power of degree $abs(E)-1$ of $g$ divided by $det g$, up to signed basis changes. Use the same exterior embedding and take minima on direct sums.

Write the array to be measured as $X=(limits(⨂)_i R_i (g))X_0$ with the indicated mixed actions and $X_0$ over the prime field. For each form $P$ of #result("3.3") use independent square matrices of variables $A_i$ at the sites. It suffices to know the coefficient order of
$ P((limits(⨂)_i A_i)X)=P((limits(⨂)_i A_i R_i (g))X_0), $ <regular-polynomial>
since at order-zero Gauss variables each $A_i$ is integral invertible. This is substitution in a fixed prime-field polynomial. On the space $V$ of linear polynomials the substitution acts by the direct sum of copies of $R_i (g)$, one per row. On degree $d$ it acts by the corresponding symmetric power.

*Integral polarization.* Here is one way to recover the coefficient order in every characteristic. For a finite free space $V$ of dimension $m$ consider the natural map from $"Sym"^D V$ into $V^(⊗ D)$ obtained by summing over the permutations of $D$ slots and dividing over $ZZ$ by
$ c_D=gcd_(abs(alpha)=D) product_i alpha_i!, $
where $alpha$ runs over $m$ nonnegative counts of sum $D$. On a monomial of counts $alpha$ each word of these counts has coefficient $(product_i alpha_i!)\/c_D$, an integer. Thus the divided map is defined and equivariant integrally by polynomial identity, including when the original sum would vanish in the field.

For $D>=d$ multiply a degree-$d$ form by the product of $D-d$ arbitrary vectors before applying this map. This gives an equivariant map
$ "Sym"^d V arrow.r V^(⊗ D) ⊗ (V^*)^(⊗(D-d)). $
It preserves minimum entry orders for the following choices. Take $D=d$ in residue characteristic zero or greater than $d$. For residue characteristic $p<=d$ take the first power $Q$ of $p$ greater than $d$ and put $D=m(Q-1)$. The list with all counts $Q-1$ minimizes the $p$-adic order of the factorial product. Indeed for each $p^a<=Q$ this list maximizes the sum of remainders and so minimizes the sum of integer quotients. For higher powers all its quotients are zero. Apply the factorial valuation formula. The divided coefficient on this list is therefore a unit. For each monomial of degree $d$ choose complementary counts to reach this list. Evaluating on the corresponding extra basis vectors, any output word with all counts $Q-1$ reads exactly that coefficient times the unit. This proves the assertion.

Apply the mixed tensor calculation to this map for the #link(<regular-polynomial>)[polynomial above]. For a fixed integer input array, fixed format and fixed tree shape we need only a bounded tensor power table, independent of the valued field. Indeed #result("3.3") uses a finite integral list independent of lengths and scale. Each degree adds just finitely many polarization choices, all integral. The #link(<power-count>)[bound] applies to the resulting fixed integer arrays after dividing out common factors, with zero reductions handled separately.

*A common field.* For a matrix $Z$ of independent Gauss variables of order zero, the same polynomial argument with one copy of $g$ gives the values $v(P(Z g))$ of all prime-field polynomials. For an inhomogeneous polynomial take the minimum over its homogeneous parts. Thus the data determine the valuation of the rational function field generated over the prime field by the entries of $Z g$. They are algebraically independent since $g$ is invertible.

For two orders with the same data identify these subfields by matching the two matrices. Their ambient valued fields admit isometric embeddings into one real-valued field agreeing on the identified subfield. To see this, first adjoin a common Gauss variable of order one. Every finite list of field relations over the shared field and comparisons of valuations of powers with powers of this variable realized in the first field is realized in an algebraic closure of the second by quantifier elimination #citekey("Mar"). Index these choices by finite lists involving elements of the first field, including their sums and products as needed. Use an ultrafilter containing every tail and the #link(<sequence-field>)[construction by sequences] in Supplement S1. Rational comparisons preserve the precise order of each nonzero element in the limit. This gives one embedding alongside the constant embedding of the second field.

Now $(Z g)^(-1)=M Z^(-1)$ is a lattice basis since $Z$ is integral invertible. Thus the two labelled orders coincide after these embeddings. Conversely such an identification preserves every projected determinant order by base change. Moreover the joint ranges of values over all local functionals then agree on the indicated tensors. Extend a functional along one embedding by #result("2.4") and restrict it along the other. #h(1fr)#box[$square.stroked$]

*The number of powers.* Over $QQ((z))$ there is no fixed truncation capturing the entire equivalence even in rank three. Take $B=O[z x]$ with $x=(0,1,a)$ for rational $a!=0,1$. Up to any fixed tensor exponent, all projected orders are constant outside finitely many $a$ since the relevant matrices have polynomial entries in $a,z$. But $h_1 (x)=-1$ for its own order and $-2$ for any other parameter, by interpolation in $1,z x,z^2 x^2$. The single test vector here varies with the pair of orders.

On page 31 of the notes, select $(i,5-i)$ in the square, so $y=5-x$. For orders below four we have $1,x,y,x^2+epsilon x^3,y^2+epsilon y^3$ of costs $0,2,2,3,3$. For $epsilon=0$ their rank is three and $x^3$ enters at order four, giving colength nine. For $epsilon=1$ the cubics are independent modulo $1,x$, giving eight.

== Labelled configurations with and without signs

Let $L subset K^E$ be any finitely generated $O$-submodule. It is a lattice in its span. Use the tables $d_r (S)$ of #result("11.14"), with infinite values for rank deficiency. Equivalently, if $L$ is generated over $O$ by the rows of a matrix with labelled columns $v_i$, take orders of wedges of the columns $v_(i_1) ⊗ dots ⊗ v_(i_r)$.

For $K$ ordered with convex valuation ring, the *signed valuation vector* of $x$ records $(v(x_i),"sgn"(x_i))$ at every label, including $(infinity,0)$ at zero. Over $RR((t))$ with $t$ positive infinitesimal we take the sign of the leading coefficient.

#theorem("11.15", [Ordered extensions])[
Two such modules over an ordered valued field have equal sets of signed valuation vectors in all tensor powers exactly when, after order-preserving isometric embeddings into a common ordered valued field with convex valuation ring, they agree up to rescaling the coordinates by positive units.

For split orders the extended labelled orders then coincide.
]

#theorem("11.16", [Projective equivalence])[
Over any valued field the tables of two such modules coincide in all powers exactly when, after isometric embeddings into a common valued field, the modules agree up to separate coordinate scalings by units.

In particular the labelled matroids of all represented tensor powers over a fixed field determine the configuration up to projective equivalence after field embeddings, taking the spans as ambient spaces. For ordered fields the sign vectors of the row spaces give the version with positive scalings and ordered embeddings.
]

For factorization of represented matroids see #citekey("HLWW"). Here we fix the labels and ask how much of a representation its powers determine. For example, take columns $(1,0),(0,1),(1,1),(1,a)$ over $QQ$, with $a!=0,1$. The matroid is constant. In the square, columns $11,23,32,44$ have determinant $a(2-a)$.

#proof(of: [#result("11.15") and #result("11.16")])[
For split orders, coordinate rescaling by a vector of units can be dropped. This vector belongs to the target order as the image of one, so multiplication by it preserves the target order, by the unit determinant.

The indicated transformations preserve minor orders. In the signed case test a tuple of orders from the original value group, allowing infinity. Impose the required zeros, then the lower bounds on the remaining coordinates. These lattice operations commute with extension by Smith reduction. Divide each remaining coordinate by a positive scalar of the prescribed order. Strict sign inequalities on the residue image descend by linear elimination over ordered fields. Thus the signed data also agree.

We prove both converses. The common step turns the tables into tests for linear equations. To use them without signs we pass to determinant ideals. With signs we will instead average positive solutions to read the signs of polynomial coefficients.

*Binary factors.* Signed data give the tables by #result("11.4"). Delete the zero coordinates and normalize each coordinate projection to $O$ using the known singleton orders, with positive scalars in the ordered case. Undoing this after embedding introduces at most unit factors.

In any power impose zero on labels $P$ and retain two labels $i,j$ with $P i j=P union {i,j}$ independent. Write $d$ for the table in this power. The two projection orders are $d(P i)-d(P)$ and $d(P j)-d(P)$, by the kernel rule of #result("11.4"). Up to coordinate scaling the pair gives the binary lattice
$ O(1,1)+O(0,z), quad v(z)=d(P i j)+d(P)-d(P i)-d(P j). $
Indeed after normalizing both projections take a lift of one in the first. If this *contact* is positive the second entry must be a unit. Its sign, when needed, is determined by the signed vectors. Contact zero gives $O^2$. These operations are available in any factor by imposing zeros on complete fibers, since kernels split off. For a dependent list of required zeros use an independent subset spanning it.

The group $G subset RR$ generated by the contacts contains all finite projected orders by induction on independent sets. Suppose some contact $h$ is positive. We may use binary factors of contacts $a+c_1,dots,a+c_m$ for any finite list $c_j in G$, with $a in G$ arbitrarily large. Express each $c_j$ as a difference of sums of contacts and take $a$ the sum of all subtracted terms plus a large multiple of $h$. For each factor combine the bits by the #link(<increase-contact>)[contact formula], which adds the contacts even for different bits. With dependent labels, an infinite correction $d_L (P)$ just means the requested rows are already dependent at bit zero. Otherwise all corrections are finite and in $G$.

In the signed case we may further impose lower bounds on any entries and read signs and orders at one common bit string across any labels. Flip outputs of combined factors as needed so that the chosen string has just one preimage, all ones. The binary lattice is unchanged by the flip. Impose each lower bound on the entire preimage of its entry. The integral row operations of the #link(<increase-contact>)[identity] preserve the bounds within each fiber and leave the singleton fibers untouched. Conversely lift a solution by making it constant on fibers, using the all-bit monomial for each product. The original pair scalings are corrected by the known orders and signs.

*Linear tests.* Put $A=L^(⊗ r)$. Use variables $X_j in A$ and scalar factors $u_j$ with $v(u_j)=c_j in G$, positive in the signed case. At each word $w$ independently form any finite list of outputs
$ sum_j a_(w j) u_j X_j (w), $ <linear-membership>
with coefficients in the prime field, varying also with the output. When $A$ is full we can read the determinant order of any full joint output image. Consequently we can impose some independent outputs equal to zero and read the projected orders of the others on the kernel whenever finite. For integer coefficients, or rational coefficients in an ordered field, these determinant orders lie in $G$.

Indeed clear denominators on the outputs, correcting their determinant orders. As in #result("11.14") use auxiliary variables of the same weight as $X_j$ to form integer multiples by addition and negation. Supply a binary factor of contact $a+c_j$ for each variable, using the scalar $t u_j$ with $v(t)=a$. Select the zero string, the strings for all addition equations and a string for each desired output, using fresh copies to keep strings distinct. Subtract the zero values and divide by $t$. The linear terms give the outputs together with the auxiliary equations, which eliminate triangularly with known determinant contributions. Higher terms are absorbed for large $a$ since this fixed linear image is full. The eventual corrected determinant order therefore suffices.

For signed data, even when $A$ has smaller rank, we can test whether the #link(<linear-membership>)[outputs] can all be zero while designated entries $X_j (w)$ are units of prescribed signs. Only lower bounds and signed orders in $G$ are needed, on arbitrary subsets of labels.

Here are details of how to read several signs. Tensor $A$ with enough copies of the original normalized pair of contact $h$ to give a distinct extra bit string to each designated entry. These are single pairs, with their sign corrections known. Every variable now gives vectors in $A$ indexed by these strings, all congruent modulo the maximal ideal. Impose the same equations at every string. Introduce one further variable $Z$ in this enlarged lattice with scalar $u$ of sufficiently negative order in $G$. At the string assigned to $X_j (w)$ impose the additional equation
$ u Z(w)+u_j X_j (w)=0 $
at that word only. At all these positions read the same bit string selecting just $Z$. Require the opposite of the designated sign and order $a+c_j$, since after subtracting the constant this string reads $t u Z$. This is possible since we can prescribe the values of $u Z$ independently at these separate strings and single words. Indeed each word projection of $A$ is onto $O$ and the extra pair factors are full. Thus a genuine solution extends by constant copies, with a suitable $Z$.

For the converse require the zero-string values and equation errors to vanish to arbitrarily high finite order after division by $t$, taking $a$ still larger. All higher terms disappear to this precision. The sign readings force the prescribed signed units at their assigned strings, hence at every string by congruence. The approximately satisfied linear equations have exact solutions with the same reductions. Apply Smith reduction to the fixed linear map on the source lattices, taking the precision greater than every finite Smith order and each $c_j$. This also explains why lower bounds on just the original entries suffice.

*Full lattices without signs.* Write $L=M O^n$, $L'=M' O^n$ with $n=abs(E)$, and assume equal tables. If no contact is positive, both lattices equal $O^n$ by their determinant orders. Otherwise fix $z$ of positive order $h$ as above. With $X_j in z^(-l) A$ we can now impose
$ (sum_j a_(i w j) X_j (w))_w in z^(c_i) A $
for integer exponents and prime-field coefficients, and measure the minimum order of any one coordinate of any variable. Indeed subtract a fresh vector of $z^(c_i) A$ for each $i$ and apply the kernel rule to the coordinate in question. Both joint images are full since the subtracted vectors vary independently and the constraints still permit the variables to range over a sufficiently small lattice.

Denote the prime field by $k_0$ and set
$ R=K ⊗_(k_0) K, quad
 R_0={sum_l a_l ⊗ b_l: v(a_l)+v(b_l)>=0 " for all "l}, quad
 pi_0=z ⊗ 1. $
Here $R_0$ is a subring and $R=R_0 [pi_0^(-1)]$. Use $M$ in the first factor and $M'$ in the second. Write $g=M^(-1)$. Let $C$ be the matrix of
$ x mapsto g "diag"(x) M', quad C_((a,b),i)= g_(a i) ⊗ M'_(i b), $
flattening the output as a vector. A solution with all $x_i$ units and $C x$ integral will suffice, by equality of determinant orders. Each coordinate vector $e_i$ has a preimage with entries in $R_0$ under $C^"T"$. Indeed choose $b$ with $M'_(i b)$ a unit. Sum the rows $(a,b)$ with coefficients $M_(i a) ⊗ (M'_(i b))^(-1)$.

Let $e=e_1 ⊗ dots ⊗ e_n$ in the free module on words of length $n$. We claim that for every $N>=1$,
$ e^(⊗ N) space in.not space (C^"T")^(⊗ n N) (pi_0 R_0)^((n^2)^(n N)), $ <no-shrinking>
where matrix powers are over $R$. This is where the data on tensor powers enter.

Suppose there were such a preimage. Put $r=n N$. Each coefficient in it is a sum of $a ⊗ b$ with $v(a)+v(b)>=h$. For these finitely many $b$ take the prime-field span $H$ of one and all products
$ b (M'^(⊗ r))_(w,J) $
for words $w,J$ of length $r$. For each $w$ seek a $k_0$-linear map $ell_w:H arrow.r K$. Its values on a fixed basis containing one give vector variables indexed by $w$. In the #link(<linear-membership>)[measurement] impose, for each $b,J$,
$ (ell_w (b (M'^(⊗ r))_(w,J)))_w in z^(floor(v(b)\/h)) A. $ <moment-bounds>
Here zero coefficients can be discarded. For $A=L'^(⊗ r)$ the identity maps work, with value one on one, and all basis variables lie in $z^(-l) A$ for large $l$. By equality of the measured minima, with $A=L^(⊗ r)$ we can achieve $v(ell_(w_0)(1))<=0$ at the word $w_0$ of $e^(⊗ N)$.

Apply $1 ⊗ ell_w$ to coordinate $w$ of the asserted equality, multiply the two resulting scalar factors and sum over $w$. This is defined because the expressions lie in $K ⊗_(k_0) H$. The left side is $ell_(w_0)(1)$. For a preimage term $a ⊗ b$ at output words $(I,J)$, the contribution on the right is
$ a sum_w (g^(⊗ r))_(I,w) ell_w (b(M'^(⊗ r))_(w,J)). $
By the #link(<moment-bounds>)[constraints] this has order at least $v(a)+h floor(v(b)\/h)>0$. This proves the #link(<no-shrinking>)[claim].

*From determinants to a common valuation.* Multiply $(C^"T")^(⊗ n)$ and $e$ by the same power of $pi_0$ to obtain a matrix $D$ and target $b$ with entries in $R_0$. Let $I$ be the ideal of full row-size minors of $D$ in $R_0$ and $J$ the ideal of minors with one column replaced by $b$. Then $J subset.eq I$ since $b$ has an integral preimage. Also $pi_0^l in I$ for some $l$ by the right inverse over $R$ and Cauchy–Binet. Write $U$ for the column span over $R_0$. Cramer's rule gives
$ I b subset.eq J U. $
No positive power $J^k$ is contained in $pi_0 I^k$. Otherwise
$ I^k b^(⊗ k) subset.eq pi_0 I^k U^(⊗ k). $
Repeat with the *same* ideal $I^k$ to gain one more factor of $pi_0$ per block of $k$ copies. Starting with $pi_0^(l k) in I^k$ and taking more than $l k$ blocks gives an integral preimage with coefficients in $pi_0 R_0$ after cancelling the scaling factors in $R$. This contradicts the claim.

In the graded ring $R_0 [I t] subset R[t]$ some generator $a t$ with $a in J$ is therefore not nilpotent modulo $pi_0$, by finite generation of $J$. Choose a prime containing $pi_0$ and avoiding $a t$, then a minimal prime below it. The minimal prime avoids $pi_0$ since this element is a non-zero-divisor. In the domain obtained by passing to the minimal prime, take a valuation ring dominating the localization at the chosen prime #citekey("Val"). In its field of fractions $t$ is available because $pi_0^l in I$. Write $w$ for this valuation, possibly of higher rank. We have
$ w(pi_0)>0, quad w(a t)=0, quad w(a)<=w(i) quad (i in I), $
the last inequality by integrality of $i t$.

Keep the elements with order bounded below by an integer multiple of $w(pi_0)$ and quotient by those above every multiple. The quotient is a field since every surviving nonzero element has a bounded inverse. Give it the real valuation
$ h sup{m\/j:j>=1, m in ZZ, j w(x)>=m w(pi_0)}. $
This is well defined since a change by an element above every multiple does not affect a finite cut. The cuts add on products and preserve the valuation inequality. The two embeddings of $K$ are isometric by comparison with powers of $pi_0$, using the defining inequalities of $R_0$ for both scalar factors. The order of $a$ remains finite since it was between zero and $l w(pi_0)$. Thus some replacement minor still attains the minimum order of the full minors of $D$.

Over this field $b$ cannot have a preimage under $D$ all of whose entries have positive order. Otherwise expansion would make every replacement minor strictly more expensive. Thus no $e_i$ has such a preimage under $C^"T"$, since we could tensor it with the integral preimages for the other coordinates. Equivalently the lattice
$ {x:C x " is integral"} $
projects onto $O$ at every coordinate. Indeed its dual is the column lattice of $C^"T"$ by Smith reduction, and each $e_i$ belongs to that dual but not to its maximal ideal multiple. After extension to infinite residue field, choose $x$ with every entry a unit by finite avoidance. Now $g "diag"(x) M'$ is integral with unit determinant since $M,M'$ have the same determinant order. This identifies the two lattices up to units.

*Full lattices with signs.* Let $L=M O^n$, $n=abs(E)$, and $g=M^(-1)$. Choose $M$ lower triangular with positive diagonal. If all contacts vanish $L=O^n$, by the determinant order. Otherwise consider a nonzero rational vector $y$ on words of length $r$, supported on one orbit $Omega$ of the group of permutations of the positions. In other words its nonzero entries use fixed counts of each letter. In lexicographic order we will recover the minimum entry order of
$ g^(⊗ r) y $
and the position and sign of the first entry attaining it.

Let $P_j$ be the prefix ending at word $j$, and let $b_j$ be the least nonnegative order of a scalar taking $y$ into $A$ on that prefix. Begin with $b_0=0$. To see why $b_j in G$, take the lattice $Q$ of $x in O^Omega$ satisfying, for every permutation $sigma$,
$ "diag"(x) sigma y in A quad "on" sigma P_j, $ <prefix-power>
using zero outside $Omega$ and projecting $A$ onto the indicated labels. Its projected orders are in $G$ by the #link(<linear-membership>)[linear tests]. Supply each $x_w$ by a separate vector using only its entry at $w$. Subtract an independent vector of $A$ for each permutation on the prescribed labels. The constraints have full image, and $Q$ contains a scalar multiple of $O^Omega$.

The group preserves $Q$ since it preserves $A$ and permutes the constraints. Averaging splits the constant line off both $O^Omega$ and $Q$ since all nonzero rationals are units. On this line the relative order is precisely $b_j$. Thus $b_j$ is one of the Smith orders of $Q$, which are differences of minima of projected orders of successive sizes. For each $c in G$, $c>=0$, we can test the #link(<prefix-power>)[conditions] with every $x_w$ a positive scalar of order $c$, using a common multiplier of that order and requiring positive units. The test holds exactly when $c>=b_j$, by averaging again. The mean of positive units is a positive unit.

By triangularity $b_j$ is the maximum of zero and the negatives of the entry orders through $j$. The final $b_j$ is $-nu(g^(⊗ r)y)$ since $M$ is integral and nonzero rationals are units. If this is zero the desired position and sign are those of the first nonzero entry of $y$, by triangularity. Otherwise take the first $j$ attaining the final value and $c=b_(j-1)<b_j$. Write $d_j$ for the order of the $j$th diagonal of $M^(⊗ r)$, known by prefix differences. For positive $u$ of order $c$, on $P_j$ write
$ u y=B+lambda e_j, quad v(lambda)=d_j+c-b_j<d_j, $
taking $B$ from the first $j-1$ columns with integral coefficients. The sign sought is that of $lambda$.

Repeat the tests on $sigma P_(j-1)$ with each $x_w$ positive of order $c$. For every $sigma$ require the difference between $"diag"(x) sigma y$ and the chosen vector of $A$ at $sigma j$ to have order $d_j+c-b_j$ and a specified common sign. This uses a fresh variable with a signed unit entry and a multiplier of that order. The true sign works by permuting the displayed decomposition. Conversely undo the permutations and average the decompositions. This replaces $x$ by a positive constant of order $c$ and preserves the required order and sign of the residual. The residual is now fixed modulo order $d_j$ by triangularity. This proves the sign test.

*Ordered generic basis.* Take an independent matrix $Z$ and diagonal matrix $D$ of Gauss variables of order zero. Order the Gauss field by the sign of the coefficient at the lexicographically largest monomial of least order, listing the diagonal variables first and then $Z$ by rows. The leading-term rules for products and sums give an order with convex valuation ring, with positive diagonal entries for $D$.

For a rational polynomial $P$ evaluated at $Z g D$ split $P$ by its degrees in the columns and rows. Distinct pieces remain separate by $D$ and the row degrees in $Z$. In each piece polarize within rows. Its coefficients before inserting $D$ form a transformed rational tensor $g^(⊗ r)y$, symmetric within groups of slots from the same row, with the letter counts fixed by the column degrees. The multinomial factors are positive units. Thus the first word of minimum order, sorted within row groups, gives the leading monomial and its coefficient sign. Comparing these terms across the pieces recovers the order and sign of the polynomial.

The common-field argument of #result("11.14") now matches the two matrices $Z g D$ by ordered embeddings. Adjoin a common positive Gauss variable and use real closures with convex valuation rings and quantifier elimination for real closed valued fields #citekey("Mar"), Theorem 4.35. Include signs in the finite lists. The limiting valuation ring and its ideal of elements of infinite limiting order are convex. Inversion gives equality of the two lattices up to positive unit factors.

*Modules of smaller rank.* We recover the tables of $L+z O^E$ for scalars $z$ of arbitrarily large order. In power $r$ put $A=L^(⊗ r)$. The required lattice is
$ sum_(J subset.eq [r]) z^(abs(J)) sum_b "diag"(1_(J,b)) A, $
where $1_(J,b)$ selects the words fixed to $b$ in positions $J$. Indeed, replacing precisely those factors by the full coordinate lattices allows an independent projection of $A$ at each such choice. Each projection is exactly the product of the remaining factors by surjectivity at single labels.

Suppose first that some power has a positive finite conditional contact $h$. Take $v(z)$ a large multiple of $h$. The sum displayed above can be measured directly. Assign one binary factor per summand indexed by $J,b$, of order $a+abs(J)v(z)$ with $a>r v(z)$ also a multiple of $h$. First set the empty-string values to zero by imposing zeros on an independent set of labels of size $dim_K (K A)$. For each requested output label read the string selecting just the summands active there. After division by a scalar of order $a$ the linear part gives the stated projection. All higher terms are absorbed because the full lattice contains $z^r O^(E^r)$. The kernel step and its determinant correction are known from the tables.

All resulting projected orders still belong to $G$. With signs take $z>0$. At arbitrary labels of the displayed sum prescribe zeros, lower bounds or signed orders with finite thresholds in $G$. These are exactly the #link(<linear-membership>)[linear tests] on $A$, subtracting at each tested word an independent entry with a multiplier of the threshold order and requiring a signed unit when equality with a sign is requested. Thus we have all data used by the full signed proof for the enlarged lattice, since its contact group is contained in $G$.

If no such contact exists, all finite projected orders in all powers are zero by induction on independent sets. Choose a minimal dependence of size at least three among the labels of $L$. If none exists the normalized coordinates are parallel copies of independent coordinates up to units, whose signs are read directly in the ordered case. This settles that case. Otherwise set all but three labels of the circuit to zero and keep the three. Up to unit coordinate scalings this gives the plane of triples $(x,y,x+y)$. Indeed each pair in the contracted circuit projects onto $O^2$ by its zero determinant order. The signs of the rescalings up to global sign are read by setting one of the three entries to zero in turn. If needed, adjoin a Gauss variable of positive order for $z$, positive in the ordered case.

To add $b$ indicated diagonal selectors on independent copies of $A$, tensor $A$ with $b$ copies of this plane. On the first two labels per plane retain as free variables just the basis words using the second label exactly once, requiring zero on all the other basis words. This leaves $b$ independent vectors in $A$. At any desired word of the original power take the third label in the positions selected there and the first elsewhere. This gives exactly the requested sum. For any projection we know its rank even on reduction. Indeed ranks after imposing zeros are differences of ranks, and all finite projected orders were zero. Add selectors in increasing order of $abs(J)$ and record these ranks. A basis of columns chosen greedily on reduction has unit determinant before weighting. It also minimizes the sum of weights $abs(J)v(z)$ over bases over $K$ since the ranks agree. This gives the projected order.

In the ordered case let $F_k$ be the unweighted sum using $abs(J)<=k$. The same plane construction gives the possible signs and zeros on its residue image. Require exact zeros on designated labels and signed units on the others, ignoring unused labels. Ranks on every projection are unchanged under reduction, so any prescribed residue zeros can be lifted to exact zeros. This test takes place over the original field.

To test a signed vector of the enlarged lattice in this power, discard negative orders as impossible. For each distinct finite requested order $c>=0$ take the largest $k<=r$ with $k v(z)<=c$. In $F_k$ on reduction require the indicated signs at entries of order $c$ and zeros at entries of larger order, including infinity. This criterion is necessary. On these labels discard the higher terms and divide by a positive scalar of order $c$. The result belongs to the projection of $F_k$, since the projection is saturated by the equality of ranks. Conversely lift each such residue vector with the required zeros exact, multiply by the corresponding positive scalar and sum. This gives precisely the requested signs and orders. Hence the enlarged lattices again have identical signed data.

Apply the full-rank result to the enlarged lattices as $v(z)$ tends to infinity. In the #link(<sequence-field>)[sequence field] of Supplement S1 take the resulting embeddings and coordinate units termwise, preserving positivity in the signed case by convexity. Each generator on one side is an integral combination of the other generators after scaling, up to errors of order at least $v(z)$. The errors disappear, giving inclusion both ways and proving the assertion. For trivial valuation reduce in the common field. Equal row spaces give equal kernels, hence the columns correspond by an isomorphism of their spans.
]

== Which questions are answered by one finite power?

The all-power statements classify individual objects. We ask next for a power which decides a *fixed predicate* uniformly in a family. First consider the flag of residue spaces of a split order $B subset.eq O^E$, $n=abs(E)$. For $h>=0$ in the value group choose $t_h$ of order $h$ and put
$ F_h (B)=overline(t_h^(-1) B inter O^E) subset.eq k^E, $
where the bar denotes reduction. These increasing spaces are independent of the choice. Use the unsigned tables of #result("11.14"), equivalently labelled scalar evaluations as in #result("E"). In the ordered case use the signed valuation vectors of #result("11.15").

Choose basis labels $I$ on any member $F$ of the flag, writing $v_i=sum_(a in I)c_(a i) v_a$ for $v in F$. These are affine chart coordinates on a Grassmannian. Allow different charts for different members.

#theorem("11.17", [Polynomial tests in a finite power])[
For any integer polynomial $P$ in the chart coordinates of the entire flag, one tensor power of $B$ decides whether $P=0$ over $k$ from the unsigned data. For an ordered field with convex valuation ring, the signed data decide the sign of $P$.

Suppose $P$ is computed from $1$ by $m$ steps of addition, negation and multiplication by an individual chart coordinate, with earlier results reusable. Exponent $O(n+log(m+2))$ suffices with an absolute constant.
]

For example let $O=k[[tau]]$ and $bold(1) in V subset.eq k^E$. The two-step order
$ B(V)=O bold(1)+tau V[[tau]]+tau^2 O^E $ <two-step-order>
has residue spaces $k bold(1),V,k^E$. For this order the bound improves to $O(log(m+2))$ irrespective of $n$. We give an exact converse for orders defined by coefficient spaces below.

Compare the incidence constructions for matroid realizations in #citekey("KPY"). Here we have to carry out the arithmetic inside powers of a prescribed order. The exponent counts tensor factors. The table can be much larger.

#proof[
*Residue spaces.* For any full integral lattice choose an ambient basis in Smith form. The reductions of the vectors of cost (Smith order) at most $h$ give a basis of $F_h$. Thus on products take tensor products of basis vectors of total cost at most $h$. By #result("11.4") the unsigned table detects vanishing on specified labels together with nonvanishing at another label in any residue space. Require all orders at least $h$, those at the specified labels greater than $h$ and the other order equal to $h$. This gives the ranks on all subsets. Signed data likewise give the sign vectors, taking $t_h>0$. Products of projections are available by restricting the labels in the corresponding factors.

Divide $E$ into blocks where evaluations coincide on reduction. These are known from the pair orders. The order is the product of its projections on these blocks. Indeed, for a label in a block multiply functions equal to one there and zero at one outside label in turn. The product $u$ is supported on the block and has unit values there. Then $1-product_i (1-u\/u_i)$ over its labels is the indicator. Hence each chart computation reduces to the separate blocks, with zero entries across blocks. We must still do arithmetic mixing their entries.

Take one factor per block, projected to it, and denote the tensor product by $L$. Its reduction consists of constants. If all blocks are singletons the assertion is immediate. Otherwise take a pair of maximum order $b>0$. Its projection is $O(1,1)+O(0,z)$ with $v(z)=b$. Every Smith order within a block is at most $(n-1)b$ by the product argument in #result("11.14").

*Putting different orders at the same level.* For each chart on a block and each $a in I$ take the unique vector $f$ on that block with basis entries $delta_(a j)$ for $j in I$. Its entries are the desired coefficients. Let $h$ be the first order where $f$ belongs to the block flag. This is detectable by the preceding test, imposing zeros on $I without {a}$ and nonvanishing at $a$. The zeros on $I without {a}$ cut out the line $k f$ at $h$ and the zero space earlier. Regard $f$ also as a function on product labels by ignoring the other blocks. The same zeros on entire fibers cut out exactly that line at $h$ for $L$, and give zero earlier. Indeed expansion in Smith bases of the other factors leaves only their constants.

Let $D$ be the set of distinct positive Smith orders of the blocks. For each $h in D$ take one auxiliary factor $A_h$. In a block where $h$ occurs choose a set of labels $P$ and one further label $i$ with
$ d(P union {i})-d(P)=h. $
Take $P$ giving coordinates just before the jump, then choose $i$ increasing the rank at the jump. On $P$ the first $abs(P)$ Smith vectors have independent reductions. On adding $i$, one more of cost $h$ completes a basis. Thus both determinant orders are the sums of the indicated costs. Take $A_h$ to be the projection onto $P union {i}$, with $i$ distinguished. In an ambient Smith basis the indicator of $i$ can be the final vector of cost $h$, and the first vector the constant one of cost zero. Indeed lift the earlier Smith vectors and use the kernel rule of #result("11.4") for the last. The first space has dimension one.

Write $H=sum_(h in D) h$, $h_(star) = max D$ and $A=limits(⨂)_(h in D) A_h$. On the auxiliary labels call the word of distinguished labels the center. The $h$-axis allows just its $h$th coordinate to vary. Impose zeros off the union of these axes. In the tensor basis above this keeps precisely the words with at most one factor different from its final indicator. They are supported there and their number is the cardinality of the union. In particular any surviving term in $L ⊗ A$ costs at least $H-h_(star)$.

At level $H$, impose support on just the $h$-axis for a chosen vector $f$ first occurring at $h>0$. Also impose its basis zeros on all fibers. Only the constant of $A_h$ can contribute, since every positive cost leaves less than $h$ for $L$. Thus the resulting residue space is a line with value $f$ at the center, and the same conditions give zero at any lower cost. For an arbitrary constant use support just at the center. This also treats $h=0$. All these instructions use coordinate zeros only.

*Reading sums of three values.* For $M$ scalar variables choose distinct subsets of the same size $l$ of $q=O(n+log(M+2))$ positions. Require that no subset be covered by the union of at most three others and that any two have union of size greater than $l+h_(star)\/b$. For the two-step order with one nontrivial block, $h_(star)\/b<=2$, so $q=O(log(M+2))$ suffices.

Here is a construction of such a cover-free family #citekey("EFF"). Use independent random binary words of length $d$. For a specified word and at most three others, the number $X$ of positions displaying one there and zero on the others satisfies $bb(E) 2^(-X)<=(31\/32)^d$. Thus $"Pr"(X<=h_(star)\/b)<=2^(h_(star)\/b)(31\/32)^d$. Choose $d$ making this bound less than $(M+1)^(-4)$ and use the union bound. Replace each bit by $10$ or $01$ to give equal sizes. Finite search also finds such a family.

Append $q$ copies of the pair of order $b$. At level $H+l b$ the values on bit set $S$ are
$ sum_(J subset.eq S) X_J, quad X_J in F_(H+(l-abs(J))b)(L ⊗ A), $
with independent $X_J$, taking negative levels to be zero. This follows from the pair basis $1,z x$ for $x in {0,1}$.

At every bit set impose support on the union of the axes. By triangularity the same holds for every $X_J$. If $J$ contains two selected subsets then $X_J=0$ by the cost bound. If $S$ contains no selected subset impose zero everywhere. If it contains just one, impose that variable's line conditions above. By induction on size, each selected $J$ now has one free scalar, and all other terms vanish. Indeed a proper superset containing just one selection must satisfy the same line conditions at strictly lower cost. Conversely arbitrary scalars work.

The union of any one, two or three selected sets therefore reads just the sum of their variables, evaluated on any common label at the center. A zero equation is a single coordinate zero.

*Arithmetic.* Store the input $u$ and all intermediate results as constant variables. Negation and addition use sums of at most three distinct variables, making copies by two negations as needed. To multiply by $c_(a i)$, copy the input into the line for $f$ by a zero sum with the negative at label $a$. Copy the value at $i$ back to a constant. This uses $M=O(m+1)$ variables and gives output $P u$. Thus the output vanishes on the space cut out by the equations exactly when $P=0$. For the sign take $u>0$ and read the output sign. All tests use the same power, with at most $2n$ factors besides the binary ones. For $B(V)$ at most three besides those suffice when the reduction is constant. Higher powers include lower ones by fixing extra labels.
]

*Converse for coefficient spaces.* Suppose $O=RR[[tau]]$ with $tau$ positive infinitesimal. Consider orders specified by a flag $V_j$ of fixed dimensions with $V_d=RR^E$, by requiring the coefficient at each degree $0<=j<d$ to lie in $V_j$, independently. On any fixed charts the predicates determined by one finite power are exactly the Boolean combinations of rational polynomial equations in the unsigned case and exactly the semialgebraic predicates over $QQ$ in the signed case.

Indeed the coefficient spaces in each power are again independent by an adapted basis. At degree $j$ use sums of tensor products of spaces of total index at most $j$. To realize given signed orders, at each distinct finite requested order $j>=0$ require a vector of this space with the desired signs at those labels and zero at all labels of higher order, ignoring earlier ones. Adding the corresponding terms suffices. Negative orders are impossible. Projected ranks of the spaces count the projected Smith orders at most $j$, recovering the unsigned table. The spaces are spanned by lists polynomial in the chart coordinates. Thus vanishing of minors determines the ranks and signs of minors determine the sign vectors by the covector description of a represented oriented matroid #citekey("RZ"). Only finitely many outcomes are possible, with the indicated kinds of defining conditions. Conversely, clear denominators, sum monomials and take a common exponent for any finite list in #result("11.17").

The hypothesis on independent coefficients matters. Take $x=(-1,0,1)$ and
$ O bold(1)+O(tau^2 x+epsilon tau^3 x^2)+tau^4 O^3, quad epsilon in {0,1}. $
These orders have the same flag. Their one-copy projected determinant orders agree since the entries of $x$ are distinct. In the square restrict to $(i,4-i)$. The two linear generators there are $plus.minus tau^2 x+epsilon tau^3 x^2$. Together with the constants and $tau^4 O^3$ they span the projection, since all products of positive-order generators cost at least four. Its determinant order is six for $epsilon=0$ and five for $epsilon=1$.

== A real four-sheet family <real-application>

The covariance calculation in the application notes, pages 21–22, produces the following instance of #link(<two-step-order>)[the order]. For $0<abs(t)<1\/2$ let
$ V(t)=ker (2 t,2,-1-t,-1-t) subset RR^4. $
Its basis labels $1,3,4$ give $c_(1 2)=-t$. In particular a coefficient vector of order one supported on the first two labels with both entries positive is possible exactly for $t<0$. In the model this is precisely the region of absolute alternating Morse count two. The count is zero on the other interval.

#cor("11.18", [Sharp order of growth for a sign test])[
For every $D>=2$ the least tensor exponent which determines the sign of
$ (4t)^D-2 $
on this family from the signed data has order $Theta(log D)$. The same bound holds for detecting equality to zero with the unsigned data.
]
#proof[
Repeated multiplication by $t$ and two doublings per step use $O(D)$ operations in #result("11.17"). Conversely a basis matrix of the order has columns
$ bold(1), quad tau(1,-t,0,0)^"T", quad tau(0,0,1,-1)^"T", quad tau^2 (0,1,0,0)^"T". $
Indeed after removing the powers of $tau$ the determinant is a nonzero constant. In tensor exponent $r$ every coefficient space is generated by the columns of cost at most its index, with the powers of $tau$ removed. Every minor has degree at most $r 4^r$ in $t$. On a neighborhood avoiding the roots of the nonzero minors, all signed and unsigned data are constant by the coefficient-space argument.

The point $t=2^(1\/D)\/4$ lies in the positive interval and has degree $D$ over $QQ$ by Eisenstein's criterion. If $r 4^r<D$ the entire table is therefore locally constant there, although the sign changes. This gives the lower bound.
]

Thus the full signed data determine the parameter by its rational cuts, and each fixed semialgebraic question over $QQ$ uses just one finite power. There is no uniform exponent for all such questions. In contrast all transcendental parameters have identical unsigned data in every power, since every minor above has rational coefficients.

*A threshold in the square.* Write $v=(1,-t,0,0)$ and $w=(0,0,1,-1)$. On the labels $12,13,21,31,44$ the determinant of the columns
$ 1, quad v_i, quad w_i, quad v_j, quad w_j $
is $(1+t)(3t-1)$. Replacing the last column by $v_i v_j$ gives $-t(1+t)$. The costs of the original columns are $0,1,1,1,1$ and the new column costs two. Thus the projected colength is four except at $t=1\/3$, where it is five. Page 32 of the notes gives the corresponding sign test.

*The whole square.* Put
$ a=sqrt(5)-2, quad b=1\/3, quad c=sqrt(2)-1. $
Unsigned data give seven classes. Each of $plus.minus a,plus.minus b,plus.minus c$ is a separate class and all other parameters give the same table. Signed data give fourteen classes. They retain the six individual points and separate the eight complementary open intervals in $0<abs(t)<1\/2$.

To prove this, write $eta=(2t,2,-1-t,-1-t)$ and let $F_j$ be the coefficient spaces of the square. We have $F_0=RR bold(1)$ and
$ F_1={ (u_i+v_j)_(i,j): u,v in ker eta }. $
Under the nonsingular diagonal pairing with entries $eta_i eta_j$, one has $F_2=F_1^perp$ and $F_3=F_0^perp$. Indeed the pairings vanish by the product description in #result("11.17"), and the dimensions in degrees zero through four are $1,5,11,15,16$. Complementary minors therefore reduce all changes within either parameter interval to those of the five-column bases of $F_1$.

Regard five selected labels $i j$ as edges in a bipartite graph on two copies of the four labels. A cycle gives a dependence by alternating signs. A forest has three components including isolated vertices. Form two triples by summing $eta$ on the left and on the right of each component. The five evaluations are independent exactly when the two triples are independent. In fact vanishing on the edges means $u$ and $-v$ are given by a common constant per component. The two triples impose the two equations on these constants, and common translation contributes the one-dimensional kernel. The signs of the basis determinants are also given, up to fixed signs and a common orientation, by the determinant of the first two columns of the two-row matrix of triples. To see this, fix one vertex value to zero and use edge differences and the other two component constants as coordinates. The resulting change has determinant $plus.minus 1$ by removing leaves. Append the two normal equations and expand along the edge differences.

A triple with an empty part is zero or proportional to $(1,-1,0)$ up to permutation. It contributes no change, since no proper nonempty subset sum vanishes on the domain. With all parts nonempty the possibilities up to permutation and nonzero factors are
$ (2,-1,-1), quad (-1-t,t,1), quad (t-1,2,-1-t), quad (1-t,2t,-1-t). $
Every ordered pair of such partitions occurs by choosing a bipartite tree within each component. Taking the two-by-two determinants against the six permutations of the second triple gives, after discarding constant factors and factors without roots in the domain,
$ 3t plus.minus 1, quad t^2 plus.minus 2t-1, quad t^2 plus.minus 4t-1. $
Each root in the domain occurs simply in a determinant with no other root there. Pairing the first and last triples gives both linear factors, the second with the third or fourth gives the middle pair, and the third with the fourth gives the last pair. A nonvanishing determinant for comparison is given by two different placements of the first triple. Thus basis vanishing detects each of the six points, while the relative signs separate the complementary intervals on each side. The sign of $t$ itself was already detected in the first power.

== The corresponding result for ordinary configurations

For an ordinary labelled real vector configuration consider its matrix $U$ of columns, using the span as ambient space. Its matroid records which subsets are independent. Its oriented matroid records all sign vectors of the row space. Both conventions retain the labels. Tensor powers here are represented by the Kronecker powers of $U$.

#cor("11.19", [Finite tests for projective predicates])[
Fix the rank and number of labels. A predicate is determined by the matroid of one finite tensor power exactly when it satisfies two conditions. It is a Boolean combination of rational polynomial equations, and its truth is invariant under basis changes and nonzero column scalings. For the oriented matroid the corresponding class consists of rational semialgebraic predicates invariant under basis changes and positive column scalings.

On a fixed normalized chart as below, arithmetic tests of size $m$ as in #result("11.17") use exponent $O(1+log(m+2))$, with constant allowed to depend on the format.
]
#proof[
Necessity follows from the minors, as in #result("11.17"). For sufficiency choose basis columns, put them in identity form and join a basis label $a$ to a nonbasis label $i$ when the entry $c_(a i)$ is nonzero. The graph is known by basis exchanges. In the oriented case the signs are known by taking a row vector with just one positive basis entry and the others zero. Loops are detected on constant words. In positive rank the other first-power data are available in every power by fixing nonzero columns in the other slots.

Choose a spanning forest. By successive column rescalings, compensating on the basis rows, put every forest entry equal to one, or to its sign in the oriented case. Only the remaining entries need to be tested. Work separately on each of the finitely many charts. If there is no cycle the normalized configuration is already given.

Use one factor per component containing a cycle. Choose one basis label as root in each, giving a root word. In the row space on the product labels, store a scalar by setting every basis coordinate except the root word to zero. We need independent copies of such vectors, with the free entry also allowed at other basis words. At any common label word we must be able to set a sum of at most three evaluations to zero.

These operations are available using $O(log(M+2))$ additional factors for $M$ copies. In one factor take two basis labels joined to the same nonbasis label by forest edges. Require zero on the other basis labels and keep these three labels. They give $(x,y,x+y)$ after correcting the known signs. In a product these restrictions are made on entire fibers, so they leave precisely the product of the restricted spaces. Prescribed sign changes on the remaining coordinates just change the corresponding output signs.

Tensor with $q$ such factors. On their first two labels per factor the vectors at the binary words are independent. Set all but the $M$ selected words to zero, using distinct subsets of the same size as in #result("11.17"). In positions of a union of at most three selected sets read the third label, and elsewhere read the first label. This sums precisely the chosen vectors. Vanishing and implications of vanishing are matroid tests. Designated signs can be imposed by oriented matroid tests.

Transfer a scalar between two basis words differing in one place along a two-edge forest path $a,i,a'$. Use a separate copy for each word. At the word with $i$ in that position, equality of the two values up to the known signs copies the scalar. To multiply by $c_(a i)$, transfer the input to $a$, use $i$ to compare with a copy at any forest neighbor of $i$, and transfer back to the root. This costs boundedly many copies. Negatives are supplied by zero sums at basis words. Thus all the arithmetic in #result("11.17") is available, proving sufficiency.
]

Even on the projective line the logarithmic order can be necessary. For the four columns after #result("11.16"), use the test $a^D=2$. At exponent $r$ the minors have degree at most $r 2^r$. Local constancy at $a=2^(1\/D)$ when $r 2^r<D$ gives the same lower bound as in #result("11.18").

== Which formulas do the measurements decide? <definable-order>

The flag is only one part of a split order. We now give an intrinsic description of the questions answered by finite measurements on the order itself. It allows quantification over field elements and does not require bounds on the orders of contact.

Fix the nontrivially valued field $K$, the labels $E$ and their number $n$. Let the split order $B subset.eq O^E$ vary. Use the language of rings with the relation $v(x)<=v(y)$, and a predicate for membership of a labelled tuple in the order. In the ordered case also use $<$. A sentence has no additional parameters. Interpret it in an algebraically closed valued extension of $K$, with the order extended by scalars. In the ordered case take a real closed ordered valued extension with convex valuation ring instead.

Lattices occur among the geometric sorts of Haskell, Hrushovski and Macpherson #citekey("HHM"). Their language uses relations evaluated on generic bases. For the real closed theory see also Mellor #citekey("Mel"). Our task for the sort of labelled split orders is to express these questions using only measurements on tensor powers.

A *comparison* tests equality or inequality between integral linear combinations of the numbers $d_r (S)$ and the orders of nonzero prime-field constants. A *sign test* asks whether a vector in $B_r$ meets given coordinate conditions. We allow zeros, lower bounds on orders and exact orders with prescribed signs, using those same linear combinations as thresholds. Both tests use the original field.

#theorem("11.20", [Finite measurements and definability])[
A predicate on the labelled split orders is given by a sentence in the indicated algebraically closed valued extension if and only if it is a Boolean combination of comparisons. For ordered fields with convex valuation ring the analogous predicates in the real closed valued extension are exactly the Boolean combinations of comparisons and sign tests.

In each case a single exponent $r$ suffices for the whole predicate, independently of $B$. Thus all order-dependent inputs for the unsigned comparisons are labelled scalar measurements of #result("E") at one placement and scale on that power.
]

For example one can ask whether there are $x,y$ in the extended order satisfying a given polynomial system in their entries with several specified differences of equal order. In the ordered version one can also require selected entries to be positive. Interpretation in the extension is essential. Existence of solutions over an arbitrary ground field is a different question.

#proof[
*From measurements to sentences.* The module $B_r$ is definable by sums of $n^r$ pure products, by expanding in a basis. Each $d_r (S)$ is the minimum order of the projected determinant of $abs(S)$ such vectors. The minimum is attained and unchanged by extension. Linear comparisons of orders use products after moving negative terms across. The sign tests descend by the linear elimination in #result("11.15"). Indeed impose zeros and bounds first and test signs on the scaled residue image. Thus these sentences give the measurements over $K$.

*Eliminating the basis.* Choose a basis matrix $M$ of $B$, put $g=M^(-1)$ and write the membership predicate as $g x in O^n$. Quantifier elimination for algebraically closed valued fields and for real closed valued fields #citekey("Mar"), Theorems 4.4 and 4.35, shows independence of the extension. In particular we can take the indicated extension to contain the Gauss variables used below.

For an invertible matrix $U$ set $L(U)={x:U x in O^n}$. Rewrite membership of $x$ as
$ "diag"(x) L(U) subset.eq L(U). $
This gives precisely the extended order when $U=Z g D$, with $Z$ integral invertible and $D$ diagonal invertible. Indeed $L(U)=D^(-1) B$ after extension. The multipliers of $B$ are exactly its elements, by the unit and multiplication. Apply quantifier elimination to the rewritten formula with $U$ free. It suffices to compare orders of finitely many polynomials in $U$ over the prime field and in the ordered case to know their signs.

For the unsigned case take $D$ to be the identity and $Z$ a matrix of independent Gauss variables of order zero. The integral polarization in #result("11.14") expresses the order of each nonzero polynomial at $Z g$ using a finite list of entry orders $h_r (y)$, minima and the orders of prime-field constants. By the #link(<power-count>)[power bound] and the formula preceding it these are piecewise rational linear in finitely many projected determinant orders and constant orders. Comparing them uses just the stated comparisons after clearing denominators.

*Uniformity in the ordered case.* Use the ordered Gauss matrices $Z,D$ of #result("11.15"). The calculation there recovers the polynomial orders and signs. We give the details needed to make the number of factors uniform. The issue is that the linear tests there use arbitrarily high precision for general modules.

Take $b$ the maximum pair order, treating $B=O^E$ separately, and $v(z)=b>0$. For $A=B_r$ we have $z^(r(n-1)) O^(E^r) subset.eq A$. With $q$ additional pair factors of order $b$, the analogous inclusion holds with exponent $R=r(n-1)+q$. Consider the #link(<linear-membership>)[linear tests] with a fixed rational matrix and column multipliers of orders $c_j$ bounded in absolute value by $C b$. The image contains
$ z^(R+C) (W inter O^m), $
where $m$ is the number of outputs, $W$ the column space over $K$, and $C$ an integer. Indeed a rational column basis spans $W inter O^m$ integrally since nonzero rationals are units. Each such column can be supplied with any coefficient of order at least $(R+C)b$. The same reasoning applies with the auxiliary addition equations included.

Thus one may take precision $(R+C+1)b$ in these tests. In a full image errors of this order are absorbed. In a kernel test the error belongs to $W$ and can be corrected by inputs in $z$ times the input lattices, preserving reductions. When reading signs at different bit strings the extra variable of #result("11.15") can have multiplier of order $-(R+C)b$, by the same lattice inclusion. Increase $C$ by $R$ before choosing the precision. In the binary expansion the common offset $a$ need only exceed this precision plus $sum_j abs(c_j)$, since after division every higher term contains at least one extra factor of order $a$.

First apply this observation with no multipliers to the projected orders of the lattice $Q$ in the #link(<prefix-power>)[prefix calculation]. The full output and constraint images there have fixed rational matrices. Their determinant orders, and hence those of $Q$ by subtraction, are integral linear combinations of table entries of bounded powers. Indeed the binary factors need only a fixed multiple of $b$, and the #link(<increase-contact>)[contact formula] uses integer corrections. The possible prefix thresholds $b_j$ are among the Smith orders of $Q$, so are taken from a fixed finite list of such expressions. They are at most $r(n-1)b$ since $Q$ contains $z^(r(n-1)) O^Omega$. The diagonal orders in the residual sign test satisfy the same bound by the kernel rule.

Finally each table entry of bounded power is a sum of boundedly many nonnegative conditional contacts, by the binary-factor argument in #result("11.15"). Each such contact in power $u$ is at most $u(n-1)b$, by the inclusion for $B_u$ even after imposing zeros. Thus all required multipliers for testing the candidate thresholds and the residual signs are differences of bounded sums of available contacts. Take the common offset to be the sum of the subtracted contacts plus a sufficiently large fixed multiple of $b$. The construction in #result("11.15") now uses boundedly many factors. It imposes only lower bounds, zeros and signed orders at integral linear combinations of table entries. All case distinctions, including the choices of minima and of the first attaining word, are finite. Fixing extra labels puts every test in a single power.
]

*Algebra maps in one more factor.* There is a short direct test for all unital $O$-algebra maps from $B_p$ to $B_q$, for $p,q>=1$. On generic fibers a map is pullback by a function $E^q arrow.r E^p$. For each component $f:E^q arrow.r E$ test
$ d_(q+1)({(w,f(w)):w in E^q})=d_q (E^q). $
Indeed the graph projection is the span of products of $B_q$ with $f^*B$. It contains $B_q$ and equality of determinant orders means equality of lattices. This is equivalent to $f^*B subset.eq B_q$. The components generate the source algebra, which proves the test independently of $p$. In particular the square determines every endomorphism of $B$. For the three labels after #result("11.17") it detects precisely when reversal preserves the order.

== Full integral lattices and coefficients

Let $L subset.eq O^n$ be a full lattice. Write $h$ for its largest Smith order and choose $v(u)=h$. Use one additional label and form
$ B(L)=O bold(1)+({0} times u L) subset.eq O^(n+1). $ <lattice-order>

#cor("11.21", [One extra label])[
For sentences about any fixed finite list of full integral lattices, #result("11.20") holds using the product of their orders #link(<lattice-order>)[$B(L)$] on disjoint sets of labels. Equivalently one can measure mixed tensor products of these orders.
]
#proof[
The construction is independent of the choice of $u$. Products lie in the displayed module since $u^2 O^n subset.eq u L$. Subtracting the first row from the others shows that its Smith list is zero followed by that of $L$ shifted by $h$. Thus $2h$ is the last order, and
$ x in L quad <==> quad (0,u x) in B(L). $
Both conversions are definable. For instance $h$ is the least order of a nonzero scalar taking $O^n$ into $L$. Recover $u$ up to a unit from the last order of $B(L)$ by requiring its square to have that order. The formulas still hold over the extensions. Finally a tensor power of a product is the product of the mixed powers on the corresponding blocks of words. Projected determinant orders add across these blocks, and sign conditions separate.
]

The extra label matters. Over an ordered field take $v(z)>0$ and the lattice of pairs congruent modulo $z$. Scaling the second entry by two removes $(1,1)$ from the lattice and preserves every signed valuation vector set in every power.

*Fixed coefficients in the ground field.* One can allow parameters from $K$ by including explicit two- and three-point orders. We describe how much precision is sufficient. After the preceding conversion let $B$ have $n$ labels and maximum pair order $b>0$, treating the unique order with all pair orders zero separately. Write $g$ for the inverse basis matrix. Eliminate quantifiers with $U$ free in the formula using $L(U)=B$ as in #result("11.20"). Divide each nonzero polynomial by a coefficient of minimum order $a$. Use a pair of contact $abs(a)$ and record the sign of $a$. In the ordered case also retain the sign of the divisor. Discard identically zero polynomials after evaluating the fixed parameters.

For maximum degree $d$ take $v(t)=(d(n-1)+1)b$. For each normalized coefficient $c in O$ use the reference order
$ O bold(1)+t O(0,1,c)+t^2 O^3. $
It specifies $c$ modulo $t$. Indeed take the ratio $(x_3-x_1)\/(x_2-x_1)$ on vectors of the order with denominator of order $v(t)$. These are exactly the permitted lifts. The contact $v(t)$ is read on the first two labels.

Now ask for some $U$ with $L(U)=B$ and some such lifts for which all these polynomial values have order at most zero and the eliminated formula holds with the recorded shifts and signs. This is a sentence about the product of the orders. For every eligible $U$ its entries have orders at least $-(n-1)b$ by the inclusion in #result("11.14"). Changing lifts therefore changes polynomial values only by terms of strictly positive order. At the prescribed bound all orders and signs are correct. Conversely $U=Z g$ with $Z$ a Gauss matrix meets the bound simultaneously. Substituting $Z=U g^(-1)$ back into each transformed polynomial is integral, so its coefficient order cannot exceed the original coefficient order zero. Thus the new sentence is equivalent to the original one. The reverse translation is definable with the fixed parameters, since the reference orders use only the indicated contacts and coefficients.

== How many powers over the rational $p$-adic field?

Over $QQ_p$ one can quantify the recovery assertion of #result("11.14"). Normalize $v(p)=1$. The observations are the integer determinant orders themselves. The field in which a sentence is interpreted in #result("11.20") also matters even for three labels.

#theorem("11.22", [Logarithmic power for a bounded conductor])[
Fix a prime $p$ and $n>=3$. For labelled orders
$ p^H ZZ_p^n subset.eq B subset.eq ZZ_p^n $
the least exponent whose table determines $B$ uniformly is $Theta_(p,n)(log(H+2))$ as $H$ tends to infinity. Polynomially many table entries in $H$ suffice, allowing adaptive choices. Even one fixed first-order sentence interpreted over $QQ_p$ itself requires this order of growth.
]
#proof[
*Shorter tests for integer vectors.* For $y in ZZ^n$ membership in $B$ is equivalent to
$ d(B+"diag"(y) B)=d(B) $
by the unit and closure under multiplication. Use the #link(<membership-cost>)[linear construction] in #result("11.14"), with $L=B$, $a=n-1$ and $z$ of maximum pair order $b>0$, treating $O^n$ separately. For entries of at most $l$ binary digits we can use $M=O(n(l+1))$ variables, with each row selecting at most three. Compute all $y_i Y$ from $Y$ by doubling, addition and negation, making copies as necessary. On label $i$ select $X$ and the variable for $y_i Y$, omitting the latter for zero.

Replace the separate binary factors by $q=O(log(M+2))$ copies of $D_a$. Assign the variables distinct bit sets of the same size $k$ with none covered by the union of three others, as in #result("11.17"). Impose zeros on all words of weight less than $k$ and on unused words of weight $k$, on every label. This operation is known by the kernel rule of #result("11.4"). In the subset expansion of #result("11.14") it kills precisely the corresponding coefficients by triangularity.

For each selected row now take the union of its bit sets. Divide by $z^(a k)$. The weight-$k$ terms give the same linear test as before. All higher terms are divisible by $z^a$, hence absorbed since the linear image contains $z^a$ times the coordinate lattice. Thus the projected determinant order on this kernel, corrected for row division and the equation factors $B$, gives the desired test. The unions are distinct at each label since the variables in a selected row can be recovered by containment. Each kernel projection uses a difference of two table entries. The #link(<increase-contact>)[contact formula] replaces the $q$ binary factors by $a q$ copies of $B$ with at most $2^q$ terms per entry. This proves the logarithmic bound on factors for each membership query.

*Recovering the lattice.* Put $L_j={x in ZZ_p^n:p^(H-j)x in B}$ for $0<=j<=H$. Start at $L_0=ZZ_p^n$. Since $p L_(j-1) subset.eq L_j subset.eq L_(j-1)$, testing $p^n$ representatives modulo $p L_(j-1)$ gives $L_j$. Reduce the actual membership queries modulo $p^H$, using $O_p (H+1)$ digits. Integer representatives and bases are available at every step by ordinary lattice operations. This gives the upper bound, since $L_H=B$ and a larger power includes every smaller table.

*An obstruction over the ground field.* Ask whether for some $x in B$ minimizing $v(x_2-x_1)$, the ratio $(x_3-x_1)\/(x_2-x_1)$ is a square. For $m>=1$, $a=2m+3$, take
$ B(c)=ZZ_p bold(1)+p^a ZZ_p (0,1,c)+p^(2a) ZZ_p^3. $
Use $c=p^(2m)$ or $u p^(2m)$ with $u$ an integer nonsquare unit modulo $p$ for odd $p$ and $u=3$ at $p=2$. The orders contain $p^(2a) ZZ_p^3$. The possible ratios are $c+p^a ZZ_p$. The answers differ, by reduction of the unit after division by $p^(2m)$, using modulo four at two.

Take the basis $bold(1), p^a (0,1,c), p^(2a) e_3$. In power $r$ every minor, after removing the column powers of $p$, is an integer polynomial in $c$ with coefficients of absolute value at most $(3^r)!$, by determinant expansion. If $log_p ((3^r)!)<2m$, its first nonzero term has strictly least order on both inputs. Thus even the complete tables agree, which forces $r=Omega(log m)$ for distinction. Use $m=floor((H-6)\/4)$ for large $H$. Adding independent factors $ZZ_p$ gives the same conclusion for every $n>=3$ by the product observation in #result("11.21").
]

Is adaptive choice useful? Even when the exponent is large enough for complete recovery, fixing all the projections in advance can cost exponentially many measurements. Count one projected order $d_r (S)$ as one query. In each round all queries are fixed before receiving any of their answers.

#cor("11.23", [Rounds and projections])[
Keep $p,n$ fixed as above. Allow exponents at most $C log(H+2)$ for any sufficiently large fixed $C$. For deterministic recovery in at most $s$ rounds, $1<=s<=H$, the minimum worst-case total number $Q$ of queries satisfies
$ log(Q+1)=Theta_(p,n,C)(log(H+2)+H\/s). $
]
#proof[
Advance the lattice chain in blocks of length $j<=ceil(H\/s)$. From $L_i$ test representatives modulo $p^j L_i$ for membership in $L_(i+j)$. There are $p^(n j)$ such tests. Each uses polynomially many queries fixed by the representative and a maximizing pair. One can request the one-copy data and the queries for every possible pair in the same round since the subsets in the construction do not use $b$. This gives the upper bound.

For the lower bound let $a=floor(H\/2)$ in $B(c)$ and vary $c$ over $ZZ_p$. The ratio calculation gives $p^a$ distinct orders. Each reply is an integer between zero and $r H n^r$ by the conductor inclusion. This is polynomial in $H$, so counting transcripts gives $Q=Omega(H\/log H)$.

Each query as a function of $c$ is the minimum order of finitely many polynomials of degree at most $D=max_r r n^r$. Indeed take the maximal minors, including any extra independent labels. Over a Gauss extension it is the order of *one* polynomial of degree at most $D$, by summing those minors with independent variables of order zero as coefficients. Factor over an algebraic closure.

Begin with the unit ball. On receiving $q$ queries choose $d=ceil(log_p (1+q D))$. The current ball of integral depth $i$ has $p^d$ subballs of depth $i+d$ with centers in $ZZ_p$. Their extensions are disjoint, so at least one contains no root of any of the $q$ polynomials. All answers are constant there by the ultrametric inequality. Continue on this ball. Successful recovery requires total depth at least $a$, so
$ a<=s(1+log_p (1+Q D)). $
Since $D$ is polynomial in $H$, combining the two bounds proves the assertion.
]

// Sections 12 to 14. Planar and adelic comparisons.
#set page(header: running([Planar and adelic comparisons],companion:true))
= Comparison with the plane <plane>

The upper bound in #result("D") uses the junction. We give a family where removing that hypothesis changes the first derivative for every simultaneous plane functional. Throughout this section $f_s$ is any one such functional. Its values at other scales need not have been specified.

== The generic and special fibers

#prop("12.1", [Existence and specialization])[
Plane functionals exist over every valued field at every scale. Given one, write $H_k$ for the ordinary residue functional in #result("7.6"). There is an ordinary plane functional $H_K$ over the original field such that for every primitive array $T$ at positions $x$,
$ H_k (overline(T); x)<=f_s (T;x)<=H_K (T;x). $
]
#proof[
By the joint convexity in the proof of #result("7.6"), also in #citekey("ATG"), Section A2, common translation preserves value by boundedness on each translation line. At infinity take the limit of $f_s (T;r x)\/r$ for nonzero $T$. After removing a scalar it exists by convexity and the wire bound. This limit ignores scalar valuations, so arbitrary linear maps are allowed by clearing denominators. The remaining rules pass to the limit since widths scale by $r$. This gives $H_K$.

*Existence.* By #result("2.4") it suffices to give examples over prime fields. For each prime $p$ use #citekey("ATG"), Section A3, restricted to $QQ$ at $p$. Sending $f(T;x)$ to $c f(T;x\/c)$ multiplies the scalar scale by $c>0$, so this covers every nontrivial valuation on $QQ$. Applied to this example, the two limits above supply ordinary plane functionals over $FF_p$ and $QQ$.
]

== The sharp rate on two wires <price-bound>

We give the matching lower bound in #result("3.8"). This is where the plane version of arithmetic tensor geometry enters. For ordinary ranks see the two-cut region in #citekey("ZRL"), Theorem 2.2. We allow arbitrary additional cuts and poles in the decompositions.

#prop("12.1A", [Charged Smith costs of two wires])[
In the notation of #result("3.8") let $x,y>=0$ run over $x^2+y^2=4$. Put $ell_e=x,y,1,0$ according as the induced cut is $A$, $B$, a singleton or any remaining type. Over any valued field and for every shift $q$,
$ lim_(m arrow.r infinity) frac(log C(W_m;m q),m)
 =max_(x,y) min_e (q_e+ell_e log 2). $
Consequently
$ D_w (W)=lim_(m arrow.r infinity) frac(S_w (W_m),m)
 =(c+2sqrt(a^2+b^2)) log 2. $
]
#proof[
The upper bound from the last part of #result("3.8") is the maximum of the smaller shifted score on the arc. Indeed the two scores move in opposite directions, and the maximum is attained at equality or at the appropriate endpoint. Use the cheapest shifts within types $A,B$. The additional direct choices cap the maximum by constants independent of the point on the arc.

For the lower bound choose planar unit vectors $u,v$ with $norm(u+v)=x$ and $norm(u-v)=y$. Place the four sites at $u,v,-v,-u$. By multiplicativity the two wires have total log value $4m log 2$. Use #result("12.1") at scale $s epsilon$ for small $epsilon>0$. For a cut $e$ the sum of the positions on one side has norm $ell_e$. Let $n$ be a unit vector along this sum, arbitrary if it vanishes. First realize the flattening of $Y_e$ at the auxiliary sites $plus.minus epsilon n\/2$, placing the chosen side at the positive site. Its log value is $epsilon log R_e (Y_e)$. Send each leg to its prescribed site by a wire of dimension $2^m$, using integral contractions. The sum of the four travel distances is
$ 4-epsilon ell_e+O(epsilon^2), $
by Taylor expansion and the zero total position. Legs of dimension one cost nothing.

Apply subadditivity at the original sites, whose width is bounded independently of $m$ and $epsilon$. For every decomposition of $W_m$ some nonzero term satisfies
$ 4m log 2<=epsilon log R_e (Y_e)+m(4-epsilon ell_e+O(epsilon^2))log 2+O(1). $
Rearrange, add its shift and take first the lower limit in $m$, then $epsilon$ to zero. This proves the claimed lower bound at each point on the arc. For $D_w$ choose $q_e=-ell_e log 2$ at a point maximizing $a x+b y$. Apply #result("3.7") and #result("3.8") to finish.
]

== Regular multiplication in the plane

#theorem("12.2", [A discriminant invisible in the plane])[
Let $B$ be an order of rank $n$ with étale generic fiber. Suppose its special fiber over an algebraic closure of the residue field is a product of algebras obtained by successive extensions $R_j=R_(j-1)[X_j]\/(g_j)$, with each $g_j$ monic of positive degree in the new variable. At any three planar sites of width $W$ the regular multiplication tensor $T$ satisfies
$ f_s (T)=W log n quad "for every "s>0. $
If $v(disc B)>0$ and the sites are noncollinear, every local functional on the matching tripod is strictly smaller at every positive scale.
]

This includes monogenic orders over $RR[[z]]$. For special fibers that are abelian group algebras the ordinary calculation follows also from the Gaussian cut formula #citekey("Code"), Appendix A. The proof below for truncated polynomials works in every characteristic.

#proof[
*Extraction.* For an ordinary plane functional $H$ we have $H(V)<=H(U)$ if $V^(⊠ m)$ is a sum of polynomially many restrictions of $U^(⊠ m)$, by subadditivity. Extend the ordinary functional to an algebraically closed field by #result("2.4").

The minimum-weight extraction of #result("7.3") also works for lexicographically ordered integer vectors of fixed length.

*Truncated multiplication.* For a finite nonempty set of sites $S$ put
$ U_d (S)=sum_(sum_(p in S) i_p=d-1) limits(⨂)_(p in S) e_(i_p), quad 0<=i_p<d. $
Write $h(S)=H(U_d (S))$. We have $h(S)<=W(S)log d$. Choose $d$ distinct scalars $a_j$ and solve $sum_j b_j a_j^i=delta_(i,d-1)$ for $0<=i<d$ by Vandermonde inversion. The array with entries $sum_j b_j a_j^(sum_p i_p)$ has rank at most $d$ and its first nonzero degree gives $U_d (S)$. In the $m$th power this uses only polynomially many restrictions from the diagonal of size $d^m$. On two sites equality holds by the wire value.

*Overlapping two tensors.* For distinct $P,Q in S$ and a new site $R$, we claim
$ h(S union {R})+norm(P-Q)log d<=h(S)+h({P,Q,R}). $ <overlap>
Multiply the two tensors on the right. In one copy use the ring $K_0 [X,Y]\/(X^d,Y^d)$ over the field $K_0$ of $H$. Take the coefficient of $X^(d-1) Y^(d-1)$ in the product of local monomials. The common sites $P,Q$ have both variables, the other sites of $S$ only $X$, and $R$ only $Y$.

List all roots $omega_0,dots,omega_(d-1)$ of $Z^d-1$ with multiplicities. Set
$ A_i=product_(j<i)(X-omega_j Y), quad B_i=product_(j>i)(X-omega_j Y). $
For $i>j$, $A_i B_j$ contains the factor $X^d-Y^d$, hence vanishes. For $i=j$,
$ A_i B_i=sum_(k=0)^(d-1) omega_i^k X^(d-1-k)Y^k. $

In $m$ copies take a set $E$ of at least $d^m\/(1+m(d-1))$ words with a common sum of digits. At $P$ use rows indexed by $u in E$ and an arbitrary word of new degrees. In a slot with letter $i$ of $u$ and degree $a$, use the coefficients of $X^a A_i$ in the original monomial basis. At $Q$ use $B_j$ in the same way with word $v in E$. If $u!=v$ some slot has $i>j$, giving zero. When $u=v$ the displayed identity gives $U_d (S union {R})^(⊠ m)$ with each entry multiplied by
$ product_(l=1)^m omega_(u_l)^(d-1-c_l), $
where $c_l$ is the degree at $R$. Indeed in each slot the sum of the $X$ degrees must be $d-1-c_l$.

Its value is at least $m h(S union {R})+norm(P-Q)log abs(E)$. To prove this, append a further copy of the common word at $P+eta w$ where $w=R-P$ and $0<eta<1$. Translate just the three word labels by $t w$. For $1-eta<=t<=1$, the first and extra copies straddle $R$. Thus the word can be copied at $R$ for free. Conditional on the word and the local degrees there, cancel the multiplier by an invertible diagonal map. Discarding the copy at $R$ is reversible in value. We are left with the tensor power times a shared label on the translated triple, of constant value throughout the interval.

By joint convexity in $t$, the value at zero is at least this constant. Let $eta$ decrease to zero for fixed $m$. Continuity and free duplication at $P$ give the lower bound, since the triple width tends to $norm(P-Q)$. Divide by $m$ and take the limit to prove the claim.

*The triangle.* Let $epsilon$ be the deficit from the upper bound for a triangle $S={0,u,v}$ of width $W$. Starting from $0,u$, successively add $(j+1)v$ and $u+(j+1)v$ for $0<=j<m$. Apply the claim first to the edge from $j v$ to $u+j v$, then to the edge from $u+j v$ to $(j+1)v$. The first triangle is a translate of $S$ and the second has the same perimeter. Each pair of steps therefore increases the value by at most
$ (2 W-norm(u)-norm(v-u))log d-epsilon=norm(v)log d-epsilon. $
Setting all degrees away from the endpoints to zero gives a wire from zero to $m v$. Thus $m epsilon<=norm(u)log d$ for all $m$, proving equality. For collinear sites the extreme wire suffices.

#block(height: 95pt, above: 8pt, below: 4pt, breakable: false)[
  #let lo(j)=(65pt+72pt*j, 61pt)
  #let hi(j)=(91pt+72pt*j, 16pt)
  #let label-at(p, v, t) = place(top+left, dx: p.at(0)-29pt, dy:p.at(1)+v, box(width:58pt,align(center,text(size:9.3pt,t))))
  #for j in range(4) {
    place(top+left, polygon(lo(j),hi(j),lo(j+1),fill:rgb("#d9eeeb")))
    place(top+left,polygon(lo(j+1),hi(j),hi(j+1),fill:rgb("#f3f5f6")))
    for (u,v) in ((lo(j),lo(j+1)),(hi(j),hi(j+1)),(lo(j+1),hi(j))) {
      place(top+left,line(start:u,end:v,stroke:0.66pt+quiet))
    }
  }
  #for j in range(5){
    place(top+left,line(start:lo(j),end:hi(j),stroke:0.7pt+quiet))
    for p in (lo(j),hi(j)) {place(top+left, dx:p.at(0)-1.75pt,dy:p.at(1)-1.75pt,circle(radius:1.75pt,fill:ink))}
    label-at(hi(j),-14pt, ([$u$],[$u+v$],[$u+2v$],[$u+3v$],[$u+4v$]).at(j))
    label-at(lo(j),4pt, ([$0$],[$v$],[$2v$],[$3v$],[$4v$]).at(j))
  }
  #place(top+left,dy:81pt,box(width:100%,align(center,text(size:9.3pt,fill:quiet)[Each shaded copy of $S$ contributes the same deficit by translation.])))
]

*The special fiber.* In one factor take the monomial basis with exponents strictly below the successive degrees $d_i$ of the defining equations. Order the exponents lexicographically with the last generator first and let $a=(d_i-1)_i$. Write $tau$ for extraction of the top coefficient. Monic reductions strictly decrease exponents. On a product of monomials $tau$ gives zero for total exponent below $a$ and one for total exponent $a$. Its pairing is therefore perfect by anti-triangularity. Use this pairing to identify the output with its dual.

On all three sites give a monomial of exponent $b$ the weight $3b-a$, padding the different factors with zeros to a common length. All nonzero entries have nonnegative total weight. The part of weight zero is the direct sum over factors of the products of the tensors $U_(d_i)$ on the three sites. The extraction rule and the product and sum laws give $H_k (overline(T))>=W log n$. Extend $H_K$ to a splitting field by #result("2.4"). There the generic multiplication is the diagonal, so $H_K (T)<=W log n$ by the same rule. Apply #result("12.1").

The largest tree value is strictly smaller for small $s$ by #result("D"). It is nonincreasing in $s$ by #result("3.3"), since the polynomials have integral coefficients and $T$ is integral.
]

For example take $O=RR[[z]]$, $v(z)=1$ and $B=O[X]\/(product_(j=0)^(n-1)(X-j z^h))$ with $h$ a positive integer. The Vandermonde determinant gives $v(disc B)=n(n-1)h$. The loss on the tripod is $s(n-1)h\/2+O(s^2)$, while in the plane it vanishes. The same calculation works over $ZZ_((p))$ with $n=p$ and $z=p$.

== A plane formula from line values

We now use the action on the separate points. Suppose these points form a finite group $G$ of size $q$. At each site $x_j$ take an order $B_j subset.eq O^G$ satisfying
$ b in B_j quad => quad ((g,h) mapsto b(g h)) in B_j ⊗_O B_j. $ <group-order>
This says that the group law extends to the integral model. Write $gamma_j (g)$ for the column of values at $g$ of a basis of $B_j$. A copy of $e_g$ will be called a tap, as in #citekey("ATG"). This corresponds to $B_j=O^G$.

Keep a tap at the origin and let $X=(x_1,dots,x_m)$. Consider the tensor and its loss
$ T_X=sum_(g in G) e_g ⊗ gamma_1 (g) ⊗ dots ⊗ gamma_m (g),
 quad D_s (X)=W({0,x_1,dots,x_m}) log q-f_s (T_X). $
Taking one more tap gives the two module indices of the normalized action. At coincident sites multiply the orders, meaning the span of products of their elements. This changes no value, since the products of basis elements generate this lattice and the two lists are related by integral maps in both directions. This product order still satisfies the condition by multiplying the expansions for its factors. At zero the resulting order is $O^G$.

For any nonnegative vector $y$ use $D_s (r y)$ for the loss with positions $r y_j$ on one ray, computed by #result("A"). Let $u=(cos theta,sin theta)$, $y(u)=((u dot x_j)_+)_j$, and $c_alpha=integral_(-pi\/2)^(pi\/2) (cos theta)^alpha dif theta$. Define
$ M_alpha (X)=integral_0^infinity D_s (r X) r^(-1-alpha) dif r, quad 0<alpha<1. $

#theorem("F", [Reconstruction in the plane])[
Every simultaneous plane functional gives the same value on these tensors. It is determined by the line values via
$ M_alpha (X)=frac(1,c_alpha) integral_0^(2 pi) M_alpha (y(u)) dif theta. $ <angular>
For each vertex $x$ of the convex hull let $theta_x$ be the angular measure of the directions for which $x$ is the unique maximizing point. Let $d_x$ be the determinant order of the order at $x$ in evaluation coordinates, with $d_0=0$. Then
$ lim_(s arrow.r 0^+) frac(D_s (X),s)=frac(1,pi q) sum_x theta_x d_x. $ <angular-disc>
]

In particular a normalized action on a noncollinear triangle with the parameter at angle $beta$ has first loss
$ frac(pi-beta,pi) frac(s,2 q) v(disc B)+o(s) $
under the group law hypothesis. For the pairs congruent modulo $z^h$ on the group of size two, that hypothesis is $h<=v(2)$. Indeed with $b(g)=z^h g$, $g=0,1$, the addition law in this coordinate is $b+b'-2 z^(-h) b b'$.

The proof adapts the mixing, angular additivity and Mellin arguments of #citekey("ATG"), Sections B2, D2 and F6. Here the data to be inverted are arbitrary line losses for a list of orders. We include the finite argument to specify where the group law and the tap enter.

== Separating directions

Let $F$ be any finite list of the above evaluations including a tap, with associated value $l(F)$. A tap may be anywhere in this notation. Write $K$ for the set of tap sites, $P$ for the set of all sites and $D(F)=W(P)log q-l(F)$. One can discard any evaluation by the unit and duplicate it by multiplication in its order. With an additional copy movable, convexity shows it is free throughout the convex hull of sites already carrying that evaluation. Also
$ 0<=D(F)<=min((W(P)-W(K))log q,s sum_j a_j), $
where $a_j>=0$ clears the inverse of the $j$th evaluation matrix, meaning that multiplication by $z^(a_j)$ makes it integral. The tensor with all taps gives the lower bound on the loss. Discarding all other evaluations or recovering all taps with these denominators gives the upper bounds.

Write $F ∨ H$ for combining two lists on the same $g$. Increments of $l$ decrease when the base list is enlarged. To see this, let $F'$ enlarge $F$ and let $H$ be one evaluation at $b$. Use independent arguments $g,h$ in $F',F$ and add $H(g h)$. The increase is $l(F ∨ H)-l(F)$. Indeed one can change $F(g) F(h)$ into $F(g) F(g h)$ locally, using duplication and the group law. The shear is reversible by iteration, since $(g,h) mapsto (g,g h)$ permutes a finite set. Reindexing the second variable separates the product.

This increase is at least $l(F' ∨ H)-l(F')$. To prove it, augment the second list with a tap a distance $epsilon$ from one of its taps. Translate the enlarged second list along the line through that tap and $b$, choosing the extra tap on that line. The increase is convex in the translation parameter by joint convexity and translation invariance. On an interval of length $epsilon$ the two taps straddle $b$, so tapping $h$ there is free. This converts $H(g h)$ reversibly to $H(g)$ by the group law. The increase thus equals the proposed lower bound on that interval and is at least as large everywhere. Return to zero translation and let $epsilon$ decrease to zero. The general assertion follows by telescoping.

Consequently $d(F,H)=l(F ∨ H)-l(F)$ satisfies the triangle inequality. Write $F+v$ for translation. Then
$ d(F,F+v)=norm(v)log q. $ <translates>
Indeed the left side is convex, vanishes at zero and is subadditive by translation invariance. Hence it scales exactly on positive integer multiples. Replacing $F$ by a tap changes it by a bounded amount independent of $v$, by the triangle inequality in both directions. Divide by the multiple and use the wire value.

Appending taps decreases $D$ by at most the increase in tap width times $log q$. For the lower bound on the decrease, compare the increment of $l$ with the increment after supplying taps everywhere on $P$. For the upper bound compare with the increment from the taps on $K$ alone.

For a closed arc $I$ of length at most $pi$ let
$ h_P (u)=max_(p in P) u dot p, quad W_I (P)=frac(1,2)integral_I h_P (u) dif theta. $
On the full circle this is $W(P)$ #citekey("ATG"). On an arc it can be negative. For arcs of positive length choose nonzero vectors $v_j$ cutting out $I$ by $u dot v_j<=0$. Use defining half circles, with strict inequalities in the interior. Add taps on $K+sum_j [0,R v_j]$, using the vertices of the segment sum. The loss decreases to a limit $D_I (F)$, independent of the choice of vectors. In fact, whenever a finite set $V$ of taps is added, the change in loss is bounded by the added tap width times $log q$. Compare two enlargements by their union, sending one radius to infinity first. For each fixed enlargement the extra width it requires over the growing one tends to zero. In the width integral its support lies below the growing support eventually outside $I$, and both tap supports equal $h_K$ inside. Dominated convergence applies since the fixed enlargement costs a bounded support increment over $K$.

We have $0<=D_I (F)<=(W_I (P)-W_I (K))log q$ by the same limit. Null arcs contribute zero. Define $l_I (F)=W_I (P)log q-D_I (F)$. Equivalently, with $J_R$ the taps at $R v_j$ only,
$ l_I (F)=lim_(R arrow.r infinity)(l(F ∨ J_R)- W({0}union {R v_j}_j)log q). $ <sector-limit>
Indeed these remote taps give the same limiting loss. Compare them with the previous enlargements by the union bound just proved. For the fixed remote taps over a growing enlargement the surviving excess width on $I$ tends to zero as their own radius tends to infinity, since their supports tend to minus infinity in the interior of $I$. For a fixed enlargement over growing remote taps the excess tends to zero directly. The width difference in the last display converges to $W_I (P)$.

#lemma("12.3", [Angular additivity])[
Losses $D_I$ and values $l_I$ add under cutting the circle or any arc into subarcs. With $d_I$ defined as for $d$,
$ d_I (F,F+v)=frac(log q,2) integral_I (u dot v)_+ dif theta. $
]
#proof[
First cut the full circle by $u dot v=0$. Put $K'=K+t v$ and put taps on $K union K'$. Add the remaining evaluations of $F$ and of $F+t v$ in two groups. Their joint increment is $l(F)-W(K)log q$ by the translation identity for $F$ and for its taps. The sum of their individual increments exceeds this by a nonnegative amount, increasing under enlarging either group by the decreasing increment property. Supply full taps to both groups. The excess then equals
$ frac(log q,2) integral_0^(2 pi) (h_P (u)-h_K (u)-t abs(u dot v))_+ dif theta, $
by the width formula, and tends to zero. Subtract the formula for the two groups from the one for full taps. The difference between the sum of the two individual losses and $D(F)$ lies between zero and the displayed excess. The two individual losses limit to those on the two half circles, after translating the second configuration back. Apply this identity also with the earlier enlargements of $K$. Taking their limits restricts both halves to $I$, since the added segment directions are combined and the decreasing limits commute. This gives subdivision.

The remote tap formula passes decreasing increments, joint convexity and free copying on segments to $l_I$. Translation by $v$ adds $(log q)\/2 integral_I u dot v dif theta$ to $l_I$, since $D_I$ is invariant under common translation. Hence the earlier proof by integer multiples applies to $d_I$. For a single tap the asserted value follows from $W_I$.
]

== From rays to a configuration <ray-config>

#proof(of: [#result("F")])[
First fix $y_j>=0$ and place the evaluations at $y_j v$, keeping the tap at zero. Write $D_I (y v)$ for the loss on $I$. If $u dot v<=u dot v'$ throughout $I$, then
$ D_I (y v)<=D_I (y v'). $
Indeed split at the zeros of the two projections. Where the first is nonpositive the first loss vanishes. Where both are positive put $b=max y_j$. All new sites lie between their old locations and their translates by $b(v'-v)$. The old list and its translate thus supply the new list, by free copying on segments. By #result("12.3") the cost is at most $(b log q)\/2 integral_I u dot (v'-v) dif theta$, exactly the increase in the full tap value.

Fix $0<alpha<1$ and put
$ m_I (v)=integral_0^infinity D_I (r y v) r^(-1-alpha) dif r. $
By additivity each loss is bounded by the full loss. The latter is $O(r)$ at zero and bounded at infinity, so the integrals converge. They are additive over arcs, monotone in the above sense and homogeneous of degree $alpha$. Their total is $M_alpha (y) norm(v)^alpha$ by line uniqueness. We claim
$ m_I (v)=frac(M_alpha (y),c_alpha)integral_I (u dot v)_+^alpha dif theta. $ <arc-moment>

For a partition of mesh $epsilon<1$ let $u_J$ be the central direction of each piece $J$ and put $w_J=m_J (u_J)$. For unit $v$, compare on $J$ with the minimum and maximum of $(u dot v)\/(u dot u_J)$ times $u_J$. Negative multiples have zero loss on $J$. These two ratios are within $O(epsilon)$ of $u_J dot v$. Monotonicity gives
$ m_J (v)=w_J ((u_J dot v)_+^alpha+O(epsilon^alpha)). $
Integrating the sum in the direction of $v$ gives bounded total weight, tending to $2 pi M_alpha (y)\/c_alpha$. Every nonconstant Fourier coefficient of the measure with atoms $w_J$ at $u_J$ tends to zero. Indeed convolution with $(cos theta)_+^alpha$ tends uniformly to the constant $M_alpha (y)$, and all Fourier multipliers of this kernel are nonzero. For
$ a_j=integral_(-pi\/2)^(pi\/2) (cos theta)^alpha cos(j theta) dif theta $
one has $a_0,a_1>0$ and $(alpha+j+2)a_(j+2)=(alpha-j)a_j$ by integrating the derivative of $(cos theta)^(alpha+1) sin((j+1)theta)$. Since $0<alpha<1$ none vanish. Density of trigonometric polynomials gives weak convergence to $(M_alpha (y)\/c_alpha)dif theta$. Using partitions respecting $I$ and summing the estimates over its subarcs proves the claim, since the endpoints have zero limiting mass.

For arbitrary $X$ take a partition also cutting at changes of projection sign. In each $J$ replace $x_j$ by $(u_J dot x_j)_+ u_J$. A site projecting nonpositively throughout $J$ is free from the tap at zero by #result("12.3"). Moving one other site by $w$ changes $l_J$ by at most $(log q)\/2 integral_J abs(u dot w)dif theta$, by supplying a translated copy of the list in either direction. The same bound holds for the full tap value. Hence for $r X$ the sum of absolute errors in losses is $O(r epsilon)$, since the discarded transverse components have projections of order $epsilon$ on their respective arcs.

Integrate first up to any fixed radius $R$. The tails for the substituted lists are uniformly $O(R^(-alpha\/2))$ in total by the arc formula with exponent $alpha\/2$. Indeed $r^(-alpha)<=R^(-alpha\/2) r^(-alpha\/2)$ in the tail and $M_(alpha\/2)(y)$ is bounded for bounded $y$. The original tail is $O(R^(-alpha))$. Thus the errors tend to zero in the Mellin integral. The arc formula with $v=u_J$ now gives the asserted integral identity, by continuity of $M_alpha (y)$ from dominated convergence. Uniqueness follows since the Mellin integrals extend holomorphically to $0<"Re" alpha<1$ and on a vertical line are Fourier transforms after $r=exp(t)$. Losses are continuous, so equality holds at every radius.

Finally $D_s (r X)$ is nonnegative and concave in $r>=0$, hence nondecreasing and bounded. Its limit at infinity is $lim_(alpha arrow.r 0^+) alpha M_alpha (X)$ by splitting the integral at one. On a ray with positive last site, combine coincident sites. Keep just the origin and last evaluation for a lower bound on value. For an upper bound replace all earlier evaluations by taps and use the last evaluation matrix on the final gap. Both bounds have limiting loss $s d_x\/q$ by the matrix expansion in #result("C"), where $x$ is the last site. A ray of zero length has zero loss. Thus the integral identity and $c_alpha arrow.r pi$ give the angular sum times $s$, by dominated convergence using the same two loss bounds. Except in finitely many directions the last site is a unique vertex. Rescaling $f_s (T;s X)\/s$ gives a scale-one functional, whose value here is unique. Consequently $D_s (X)=s D_1 (X\/s)$ and the first loss follows.
]

== The inverse on a single triangle

#cor("12.4", [The complete list of Smith orders])[
Fix a noncollinear triangle with parameter site $B$ and module sites $A,C$. Let $Gamma subset.eq O^G$ be an order satisfying the group law condition of #result("F"). For its action on $O^G$, the values at these sites over all $s>0$ and the Smith orders $lambda_j$ of the inclusion $Gamma subset.eq O^G$ determine one another, with $q$ known.
]
#proof[
Use scale one and put
$ p(u)&=(u dot B-max(u dot A,u dot C))_+, \
 L(t)&=t log q-t log sum_j exp(-lambda_j\/t), quad L(0)=0. $
Translate $A$ to zero. On the projected ray the loss is $L(r p(u))$. Indeed a parameter short of the last tap is free. Otherwise the final gap is $r p(u)$. Right translations of the group preserve $Gamma$ by evaluating one argument of the group law. Thus in #result("11.3") the objective with equal multiplicities is invariant under a transitive permutation group. Averaging the shifts gives a constant minimizer by convexity. If the two taps coincide use the matrix rule.

The Mellin integral of the plane loss is therefore the Mellin integral of $L$ times
$ frac(1,c_alpha) integral_0^(2 pi) p(u)^alpha dif theta, $
which is strictly positive because $B$ is outside the segment. By #result("F") dilation at scale one is equivalent to varying the scale at fixed positions. Mellin uniqueness gives equivalence with $L$, and the exponential sum determines the list by successively recovering the smallest rate and its multiplicity as $1\/t arrow.r infinity$.
]

For a direct evaluation set
$ J(t)=frac(1,pi)integral_0^(pi\/2) sin phi (L(a)+a L'(a)) dif phi, quad a=t sin phi, $
with $J(0)=0$. The loss at scale $s$ is
$ s integral_0^(2 pi) J(p(u)\/s) dif theta. $
Indeed $L$ is nondecreasing, bounded and concave with $L(0)=0$, so $0<=a L'(a)<=L(a)$. Integration by parts shows that the Mellin integral of $J$ equals that of $L$ times $(1+alpha) c_(alpha+1)\/(2 pi)=1\/c_alpha$, using the beta integral. This gives precisely the multiplier in the proof.

For example let $Gamma=O[H]$ for a finite abelian group $H$ of order $q$ in characteristic zero, over a field containing its character values. Here $G$ is the character group. Evaluation identifies the order with the span of the characters of $G$, which satisfy the group law condition. The trace matrix is $q$ times the permutation for inversion, so $v(disc Gamma)=q v(q)$. Regular multiplication has zero loss by #result("12.2"). On the normalization the first loss at parameter angle $beta$ is $s (pi-beta) v(q)\/(2 pi)$. When $v(q)>0$ the loss is strictly positive at every scale, by concavity and monotonicity in dilation of the scale-one loss.

= Collisions without an integral group law <affine>

In residue characteristic zero the order of pairs congruent to positive order fails the group law condition of #result("F"). We prove the same triangle formula in this case by a different argument. The formula applies at every scale to any number of roots with a common contact order.

Let $X subset O$ consist of $q>=2$ points with pairwise distinct reductions. Choose $t in O$ with $h=v(t)>0$ and let
$ Gamma=O[(t z)_(z in X)] subset O^X. $
The evaluation columns are $(1,t z,dots,(t z)^(q-1))$ by the monic relation. The Smith orders are $0,h,dots,(q-1)h$ by Vandermonde inversion.

#theorem("13.1", [A common contact order])[
For the action of $Gamma$ on $O^X$ at a noncollinear triangle, let $beta$ be the angle at the parameter. The first loss is
$ frac(pi-beta,pi) frac(q-1,2) s h + o(s). $
At every scale the value is given exactly by the integral in #result("12.4"), with the Smith orders above. In particular one observation determines $h$ when the angle, side lengths, scale and $q$ are fixed.

This covers the action on the normalization of every order of two split points. The case $h=0$ gives the ordinary shared label.
]

We use power series as in #citekey("ATG"), Section F. The main step is an identity for two complementary weighted tensors (#result("13.4")). We will determine a two-endpoint function from its diagonal values. Polynomial substitution gives a stationarity identity for broken lines. A planar Crofton formula then recovers the function. All the comparisons are local and keep the original choice of $f_s$ fixed.

== A limit of polynomial evaluations

Write $a=s h$, $B_a (l)=-l log(1-exp(-a\/l))$ for $l>0$ and $B_a (0)=0$. Put the parameter at zero and the other two sites at $x,y$. Write $D=norm(x-y)$ and $W=W({0,x,y})$. We use $[i]_x$ for a basis vector at $x$. Consider
$ Z_M=sum_(0<=i<M, k>=0) t^k [i]_x [i+k]_y [k]_0, quad G_M (x,y)=f_s (Z_M)-D log M. $
Juxtaposition of basis vectors denotes their tensor product. Unless indicated otherwise, infinite sums here mean limits of values under increasing degree cutoffs. These exist by projection and the ordinary sum bound. In particular $0<=G_M<=B_a (W)$ by grouping on $k$, and $G_M (x,x)=B_a (norm(x))$ by the matrix rule.

When auxiliary scalars are needed, extend the functional to an algebraically closed valued field by #result("2.4"). This supplies alphabets of arbitrary finite size with distinct residues. All ensuing restrictions and products can be taken there.

#lemma("13.2", [Truncation])[
The limit $g_a (x,y)=lim_M G_M (x,y)$ exists, is symmetric, and is continuous for $x!=y$. The error is $O(M^(-delta))$ on any compact set off the diagonal, for some $delta>0$. The limit is unchanged if one takes $i+k$ modulo $M$, or replaces $Z_M$ by
$ sum_(z in Y) [z]_x [z]_y H(z)_0, quad H(z)=((t z)^k)_(k>=0), $
for any $M$ integral letters with distinct residues. For $x!=y$ take degree cutoffs first. These errors are also $o(1)$ when $D$ is of order $(log M)^2$ and $W=D+O(1)$.
]
#proof[
For $0<K<M$ let $Z^-$ keep $i<M-K$ and $k<K$. If $W>0$ and $K<=M\/2$, the log cost of replacing $Z_M$ by $Z^-$ is at most
$ 2 W frac((K\/M)^(D\/W)+exp(-a K\/W),1-exp(-a\/W)). $
Indeed in the exponential sum the last $K$ rows contribute at most $K^(D\/W)\/(1-exp(-a\/W))$ and the tail contributes at most $M^(D\/W) exp(-a K\/W)\/(1-exp(-a\/W))$. Divide by the retained contribution, at least $(M-K)^(D\/W)>=M^(D\/W)\/2$, and use $log(1+r)<=r$.

Writing $i=M j+l$ shows that $Z_(M N)$ is obtained from $Z_M$ and a wire of size $N$ by adding $M j$ to the sum index. Conversely it gives $Z^-$ times that wire by keeping $l<M-K$ and $k<K$, so no carry occurs. Thus $G_(M N)$ lies between $G_M$ and $G_M$ less the error. Set $K=floor(M^(1\/3))$ and compare common multiples. This proves convergence and the asserted rates for $D>0$.

The cyclic version is obtained by folding and gives back $Z^-$ by projection. Negating and interchanging its endpoint indices proves symmetry of the limit. Continuity off the diagonal follows by local uniform convergence, using the same tail estimate for finite truncations. For the evaluation array change basis at $x$ by the powers $z^i$ and at $y$ by the inverse transpose. The sum index becomes the coefficient vector interpolating $z^(i+k)$ on $Y$. Thus the array is obtained from $Z_M$ by an integral map, with exact agreement in the retained range. At $x=y$ the cyclic version gives the matrix rule up to the first $M$ terms, as does interpolation on the alphabet. This proves the assertions.
]

== Moving a point off a segment <off-segment>

Abbreviate $g=g_a$. For a list of polynomials in a formal variable $z$, placed in separate arrays, recording the total degree at $o$ means multiplying the polynomials and replacing each $z^j$ by $[j]_o$. Let $P_N (z)=(1,z,dots,z^(N-1))$. Use the value
$ V_(N,M)(x,o,y)=f_s (sum_(i<N,j<M,k>=0) t^k [i]_x [j]_y [k]_0 [i+j+k]_o), $
with $i,j>=0$. This records the degree of $P_N (z)$ at $x$, $P_M (z)$ at $y$ and $H(z)$ at zero. All arguments with these lists can be made at finite cutoffs on $H$ and then passed to the limit. The bounds for convergence follow by summing the geometric tail at fixed $N,M$.

Project the total degree to $M-1$ in $V_(M,M)$ and reverse the $j$ index. This gives $Z^-$ after restriction. Hence, locally uniformly for $x!=y$,
$ V_(M,M)(x,o,y)>=D log M+g(x,y)-O(M^(-delta)). $ <anchor-lower>
In the reverse direction, if $o$ lies on the segment from $x$ to $y$, convexity in $o$ gives
$ V_(N,M)(x,o,y)<= norm(x-o)log N+norm(y-o)log M+g(x,y)+o(1) $
as both cutoffs grow. Indeed at $o=x$ the extra local index $i$ can be removed, leaving $Z_M$ with the endpoints reversed. For each $l=j+k$ the vectors $sum_i [i][i+l]$ have disjoint supports and admit an integral left inverse. At $o=y$ one obtains $Z_N$. If $x=y=o$ the value is $g(o,o)$ directly, also in the lower bound.

The polynomial operation used twice below takes two lists on independent variables $z,w$ with their degrees recorded at the same $o$. At zero replace $H(z)H(w)$ by $H(z)H(w-z)$ using the binomial formula. A cutoff twice the desired degree suffices since $(t z)^i (t(w-z))^j$ has integral coefficients in $t z,t w$. Wherever two copies $P_M (z)P_M (w)$ are designated, retain $P_M (w-z)$ by the same argument. Substitute $w=z+u$ on the two degree indices at $o$, an integral map by binomial expansion. The remaining factors in $w$ now carry powers of $z+u$. Give each entry weight equal to its recorded $u$ degree less the sum of degrees on the factors now in $u$ alone. These weights are sums of local weights and are nonnegative on the support. Extraction of weight zero replaces every remaining $z+u$ by $z$. The projection argument of #result("12.2") uses integral maps here, so it applies at positive scale. The result is a product of two independent lists, one on $z$ and one on $u$.

First use one list with $P_M$ at $x$ and one with $P_M$ at $y$, without designated pairs. The resulting value is $V_(M,M)(x,o,y)+g(o,o)$. Comparing with the inputs gives
$ g(x,y)+g(o,o)<=g(x,o)+g(o,y)
 +(norm(x-o)+norm(o-y)-D)log M+O(M^(-delta)). $ <bending>
The error is uniform on compact sets of pairwise distinct triples, with $delta>0$ depending on the compact set.

Next take collinear points ordered $a_0<=x<=o<=y<=a_1$. Put $P_N$ at $a_0$ in the first list and at $a_1$ in the second. In *both* lists put $P_M$ at $x$ and $y$ as designated pairs. The output has value
$ V_(N,N)(a_0,o,a_1)+V_(M,M)(x,o,y). $
Bound the first input by moving its $P_M$ at $x$ to $a_0$ or $o$ and taking the larger bound. At $o$ this factor is free. At $a_0$ it increases the cutoff $N$ to $N+M-1$ by grouping equal degrees. Treat $y$ in the second input in the same way. With $N=M^2$ the increase in log cutoff vanishes. Apply the upper segment bound to the inputs and the lower bound to the output. The log terms cancel since the distances on each line add. This gives
$ g(a_0,a_1)+g(x,y)<=g(a_0,y)+g(x,a_1), $ <nested>
also for $x=y=o$.

== Separated ends <sep-ends>

We will need a comparison for a finite alphabet $E$ on which a group acts freely and transitively. Use full taps on a nonempty set $K$, and optionally copies of a column $U(z)$ at other sites, on the same letter $z$. Assume that a column can be discarded, duplicated and shifted by a fixed group element by integral maps. For this comparison take an abelian group.

Write $b_K (P)$ for the cost of adding the columns at $P$ to the taps, and $w_K (P)=(W(K union P)-W(K))log abs(E)$ for the cost with full taps instead. For two single sites $p,r$,
$ b_K (p)+b_K (r)-b_K ({p,r})<=
 w_K (p)+w_K (r)-w_K ({p,r}). $ <interaction>
Indeed the increment at $r$ can only decrease if the reading at $p$ is upgraded to a tap. Start with the list having both readings on letter $z$ times full taps on $K union{p}$ on an independent letter $y$. Substitute $z=u y$. The taps of $y$ permit undoing the shift on $K$ and at $p$. The reading at $r$ is still on $u y$. Translate the list on $u$, including its reading at $p$, with an extra nearby tap as in the mixing argument of Section 12. On an interval $u$ is available at $r$ and the reading there becomes one on $y$ alone. Convexity bounds the original value from below by that product value. Subtraction gives the assertion, which also works with a tap at $r$. Apply it twice, once for each upgrade, to get the inequality.

Take $K={x,y}$, let $e$ point along $y-x$, and use any unit direction for $x=y$. Adjoin a translate by $R e$ of the whole list with one reading at zero. The increase is at most $R log abs(E)$. In fact the value is convex in $R$, agrees with the original at zero by duplication and has at most this slope at infinity by supplying full taps. The tap width on adjoining the translated endpoints increases by $R$. The reading at a translated site uses the same letter as the original. Thus the joint cost of the two readings over those taps is at most $b_K (0)$. By the last inequality the sum of their individual costs exceeds this bound by at most
$ frac(log abs(E),2) integral_0^(2 pi)(-h_K (u)-R abs(u dot e))_+ dif theta=O(log abs(E)\/R). $
Intermediate taps on a segment are free. Consequently, writing $b(x,y)=b_({x,y})(0)$,
$ b(x,y+R e)+b(x-R e,y)<=b(x,y)+O(log abs(E)\/R). $ <two-ends>

Apply this comparison to the $M$th roots of unity for $M$ prime to the residue characteristic, with $U(z)=((t z)^k)_(0<=k<M)$. Their reductions are distinct. Duplication uses $z^M=1$ and shifts are diagonal. Apply the Fourier matrix at each tap. The sum over the group vanishes unless the total exponent is zero modulo $M$, in which case it equals the unit $M$. With two taps the increment is precisely the cyclic version of $G_M$, up to the geometric tail.

For fixed $x$ the increment decreases when the other endpoint moves farther out on a ray, by the copying bound for ordinary taps. Indeed the increment of adding a tap is at most its cost from the existing taps alone, proved by the same mixing argument with an independent list of *only* those taps, as in #citekey("ATG"), Section B2. The monotonicity passes to $g$. With $R=(log M)^2$ use #result("13.2") in the two-end bound. The reverse inequality in the limit follows from the nested interval inequality and $g>=0$. We obtain
$ g(x,y)=lim_(R arrow.r infinity)(g(x,y+R e)+g(x-R e,y)). $ <ends>
The limits on the right exist separately. On any oriented line this expresses the value on an interval as a sum of a function of each endpoint. Therefore
$ g(x,y)+g(o,o)=g(x,o)+g(o,y) quad (o in [x,y]). $ <line-cocycle>

== A planar integral determined by its diagonal

For nonintegral $rho>1$ set
$ P(x,y)=integral_0^infinity g(r x,r y)r^(-1-rho) dif r, quad C=integral_0^infinity B_a (r) r^(-1-rho) dif r. $
These converge locally uniformly in the positions by the bound $B_a (r W)$, exponentially small at zero and $O(r log r)$ at infinity. We have $P(x,x)=C norm(x)^rho$ and $P(x,0)=0$ by grouping the parameter with the endpoint.

#lemma("13.3", [Angular measure])[
With $c_rho$ as in #result("F"),
$ P(x,y)=frac(C,c_rho) integral_0^(2 pi) min((u dot x)_+,(u dot y)_+)^rho dif theta. $
]
#proof[
We give the planar argument, related to the Crofton representation of projective Finsler metrics #citekey("Cro"). Here a signed density suffices. Put
$ L(x,y)=frac(1,2)(P(x,x)+P(y,y))-P(x,y). $
This symmetric function is additive on segments and homogeneous of degree $rho$ under simultaneous dilation. Off the diagonal, for $o=(1-lambda)x+lambda y$ with $0<lambda<1$ we have the stationarity identity
$ partial_2 L(x,o)+partial_1 L(o,y)=0 $ <stationary>
in distributions in $(x,y)$, where the partials are gradients.

Indeed first use $g$ in place of $P$. Displace $o$ by $epsilon w$ for fixed $w$. In the inequality for moving a point off the segment the excess distance is $O(epsilon^2)$ locally uniformly. Take $M=ceil(exp((log abs(epsilon))^2))$. Since equality holds on the segment, the sum of the two lengths can increase by at most $O(epsilon^2 (1+log^2 abs(epsilon)))$. Integrate against a nonnegative smooth test function compactly supported off the diagonal. The changes $(x,y) mapsto (x,o)$ and $(x,y) mapsto (o,y)$ are invertible, so the displacement differentiates the test function. Using both signs gives the identity. Dilation preserves this identity. Integrate it against the Mellin weight after transferring derivatives to the tests, using the preceding bounds.

Smooth $L$ off the diagonal by averaging over simultaneous affine transformations near the identity. Such averages with smooth compactly supported densities are smooth there, since the affine group acts transitively on distinct pairs. They preserve segment additivity, symmetry and stationarity. For such an average $L_j$ put
$ F_j (x,v)=partial_2 L_j (x-v,x) dot v, quad v!=0. $
Additivity on a line makes this the derivative at $x$ of length from *any* earlier point in direction $v$. Thus $F_j$ is positively homogeneous of degree one in $v$ and even by symmetry, and
$ L_j (x,x+v)=integral_0^1 F_j (x+t v,v) dif t. $
Stationarity says that the first variation vanishes for a displacement at any interior point extended linearly to zero at the endpoints. Piecewise linear variations are sums of these. Differentiating the integral and integrating by parts on the straight segment gives the Hamel equations
$ nabla_x F_j=(v dot nabla_x)nabla_v F_j. $
After differentiation in $v$ the difference of the two mixed derivative matrices is skew symmetric, whereas $(v dot nabla_x)nabla_v^2 F_j$ is symmetric. Hence the latter vanishes.

Let $e_theta=(cos theta,sin theta)$ and $n_theta=(-sin theta,cos theta)$. For $b_j (x,theta)=F_j (x,e_theta)$ the transverse second derivative in $v$ at $e_theta$ is $b_j+partial_theta^2 b_j$. The above identities pass to distributions as the averaging kernels shrink to the identity. Indeed the formula for $F_j$ uses an invertible linear change off the diagonal. Degree-one homogeneity permits passage to angles by averaging over a fixed annulus in $v$. The integral formula for $L_j$ uses only the shears $(x,v) mapsto (x+t v,v)$, so it passes to the limit as well. Writing $b$ for the angular limit, we have
$ (1+partial_theta^2)b(x,theta)=K(theta,n_theta dot x), $
since the right side is constant along $e_theta$ in the $x$ variable.

Homogeneity makes $K(theta,p)$ of degree $rho-1$ in $p$. On each half-line the Euler equation gives a multiple of $abs(p)^(rho-1)$. No distribution supported at zero can contribute, since derivatives of a point mass have negative degrees. Evenness in $v$ interchanges the two half-lines when $theta$ is increased by $pi$. To treat the angular coefficients, carry out this construction for averages of $L$ over rotations about zero with a smooth density. They retain homogeneity and the same values $L(x,0)$. This simply convolves the angular coefficients, so we can write
$ K(theta,p)=A(n_theta) p_+^(rho-1)+A(-n_theta)(-p)_+^(rho-1) $
with $A$ smooth, and remove this averaging at the end.

On $pi$-periodic functions the inverse of $1+partial_theta^2$ is integration against $abs(sin(theta-phi))\/4$ over a full circle. Indeed the derivative jumps at zero and $pi$ give the identity, and the homogeneous solutions have no nonzero $pi$-periodic member. Thus the limiting integrand for length is
$ F(x,v)=frac(1,4) integral_0^(2 pi) abs(n_theta dot v) K(theta,n_theta dot x) dif theta. $
It is now continuous. Integrating on the segment and pairing opposite directions gives pointwise off the diagonal
$ L(x,y)=frac(1,2 rho) integral_0^(2 pi) A(u) abs((u dot x)_+^rho-(u dot y)_+^rho) dif theta. $
Taking $y=0$ yields $C norm(x)^rho\/2$. The Fourier recurrence in the proof of #result("F") also holds for nonintegral $rho>1$, so every multiplier is nonzero. It forces $A=rho C\/c_rho$. Undo the rotation averages and subtract the length from the mean of the diagonal values to obtain the claimed minimum.
]

== Two complementary weighted tensors

Let $U_q$ be the tensor of total degree $q-1$ used in #result("12.2"). At any designated site give degree $i$ the coefficient $t^i$. Put $A_q (x,y)$ equal to the value at $x,y,0$ with only zero weighted, less $D log q$. Let $C_q (p,r)$ be the value at $0,p,r$ with $p,r$ weighted. Define
$ T_a (p,r)=f_s (sum_(j,k>=0) t^(j+k) [j+k]_0 [j]_p [k]_r), quad
 L_q (l)=B_a (l)-B_(q a)(l). $
Thus $L_q (l)=l log sum_(j=0)^(q-1) exp(-a j\/l)$ for $l>0$ and $L_q (0)=0$.

#lemma("13.4", [Complementary values])[
For a noncollinear triple $0,x,y$,
$ A_q (x,y)&=g_a (x,y)-g_(q a)(x,y), \
 C_q (-y,-x)&=T_a (-y,-x)-T_(q a)(-y,-x). $
]
#proof[
*Lower bound for the sum.* The overlap inequality in #result("12.2") persists with these weights if the wire term is replaced by the weighted two-site value. We give the changes. All roots of $Z^q-1$ are units, including when the list has repetitions, so conditional cancellation of the multipliers is integral.

In the common sites take $P$ unweighted and $Q$ weighted, the case needed here. The row $X^b B_j$ in the overlap proof is homogeneous of degree $b+q-1-j$. Thus after agreement of the two words the retained tensor has the desired weight $t^b$, with an extra factor $t^(q-1-j)$ in each slot. For a class $E$ of length $m$ and digit sum $l$ the shared label now contributes
$ norm(P-Q)log abs(E)-a(m(q-1)-l). $
Maximize over digit sums using entire classes. After division by $m$ this tends to $L_q (norm(P-Q))$ by the multinomial expansion, since the number of classes is linear in $m$.

Repeat the strip construction with vertices $x+j v$ unweighted and $j v$ weighted, where $v=y-x$. In one step the new vertices are $y+j v$ and $(j+1)v$ in that order. The first triangle has value $D log q+A_q (x,y)$. Translating the second so its unweighted vertex is zero gives value $C_q (-y,-x)$. Their common edges with the preceding sites have values $L_q (norm(x))$ and $L_q (norm(y))$ respectively. Keeping the extreme unweighted wire gives
$ A_q (x,y)+C_q (-y,-x)>=L_q (norm(x))+L_q (norm(y)). $ <sum-strip>

*Separate upper bounds.* In $Z_(q M)$ write the two summands of the sum index in base $q$, keeping one low digit. Take the quotient of the sum by $q$, rounded down, less the two input quotients as the local weight sum. It is the carry. Its zero part is the product of $Z_M$ with multiplier $t^q$ and the tensor defining $A_q$, reversing the low output digit. The same extraction in $T_a$ gives the tensors for $C_q$ and $T_(q a)$. These operations can first be performed with the unbounded indices cut off at multiples of $q$. The integral weight extraction and passage to limits give the two asserted equalities with $<=$ in place of equality.

*Equality in the limit.* As $q$ grows, $A_q (x,y) arrow.r g_a (x,y)$ by #result("13.2"), since the only extra condition is that the sum index be less than $q$. Likewise $C_q (p,r) arrow.r T_a (p,r)$ by truncation. We claim
$ g_a (x,y)+T_a (-y,-x)=B_a (norm(x))+B_a (norm(y)). $ <infinite-strip>
The lower bound follows from the finite strip inequality. For the reverse put $e=(y-x)\/D$, $p=-y$, $r=-x=p+D e$. Take $R>D$.

Use two independent polynomial lists with degrees recorded at zero. Both have $H$ at $p$ and $r$. The first has $P_M$ at $R e$, the second $P_M$ at $-R e$. Apply the #link(<off-segment>)[substitution for a point off the segment] at both common readings and extract the lowest weight as there. One resulting list is precisely the pair of readings defining $T_a (p,r)$. The other includes both $P_M$ factors. Keep their degrees summing to $M-1$ by projection at zero after setting both reading indices to zero. This gives a wire of size $M$ between $R e$ and $-R e$.

For the first input, interpolate $r$ between $p$ and $p+R e$ with weight $D\/R$. At $p$ the duplicate power reading is free by adding degrees. At $p+R e$ the extra cost over a single reading at $p$ is at most $B_a (norm(p))+o(1)$ as $M$ tends to infinity for fixed $R$. To see this, reduce the sum index modulo $M$. The change costs $o(1)$ by #result("13.2") with two degree indices, since cutting both below $K$ removes a geometric tail and keeping $i<M-2 K$ avoids wraparound. In the cyclic array supply the extra degree by the geometric diagonal between $p+R e$ and $R e$. Subtract it from the $P_M$ index modulo $M$ at $R e$ and reindex the sum. This produces the desired second reading. The second input uses the same argument with $-e$ and $r$.

The input values therefore sum to at most
$ 2 R log M+G_M (y+R e,y)+G_M (x-R e,x)
 +frac(D,R)(B_a (norm(x))+B_a (norm(y)))+o(1). $
Subtract the cost of the extracted wire. Let $M$ and then $R$ tend to infinity. By the #link(<sep-ends>)[formula for separated ends] the two remaining directional limits sum to
$ g_a (y,y)+g_a (x,x)-g_a (x,y), $
since they use the opposite ends of the same oriented line. This proves the claim.

Subtract this identity at $q a$ from the identity at $a$. The two separate upper bounds now add to the lower bound for the sum. Both must be equalities.
]

== Evaluation at distinct residues <distinct-residues>

#proof(of: [#result("13.1")])[
Put $b(x,y)=f_s (T)-D log q$ for the action on the separate points, with its parameter at zero. We will prove $b(x,y)=A_q (x,y)$.

*Lower bound.* Use the basis $1,z,dots,z^(q-1)$ on the module, where $z$ denotes the coordinate function on $X$. It is integral by the unit differences. Identify the output with its dual by top coefficient extraction as in #result("12.2"). The part of least total degree of the action tensor is exactly $U_q$ weighted at zero. Integral degree extraction gives $b(x,y)>=A_q (x,y)$.

*Specialization.* If local maps with entries in $O((u))$ produce an array with no negative powers of $u$, its constant term has value at most that of the input. Indeed in the $m$th power extract the constant term. Each grouped map has pole order $O(m)$, so only polynomially many tuples of exponents contribute. Each tuple uses integral maps and ordinary addition costs $O(log(m+1))$. Divide by $m$.

Put $Q(Z)=product_(xi in X)(Z-xi)$. Choose $M$ letters $w$ with distinct residues. Write $U(y)=((t y)^i)_(0<=i<q)$. Use the $q M$ letters
$ y_(xi w)(u)=xi+u w\/Q'(xi). $
Every $Q'(xi)$ is a unit. Differences between two letters have unit leading coefficient, at degree zero for different $xi$ and degree one otherwise. The Vandermonde matrix and its inverse thus have entries in $O((u))$ over the chosen extension.

Apply the evaluation construction of #result("13.2") to $Z_(q M)$ truncated to the first $q k$ powers, for $1<=k<M$. At zero form both $U(y)$ and the first $k$ powers of $t^q Q(y)\/u$ on the letter $y=y_(xi w)(u)$. This uses allowed maps since $t^q Q(y)$ is integral polynomial in $t y$ and the combined degree is at most $q k-1$. The resulting array is polynomial in $u$, since $Q(y)$ vanishes at zero. Its constant term has the two independent tapped letters $xi,w$, with the readings $U(xi)$ and $((t^q w)^j)_(0<=j<k)$. Interpolation in $w$ gives the restriction $Z^-$ of #result("13.2") with multiplier $t^q$ and cutoff $k$. Subtract $D log(q M)$, take $k=floor(M^(1\/3))$ and let $M$ grow. This gives $b(x,y)<=g_a (x,y)-g_(q a)(x,y)$, which is $A_q (x,y)$ by #result("13.4").

*Inversion.* The difference in #result("13.4") has the angular Mellin formula in #result("13.3") with $B_a-B_(q a)$ in place of $B_a$. The #link(<ray-config>)[integral operator $L mapsto J$] has multiplier $1\/c_rho$ also for these functions and $rho>1$, by the same integration by parts. At zero the functions and their scaled derivatives decay exponentially. Thus the increment is obtained by integrating this operator applied to $B_a-B_(q a)$ over directions, evaluated at #link(<ray-config>)[$p(u)$]. Indeed $p(u)$ is the projected minimum in #result("13.3") after negating the direction. Use Mellin uniqueness on $1<"Re" rho$.

The operator sends $r log q$ to $r(log q)\/2$, with directional integral $(W-D)log q$. Subtracting gives precisely the loss formula of #result("12.4"), with scale absorbed in $a$. Its first coefficient follows by bounded convergence since $J(r)$ for the scale-one matrix loss tends to the mean Smith order divided by $pi$ at infinity. The positive directions have angular measure $pi-beta$.

To see strictness at a fixed scale, write the increment for $h=1$ under spatial dilation by $r$ as $G(r)$. It is convex, vanishes at zero, is positive for $r>0$ and has $G(r)\/r arrow.r 0$ as $r$ decreases to zero, by #result("7.2") and rescaling. Thus $G(r)\/r$ is strictly increasing. Equality at two positive radii would give linearity back to zero. Since the formula at contact $h$ is $h G(1\/h)$ for the increment, the value is strictly decreasing in $h$. For the reference value $h=1$ one may use a field with all real values by #result("12.1"), since the same formula holds there. Finally a split two-point order contains the constants and its ideal of differences is principal, giving the stated form.
]

== Several generators and four real points

Take $q$ points $P$ in $O^m$ with pairwise distinct reductions and denote the coordinate functions on them by $z_i$. Write $Gamma=O[t_1 z_1,dots,t_m z_m] subset O^P$ where $a_i=s v(t_i)>0$ are finite. These generators are integral and separate the points. For vectors $u,v$ write $u v$ for coordinatewise multiplication and $t^alpha=product_i t_i^(alpha_i)$. Write $t^([d])=(t_i^(d_i))_i$.

#prop("13.5", [Polynomial equations with weighted coefficients])[
Let $d_i$ be positive integers with $product_i d_i=q$. Suppose that polynomials $Q_i (Z)$ over $O$ vanish on $P$ with unit Jacobian determinant there, and that every term $c Z^alpha$ of $Q_i$ satisfies
$ c t_i^(d_i)\/t^alpha in O. $
At noncollinear sites with the parameter at zero and module sites $x,y$, the action of $Gamma$ on $O^P$ satisfies
$ f_s (T)-D log q<= sum_(i=1)^m (g_(a_i)(x,y)-g_(d_i a_i)(x,y)). $
There is equality if the reductions $overline(Q)_i$ have leading monomials $Z_i^(d_i)$ for a common monomial order. A different such presentation with the same $d_i,a_i$ over an extension suffices.
]
#proof[
*Truncation in several variables.* For positive integer weights $l_i$ put $E_R (l)={alpha in NN^m : l dot alpha<R}$, including the zero multi-index. Consider
$ Z_R (l,t)=sum_(alpha in E_R (l), gamma in NN^m)
 t^gamma [alpha]_x [alpha+gamma]_y [gamma]_0. $
Then
$ f_s (Z_R (l,t))=D log abs(E_R (l))+sum_i g_(a_i)(x,y)+o(1) $
as $R$ grows. To see this, tile the nonnegative orthant by boxes of side $L$ in the integer grid. Use all boxes inside $E_R (l)$. At fixed $L$ the omitted strip has $O_L (R^(m-1))$ elements, whereas $abs(E_R (l)) tilde.op R^m\/(m! product_i l_i)$ by the volume of the simplex. For a set of $b$ omitted indices the sum bound gives at most
$ b^(D\/W) product_i (1-exp(-a_i\/W))^(-1) $
in exponential units, negligible compared with $abs(E_R (l))^(D\/W)$. The full boxes are supplied by a wire carrying the box index and a product of the one-variable arrays of cutoff $L$ with multipliers $t_i$. Add the box offset at the output. Conversely restrict to the interior ranges in #result("13.2") in each coordinate so there is no carry. The output then recovers the whole box index. Take $R$ and then $L$ to infinity. The same limit holds with $alpha+gamma in E_R (l)$. The interior lower bound is unchanged, and output projection gives the upper bound.

*Interpolation.* The surviving monomials in $overline(Q)_i$ satisfy $a dot alpha<=a_i d_i$. Choose positive integer weights $r$ satisfying the same inequalities. Indeed rational points are dense in this rational polyhedral cone and one can clear denominators. Set $l=r d$. For $alpha in E_R (l)$ take points $w_alpha$ on a product grid. In coordinate $i$ the value depends only on $alpha_i$ and distinct levels have distinct residues. Evaluation on this set of the monomials in $E_R (l)$ is invertible integrally. Indeed use the products of the one-variable Newton polynomials vanishing at all earlier levels in their coordinate. The set of exponents is closed under decreasing coordinates, so this is a triangular change of basis and the diagonal evaluations are units.

At each point $p$ let $Y_p (V)$ be the formal inverse of $Q$ at zero with $Y_p (0)=p$. Its coefficients are integral by recursive solution with the unit Jacobian. In the #link(<distinct-residues>)[variable $u$ used for distinct residues] take letters
$ Y_(p,alpha)=Y_p ((u^(l_i) w_(alpha i))_i). $
Then $Q_i (Y_(p,alpha))\/u^(l_i)=w_(alpha i)$.

We claim that evaluation on these letters from the monomials in $E_(R+C)(r)$ has a right inverse over $O((u))$, for a fixed $C$ independent of $R$. At each $p$ apply inverse grid interpolation to the values of a polynomial $A$ and divide the coordinate for $beta in E_R (l)$ by $u^(l dot beta)$. The result is in $O[[u]]$ with constant term $[V^beta] A(Y_p (V))$, because all omitted monomials have $u$-order at least $R$.

On reduction, these coefficient maps are jointly surjective. Use polynomials $L_p$ giving the point indicators, obtained by products of normalized coordinate differences. Take
$ L_p (Z) product_i overline(Q)_i (Z)^(beta_i), quad beta in E_R (l), $
over the residue field. Their $r$-degrees are below $R+C$ for $C$ larger than all indicator degrees. Their coefficient matrix is triangular with identity diagonal blocks by $l$-degree, since substitution at any point gives the indicated monomial times the corresponding indicator plus terms of strictly higher weight. Thus the transformed evaluation has a unit maximal minor over $O[[u]]$. Undo the transformation over $O((u))$. This proves the claim, even with high-degree terms in the original equations.

Start with $Z_(R+C)(r,t)$. At its output index evaluate the monomials on the letters $Y_(p,alpha)$, and at its input use the one-sided inverse. The two remaining labels agree, and the parameter now supplies all powers of the coordinates of $t Y_(p,alpha)$. From them form a basis of the order evaluated on those letters and the required powers of $t_i^(d_i) Q_i (Y_(p,alpha))\/u^(l_i)$. These operations use integral Laurent series by the coefficient condition. Only finitely many powers are needed for each fixed $R$.

The constant term gives the desired action times the grid readings. Using grid interpolation in both endpoint bases as in #result("13.2") recovers $Z_R (l,t^([d]))$ with $alpha+gamma in E_R (l)$. More precisely, the coefficient vector interpolating the monomial of exponent $alpha+gamma$ agrees with its coordinate vector in that range. Outside this range each output exponent $eta$ satisfies $l dot eta<R<=l dot (alpha+gamma)$. Thus the local weight sum $l dot (alpha+gamma-eta)$ is nonnegative and picks out the required array at zero. First apply the specialization rule to the constant term, then extract weight zero by powering. This uses only finitely many $gamma$, since we can start with $l dot gamma<R$. Since $abs(E_(R+C)(r))\/abs(E_R (l)) arrow.r q$, subtraction gives the asserted bound.

*Equality.* Restrict the parameter to the monomials $t^alpha z^alpha$ in the box $0<=alpha_i<d_i$. By #result("7.6") the value dominates that on the reduced points with the same diagonal weights, using formal multipliers of orders $v(t_i)$. On reduction, division by the given equations shows that the box spans all functions. It is a basis since its size is $q$.

Use extraction of the top box coefficient to pair the two module legs, as in #result("12.2"). Indeed products of smaller total exponent in the monomial order have zero top coefficient and the pairing is anti-triangular. Extract the minimum total exponent in the three legs. The argument on powers works for any monomial order, since it respects addition and only polynomially many total exponent vectors occur. This gives exactly the product of the weighted tensors in #result("13.4") with one weighted site, proving the reverse bound.
]

#cor("13.6", [Four points])[
Let $m=2$, $q=4$ and $t_1=t_2$ of order $h$, with residue characteristic different from two. If no three reduced points are collinear, then the value equals twice that of the two-point action with contact $h$ at the same sites. Thus no planar placement or scale distinguishes two such quadrangles by this action.
]
#proof[
Use two quadrics, each a product of the lines through the two pairs in a different pairing. Their gradients are independent on reduction at each point. For equality let $U$ be the span of the constant and the two coordinates on the four points. Its annihilator has a generator $c$ with all entries units, by the condition on triples. On $U$ modulo constants the bilinear form $sum_i c_i x_i y_i$ is nonsingular on reduction. Indeed the orthogonal complement of $U$ for this diagonal pairing is exactly the constant line, also on reduction. After finite extension a binary nonsingular form has two independent isotropic directions, with integral representatives independent on reduction since the two roots are simple there. Use them as new coordinates. Their squares belong to $U$, so the hypothesis of #result("13.5") holds with degrees $2,2$. Apply #result("13.1") and extend to collinear sites by continuity.
]

== Recovering the tree of contacts

For a set $E subset O$ of $n>=2$ distinct roots, write $B=O[(z)_(z in E)] subset O^E$ and let $h_1<dots<h_m$ be the distinct orders of pairwise differences. At level $i$ the classes are defined by $v(z-z')>h_i$. Level zero is the single class $E$. The nested classes, marked by their splitting heights, are the contact tree. The relation between orders of polynomial evaluations and rooted trees is classical in the theory of $P$-orderings and tree factorials #citekey("Ami").

#theorem("13.7", [Uniform branching at each height])[
Suppose that all classes at any one level have the same size. On a fixed noncollinear triangle the values of the action of $B$ on $O^E$ over all positive scales and the contact tree up to relabelling determine one another. The formula is the one in #result("12.4") using the actual Smith orders of evaluation. In particular the first loss is
$ frac(pi-beta,pi) frac(s,2 n) v(disc B)+o(s), $
where $beta$ is the parameter angle.
]
#proof[
Write $r_i$ for the number of classes at level $i-1$, including $r_1=1$, and set $r_(m+1)=n$, $d_i=r_(i+1)\/r_i$. First let $h_1>0$. Define $w_i$ and choose $t_i$ by
$ w_1=h_1, quad w_(i+1)=d_i w_i+h_(i+1)-h_i, quad v(t_i)=w_i. $
Choose one representative from every level-$(i-1)$ class. Let $P_i (Z)$ be the monic product of $Z$ minus these representatives and put $z_i=P_i\/t_i$ as a function on $E$.

On each such class the reductions of $z_i$ distinguish exactly the $d_i$ children. Indeed the sum of the orders of the factors from other classes plus $h_i$ equals
$ h_i+sum_(j<i) (r_i\/r_j-r_i\/r_(j+1)) h_j=w_i $
by counting the first split. The outside factors divided by scalars of their respective orders reduce to nonzero constants on the class. The remaining factor, divided by a scalar of order $h_i$, distinguishes the children. Successive Vandermonde inversion, starting with the last split, therefore makes the monomials $z^alpha$ with $0<=alpha_i<d_i$ a basis of $O^E$.

In this box the products $product_i P_i^(alpha_i)$ are monic of the distinct degrees $r dot alpha=0,dots,n-1$. They give an integral basis of $B$, which is thus generated by the $t_i z_i$. To expand $P_i^(d_i)$ use this monic basis, reducing first by the root polynomial in degree $n$. Only degrees at most $r_i d_i$ occur. For $i<m$ the only possible term of equal degree is $P_(i+1)$. For $i=m$ all degrees are smaller. After division by $t_i^(d_i)$ the expansion has integral coefficients in the $z^alpha$, since they form a lattice basis. Its scaled coefficients satisfy #result("13.5") by the original monic expansion. Order by $r$-degree and break ties by comparing the earlier variables first. These equations reduce every power to the box and present $O^E$ since its box basis is independent. In particular their Jacobian is invertible on reduction. Indeed any tangent vector in its kernel would give a derivation of a product of fields at a point.

Equality in #result("13.5") gives the sum of the one-variable increments with parameters $(d_i,s w_i)$. The Smith orders are the weights $w dot alpha$. Their exponential sum factors, so the #link(<ray-config>)[integral operator from the ray formula] gives exactly the same formula from this list. If $h_1=0$, first split the order over the residue classes by the Chinese remainder theorem. All the resulting trees have identical remaining data. Direct sum adds $W log d_1$ and repeats their Smith list $d_1$ times. This agrees with the same rule taking $w_1=0$.

Finally read the box in increasing degree. Each increment of the degree adds one to some digit $i$ and resets the earlier digits to zero. The change in weight is
$ w_i-sum_(j<i)(d_j-1) w_j=h_i. $
These changes are nonnegative, so this is the ordered Smith list. In its successive differences $h_i$ occurs $n\/r_i-n\/r_(i+1)$ times. The inverse of #result("12.4") gives the list, and these counts recover all the branching numbers. This also proves the first loss formula by summing the orders.
]

== Arbitrary contacts

Take any distinct integral roots $x_1,dots,x_n$, $n>=2$, and the monogenic order $B=O[(x_i)_i]$. Use the triangle of #result("13.1"), of width $W$, and put
$ T(x)=sum_i e_i ⊗ (1,x_i,dots,x_i^(n-1)) ⊗ e_i, quad D_s (x)=W log n-f_s (T(x)). $
Write $ell_q (u)$ for the planar loss of #result("13.1") with $q$ roots of common contact $h$ and $u=s h$. Set $V(X)=product_(i<j)(X_i-X_j)$ and $c=(pi-beta)\/pi$.

#theorem("13.8", [The angular discriminant for arbitrary clusters])[
With $d=v(V(x))=v(disc B)\/2$, at every scale and for every simultaneous plane functional,
$ W log frac(n,n-2+2 exp(-ell_2 (s d)\/W)) <= D_s (x) <= frac(c s d,n). $ <all-contacts>
The lower bound is attained if only one pair has positive contact. Consequently
$ D_s (x)=frac(c s d,n)+O((s d)^2) quad (s d arrow.r 0), $
with a constant depending only on $n$ and the triangle.
]

#proof[
Extend by #result("2.4") to an algebraically closed field with all real values. Put $k=binom(n,2)$, $a=c\/n$, and denote the left side of #link(<all-contacts>)[the bounds] with $d=h$ by $B_s (h)$. When one pair has contact $h>0$ and all other contacts vanish, the Chinese remainder theorem splits the order into that pair and $n-2$ singletons. The direct sum rule gives exactly $B_s (h)$. By #result("13.1"),
$ lim_(s arrow.r 0^+) B_s (h)\/s=a h, quad ell_n (u)=k a u+o(u). $
At $d=0$ the order is already split, so assume $d>0$.

*Polynomial tests.* Fix $s$. By #result("2.7") for every $N$ there is a finite family of polynomials $P$ in the roots, of degrees at most $(n-1)N$, such that for all integral $y$
$ N D_s (y)\/s<=min_P v(P(y))<=N D_s (y)\/s+O_s (log(N+1)). $ <root-tests>
Indeed substitute $T(y)$ in the degree-$N$ forms there, including their constants by scalar multiplication. A common rescaling accounts for $W log n$ and puts the uniform error on the indicated side. The polynomials have integral coefficients since $D_s>=0$ by restriction from the full diagonal and the residue field is infinite.

Each homogeneous part still satisfies the lower inequality separately. Multiplying the roots by a common unit acts by an integral isomorphism at the parameter. Interpolate the parts using units with distinct reductions.

For $h>0$ write $nu_(i j,h)$ for the Gauss order after substituting $X_i=X_j+z^h Z$, with $Z$ and the remaining variables of order zero. For every test, including its homogeneous parts,
$ nu_(i j,h)(P)>=N B_s (h)\/s, quad nu_(i j,h)(V)=h. $ <root-pair>
Indeed at generic residues the leading coefficient polynomial survives and only this pair has positive contact.

*Lower bound.* Suppose $nu_(i j,d)(P)>=M$ for all pairs. We claim $v(P(x))>=M$ for integral $P$. For $M>0$ every difference divides $P$ modulo $z^M$, by setting $X_i=X_j$. Their product divides it too. Modulo any one difference every other difference is a nonzerodivisor, since identifying two variables leaves a linear polynomial with a unit coefficient. The same holds modulo powers of the difference by successive division. This argument works over the quotient of $O$ even when it has zero divisors.

Write $P=V Q+R$ with $Q$ integral of smaller degree and $nu(R)>=M$, using that $V$ is homogeneous with unit leading coefficient. The #link(<root-pair>)[pair orders] of $Q$ are at least $M-d$. Induct on degree, the claim being immediate for $M<=0$. Apply this to the #link(<root-tests>)[polynomial tests] with $M=N B_s (d)\/s$ and let $N$ tend to infinity.

*Upper bound to first order.* For fixed $s$ take roots of common contact $tau=N^(-1\/2)$, all of orders at least $tau$. The upper inequality in #link(<root-tests>)[the tests] supplies a homogeneous part $P$ of degree $l$ and coefficient order $b$ with
$ b+tau l<=(k a+o(1)) N tau. $
Indeed each part evaluates to order at least its coefficient order plus $tau$ times its degree. Thus $l<=N(k a+o(1))$ and $b=o(N)$.

Fix $L>d$, $M_0>L k a$ and $0<epsilon<a$. Choose $h>2M_0\/epsilon$. For all sufficiently small $s$ we have $B_s (h)\/s>=(a-epsilon\/2)h$, uniformly in the functional. In coordinates using $X_i-X_j$ in place of $X_i$, every coefficient of exponent below $r=floor(N(a-epsilon))$ in this variable has order at least $M_0 N$ by #link(<root-pair>)[the pair orders]. As above, $V^r$ divides $P$ modulo $z^(M_0 N)$. The quotient lifts to a homogeneous $Q$ of degree $l-r k$ with $nu(Q)=b$, since $b<M_0 N$ for large $N$ and $nu(V)=0$.

Perturb the original roots to $x'=x+z^L u$ with generic integral $u$. The determinant order stays $d$ and $D_s (x')=D_s (x)$. Indeed the Vandermonde matrix changes by an integral isomorphism since its inverse loses at most $d$ in entry order. The highest homogeneous part in $u$ gives $v(Q(x'))<=b+L(l-r k)$. Thus for large $N$
$ N D_s (x)\/s<=v(P(x'))<=r d+b+L(l-r k)<M_0 N. $
The last strict bound follows from $d<L$ and the estimate on $l$, so the error modulo $z^(M_0 N)$ cannot intervene. Divide by $N$, let $N$ tend to infinity, then let $epsilon$ decrease to zero. This proves the uniform upper limit $a d$.

*All scales.* For a fixed functional dilate the triangle by $R$. The loss is nonnegative and concave in $R$ by the convexity in #result("7.6"), hence nondecreasing. Dividing the resulting functional by $R$ gives one at scale $s\/R$ on the original plane. The uniform limit just proved together with the lower bound shows that the loss on the dilated triangle tends to $s a d$. This gives the upper bound at $R=1$.

For the error estimate use #result("12.4") with orders $0,1$. There $L(t)+t L'(t)=1\/2+O(t^(-3))$ at infinity by Taylor expansion, and it is bounded. Splitting the integral at $sin phi=1\/t$ for $t>=1$ gives $J(t)=1\/(2 pi)+O((1+t)^(-2))$. On its positive arc the projection gap vanishes linearly at the two endpoints. Hence $ell_2 (u)=c u\/2+O(u^2)$. Expand the lower bound to conclude.
]

*A boundary of the formula.* A general split order can have strictly larger first loss. In a unit equilateral triangle take $n=512$ and the order $O bold(1)+z O^n$ with $v(z)=1$. Its determinant order is $n-1$. Use the constant and $z$ times $n-1$ coordinate indicators as a basis. The first term of the action is a wire and the rest give a scaled shared label. At scale $s_0=(3\/2)log 2$, ordinary addition gives
$ exp(f_(s_0)\/W)<= n^(2\/3)+(n-1)\/2 <5n\/8. $
Thus the loss exceeds $(3\/2)log(8\/5)>log 2$. For $s<=s_0$ shrink the triangle by $s\/s_0$ and use the same rescaling argument as above. Monotonicity under dilation gives
$ D_s\/s >= log(8\/5)\/log 2 > 2\/3 > c(n-1)\/n. $
This example also has a transitive group of coordinate permutations.

== A Smith list that admits two different readings

Over $RR[[z]]$ compare the roots
$ (0,z^2,z,z+z^4) quad "and" quad (0,z^2,z^2+z^3,z). $
Both have minimum colengths $0,1,4,10$ in sizes one through four, hence Smith list $0,1,3,6$. Yet their centered lists in #result("11.6") are respectively
$ (-3,-1,1,3) quad "and" quad (-3,-1\/2,1\/2,3). $
Indeed take half the sum of contacts at each root as its shift, by the trace dual of a monogenic order. By Vandermonde, a centered prefix of size $j$ equals minus half the largest sum of contacts across a cut separating $j$ roots from the others. Thus $sigma^2$ is $5$ and $37\/8$ respectively. Even the second terms in the maximum Tor lengths differ. For regular multiplication the lists $3 gamma$ in #result("11.10") are $(-6,-1,5,12)$ and $(-6,0,4,12)$. Thus for $0<s<=log(3\/2)\/18$ the first exponential rate exceeds the second by $(exp(s)-1)(1-exp(-5s))$.

For a comparison at a specified finite scale put the parameter at zero, the module sites at one and two, and $s=log 2$ in #result("11.3").

Take one root of each pair in either order, then complete the pair of contact two. Each prefix minimizes colength. For either ordering $sigma$ the first cost is at least its unshifted value plus
$ s sum_j p_j y_(sigma(j)), quad p=(64,32,8,1)\/105. $
Indeed these prefixes bound the shifted Smith sums above. Apply #result("2.2") and the tangent inequality. Start with the pair of contact two with probability $25\/64$, choosing uniformly inside each pair. The averaged weights are $1\/4$ per label. Jensen for the second cost cancels this tangent. Thus zero is optimal and the exponential is $4(105\/64)=2940\/448$.

In the second set take $exp(-s y_i)=8\/7$ on the isolated root $z$, one elsewhere. This shift of magnitude below one affects precisely the prefix minima of size at least two, all involving $z$. The trial gives $(73+32 dot 7\/8)(3+8\/7)\/64=2929\/448$. Moving the parameter perpendicularly by $1\/1024$ preserves separation since the combined log change is at most $2 log(4)\/1024<log(2940\/2929)$.

== A complete intersection at a collision

Let $O=k[[z]]$, $v(z)=1$, and let $F_i (z,X)$, $1<=i<=m$, be formal series in $z$ and $m$ coordinates $X$. Suppose their first homogeneous parts $H_i (z,X)$ have degrees $d_i>0$ and
$ h_i (X)=H_i (0,X) quad "form a regular sequence". $
Assume $H_i (1,X)=0$ have $q=product_i d_i$ distinct common solutions over $k$ with invertible Jacobian. Each solution lifts uniquely by the implicit function theorem after putting $X=z Z$ and dividing equation $i$ by $z^(d_i)$.

Let $B$ be the order of functions on the lifted sheets generated by $X$ and write $A=k[X]\/(h_1,dots,h_m)$. Denote regular multiplication by $mu$, and the action of $B$ on $O^q$ by $C(B)$. In a homogeneous basis let $mu_A [U]$ weight the parameter index of degree $j$ by $U^j$, where $U$ has Gauss order one. Let $P_d$ be the log value in #result("13.1") for $d$ points of contact one at the given scale and sites, allowing a residue field extension, with $P_1=0$.

#theorem("13.9", [Comparison by the initial equations])[
At noncollinear sites of width $W$, with $H_k$ from #result("12.1"),
$ H_k (mu_A)&<= f_s (mu_B)<= W log q, \
 H_k^G (mu_A [U])&<= f_s (C(B))<=sum_i P_(d_i). $
Both lines consist of equalities if the homogeneous ideal of the $h_i$ admits homogeneous generators with leading monomials $X_i^(d_i)$ in some linear coordinates and monomial order, possibly over an extension.

For $k=RR$ suppose the $h_i$ vary rationally in one real parameter and have this property at one specialization, possibly at infinity. For each fixed plane functional both lines are equalities outside a countable set of parameters, simultaneously at all noncollinear placements. This conclusion only requires that the other hypotheses hold at the parameters being measured.
]
#proof[
*The two graded algebras.* The Hilbert series of $A$ is $product_i (1+u+dots+u^(d_i-1))$ by successive multiplication by nonzero divisors. Filter functions on the reduced points by total degree. The relations $H_i (1,X)$ have top parts $h_i$, so the associated graded is a quotient of $A$. Both have dimension $q$, so it is $A$.

In $k[[z,X]]\/(F_i)$ set $z=0$ and filter by powers of the maximal ideal. Again the associated graded is a quotient of $A$. Thus any homogeneous monomial basis of $A$ spans this fiber. It generates the full quotient over $O$ by successive approximation modulo powers of $z$, using completeness at the origin. On the lifted points these $q$ monomials are independent, since removing $z^j$ in degree $j$ gives invertible evaluation on reduction by the preceding paragraph. Therefore the quotient identifies with $B$, is free, and the second associated graded is also $A$.

*Lower estimates.* For regular multiplication use #result("12.1") and extract the associated graded multiplication by the minimum of output degree minus the two input degrees. For the normalized action first remove the parameter factors $z^j$ in the monomial basis and apply #result("7.6"). Over the residue field use the degree filtration of functions on the reduced points on both module legs. Now extract the minimum of the input degrees minus output degree, retaining the formal parameter weights. This gives the two stated lower bounds.

*Upper estimates.* The first follows by generic splitting. For the second write $Q_i (Z)=z^(-d_i) F_i (z,z Z)$. The coefficient of $Z^alpha$ has order at least $abs(alpha)-d_i$, with $abs(alpha)=sum_j alpha_j$. Truncate modulo $z^N$ for $N>q$. Restore exact vanishing on the lifted $Z$ by subtracting the errors times integral point indicators of degree at most $q-1$. These exist by unit separation, and the corrections preserve the coefficient inequalities and the reduced Jacobian. Apply #result("13.5") with $t_i=z$.

*Equality.* Under the monomial hypothesis the top coefficient extraction of #result("13.5") applies to $A$, with and without the formal weights. The extractions give the products of the truncated multiplication tensors of sizes $d_i$ in #result("12.2") and #result("13.4"). Thus the lower bounds attain the upper bounds. Linear changes preserve the degrees, and #result("2.4") permits scalar extension.

Finally choose a homogeneous basis at the indicated specialization. In each relevant degree, complement this basis by multiples of the $h_i$ to a basis of the polynomial space. These bases work generically. Thus the multiplication entries are rational functions regular at the specialization. At fixed sites, outside a countable set each lower bound is at least its value at the specialization by the interpolation argument of #result("3.4"). For the second bound one may extend to $RR((U))$ by #result("2.4"). Apply this to a countable dense set of triples and use continuity in the sites. The upper bounds are independent of the parameter, proving the last assertion.
]

= Adelic comparison on a tree <adelic>

We return to the arithmetic question that motivates local functionals. Let $K$ be a number field of degree $d$ and fix a nonzero $T$ over $K$ on a finite metric tree with at least one edge. Use all embeddings $sigma:K arrow.r CC$. For a place $v$ over a prime $l$ take the valuation $v(a)=-log abs(a)_v$ with $abs(l)_v=1\/l$, and weight $n_v=[K_v:QQ_l]\/d$. Thus for $a!=0$
$ sum_(v " finite") n_v v(a)=frac(1,d) sum_sigma log abs(sigma(a)). $

Write $H_0$ for the largest log value at trivial valuation and $p_e$ for its unique maximizing probabilities in #result("3.3"). Put $h_e=H(p_e)$, so $H_0=sum_e w_e h_e$. For the largest functional at $v$ put
$ c_v=lim_(s arrow.r 0^+) frac(H_0-Pi_(s,v)(T),s), quad
 B(p)=sum_x max_(e " incident to " x) h_e-sum_e h_e. $
This correction depends only on the cut entropies and the tree. In fact it is the integral over $r>0$ of the number of connected components of the forest of edges with $h_e>=r$, retaining only their endpoints. Each component contributes one more vertex than edge. In particular $B(p)>=max_e h_e$.

#theorem("G", [Tree height inequality])[
All $c_v$ exist and vanish outside a finite set. For each $s>0$,
$ sum_v n_v frac(H_0-Pi_(s,v)(T),s)
 <=sum_v n_v c_v
 <=frac(1,d) sum_sigma log norm(sigma(T))_"F"-frac(1,2)B(p), $ <height>
where the sums on the left are over finite places and the norms are Frobenius norms. Equality holds throughout for a shared label of any size on all vertices.
]

There is a stronger version of the right side. Root the tree. On each complex tensor $Z=sigma(T)$ one may replace $log norm(Z)_"F"$ by
$ log norm(Z')_"F" +sum_e sum_i p_(e i) log s_i (G_e^(-1)), $ <arch-cost>
where $s_i$ are singular values in decreasing order. To obtain $Z'$ apply an arbitrary invertible map $G_e$ on the grouped physical space on the far side of each edge, starting with the descendants and working toward the root. The choices may differ at each embedding.

For integral tensors the losses are nonnegative by #result("3.3"). Compare the simultaneous planar inequality of #citekey("ATG"), Theorem A3. Here the tree and its largest functional prescribe every local term. The logarithmic rank correction for two factors occurs in Bost and Chen #citekey("BC"), Proposition 4.2. For the singleton cuts of a star our estimate is closely related to the common-marginal inequality of Yan and Gan #citekey("YG"), Theorem 5.1. We use their strategy of controlling divisibility by a determinant on permutation modules. Here one set of edge permutations implements projections across all nested cuts. Selecting one incidence per vertex produces the forest correction above.

*The local limit.* The probability projection of the polytope in #result("3.3") is independent of $v$, since nonvanishing is independent of the place. At $s=0$ strict concavity selects $p$. Compactness gives the limit $c_v$ as the smallest last coordinate over $p$, by comparing an optimizer at $s>0$ to this point and taking a convergent subsequence as $s$ decreases to zero. Only the finitely many places occurring in the nonzero polynomial evaluations can contribute. Moreover
$ c_v=sup sum_e p_e dot alpha(D_e), $ <local-slope>
over integral minimal representations after valued extension at $v$. Indeed the constraints of Section 3 bound every such sum by the indicated last coordinate. Conversely Gibbs evaluated at $p$ gives $H_0-Pi_(s,v)(T)$ at most $s$ times this supremum. This proves the first inequality and the formula.

== The integral Specht lattice

For a partition $lambda$ of $N$ with at most $m$ rows, take the orthonormal basis of words with letter counts $lambda_i$. A tableau fills the diagram by the slots $1,dots,N$. Its row word assigns to each slot its row. Alternate this word in each column, without dividing by a factorial, to obtain a polytabloid. Let $L_lambda$ be their integral span, $S_lambda$ the rational span and $f_lambda$ its dimension.

The standard tableaux give an integral basis. Indeed their vectors span over $QQ$ by the determinant argument in #result("5.2"), and the distinct first words give a triangular minor with diagonal one. The signed column sum $C_lambda$ in the group algebra sends a vector in this word space to its pairing with the chosen polytabloid times that polytabloid, as in the proof of #result("5.4"). This proves absolute irreducibility of $S_lambda$, since a nonzero submodule pairs nontrivially with some translate and must then contain its orbit. On words of counts $mu$ it acts by zero unless $mu$ rearranged decreasingly is dominated by $lambda$, meaning that each of its prefixes is at most the corresponding prefix of $lambda$. Indeed any $j$ letters can occupy at most the first $j$ rows' worth of slots if no column repeats a letter. This distinguishes the modules, which exhaust the complex irreducibles of $S_N$ since partitions count conjugacy classes.

#lemma("14.1", [Covolume])[
For fixed $m$, uniformly in $lambda$,
$ gamma_lambda:=frac(log "vol"(L_lambda),f_lambda)=O_m (sqrt(N)). $
]
For rectangles see Chen and Yuan #citekey("CY"), Proposition 5.1, and S. Chen #citekey("SC"), Lemma 3. For the sublinear estimates needed in height comparisons see also #citekey("YG"), Lemma 5.3. We give a direct argument using a second moment of the successive shapes.

#proof[
The integral Gram matrix gives $gamma_lambda>=0$. Filter $S_lambda$ by requiring that the last letter be at most $j$. The standard basis vectors whose last slot is in a row at most $j$ form a basis of this step. Indeed for a removable row $j$ projection onto last letter $j$ takes the standard polytabloids ending in that row to the standard basis of $S_(lambda-e_j)$, and kills earlier rows. Descend from the largest row.

Take orthogonal successive differences $B_j$. The indicated projection on $B_j$ is a similarity by irreducibility under $S_(N-1)$. Its squared ratio $a_j$ satisfies $1\/j<=a_j<=1$. Indeed lifting one smaller standard polytabloid by adding the last box multiplies squared norm by $j$, and removing the preceding filtration step can only shorten the lift. Write $p_j=f_(lambda-e_j)\/f_lambda$, zero on nonremovable rows, and $q_i=lambda_i\/N$. Orthogonal projection of the integral basis gives
$ gamma_lambda=sum_j p_j (gamma_(lambda-e_j)-frac(1,2)log a_j), $
omitting zero terms and starting with covolume one for the empty diagram.

There is a coupling of $j$ of law $p$ and $i$ of law $q$ with $i<=j$ and diagonal masses $p_j a_j$. Use the squared Hilbert–Schmidt norm of projection from $B_j$ onto last letter $i$, divided by $f_lambda$. The second marginal follows by slot symmetry, since each word contains $lambda_i$ occurrences of $i$. Thus
$ -sum_j p_j log a_j<=m sum_j p_j (1-a_j)<=m bb(E)(j-i). $

Choose a uniform standard tableau. Let $mu(k)$ be its shape through step $k$ and $j_k$ the row added then. The reverse transitions are exactly $p$ at each shape. The coupling implies $bb(E)mu(k)\/k$ dominates $lambda\/N$ for $k>=1$. Indeed deleting a letter from a later row leaves at least as many boxes in each prefix as deleting a uniformly chosen box. Iterate this conditional inequality.

We claim $bb(E) norm(mu(k)-k lambda\/N)^2<=2 m k$. The sum of transpositions acts on $S_lambda$ by the scalar
$ b(lambda)=frac(1,2) sum_i lambda_i (lambda_i-2i+1). $
Read its coefficient at the original row word of a polytabloid. Swaps within rows contribute one and swaps within columns minus one, giving the stated content sum. No other swaps can return an alternated word to the original. Restriction through the orthogonal steps above and equality of traces of all transpositions now give, for $N>=2$,
$ bb(E) b(mu(k))=frac(k(k-1),N(N-1)) b(lambda). $
Consequently $bb(E) norm(mu(k))^2<= (k\/N)^2 norm(lambda)^2+2 m k$. Dominance gives $bb(E) mu(k) dot lambda>=(k\/N) norm(lambda)^2$ by summation by parts. This proves the claim.

Sum the covolume recursion along the random tableau. Since $sum_k j_k=sum_i i lambda_i$, the upper bound is
$ frac(m,2) sum_(k=1)^N sum_i i (lambda_i\/N-bb(E) mu_i (k)\/k)=O_m (sqrt(N)) $
by the second moment estimate and Cauchy–Schwarz.
]

== Permutations on the edges

Orient every edge away from the root. Give each edge $e=x y$ a permutation $g_e$ of $N$ copies. Choose permutations $h_x$ at the vertices with $g_e=h_x h_y^(-1)$. This is possible on a tree and unique up to common right translation. Put
$ W(g)=(limits(⨂)_x h_x) T^(⊠ N), $
where the action permutes slots in the physical leg at $x$. It is independent of the common choice. In any representation of $T$ this amounts to applying $g_e$ on the $x$ index of each pairing power $D_e^(⊗ N)$, since the copies of each vertex tensor are identical.

Use the invariant inner product to view the action on $S_lambda$ as a two-leg tensor $M_lambda (g)$, rational since the Gram matrix is. Expand in the orthogonal basis of matrix coefficients,
$ W(g)=sum_"shapes" J_(bold(lambda)) (limits(⨂)_e M_(lambda_e)(g_e)). $ <fourier>
Here $bold(lambda)=(lambda_e)_e$ ranges over tuples of partitions of $N$, and $J$ is multilinear on one copy of $S_(lambda_e)$ per incidence, with values in the grouped physical spaces. It is defined over $K$ by uniqueness. The change $g_e mapsto k_x g_e k_y^(-1)$ acts by $k_x,k_y$ on the two legs, so $J$ intertwines independent permutations at the vertices, acting simultaneously on their incident slots.

Among nonzero components maximize $sum_e w_e H(lambda_e\/N)$. Denote this coefficient by $J$.

#lemma("14.2", [Divisibility and entropy])[
Each selected diagram has at most $n_e$ rows at edge $e$. Let $a_v (J)$ be the minimum entry order on integral polytabloids at every incidence. For every integral minimal representation at $v$,
$ a_v (J)>=sum_e lambda_e dot alpha(D_e). $ <divisibility>
Along a sequence of degrees tending to infinity the selected $lambda_e\/N$ converge to $p_e$ on every edge.
]
#proof[
Extend the expansion linearly to group algebra inputs. At edge $e$ use two arbitrary translates of the reference polytabloid, by $l_e,r_e$. Evaluate $W$ on $l_e C_(lambda_e) r_e^(-1)$ at all edges. A surviving component must be dominated at every edge by the selected shapes. Any strict domination would increase the entropy sum by strict Schur concavity and positivity of the lengths. Thus only the selected tuple survives. On that component the input is exactly the product of the two translated polytabloids by the rank-one action of the signed column sum. This evaluates $J$ with no denominators.

On pairing powers we obtain products of minors whose sizes are the column heights. This proves both bounds by integrality at the vertices. For the trivial valuation the left side is zero, even after extension. Write $q_e=lambda_e\/N$. Gibbs at an optimizer gives
$ H_0-sum_e w_e H(q_e)>=sum_e w_e sum_i q_(e i) log(q_(e i)\/p_(e i)). $
Indeed the additional term $-sum_e q_e dot alpha(D_e)$ is nonnegative.

To approach equality use the reductions at that optimizer. As in #result("5.1") approximate the $p_e$ by rational feasible probabilities preserving their ties and strict gaps, simultaneously at all vertices with common edge variables. For a sufficiently divisible $N$ use the corresponding integer row lengths. At each vertex #result("5.2") supplies prefix determinants of precisely these shapes with nonzero evaluation on the reduction. There are no auxiliary slots in characteristic zero.

Choose left and right translates independently to place these determinants on the desired slots. After removing the minimum order on each column, the alternating pairing reduces to the product of the two prefix determinants up to a unit, by the strict gap at that height as in #result("4.3"). Thus the leading contraction is a product of nonzero vertex evaluations. The corresponding group algebra value of $W$ is nonzero. Some nonzero component is therefore dominated by these trial shapes. The maximizing entropy is at least their weighted entropy and hence approaches $H_0$ along such a sequence. The displayed relative entropies force convergence.
]

== The determinant estimate

For a Euclidean lattice $L$ put $gamma(L)=log "vol"(L)\/"rank"(L)$. For a $k$-dimensional subspace $A subset.eq L ⊗_ZZ K$, take the height
$ h(A)=frac(1,d)sum_sigma log norm(sigma(z))-sum_v n_v nu_v (z), $
using any nonzero exterior generator $z$ of $A$. The exterior norm is Hermitian and the finite order uses the lattice basis. This is independent of the generator by the product formula. In particular the full height is $k gamma(L)$.

If a finite group of integral isometries acts absolutely irreducibly on the rational span, then
$ h(A)>=k gamma(L). $ <ar-height>
Indeed height is submodular on subspaces. Extend a common intersection basis separately to the two bases and concatenate the extensions for the sum. Orthogonal projection gives the volume inequality at infinity and the same argument in adapted integral bases gives it at the finite places. Heights in each dimension are bounded below by using one nonzero Plücker coordinate, the product formula and norm equivalence at infinity. Choose the largest dimension realizing the smallest infimum of height divided by dimension. If proper, take an approaching sequence of subspaces in that dimension and for each a distinct group translate. Submodularity and the minimal lower bound on the intersection give the same limiting ratio for their sums along a subsequence of fixed dimension, a contradiction. Use height zero for the zero space.

#proof(of: [#result("G")])[
At each embedding the squared Hilbert–Schmidt norm of the selected $J$ satisfies
$ norm(sigma(J))^2_"HS" <= norm(sigma(T))_"F"^(2 N) product_e f_(lambda_e) $
by orthogonality of matrix coefficients with uniform probability measure. Indeed the squared norm of each matrix entry is $1\/f_(lambda_e)$.

At each vertex choose one incident edge of largest $f_(lambda_e)$. Regard $J$ as a map on the tensor product $L$ of the chosen incidence lattices, with target $M$ the tensor product of the dual lattices at unchosen incidences and the physical coordinate lattices in all slots. Write $D="rank"(L)=product_x max_(e " at " x) f_(lambda_e)$. The source is irreducible under independent vertex permutations, since just one factor was chosen at each vertex. Thus the map is injective and at every embedding all $D$ singular values equal $norm(sigma(J))_"HS"\/sqrt(D)$ by Schur's lemma. For the height lower bound on its image we can use a different group on $M$, acting independently on all remaining factors by slot permutations on the Specht modules and signed coordinate permutations on the physical spaces. This is again absolutely irreducible.

Compute the image height using the exterior product of images of an integral basis of $L$. Its order is at least $D a_v (J)$ at $v$. Its norm at each embedding is the source covolume times the common singular value to power $D$. Normalized log covolumes add under tensor products and change sign on taking duals. Hence
$ sum_v n_v a_v (J) <= frac(1,d)sum_sigma log frac(norm(sigma(J))_"HS",sqrt(D))
    +2 sum_e gamma_(lambda_e). $ <volume-bound>
The factor two counts the incidences. By #result("14.1") the last sum is $o(N)$. By the hook-length bounds of #result("5.4") and #result("14.2"), $log f_(lambda_e)\/N arrow.r h_e$ on the chosen sequence. Thus after division by $N$ the upper limit is at most the right side of #result("G").

For an integral $T$ all $a_v (J)$ are nonnegative by the alternating formula. Fix any finite set of places and at each choose any integral minimal representation. Use #result("14.2") and pass to the limit on this finite set. Taking the independent suprema in the local formula proves the assertion. Clearing denominators handles arbitrary $T$ by the product formula.

*The stronger archimedean bound.* On the physical tensor power let $P_e$ project orthogonally to the isotypic subspace of shape $lambda_e$ under simultaneous slot permutation on the far side of $e$. These projections commute, since the sets are nested or disjoint. In fact for $Z=sigma(T)$,
$ frac(norm(sigma(J))_"HS",sqrt(product_e f_(lambda_e))) =
 norm((product_e P_e) Z^(⊠ N)). $
To see this, take the root permutation to be the identity. Apply the far-side permutations $g_e^(-1)$ in order from the root outwards, so $h_y=g_e^(-1)h_x$. This gives $W(g)$ at the embedding. Orthogonal projection in each variable $g_e$ to the indicated matrix coefficients inserts $P_e$ at that step. It commutes with earlier operations since they act on supersets or disjoint sets. Thus the projections can all be moved to the input. The remaining permutations are isometries, giving the identity by taking the mean square.

For a terminal edge apply $G_e$ to its block in $Z$. Its inverse on the power commutes with all remaining projections. On the image of $P_e$ its norm is at most $product_i s_i (G_e^(-1))^(lambda_(e i))$. Use singular value decomposition. Each coordinate word occurring has sorted counts dominated by $lambda_e$, since otherwise the signed column sum kills the word orbit and excludes this irreducible. Remove $P_e$ by contraction after applying this estimate. Repeat toward the root. This gives the stronger bound after passage to the limit.

Finally for a shared label of size $n$ all $h_e=log n$, the losses vanish and $norm(Z)_"F"=sqrt(n)$. Thus equality holds.
]

== The discriminant over a number field

For multiplication in a basis of a finite étale algebra of rank $n$ on a tripod, every cut entropy is $log n$. The finite coefficient is $v(disc B)\/(2n)$ by the split basis proof of #result("D"), valid for the discriminant of any basis. Thus
$ frac(1,2n d) log abs(N_(K\/QQ)(disc B))+frac(1,2) log n
 <= frac(1,d) sum_sigma log norm(sigma(T))_"F". $
Indeed the trace matrix pairs the multiplication matrices by $tr(X Y)$. Cauchy–Schwarz on exterior powers bounds its absolute determinant by their squared Euclidean volume. Apply the arithmetic–geometric mean to the squared singular values.

At infinity undo the split matrices at the junction to get the diagonal tensor. The corrections sum to $log abs(sigma(disc B))\/(2n)$, giving equality after optimization by the product formula.

// Sections 15 and 16. Marginal spectra and measures.
#set page(header: running([Marginal spectra and measures],companion:true))
= Energy and Monge–Ampère measure <energy>

Which lists $p_e$ of squared singular values occur simultaneously on the cuts of one complex unit tensor? Write $Sigma$ for the feasible tuples in decreasing order. Contract independent Gauss variables of absolute value one at the vertices, using diagonal edge entries of absolute values $p_(e j)^(w_e\/s)$ as in #result("I"). Call the result $Xi(p)$. With $D$ denoting relative entropy, #result("I") gives
$ -Pi_(w,s)(Xi(p))=min_(q in Sigma) sum_e w_e D(q_e||p_e). $
The minimizing lattices recover the optimizer. Over any complete nonarchimedean field, the Monge–Ampère measure of the metric in #result("3.5") has support homeomorphic to $Sigma$ and corresponds to the spectra of a Haar-random complex unit tensor.

For prescribed vertex tensors #result("16.1") replaces feasibility by a convex cost on the spectra. On a star its domain over trivially valued $CC$ is the entanglement polytope (#result("6.11A")). For a nonsingular square matrix the cost determines every Smith order (#result("16.3")). The restricted metric on an orbit closure recovers the distribution as well (#result("16.4")).

The descriptions of marginal spectra by highest weights and of the average entropy of a subsystem are classical #citekey("CVZ") #citekey("BFG") #citekey("Page") #citekey("Sen"). The comparison here identifies their role in the measure and energy of a nonarchimedean metric. We use the theory of plurisubharmonic metrics and relative volumes of #citekey("BE"), #citekey("BGM") and #citekey("Reb").

== Relative volumes

For a fixed tree put $V=limits(⨂)_x H_x$, $d=dim V$ and $D_N=binom(N+d-1,d-1)$. Use the metrics $phi_w=Pi_(w,s)\/s$ of #result("3.5") over a complete nonarchimedean field $K$ with residue field $k$. The weights $w,u$ are arbitrary nonnegative length vectors on the same tree. Write $a_e<=b_e$ for the two physical dimensions of cut $e$, so $a_e b_e=d$.

Consider the #link(<section-norm>)[sup norms] $norm(dot)_w,norm(dot)_u$ on the space of degree $N$ forms on $V$. In a common orthogonal basis $P_i$ take the relative weights
$ r_(N i)=frac(1,N) log frac(norm(P_i)_u,norm(P_i)_w). $ <relative-list>
Orthogonality here means that the norm of a sum in the basis is the largest norm of its terms. Such bases exist. For a maximum of finitely many weighted linear forms, take the dual basis to independent forms maximizing absolute determinant times product of weights. Cramer's rule gives orthogonality. For two such norms apply elimination to the transition matrix. Pivot at an entry maximizing absolute value times target basis norm divided by source basis norm. Row and column clearing then use isometries. Induct on the remaining matrix.

The $j$th largest relative weight is the maximum over subspaces of dimension $j$ of the minimum log ratio divided by $N$. Use the first $j$ basis vectors for attainment and intersection with the span from $j$ onward for the converse. Thus the list is intrinsic.

#theorem("H", [Relative spectrum and energy])[
Take a Haar-uniform unit vector $Z$ in the *complex* tensor space of the same format. At each edge let $h_e (Z)$ be the entropy of the squared singular values of $M_e (Z)$. In every characteristic and every residue characteristic the uniform law on the $D_N$ relative weights converges weakly to the law of
$ frac(1,s) sum_e (w_e-u_e) h_e (Z). $
All moments converge. In particular the relative Monge–Ampère energy is
$ E(phi_w,phi_u)=frac(1,s) sum_e (w_e-u_e) (sum_(j=b_e+1)^(a_e b_e) frac(1,j)-frac(a_e-1,2 b_e)). $
]

The same random vector is used at every cut. Thus the limiting mean absolute weight, the $d_1$ distance of #citekey("Reb"), is the mean of the absolute value of the displayed random sum. For three two-dimensional legs, $s=1$ and lengths of sum one, the energy relative to $phi_0$ is $107\/210$.

Let $Lambda(Z)$ be the tuple of decreasing lists of squared singular values, padded with zeros up to the child dimensions $N_e$ of #result("3.2"). Write $sigma$ for its law and $Sigma$ for its image as $Z$ ranges over the unit sphere. Then $Sigma$ is compact and equals the support of $sigma$. We will also compute the full Monge–Ampère measure in #result("I").

== Joint constraints on the coefficients

Over any field $F$ use the polynomial substitution in #result("3.5"), with no valuation. On the product of the probability simplices of sizes $N_e$ fix finitely many continuous concave functions $g_j$, each invariant under separate permutations of every list. For real thresholds $t_j$ write $L_F (N,t)$ for the space of degree $N$ forms $P$ satisfying
$ C_m (P)!=0 quad ==> quad g_j (m\/N)>=t_j quad "for every " j. $ <joint-tail>
Here coefficient polynomials must vanish identically when required, even over finite fields.

#lemma("15.1", [Joint dimensions])[
At continuity thresholds of the respective distributions of $g_j (Lambda(Z))$,
$ frac(dim L_F (N,t),D_N) arrow.r bb(P) (g_j (Lambda(Z))>=t_j quad "for every " j). $
]

*Characteristic zero.* The coefficient conditions are integer linear equations. Work over $CC$ and use the symmetric power of the tensor space, dual to the forms. At cut $e$ project the $N$ copies of the child side onto the isotypic component of shape $lambda_e$, a partition of $N$. Denote this operator by $R_(e,lambda_e)$ on the whole power, using the identity on the other side. These projections commute. For nested cuts, a permutation on the larger side conjugates the smaller projection to itself by centrality. They preserve the symmetric power by the same argument.

We claim that $L_(CC)(N,t)$ is the direct sum of the dual joint components for the tuples $bold(lambda)$ satisfying #link(<joint-tail>)[the inequalities] with $m=bold(lambda)$. First consider a coefficient at counts $m_e$ across one edge. On the child side the contracted array is obtained by applying the same map in each slot to a word with these counts. This operation commutes with slot permutations. By the column alternation argument of Section 14, a contributing shape must dominate the decreasing rearrangement of $m_e$. Each $g_j$ can only increase on passing from the normalized shape to the normalized counts, by symmetry and concavity. This gives the inclusion for every allowed tuple.

Conversely, if $C_(bold(lambda))(P)=0$ for a tuple of shapes, then $P$ annihilates its joint component. To see this, start with the representation by identifications in #result("3.2") with an arbitrary tensor at the root. At each edge insert
$ G_e "diag"(z_e) B_e $
using arbitrary matrices on the two incident vertex arrays. This applies the indicated maps to the corresponding grouped indices of the root tensor, starting with the edges nearest the root. At degree $N$ the coefficient of counts $lambda_e$ in the edge map is
$ G_e^(⊗ N) U_(lambda_e) B_e^(⊗ N), $
where $U_(lambda_e)$ projects onto the span of the words with those counts.

The linear span of the matrices $G_e^(⊗ N)$ is the full commutant of the slot permutations. Indeed the coefficients in the entries of $G_e$ are the sums over the simultaneous permutation orbits of pairs of words, and interpolation gives all these sums. Thus the span of the displayed operators is the two-sided ideal of this commutant generated by $U_(lambda_e)$. It contains $R_(e,lambda_e)$. In fact the commutant is a direct sum of full matrix algebras on the multiplicity spaces, and the word space of counts $lambda_e$ contains the polytabloid of that shape. Apply this argument independently at every edge. Vanishing of $C_(bold(lambda))(P)$ therefore implies vanishing on the joint projection of every pure power. These powers span the symmetric power, proving the claim.

Dividing joint dimensions by $D_N$ gives the outcome probabilities of these commuting projections on $Z^(⊗ N)$, averaged over $Z$. Indeed the mean orthogonal projector onto this unit vector is the identity on the symmetric power divided by $D_N$, by unitary invariance and irreducibility. For fixed $Z$ the marginal at each cut is the Schur–Weyl measurement on $N$ copies of the reduced density matrix. Its normalized rows converge in probability to the spectrum by the theorem of Keyl and Werner #citekey("KW"). The convergence is uniform and exponentially fast outside any fixed neighborhood. Indeed for decreasing eigenvalues $p$ each word in a contributing weight space has probability at most $product_i p_i^(lambda_i)$ by dominance. The isotypic dimension is at most a polynomial in $N$ times $exp(N H(lambda\/N))$ by the tableau bound in #result("5.4"), since the commutant has polynomial dimension. Thus the probability is at most $"poly"(N) exp(-N D(lambda\/N || p))$ with $D$ the relative entropy. There are polynomially many partitions with the given row bound. A union bound gives joint convergence. Average and use the continuity assumption.

== Passage to positive characteristic

The dimensions can increase on reduction. For a tripod with three two-dimensional factors require both counts to be equal on every edge in degree two. In characteristic two the form
$ sum_(i,j in {0,1}) X_(0 i j) X_(1,1-i,1-j) $
qualifies. Indeed under a shear on any leg the extra complementary products occur twice, and swaps preserve the form. A diagonal map contributes its determinant. These identities give the polynomial identity for arbitrary matrices by working over the algebraic closure. In characteristic zero the three required shapes are sign representations, whose product contains no invariant vector.

*Proof of #result("15.1") in arbitrary characteristic.* The integer equations give $dim L_F (N,t)>=dim L_(QQ)(N,t)$. We prove that for every $epsilon>0$ there is a fixed $l>=0$ such that
$ dim L_F (N,t)<=dim L_(QQ)(N+l,t-epsilon bold(1)) $ <shifted-tails>
for every $N>=1$. This suffices by the characteristic-zero result at continuity thresholds approaching $t$ from below.

Let $C_0$ be the closed convex set of tuples of probability vectors satisfying the bounds in #link(<joint-tail>)[the coefficient condition], in the full edge dimensions $N_e$. We may assume a nonzero form qualifies in some positive degree. Take a rational polytope $C$ containing a neighborhood of $C_0$ relative to the product of simplices and contained in the bounds relaxed by $epsilon$. We can require invariance under separate coordinate permutations. Indeed take the convex hull of the vertices of all sufficiently fine rational grid cells meeting $C_0$, including their neighbors, and symmetrize. This stays close to $C_0$ by convexity.

Take the nonzero polynomials $f_i$ of #result("3.2") over $F$, of degrees $d_i$ and shapes $p^i$ from #result("3.3"), including all coordinates. In the polynomial ring of the tensor entries take the algebra $B$ spanned by constants and the products
$ product_i f_i^(n_i), quad frac(sum_i n_i d_i p^i,sum_i n_i d_i) in C. $
This is a finitely generated graded algebra. The exponents are the lattice points of a rational polyhedral cone. After choosing finitely many integral ray generators, removing integer parts of the coefficients leaves lattice points in a bounded set.

In the network expansion of $f_i$ each exterior power of size $h$ uses $h$ distinct letters on that edge. Thus each tuple of normalized counts is majorized on every edge by $p^i$. This holds already over the integers, by the multidegrees before substitution. It follows by convexity and symmetry that every displayed product, lifted over the integers, satisfies the relaxed bounds. In particular
$ dim B_j<=dim L_(QQ)(j,t-epsilon bold(1)) $
in every degree $j$, by comparing ranks of the spanning polynomials.

*Integrality.* Let $T$ be the tensor of independent variables over $F$, and let $P!=0$ qualify in degree $N$. Give $F(T)$ a real valuation trivial on $F$. Put $c_i=v(f_i (T))\/d_i$. For any lists $alpha$ with $p^i dot alpha<=c_i$ for all $i$, #result("3.2") gives
$ frac(v(P(T)),N)>=min_(q in C_0) q dot alpha. $
Here dot products sum over all edges. Indeed sort the lists increasingly, which preserves the inequalities and the minimum. In a realizing network the actual Smith lists dominate the sorted lists in all prefix sums. In Smith coordinates every coefficient of the expansion of $P$ is integral at the vertices. The valuation of a monomial divided by $N$ is at least the pairing of its decreasingly rearranged normalized counts with the sorted trial lists, by summation by parts.

For the trivial valuation, separation now shows that $conv{p^i}$ meets $C_0$. Otherwise a separating vector, translated by a constant on one edge, would violate the bound. Hence some product $b$ has an average shape inside $C$ with a whole relative neighborhood there, by rational approximation. For all large $m$, $b^m f_i in B$ for every $i$. Since these include the coordinate polynomials as factors, $B$ has fraction field $F(T)$.

For a valuation nonnegative on $B$ replace $C_0$ by $C$ in the lower bound and maximize over the trial lists. Linear programming duality gives
$ frac(v(P(T)),N)>= min_(u_i>=0,sum u_i=1,sum u_i p^i in C) sum_i u_i c_i>=0. $
Indeed the constraints on the minimum use the finitely many vertices of $C$. Their dual multipliers sum to one, and the trial lists impose equality of the averaged vertices and averaged shapes. The last minimum has a rational minimizer. Clearing denominators of $u_i\/d_i$ gives a product in $B$.

The normalization of $B$ is finite and is the intersection of its localizations at height-one primes, which are discrete valuation rings #citekey("Nor"). Thus it contains every such $P$. There is a single nonzero denominator in $B$ taking the normalization into $B$. Any nonzero homogeneous component of that denominator still takes all our homogeneous $P$ into $B$ by grading. Multiplication by it proves the #link(<shifted-tails>)[desired inequality] with $l$ its degree. #h(1fr)#box[$square.stroked$]

== Two section norms at once

#proof(of: [#result("H")])[
*One norm.* For a continuous symmetric function $g$ on the product of simplices put
$ B_(g,N)(P)=max_m abs(C_m (P))_G exp(-N g(m\/N)). $
In particular $B_(0,N)=norm(dot)_0$ is the coefficient norm and $B_(cal(H)_w,N)=norm(dot)_w$ by #result("3.5"). Suppose $g$ is concave. The number of relative weights for $B_(g,N)$ against $B_(0,N)$ at least $t$ equals the dimension of the reduction of
$ {P:norm(P)_0<=1, B_(g,N)(P)<=exp(-N t)} $
inside the reduction of the coefficient unit ball. Indeed use a common orthogonal basis scaled to have unit coefficient norm.

This reduction contains the reduction of the integral elements of $L_K (N,t)$, by the #link(<section-norm>)[norm formula]. The dimension is preserved since the integral elements form a direct summand by elimination. The reduction is contained in $L_k (N,t)$, since every coefficient with $g(m\/N)<t$ must have strictly positive valuation. Thus #result("15.1") proves the limit for one norm. The relative weights lie between the extrema of $g$. In particular their mean satisfies
$ V_N (g):=frac(1,N D_N) log frac(det B_(0,N),det B_(g,N)) arrow.r integral g dif sigma. $ <coefficient-volume>

*Two norms.* Take $g=cal(H)_w,cal(H)_u$. Fix a finite grid for each of the two entropy variables, using continuity thresholds, starting below zero and ending above the possible values. Use meshes at most $eta$, with initial thresholds at least $-eta$. On the reduction of the coefficient unit ball take the two decreasing filtrations $A_i,B_j$ given by reducing the integral elements of $L_K$ for the single conditions at thresholds $t_i,r_j$ respectively.

The intersection $A_i inter B_j$ contains the reduction of the integral elements satisfying both exact coefficient conditions over $K$, and is contained in the space satisfying both over $k$. By #result("15.1") its dimension divided by $D_N$ tends to the joint upper tail. The smaller subspace misses only $o(D_N)$ dimensions there.

Use bases of the quotients
$ (A_i inter B_j) \/ ((A_(i+1) inter B_j)+(A_i inter B_(j+1))). $
Representatives together give a basis splitting both filtrations, by descending induction and the dimension formula. For the fixed grids we can take all but $o(D_N)$ representatives from the smaller subspaces above. Lift these to integral forms satisfying both exact conditions, and lift the exceptions arbitrarily to integral forms. This gives an orthogonal basis for the coefficient norm with every vector of norm one.

Give such a basis element in cell $(i,j)$ the two norms $exp(-N t_i)$ and $exp(-N r_j)$, using one for both norms on the exceptions. Extend diagonally. The resulting norms dominate the respective original section norms. The cell proportions converge to the probabilities of the grid rectangles, by taking differences of joint tails. Thus the two lists relative to the coefficient norm have the joint limiting law rounded down to the grids, and their difference gives the corresponding rounded law for the pair.

*Removing the grids.* The sum of the relative weights is $1\/N$ times the log ratio of the determinant norms in the same order as in #link(<relative-list>)[their definition]. This follows by multiplying the lengths of an orthogonal basis. The one-norm result shows that each dominating replacement changes this log determinant divided by $N D_N$ by at most $eta+o(1)$. Replacing either norm changes all the ordered relative weights in the same direction by the min–max formula. Thus their mean absolute change for the two replacements together is at most $2 eta+o(1)$. Test against Lipschitz functions and send $eta$ to zero. Uniform boundedness gives convergence of moments.

Finally by Boucksom and Eriksson #citekey("BE"), Theorem A, relative energy is relative volume. In dimension $d-1$ its normalization $(d-1)!\/N^d$ on the log determinant ratio is asymptotic to $1\/(N D_N)$. Apply the mean formula of Page #citekey("Page"), proved by Sen #citekey("Sen"), to each cut. This proves the energy identity.
]

== Recovering the joint marginal spectra

Assume $w_e>0$. For probability lists $p_e$ of sizes $N_e$ use the same network $mu(A,z)$ as in #result("3.5"). Evaluate with independent Gauss variables, giving the vertex entries absolute value one and the diagonal entries
$ abs(z_(e j))=p_(e j)^(w_e\/s). $
Set an entry to zero if its probability is zero. Write $Xi(p)$ for this tensor and $eta(p)$ for its projective analytic point. It is nonzero since the largest absolute entry is $product_e (max_j p_(e j))^(w_e\/s)$. Its polynomial absolute values are continuous functions of $p$, invariant under permuting each list.

Use relative entropy $D(q||p)=sum_j q_j log(q_j\/p_j)$, ignoring zero numerators and taking the value $+infinity$ if a positive numerator has a zero denominator.

#theorem("I", [The marginal problem and the Monge–Ampère measure])[
For decreasing probability lists $p_e$ the tree value is
$ Pi_(w,s)(Xi(p))=-min_(q in Sigma) sum_e w_e D(q_e||p_e). $
The unique minimizer is the probability tuple in #result("3.3") for $Xi(p)$. In particular $p$ occurs as the joint cut spectra of a complex pure state exactly when the tree value is zero.

The Monge–Ampère measure of $phi_w$ is the distribution of $eta(Lambda(Z))$ for the Haar vector $Z$ of #result("H"). The map $eta$ sends $Sigma$ homeomorphically onto its support.
]

*Variation of the coefficient norms.* Put $h=cal(H)_w$. For every continuous function $b$ invariant under separate permutations, the #link(<coefficient-volume>)[normalized log determinants] satisfy
$ lim_(t arrow.r 0) limsup_(N arrow.r infinity)
 abs(frac(V_N (h+t b)-V_N (h),t)-integral b dif sigma)=0. $ <coefficient-derivative>
For a polynomial $b$, the functions $h+t b$ remain concave for all sufficiently small $abs(t)$. Indeed in the relative interior the negative Hessian of $h$ is bounded below by $(min_e w_e)\/s$ times the identity on the tangent space. Apply the volume limit. For general $b$ approximate uniformly by polynomials and average over permutations. The $V_N$ are one-Lipschitz in the uniform norm by comparison of the determinant norms.

For $C_m (P)$ in degree $N$, taking $r=m\/N$ gives
$ abs(P(Xi(r)))>=abs(C_m (P))_G exp(-N h(r)). $ <gauss-test>
Indeed this term of the expansion cannot cancel. Let $c(p)=phi_w (Xi(p))$, using the specified affine representative. Then $c<=0$ by the network trial. For $0<=t<=1$ the last inequality gives
$ norm(P)_w>=B_(h+c,N)(P)>=B_(h+t c,N)(P)>=B_(h,N)(P)=norm(P)_w. $
Hence the #link(<coefficient-derivative>)[variation formula] gives $integral c dif sigma=0$. By continuity $c=0$ on $Sigma$.

For a continuous real function $u$ on the analytic projective space, let $norm(dot)_(phi_w+t u)$ be the section sup norm. The #link(<gauss-test>)[same evaluation] and $c<=0$ give, for either sign of $t$,
$ norm(P)_(phi_w+t u)>=B_(h+t u compose eta,N)(P). $
Form log determinant ratios as in #link(<coefficient-volume>)[the volume limit], with the displayed norms as denominators. The left ratio is bounded above by the right one, with equality at zero. The derivative at zero of the limiting relative volume on the left is the integral of $u$ against the Monge–Ampère measure, by Boucksom, Gubler and Martin #citekey("BGM"). On the right use #link(<coefficient-derivative>)[the variation formula]. Taking both signs proves that this integral equals $integral (u compose eta) dif sigma$.

*Joint shapes.* We need one further consequence of the characteristic-zero argument of #result("15.1"). The closed set $Sigma$ is the closure of the normalized tuples of shapes occurring in the joint decomposition of the symmetric powers, and it is convex.

Indeed the tuples form an additive semigroup across degrees. Choose forms supported in two nonzero joint components of shapes $bold(lambda),bold(gamma)$. In their product the coefficient at $bold(lambda)+bold(gamma)$ is the product of their nonzero coefficients at those shapes. Each list of counts in a summand is dominated by its own shape, so equality of all prefixes forces each list to agree with its shape. No larger joint shape can occur, since it would give its own nonzero coefficient. Conversely a nonzero coefficient requires a dominating shape. Thus the sum occurs. It follows that the closure of the normalized tuples is convex.

The distribution of normalized tuples with multiplicities divided by $D_N$ converges to $sigma$ by #result("15.1") and its Schur–Weyl argument. Hence the closure contains $Sigma$. Conversely a tuple occurring in degree $N$ occurs stretched in every multiple $l N$, with probability at least $1\/D_(l N)$. Outside any fixed neighborhood of $Sigma$ the joint probability is exponentially small by that argument, while $D_(l N)$ grows only polynomially. This proves the assertion.

#proof(of: [the relative entropy formula in #result("I")])[
*Upper bound.* In #result("3.3") take any $f_i$ nonzero on $Xi(p)$. Choose a tuple of counts realizing its Gauss value. That coefficient polynomial is nonzero over $QQ$ since the construction is integral. In characteristic zero some joint component of $f_i$ dominates the counts. Its normalized shape $q^i$ lies in $Sigma$, and $p^i$ dominates $q^i$ by the exterior power argument in #result("15.1"), since the component gives its own nonzero coefficient.

All integer coefficients have absolute value at most one. The lists $log p_e$ are decreasing, so
$ frac(1,d_i) log abs(f_i (Xi(p)))<=sum_e frac(w_e,s) q_e^i dot log p_e. $
Zero coordinates cause no problem. The chosen counts are supported on the positive coordinates, so any dominating shape is too.

Use an optimizing mixture $theta_i$ in #result("3.3"). Put $q=sum_i theta_i q^i in Sigma$. Its entropy term $h(q)$ is at least $h(sum_i theta_i p^i)$, with equality only for identical tuples by strict Schur concavity. Therefore
$ phi_w (Xi(p))<=h(q)+sum_e frac(w_e,s) q_e dot log p_e
 =-sum_e frac(w_e,s) D(q_e||p_e). $

*Lower bound.* Take any $q in Sigma$ supported where $p$ is positive. In the Gauss prescription replace its positive entries by $exp(y_(e j))$, keeping the other entries zero. The value of $phi_w$ on these tensors is convex in $y$ by #result("3.3") and the Gauss rule. It lies below
$ sum_e frac(w_e,s) log sum_(j:q_(e j)>0) exp(y_(e j)) $
by the network trial. At $y=log q$ both values are zero by the contact result above. Thus the tangent of this smooth upper bound supports the convex function there. Evaluate the tangent at the corresponding entries of $log p$ and then restore any remaining entries. The latter operation cannot decrease any polynomial absolute value, by independence of Gauss variables. This gives the reverse bound.

A feasible tuple with finite objective exists by using a product state. Strict convexity on the relevant face gives uniqueness, and equality in the upper bound identifies the optimizer as asserted. On $Sigma$ this optimizer recovers $p$ itself. It depends only on the projective analytic point since rescaling shifts the objective by a constant. Thus $eta$ is injective on $Sigma$. Compactness and the measure formula give the homeomorphism.
]

In particular the finitely many shapes of the nonzero joint components of the polynomials $f_i$ over $QQ$, each divided by the corresponding $d_i$, have convex hull exactly $Sigma$. Indeed all are in $Sigma$, and at each $p in Sigma$ the upper bound represents the optimizer $p$ by these shapes.

For example take a path with two edges of lengths $a,b$, no physical leg in the middle and equal dimensions at the ends. The two spectra must coincide. For candidate lists $p,r$ the minimizing list is proportional to $p_j^(a\/(a+b)) r_j^(b\/(a+b))$, by the Gibbs formula. The tree value on the prescribed network is
$ (a+b) log sum_j p_j^(a\/(a+b)) r_j^(b\/(a+b)). $

== An equality test for a local functional

Let $K$ now be algebraically closed and complete. Fix the tree, positive lengths, the scale and the physical dimensions. If $f$ is any local functional, write $psi=f^"an"\/s$ on this format as in #result("2.7"). For each degree use the sup norms defined by these weights.

#cor("15.2", [The energy deficit])[
For the Haar vector of #result("H") one has
$ frac(1,s) sum_e w_e bb(E) h_e (Z)- E(psi,phi_0) = d_1 (phi_w,psi)>=0. $
Equality holds exactly when $f^"an"$ agrees with the largest tree functional on every array of this format over all valued extensions. For nontrivial valuation it suffices to compare their values on $K$ itself.
]
#proof[
We have $psi<=phi_w$ by #result("A"). Thus in each degree the sup norm for $psi$ dominates that for $phi_w$. The relative spectrum has one sign. Its normalized mean absolute value therefore equals the normalized log determinant ratio. This holds also for nonsplit norms by approximation #citekey("BE"), Theorem 1.19. In the limit the distance is the difference of energies by the relative volume formula. Use #result("H") with $u=0$ and the separation property of $d_1$ on continuous plurisubharmonic metrics #citekey("Reb"), Proposition 5.1.3. For nontrivial valuation the approximation of extension points by ground field tuples in #result("2.7") applies to both continuous metrics.
]

The criterion uses a single real number per format. The value on the right can vanish only if all the measurements in that format agree. Determining whether the local rules force this equality on a branching tree remains a separate question.

== The spectral law detects crossing cuts

For a system of cuts as in #result("3.6") compare the section norms of its envelope $I_w$ with those of $phi_0$, using the same sup formula. We can use the min–max definition of the relative weights, with suprema and infima if necessary.

#cor("15.3", [The upper end of the distribution])[
The limit law of #result("H") with $u=0$ holds in every format for $I_w$ if and only if the cuts are pairwise noncrossing.
]
#proof[
For noncrossing cuts apply #result("3.6") and #result("H"). Otherwise take the four sites of #result("3.8") with dimension $q=3$ and $m=q^2$. The two flattening determinants are relatively prime over every residue field. Each is the determinant of a generic square matrix, hence irreducible. They are distinct up to scalars since the product of wires on $13,24$ has rank one on $B$ and rank $m$ on $A$.

Normalize a nonzero degree $N$ form $P$ to have largest absolute coefficient one. For at least one determinant the multiplicity in the reduced polynomial is $r<=N\/(2m)$, since both have degree $m$. Call its cut $e$. For $t>=0$ test on the matrix
$ G "diag"(1,dots,1,z) B', quad v(z)=t, $
with independent Gauss variables of order zero as entries of $G,B'$ and $z$ an additional Gauss variable. The coefficient of $z^r$ in the evaluation is a unit. Indeed after dividing the reduction by the determinant power the quotient is nonzero at a generic matrix of rank $m-1$. Such matrices are parametrized by the displayed product at $z=0$. Hence
$ -frac(s,N) log norm(P)_e <= inf_(t>=0) (log(m-1+exp(-s t))+s t r\/N)
 <= H(x,(1-x)\/(m-1),dots,(1-x)\/(m-1)), $
where $x=1\/(2m)$. Denote the strict gap from $log m$ by $epsilon_m>0$.

For every tensor of entry norm one over any extension, a form of unit coefficient norm has absolute value at most one. Each matrix weight is at most $(log a_e)\/s$, where $a_e$ is the smaller side dimension of that cut. Use the determinant loss on at least one of $A,B$. Therefore
$ I_w-phi_0<=frac(1,s) (sum_e w_e log a_e-min(w_A,w_B) epsilon_9). $
This bounds every relative weight from above.

In the complex space use the four-qutrit state of #citekey("GAL"), equation (11),
$ frac(1,3) sum_(i,j in bb(F)_3) e_i ⊗ e_j ⊗ e_(i+j) ⊗ e_(i+2j). $
Any two labels determine both summation indices, so every two-against-two flattening is a permutation matrix divided by three. Each one-site marginal is uniform as well. Thus all the entropies attain $log a_e$ simultaneously. A neighborhood of positive Haar measure exceeds the strict upper bound, excluding the proposed limit.
]

= Prescribed vertex tensors <prescribed>

In #result("I") every vertex entry was a Gauss variable. We now keep the tensors at the vertices fixed, allowing any valuations on their entries. The quantities that replace the marginal constraints are convex functions attached to the individual tensors.

We use the local heights of #result("6.11A") in their exterior presentation #result("6.11C"), with generic row wedges $L$, shapes $q^P$ and costs $c^P$. Write $Delta q_h=q_h-q_(h+1)$ with terminal zero.

For example, take the two active spaces of a square matrix family $X(Q)$ in Section 10, leaving the parameter passive. At the uniform lists of size $n$ only the determinant wedges contribute. Thus
$ c_(X(Q))("unif","unif")=sup_(B,C) (nu(B X(Q) C)-frac(v(det B)+v(det C),n))=kappa_X (Q). $
Indeed the last wedges initially have order zero and transform by inverse determinant. Move a common scalar into $B$ to make the entry order zero and use #result("10.1").

== Joining the local functions

On a tree use arbitrary positive incidence sizes, equal at the two ends of each edge. At each vertex $x$ prescribe a nonzero $A_x$. Apply independent matrices $G_(x e)$ of Gauss variables of order zero on every incidence. Contract using diagonal pairings of independent variables with finite increasing orders $alpha_(e j)$. Write $Y(alpha)$ for the resulting tensor. It is nonzero since an arbitrary coordinate of each vertex can be selected in the polynomial before evaluation.

#theorem("16.1", [Prescribed vertices])[
For $w_e,s>0$ the largest value is
$ Pi_(w,s)(Y(alpha))=max_q (sum_e w_e H(q_e)-s sum_e q_e dot alpha_e -s sum_x c_(A_x)(q_(partial x))). $
Here $q_e$ is the *same* decreasing probability list at both ends of $e$, and $q_(partial x)$ collects the lists at $x$. The maximizing tuple is unique and is the tuple of #result("3.3").
]

#proof[
This follows from the two constructions in #result("6.17"). We spell out the passage from heights to the metric, because the physical legs here are placed at different vertices.

Take rational mixtures of local tests matching at $q_e$. The lift on rank-one exterior pairings in that proof gives a form $P$ in the physical tensor, of some degree $N$, with
$ v(P(Y(alpha)))\/N<=sum_x c_x+sum_e q_e dot alpha_e, $
where $c_x$ are the costs of the chosen mixtures. On any integral representation with Smith orders $beta_e$, the same evaluation has order at least $N sum_e q_e dot beta_e$ by the exterior multidegrees. Pad smaller minimal representations with zeros. The nonvanishing excludes missing directions required by $q_e$. The Gibbs inequality on the minimizing representation followed by rational approximation gives the lower bound.

Conversely use a nonvanishing degree-$N$ generator $f_l$ of #result("3.3") at $Y(alpha)$. In the proof of #result("6.17") take this form in place of the output test, with all physical indices passive. Its evaluation gives a tuple $q_e=m_e\/N$ of decreasing lists satisfying the #link(<local-leading-cost>)[local bounds]. Thus
$ sum_x c_(A_x)(q_(partial x))+sum_e q_e dot alpha_e<=v(f_l (Y(alpha)))\/N. $
Every count tuple in that expansion is majorized by the prescribed lists of $f_l$ by its exterior degrees. At ties of the orders, choose a fixed leading tuple along a subsequence of strict perturbations. Mix these tuples with the maximizing proportions from #result("3.3"). Convexity bounds the costs and Schur concavity bounds the entropies in the required direction. Equality forces identical average lists by strict Schur concavity.

For arbitrary incidence sizes use the zero padding from #result("6.17"), including the corresponding passive zero padding. The original value is unchanged under passive coordinate inclusions with integral left inverses. Equivalently, increase the orders of the unused diagonal variables to infinity. Both the polynomial formula and the displayed maximum converge by compactness, since terms of divergent cost can carry no mass in a limiting optimizer.
]

The independence condition matters. With $D="diag"(1,t)$, $v(t)=1$, generic changes in $D G_1 G_2 D$ give Smith orders $0,2$. But for
$ G_1=mat(1,1;0,1), quad G_2=mat(1,0;-1,1) $
the orders are $1,1$, even though each leading principal minor of both matrices is a unit.

== Orders of the Schur projections

For the moment $K$ has characteristic zero. Over $V=K^r$ write $R_lambda$ for the slot-permutation isotypic projector of shape $lambda$ in degree $N$, as in #result("15.1"). Use the rational matrix in word bases.

#lemma("16.2", [Coefficient orders])[
At one vertex, for partitions $lambda_i$ of $N$ of the permitted heights and $q_i=lambda_i\/N$,
$ nu((limits(⨂)_i R_(lambda_i)) A^(⊗ N))>=N c_A (q)-O(log(N+1)). $
The implicit constant may depend on the format and the valuation. The estimate includes positive residue characteristic.
]
#proof[
*Unitary averages.* We use Schur–Weyl duality #citekey("Kos"). In fixed dimension $r$ every Haar average over $U(r)$ of a monomial of total degree $O(N)$ in entries and their conjugates is rational of order at least $-O(log(N+1))$. To verify this, integrate columns from last to first. Given the preceding columns the current one $z$ is uniform on the unit sphere in their orthogonal complement of dimension $l$. Its projector $P$ is the identity minus the sum of the preceding column projectors. For multi-indices of equal size $m$ the conditional moment is
$ bb(E) (z^a overline(z)^b)=frac(a! b!,l(l+1) dots (l+m-1)) sum_M frac(P^M,M!). $
Here $M$ has row and column sums $a,b$, factorials are products over entries, and $P^M$ denotes the entry monomial. Unequal sizes give zero. Indeed a standard complex Gaussian on the complement gives the numerator sum by expanding the generating function $exp(x^"T" P y)$. Its squared radius has gamma law of shape $l$, giving the denominator.

The factors $b!\/M!$ are integral. The remaining denominators divide a product of factorial ratios $binom(l+m-1,m) m!\/a!$. At any fixed prime their orders are $O_r (log(N+1))$ by the factorial digit formula. Substituting the entries of $P$ introduces no denominators and does not increase total degree. After $r$ steps this proves the assertion.

Write $U_N=U^(⊗ N)$, let $W_lambda$ project onto words of counts $lambda$, and denote the unitary irreducible character and dimension by $chi_lambda,d_lambda$. Then
$ R_lambda &=d_lambda integral overline(chi_lambda (U)) U_N dif U \
 &=d_lambda integral U_N^* W_lambda R_lambda U_N dif U. $
The first identity is character orthogonality. In the second, weight $lambda$ has multiplicity one in the unitary representation of that highest weight. The average on that factor is therefore the identity divided by $d_lambda$. The character is a Schur polynomial in the eigenvalues and hence an integral polynomial in matrix entries. The first identity bounds the denominators of the entries of $R_lambda$ as above.

*Prefix determinants.* Each row of $W_lambda R_lambda$ is a combination of standard polytabloids. Indeed the projector is symmetric, preserves word counts and has just one Specht copy of that shape on those counts. In the standard polytabloid basis the same order bound holds for the coefficients by the unit triangular minor of Section 14.

Use the second integral identity on all active legs. Before integration a tuple of such polytabloids on the transformed tensor power gives a product of prefix determinants in the slots, with physical coordinates selected. The resulting polynomial is an integral invariant evaluated at the generic row wedges. Indeed replace each prefix determinant of height $h$ by evaluation of the corresponding exterior covector on the indicated slots. Its shape is $q$, so the least coefficient order is at least $N c_A (q)$. Multiplying by the matrices $U_N^*$ and integrating loses only $O(log(N+1))$ by the preceding estimates. These identities are used as rational coefficient identities before substitution in $K$. This proves the bound.
]

== Reading heights from Schur projections

#cor("16.2A", [An asymptotic order])[
Assume characteristic zero, with arbitrary residue characteristic. Fix rational lists $q$. If $c_A (q)$ is finite, there is an integer $m>0$ such that on positive multiples $N$ of $m$,
$ nu((limits(⨂)_i R_(N q_i)) A^(⊗ N))=N c_A (q)+O(log(N+1)). $
If the height is infinite the projection vanishes in every degree with integral shapes.
]
#proof[
The lower bound and vanishing are #result("16.2"). For the reverse bound choose a rational minimizing mixture from #result("6.11A"). Rationality follows by taking a vertex of the rational polytope of mixtures with mean $q$, even for real costs. Multiplication gives a highest weight test $P$ of degree $m$ and shape $m q$ with $nu(P(G A))=m c_A (q)$.

Polarize $P^(N\/m)$ in the tensor entries. In the symmetric covector so obtained, the denominators divide multinomial coefficients in a fixed number of variables. Their orders are $O(log(N+1))$ by the factorial digit formula. Polarization commutes with linear changes, so the covector is still a highest weight vector of shape $N q$. By Schur–Weyl duality it is unchanged by the indicated joint projector. This projector commutes with the integral generic changes $G$. Evaluating the covector after projection and these changes gives order $N c_A (q)$ and can lower the order of the projected tensor by at most the stated denominator bound.
]

== The two-leg inverse

For a matrix the heights are linear on their domain. This identifies the information carried by #result("6.11B") in the case of Smith orders.

#cor("16.3", [Two legs])[
For a nonsingular square matrix $A$ with Smith orders $beta_j$,
$ c_A (p,r)=cases(sum_j p_j beta_j &"if "p=r, +infinity &"otherwise"). $
Thus the domain imposes equality of spectra and the heights recover every order.
]
#proof[
Use arm lengths $a,b>0$. With positive lists $p,r$, the two-site rule gives
$ Pi_(w,s)(Y_A ((p,r);s))=(a+b) log sum_j p_j^(a\/(a+b)) r_j^(b\/(a+b)) exp(-s beta_j\/(a+b)). $
Indeed the three ordered lists of Smith orders add entrywise. Cauchy–Binet gives the prefix bounds, attained by the generic changes since they can be specialized to match Smith bases. Zero probabilities follow by continuity. Strictness in Hölder's inequality and the #link(<height-inverse>)[filtered inverse] give infinite cost unless $p=r$. On the diagonal differentiation gives the asserted average. Take uniform lists on successive prefixes to recover the individual orders.
]

== Restriction to a projective variety

Work over $CC$ with the trivial valuation. At each vertex choose a nonzero irreducible closed cone $X_x$ in its tensor space, stable under all incidence groups. Keep the sizes of #result("3.2"). Let $Y$ be the projective closure of the nonzero contractions of these cones, using identity pairings. On a star rooted at its center we can take a single orbit closure at the center and unrestricted matrices at the leaves. Then $Y$ is that projective orbit closure, including any passive index.

Use two measures on $Y$. On the complex points take normalized Fubini–Study volume on the smooth locus. On the nonarchimedean analytification take the Monge–Ampère measure of the restricted metric, divided by $deg Y$. Let $eta_Y (p)$ be the point of #result("I") formed using independent generic points of the cones, their joint function field trivially valued, and the same independent diagonal variables. The leading entry bound in Section 15 still holds since the incidence changes can select nonzero coordinates. Write $Xi_Y (p)$ for its affine representative.

#theorem("16.4", [Marginal law on a variety])[
Let $Z$ represent a Fubini–Study random point of $Y$ by a unit vector. Its joint cut spectra have support
$ Sigma_Y={q:q_(partial x) in Delta (X_x) " for every "x}, $
where $Delta$ is the moment polytope for the active incidence groups. With positive lengths,
$ -Pi_(w,s)(Xi_Y (p))=min_(q in Sigma_Y) sum_e w_e D(q_e||p_e). $
The normalized Monge–Ampère measure is the law of $eta_Y (Lambda(Z))$. The map $eta_Y$ is a homeomorphism from $Sigma_Y$ onto the support. The relative spectrum in #result("H") on $Y$ uses this same $Z$ in place of the Haar vector.
]

#proof[
*The restricted section norms.* The incidence groups may be replaced by all endomorphisms by density. For any vertex $x$ of a contracted tensor, apply arbitrary maps from the physical space of each complementary branch to the corresponding incidence space. The resulting tensor belongs to $X_x$. This closed condition persists on the affine cone of $Y$ and over extensions. In a minimal representation the branch maps out of the incidences have full column rank, so their left inverses recover the vertex, padded with zeros, in $X_x$. Thus the #link(<section-norm>)[section norm formula] holds on $Y$ with the coefficients restricted to $product_x X_x$. Their absolute values are one for nonzero restrictions and zero otherwise. For the upper bound a vanishing coefficient stays zero and an integral evaluation has absolute value at most one. Generic vertices give the reverse bound. In all sufficiently large degrees the restrictions of forms give all sections by Serre vanishing.

*Dimensions in each degree.* For a cone $X_x$ let $m_x (bold(lambda)_(partial x))$ be the multiplicity of the indicated tuple of Schur modules in the span of the $N$th powers of its elements. In the span $S_N (Y)$ of the powers from $Y$, the joint component of #result("15.1") has dimension
$ d_(bold(lambda))=product_x m_x (bold(lambda)_(partial x)). $ <network-multiplicity>

Indeed the vertex span is invariant under the incidence groups. In Schur–Weyl coordinates its multiplicity space lies in
$ (H_x^(⊗ N) ⊗ limits(⨂)_(e in partial x) [lambda_e])^(frak(S)_N), $
where brackets denote the Specht module. The global span is the contraction of the tensor product of the vertex spans. Identity pairings match equal shapes and contract their Schur factors by perfect duality, leaving contraction of these multiplicity spaces along the Specht factors. Take real orthogonal models for the latter. Each resulting vector belongs to the stated joint component since the subtree map across each cut intertwines the slot permutations.

For fixed shapes this last contraction is injective. In the inner product of two outputs, sum first over the physical slots at a leaf. The resulting operator on its Specht factor commutes with permutations, hence is scalar, with trace the inner product of the two leaf vectors. Remove that leaf and repeat. Thus inner products of pure inputs are multiplied by $product_e (dim [lambda_e])^(-1)$, giving the #link(<network-multiplicity>)[dimension formula].

*Limit law.* Put $r=dim Y$, $D_N=dim S_N (Y) ∼ (deg Y) N^r\/r!$, and write $mu$ for the complex probability on $Y$. We claim that the mean projector onto $Z^(⊗ N)$ differs from $I_(S_N (Y))\/D_N$ by a quantity tending to zero in trace norm. First integrate only over a compact subset $K$ of the smooth locus, obtaining $A_N$. For unit representatives $z$ of points of $K$,
$ integral_Y abs(⟨ z,y ⟩)^(2N) dif mu(y) ∼ frac(r!, (deg Y) N^r) $
uniformly. In affine coordinates at $z$, write $Y$ locally as a graph over its orthonormal tangent coordinates $u$. The integrand is $(1+norm(u)^2+O(norm(u)^4))^(-N)$ and the volume density at zero is $r!\/((deg Y) pi^r)$ by the projective degree formula #citekey("BL"). Rescale by $sqrt(N)$ and integrate the limiting Gaussian. Compactness gives uniform graph bounds and exponential decay off these neighborhoods.

Thus $D_N "tr"(A_N^2)<=mu(K)+o(1)$ by integrating the squared overlaps. Cauchy–Schwarz bounds the squared trace norm of $A_N-I\/D_N$ by $1-mu(K)+o(1)$. The omitted part has trace norm $1-mu(K)$. Exhaustion proves the claim. The Schur–Weyl concentration in #result("15.1") now gives
$ sum_(bold(lambda)) frac(d_(bold(lambda)),D_N) delta_(bold(lambda)\/N) arrow.r "law"(Lambda(Z)). $

Each occurring tuple lies after normalization in $Sigma_Y$ by #citekey("BFG"), Theorem 2.4, applied at every vertex. Conversely each rational point of that polytope occurs in some degree by the same criterion and the #link(<network-multiplicity>)[product formula]. Take a common multiple of the local degrees, raising the polynomial tests to powers. Every further multiple still works. Its probability there is at least $1\/D_N$, so the exponential concentration excludes points outside the compact image of the spectra on $Y$. That image is the support by density of the smooth locus. Rational density proves the equality.

*The metrics.* At the generic vertices the cost functions of #result("16.1") are zero on the local moment polytopes and infinite elsewhere. The proof of #result("6.11A") applies since a test survives precisely when nonzero somewhere on the cone, and generic incidence changes preserve genericity. This proves the relative entropy formula and identifies its optimizer with the tuple of #result("3.3"), including at zero entries by continuity. On $Sigma_Y$ the optimizer recovers the input, proving injectivity.

Finally in the joint decomposition a component contributes only counts dominated by its shapes, and always contributes its own shapes for a nonzero dual vector. For the latter property vary the incidence changes on both sides of each diagonal pairing. The coefficient at the shape inserts the word projection of #result("15.1"), whose two-sided span contains the shape projection. Thus vanishing of this coefficient annihilates the component. Consequently for every symmetric concave $g$ the coefficient norm $B_(g,N)$ in a dual joint basis has diagonal entries $exp(-N g(bold(lambda)\/N))$ with multiplicities $d_(bold(lambda))$. The limit law proves the relative spectrum assertion. The #link(<coefficient-derivative>)[coefficient variation] and the two-sided volume comparison of #result("I") apply verbatim with these probabilities and $eta_Y$. In the derivative formula #citekey("BGM") the normalization $1\/(N D_N)$ divides the measure by $deg Y$, as required.
]

#cor("16.5", [Identical Gauss values and different energies])[
Take two active spaces $CC^2$ and a passive space $CC^4$ with orthonormal basis $h_(i j)$, $i,j=1,2$. Consider the projective orbit closures of
$ A=sum_(i,j) h_(i j) ⊗ e_i ⊗ e_j, quad B=sum_i h_(i i) ⊗ e_i ⊗ e_i $
under the two active groups. All scalar values in #result("6.11B") agree. Yet the energies of the two restricted metrics relative to $phi_0$, multiplied by $s\/((w_1+w_2) deg Y)$, are $1\/3$ and $127\/360$, respectively.
]
#proof[
For $A$ the cone consists of products of two matrices of size two after grouping each active index with its matching passive index. For $B$ it consists of two independent slices of rank at most one, the other slices zero. In both cases all pairs of spectra occur. For $A$ take diagonal matrices. For $B$ use equal slice norms and vary independently the overlaps between the two left factors and between the two right factors. This proves agreement by #result("6.11B").

By #result("16.4") and #citekey("BE") it suffices to compute the mean entropy on either leg. For $A$ the Segre embedding gives product Fubini–Study probability since its form is the sum of the two pullbacks. Use the two-by-two mean in #result("H").

For $B$ use the #link(<network-multiplicity>)[joint dimensions]. In degree $N$ split off degree $l$ on the first slice. Since the slices are independent rank-one cones, the span on each active leg is
$ "Sym"^l CC^2 ⊗ "Sym"^(N-l) CC^2. $
The two legs give a tensor product. The block therefore has dimension $(l+1)^2 (N-l+1)^2$. On either leg the two-row shapes $(N-k,k)$ for $0<=k<=min(l,N-l)$ occur once each, with dimension $N-2k+1$, by the Clebsch–Gordan rule. Indeed multiplying the two sums of monomials in the diagonal characters gives precisely this decomposition.

Taking Riemann sums, $t=l\/N$ has limiting density $30 t^2 (1-t)^2$. Given $t$, the two smaller eigenvalues have independent limiting densities $(1-2x)\/(t(1-t))$ on $0<=x<=min(t,1-t)$. In particular the determinants $x(1-x)$ are positively correlated since their common conditional mean $t(1-t)\/2$ varies. Either smaller eigenvalue has density
$ (1-2x) integral_x^(1-x) 30 t(1-t) dif t=frac(5,2)(3(1-2x)^2-(1-2x)^4). $
Integrate the binary entropy against this density. By symmetry integrate $-x log x$ against the same polynomial from zero to one, giving $127\/360$.
]

// Sections 17 to 19. Partition rank and changes of tree.
#set page(header: running([Partition rank and tree comparisons],companion:true))
= Unrestricted partition rank <unrestricted>

#result("3.6") treats agreement at fixed positive weights. Minimizing over the weights can restore agreement even for a crossing family. The unrestricted rank problem allows a separate choice of cut for each summand. In characteristic zero #result("J") and #result("K") give
$ lim_N frac(1,N) log "pr"(T^(⊠ N))
 = min_(cal(T),w) Pi_(w,1)(T) $
at trivial valuation, with the minimum over tree topologies on the sites and nonnegative lengths of sum one. The same limit holds for border partition rank. In fixed format the set of possible limits is finite. For the four-site determinant the one-copy rank is three and the limit is $log 4$.

In residue characteristic zero the same minimization at scale $s$ gives the growth of the sum of Smith costs. One tree also suffices at each prescribed precision. The minimizing tree can change with the precision. For four sites #result("19.2") proves the result over every valued field when one split strictly improves the star rate.

Comparing different trees requires a separate argument. If the trees on the right admit a common cyclic order, then
$ Pi_(d,sum_j s_j)(T)<=sum_j Pi_(d^j,s_j)(T) quad "for every " T $
if and only if $d<=sum_j d^j$ on the pairs of sites. Here $d$ on the left can be any tree metric. The proof uses a weak monotonicity inequality for entropy targets on two resolutions of a four-way vertex (#result("19.3")).

The proofs for unrestricted rank use characteristic zero for representation theory and complex subspace estimates. The comparison results #result("L") and #result("M") use Gauss differentiation in every characteristic. The refinement in #result("19.7") assumes residue characteristic zero.

== Partition rank with crossing cuts

The obstruction in #result("3.6") concerns multiplicativity. The same interpolation still computes the growth rate of unrestricted partition rank in characteristic zero.

Take $k>=2$ sites indexed by $I$. Let $cal(E)$ be a nonempty family of nonempty proper subsets, satisfying the following condition. If $S,J in cal(E)$ overlap and neither contains the other, then
$ S without J, J without S in cal(E). $ <cut-differences> Use the cuts $S | (I without S)$ with $S in cal(E)$ and write $R_(cal(E))$ for partition rank using these cuts. Repeating a cut has no effect. For unrestricted partition rank take all nonempty proper subsets. The #link(<cut-differences>)[difference condition] also holds for every family of disjoint or nested sets, for all proper intervals in a linear order and for the singletons together with any collection of pairs.

Work at trivial valuation in characteristic zero and take $s=1$. For degree-$N$ forms use the matrix section norms of #result("3.6") and set
$ a_N (T)=max_(P(T)!=0) min_(S in cal(E)) (-log norm(P)_S). $
By the #link(<section-norm>)[section norm formula] each negative log norm is $N$ times the least surviving entropy on that cut. The maximum thus exists. Border partition rank uses the Zariski closures of the rank bounds over the algebraic closure.

#theorem("J", [Partition rank and simultaneous interpolation])[
For $T!=0$ in a fixed format,
$ log R_(cal(E))(T^(⊠ N))=a_N (T)+O(log(N+1)). $ <cross-comparison>
With $I_w$ the #link(<simplex-envelope>)[simultaneous interpolation], omitting cuts of weight zero,
$ lim_(N arrow.r infinity) frac(1,N) log R_(cal(E))(T^(⊠ N))
 =sup_(N>=1) frac(a_N (T),N)
 =min_(w_S>=0,sum w_S=1) I_w (T). $
In particular the unrestricted limit exists in every order in characteristic zero. The rate is invariant under field extension. The finite estimate and limit hold also for border partition rank.
]

For noncrossing cuts the equality of rates follows from #result("6.2"). For crossing cuts the projections in #result("15.1") need not commute. The issue is cancellation between summands of small ranks measured on different cuts. We first control such cancellations over the complex numbers.

== Subspaces on overlapping sets of indices

Take finite-dimensional complex Hilbert spaces $H_i$ and write $H_S=limits(⨂)_(i in S) H_i$. For $R subset.eq S$ write $X_R^S$ for extension of an operator by the identity on $H_(S without R)$. Use $1$ for identity operators and $P_U$ for orthogonal projection onto $U$. Inequalities are in the positive semidefinite order.

#lemma("17.1", [A bound for a sum of subspaces])[
For each nonempty proper subset $S$ fix $U_S subset.eq H_S$ of dimension $r_S$, zero for $S in.not cal(E)$. There are operators $0<=X_S<=1$ on $H_S$, also zero off $cal(E)$, with
$ "rank" X_S<=r_S+kappa_k sum_(S subset.neq J subset.neq I) r_J, $ <rank-certificate>
where $kappa_k$ depends only on $k$. For every nonempty $S subset.eq I$, putting $X_I=0$, one has
$ P_(U_S)<= X_S+2 sum_(emptyset != R subset.neq S) X_R^S, quad
 U_I:=sum_(emptyset != J subset.neq I) U_J ⊗ H_(I without J). $ <subspace-certificate>
All operators in the sum act on $H_S$.
]
#proof[
*The matrices.* Fix $t>0$. Choose positive semidefinite operators $C_S$ for nonempty proper $S$ with
$ C_i>=1+t P_(U_i), quad C_S>=t P_(U_S) quad (abs(S)>=2), $
using $i$ also for its singleton. Outside $cal(E)$ fix $C_i=1$ on singletons and $C_S=0$ otherwise, including $C_I=0$. For every $S$ set
$ B_S=sum_(pi " partition of " S) limits(⨂)_(J in pi) C_J, quad B_emptyset=1. $
For $abs(S)>=2$ put $A_S=B_S-C_S$ and set $A_i=1$. All $B_S,A_S$ dominate the identity by the partition into singletons. For every nonempty $R subset.neq S$,
$ B_R ⊗ B_(S without R)<=A_S, $
by retaining partitions respecting this split.

Put $c_S=M^(abs(S))$ with $M=2^(k+1)$. Minimize
$ sum_(emptyset != S subset.neq I) c_S (log det B_S-log det A_S). $
The terms are nonnegative. On a sublevel set, $C_i$ is bounded by its determinant bound. Induct on size. Once $A_S$ is bounded so is $det B_S$, hence $B_S$ and $C_S$. This gives a minimum.

For the moment set $X_S=A_S^(-1)-B_S^(-1)$. It is a positive contraction. For $R subset.neq S$ nonempty put
$ Y_(S R)="Tr"_(S without R) ((1⊗ B_(S without R)) X_S), $
where the partial trace is over the complementary factors in $S$. This operator is positive since we can split the factor $B_(S without R)$ into square roots on either side. For $R in cal(E)$ the derivative in $C_R$ under the trace pairing is
$ D_R=c_R B_R^(-1)-sum_(R subset.neq S) c_S Y_(S R)>=0. $ <partition-derivative>
Indeed varying $C_R$ by $D$ varies both $A_S,B_S$ by $D ⊗ B_(S without R)$ for strict supersets. Every positive increment is allowed. Moreover $D_R$ annihilates the range of the excess of $C_R$ above its lower constraint, since this excess may also be subtracted.

*Ranks.* We have $X_S=0$ outside $cal(E)$. For $R in cal(E)$ conjugate #link(<partition-derivative>)[the derivative] by $sqrt(B_R)$. This preserves nullity. On its kernel the subtracted positive operator is $c_R$ times the identity, so the kernel dimension is at most
$ sum_(R subset.neq S) frac(c_S,c_R) "tr"((B_R⊗ B_(S without R))X_S)
 <= sum_(R subset.neq S) frac(c_S,c_R) "rank" X_S, $
because $sqrt(A_S) X_S sqrt(A_S)<=1$. Thus the rank of the excess is bounded by this last sum. Since $"rank" X_R="rank"(B_R-A_R)$, downward induction proves the #link(<rank-certificate>)[rank bound], including the singletons.

*Separate coordinates for the partitions.* For nonempty $S$ let $G_S$ be an orthogonal direct sum of copies of $H_S$, one per partition. Use $G_emptyset=CC$. Define $L_S:G_S arrow.r H_S$ by summing the maps $limits(⨂)_(J in pi) sqrt(C_J)$ from the respective copies. Then $L_S L_S^*=B_S$. We identify $G_R ⊗ G_(S without R)$ isometrically with the summands whose partitions respect that split. There $L_S$ acts as $L_R⊗ L_(S without R)$.

For $abs(S)>=2$ remove the one-block summand to obtain $G_S^-$ and restrict the map to $L_S^-$. Thus $L_S^- (L_S^-)^*=A_S$. Consider the relation space
$ W_S=ker L_S ⊖ ker L_S^- $
with the smaller kernel embedded by zero. The compression of $P_(W_S)$ to $G_S^-$ is
$ (L_S^-)^* X_S L_S^-, $ <kernel-difference>
by subtracting the two kernel projections. On $G_R⊗ G_(S without R)$ for $R subset.neq S$ with $R in cal(E)$, the partial trace of the compression over the second space is therefore
$ L_R^* Y_(S R) L_R <= frac(c_R,c_S) L_R^* B_R^(-1) L_R <= 1\/M. $ <partial-traces>
Use #link(<partition-derivative>)[positivity of the derivative] and the fact that $L_R^* B_R^(-1)L_R$ is a projection.

*Angles.* Inside $G_T$, for each proper $S subset.neq T$ with $abs(S)>=2$ let $P_S$ project onto $W_S⊗ G_(T without S)$, acting by zero on partitions not respecting the split. These ranges span $ker L_T^-$. Indeed they lie in that kernel. Modulo their sum one can replace any block $S$ of size at least two by proper refinements. The projection of $W_S$ onto its one-block coordinate is onto because $L_S^-$ is onto. This leaves only the all-singleton summand, where $L_T$ is invertible.

For disjoint $S,J$ the projections commute. Altering a partition inside one set has no effect on compatibility with the other. For $S subset.neq J$ their ranges are orthogonal. On partitions respecting both splits one uses $W_S ⊗ G_(J without S) subset.eq ker L_J^-$.

If $S in.not cal(E)$, then $W_S$ is just the one-block summand. For overlapping incomparable $S,J$ this has zero projection onto partitions respecting the split at $J$. We can thus assume both sets belong to $cal(E)$. Write $A=S inter J$, $B=S without J$, $C=J without S$. These sets are nonempty. In particular $B,C in cal(E)$ by the #link(<cut-differences>)[difference condition]. Only partitions respecting the four parts $A,B,C,T without (S union J)$ contribute to the inner product. On the first three parts take orthonormal bases of $W_S,W_J$ and project them to $G_A⊗ G_B,G_A⊗ G_C$, obtaining lists $u_a,v_b$. Regard these vectors as matrices from their second index to their first. For coefficient vectors $x_a in G_C,y_b in G_B$,
$ abs(⟨ sum_a u_a ⊗ x_a,sum_b v_b ⊗ y_b ⟩)
 <= (sum_(a,b) norm(u_a overline(y_b))^2)^(1\/2) (sum_(a,b) norm(v_b overline(x_a))^2)^(1\/2). $
This is Cauchy–Schwarz in $a,b$ and the common index. Each sum is at most $1\/M$ times the squared norm of the corresponding coefficient list by the #link(<partial-traces>)[partial trace bounds] on $G_B,G_C$. Projecting the coefficients to compatible partitions can only shorten them, and the fourth part carries identities. Hence $norm(P_S P_J)<=1\/M$.

Set $P=sum_S P_S$. For each overlapping incomparable pair the cross term in $P^2$ is bounded below by $-(P_S+P_J)\/M$ by the inner product estimate. All other cross terms are nonnegative. Since there are fewer than $M\/2$ projections, $P^2>=P\/2$. On the span of the ranges this gives $P>=1\/2$, or
$ P_(ker L_T^-)<=2 sum_S P_S. $

*Returning to the original spaces.* Lift $z in H_T$ to the all-singleton summand by $y=(limits(⨂)_(i in T) C_i^(-1\/2)) z$. For $abs(T)>=2$ the squared norm of the projection of $y$ off $ker L_T^-$ is $⟨z,A_T^(-1)z⟩$, by the formula for the minimum-norm lift $(L_T^-)^* A_T^(-1)z$. The difference $norm(z)^2-norm(y)^2$ is bounded by the sum of the single-site forms $1-C_i^(-1)=X_i$ on $z$. Moreover
$ norm(P_S y)^2=⟨ z, (X_S ⊗ limits(⨂)_(i in T without S) C_i^(-1)) z ⟩<=⟨z,X_S^T z⟩ $
by #link(<kernel-difference>)[the compression formula]. We conclude
$ 1-A_T^(-1)<=2 sum_(emptyset != S subset.neq T) X_S^T, $
also true for a singleton. Add $X_T$ to obtain the corresponding bound on $1-B_T^(-1)$.

Finally let $t$ tend to infinity along a subsequence on which all the contractions $X_S$ and $B_S^(-1)$ converge. The rank bounds persist. For proper $T$ one has $B_T>=1$ and $B_T>=t P_(U_T)$. Thus $norm(B_T^(-1) P_(U_T))<=t^(-1\/2)$, by conjugating the second inequality by $B_T^(-1\/2)$. For $T=I$ the same holds on every $U_S ⊗ H_(I without S)$ by the partition with block $S$ and all other blocks singletons. It therefore holds on their sum. In each case the limit of $1-B_T^(-1)$ is a positive contraction acting as identity on $U_T$, so dominates $P_(U_T)$.
]

== From cut projections to the limit

#proof(of: [#result("J")])[
The conditions on counts are integer linear equations on the coefficients of forms. Thus $a_N$ is invariant under field extension, since evaluation on their common solution space is nonzero precisely when it is nonzero on some basis vector. Use complex spaces for the moment.

Put $X=T^(⊠ N)$ and $H_i=V_i^(⊗ N)$ for the original leg spaces $V_i$. The same slot permutation acts at all sites. Fix a polynomial bound $p=p(N)>=1$ such that on each subset of sites the sum of multiplicities of the irreducible modules is at most $p$, and a shape $lambda$ has dimension $f_lambda$ satisfying
$ p^(-1) exp(N H(lambda\/N))<= f_lambda <= exp(N H(lambda\/N)). $
Indeed the dimension of the commutant is polynomial by counting pairs of words up to permutation, and the dimension estimates are the tableau bounds of #result("5.4").

*The upper bound.* For one cut, the proof of #result("15.1") identifies the forms with $-log norm(P)_e>=t$ with the annihilator of the components of the symmetric power whose shape on that cut satisfies $N H(lambda\/N)<t$. For $t>a_N$ the intersection of all these spaces of forms annihilates $X$. Hence $X$ is a sum over the cuts of tensors in the corresponding low components. Each has rank on its own cut at most $p exp(t)$ by the dimension bound. Let $t$ decrease to $a_N$. This upper bound holds over the original field as well. The component projections are rational matrices, and membership in the sum is a linear system over the ground field.

*The high components.* For a threshold $a$ put $D=p^(k+2) (N+1)$ and for $1<=j<=k$ set
$ b_j=exp(a)\/(p D^(j-1)). $
For each $S in cal(E)$ let $W_S subset.eq H_S$ be the sum of the isotypic components of irreducible dimension below $b_(abs(S))$. Thus $dim W_S<=p b_(abs(S))$. Let $W=sum_(S in cal(E)) W_S ⊗ H_(I without S)$. For $a=a_N$ the orthogonal projection of $X$ onto $W^perp$ is nonzero. Indeed the representing vector of any form attaining $a_N$ lies in the high components on every cut by the one-cut statement, and pairs nontrivially with $X$. It is invariant under simultaneous slot permutations. We will use a bound for *any* $a$ and any unit vector $Z in W^perp$ invariant under these permutations.

Remove from $W_S$ the contributions already accounted for on smaller subsets. Put
$ V'_S=W_S inter (sum_(emptyset != R subset.neq S) W_R ⊗ H_(S without R))^perp. $
Here and in sums over proper subsets below, retain only $R in cal(E)$. These spaces yield the same sum $W$. Indeed the subspace in parentheses is invariant under simultaneous slot permutations on $S$, so its orthogonal projection preserves the isotypic sum $W_S$. Induct on subset size.

Write $rho_R$ for the reduced density matrix of $Z$ on $H_R$ and $"Tr"_(S without R)$ for partial trace over the indicated factors. For $R subset.neq S$ both in the family we have
$ rho_R <= frac(1-P_(W_R),b_(abs(R))), quad
 "Tr"_(S without R) P_(V'_S)<=frac(dim V'_S,b_(abs(R))) (1-P_(W_R)). $ <density-bounds>
The first bound applies to every $R in cal(E)$. Both operators commute with the permutations and vanish on $W_R$, so each nonzero eigenspace has dimension at least $b_(abs(R))$. Use the traces, one and $dim V'_S$ respectively.

*Excluding small ranks.* We claim the uniform distance bound
$ "dist"(Z,W + {Y:R_(cal(E))(Y)<=r})>=1-o(1) quad "for" quad r<b_k. $ <excluded-ranks>
Take any point in this sum. It belongs to a subspace
$ U_I=sum_(S in cal(E)) U_S ⊗ H_(I without S), quad V'_S subset.eq U_S, quad dim U_S<=dim V'_S+r. $
Use zero spaces at other proper subsets. Apply #result("17.1"). Its positive contractions $X_S$ vanish outside $cal(E)$. We claim that
$ l_S:="tr"((1-P_(W_S))X_S)\/b_(abs(S))=o(1) $
on every allowed subset.

Indeed, set $j=abs(S)$. By the rank bound,
$ "tr" X_S<=dim V'_S+r+O_k (p b_(j+1)). $
Compress the #link(<subspace-certificate>)[subspace inequality] to $V'_S$ and take traces. By the #link(<density-bounds>)[second partial trace bound],
$ dim V'_S <= "tr"(P_(V'_S) X_S)+2 dim V'_S sum_(emptyset != R subset.neq S) l_R. $
Since $V'_S subset.eq W_S$, subtraction gives
$ l_S<=frac(r,b_j)+O_k (p\/D)+2 p sum_(emptyset != R subset.neq S) l_R. $
As $r\/b_j<=1\/D$, induction gives $l_S=O_k (p^j\/D)=o(1)$. Applying the #link(<subspace-certificate>)[same inequality] on $Z$ gives
$ norm(P_(U_I) Z)^2<=2 sum_(S in cal(E)) "tr"(rho_S X_S)<=2 sum_(S in cal(E)) l_S=o(1), $
proving the #link(<excluded-ranks>)[distance bound].

Here the Euclidean and Zariski closures of the sum in that bound agree. It is a finite union of polynomial images by fixing the allocation of ranks, so is constructible by Chevalley's theorem. A Zariski dense open subset of an irreducible complex variety is dense in its Euclidean topology. Use $a=a_N$ and the normalized projection of $X$ off $W$. If $X$ had border partition rank below $b_k$, its normalized projection would belong to the #link(<excluded-ranks>)[excluded closure]. This proves #link(<cross-comparison>)[the comparison] since the thresholds differ from $exp(a_N)$ by polynomial factors.

For any field of characteristic zero embed the finitely generated subfield of entries into $CC$. The closure conditions transfer, since the ideals of the images above are kernels of polynomial substitutions defined over $QQ$, and kernels commute with field extension. The upper bound already descends by linear algebra.

*The limit.* For $P(T)!=0$ consider the vectors $(-log norm(P)_e\/N)_e$ in all positive degrees. They lie in a fixed box, and products of forms dominate degree-weighted averages by submultiplicativity of the norms. In particular $a_N$ is superadditive. On the closed convex hull of the vectors, the maximum of the smallest coordinate is therefore $sup_N a_N\/N$, by approximating mixtures by products. By minimax this is the minimum over probability weights $w$ of the support function of the hull, which is $I_w (T)$ by #result("3.6"). This proves the formula.
]

== A lower bound by marginal entropies

For $X$ a complex unit tensor let $h_e (X)$ be the entropy of the squared singular values at cut $e$, which may belong to any family as in #result("J").

#cor("17.2", [The lower quantum functionals])[
For any nonzero complex tensor $T$ the log rate of #result("J") is at least
$ min_w sup_g sum_(e in cal(E)) w_e h_e (g T\/norm(g T)_"F"), $
where $w$ ranges over probability weights on the allowed cuts and $g$ over invertible changes on the individual legs. In particular the ordinary partition rank of the $N$th power of the determinant tensor on $k$ sites is between $c k^N$ and $k^N$ for a constant $c>0$, where $k$ is the size of the determinant.
]
The inner supremum is the log of the lower quantum functional #citekey("BCF"), Definition 2.15, with natural logarithms. The case of the four-site determinant is discussed there in the introduction. Its one-copy partition rank is three by Lampert and Moshkovitz #citekey("LaM"), Theorem 3.

#proof[
*One tensor.* There is a constant $C$ depending only on $k$ such that if a tensor of partition rank $r$ on the allowed cuts approximates $X$ within Frobenius error $delta<1$, on some allowed cut the first $C r$ squared singular values of $X$ have total mass at least $(1-delta^2)\/C$. Indeed take the spaces $U_S$ of dimensions at most $r$ from a decomposition of the approximant, using zero outside $cal(E)$. The squared norm of the projection of $X$ onto their extended sum is at least $1-delta^2$. By #result("17.1") the operators have ranks $O_k (r)$, vanish outside the family and one has expectation at least $(1-delta^2)\/(2 abs(cal(E)))$ on $X$. Use the variational characterization of sums of the largest eigenvalues of the reduced density matrix.

*Powers.* At each cut the squared singular values on the power are product probabilities. For fixed $eta>0$, sets of size at most $exp(N(h_e (X)-eta))$ have mass tending to zero, by the law of large numbers for the information of a random letter. Hence the log rate is at least $min_e h_e (X)$. This applies to every normalized $g T$. It also applies to rational mixtures of their entropy vectors by taking a product with the corresponding multiplicities. This product is equivalent under local basis changes to a power of $T$, and entropies add. Take the closed convex hull and apply minimax.

For the determinant the nonzero squared singular values after normalization are equal at each cut, with count $binom(k,j)$ on a cut with $j$ indices on one side. Indeed the alternating sum splits across a cut by the subset of letters on one side, giving orthogonal rank-one blocks of equal norm. Apply the one-tensor estimate to the powers and use any singleton cut for the upper bound.
]

== Valued fields and crossing cuts

Keep the family of #result("J"). Write $T_N=T^(⊠ N)$ and let $C_s (T_N)$ denote the cost in #result("6.2") using these cuts, with unit exponents $xi_e$ and zero shifts. Use the same definitions of the matrix norms and $I_w$ at scale $s>0$, allowing valued extensions in the sup norms. For $b>=nu(T)$ set
$ R_N (b)=min_(nu(E)>N b) R_(cal(E))(T_N-E). $

#theorem("17.3", [Precision for crossing cuts])[
If the residue characteristic is zero, both limits
$ G(b)=lim_N frac(log R_N (b),N), quad P_s=lim_N frac(log C_s (T_N),N) $
exist for nonzero $T$. They are invariant under valued extension and satisfy
$ P_s=min_w s I_w (T)=sup_(b>=nu(T))(G(b)-s b), quad
 G(b)=inf_(s>0)(P_s+s b). $
The function $G$ is continuous, and $G(nu(T))$ is the ordinary log rate of #result("J") for the reduction of a primitive rescaling. In every characteristic the upper limit of the normalized log cost is at most $min_w s I_w (T)$.
]

#proof[
*Coefficient basis.* Use #result("6.7") at zero shifts. Write $d_(N,s)=d_(N,s)(0)$ for its #link(<weighted-rows>)[maximum] and $h_i=h_(B_i)$ for the log rank bounds of the chosen coefficient basis. Thus $log C_s (T_N)<=d_(N,s)+O(log(N+1))$ over every field.

The argument at the end of #result("J") gives $lim_N d_(N,s)\/N=min_w s I_w (T)$. Here the score vectors in the #link(<weighted-rows>)[maximum], divided by $N$, are bounded above. Their coordinates differ by at most $log dim V$ for $V$ the full tensor space, since the matrix costs at any two cuts differ by at most this constant. Thus vectors sufficiently far below the score of a minimum-order coordinate power can be discarded before taking the convex hull. This proves the upper bound over every field.

*Rational forms.* For the rest of the proof the residue characteristic is zero. All nonzero rationals are units. We can therefore take a rational basis by processing coefficient vectors in order of increasing $h_B$, keeping independent ones. It has the stated determinant property at every scale. For a nonzero rational form put $h(P)=min_(B:P[B]!=0) h_B$. Every vector of score less than $h_i$ is in the span of the earlier basis vectors. Thus $h(P_i)=h_i$. Set
$ a_N (b)=max_(P " rational", v(P(T))<=N b) h(P)
 =max_(i:v(P_i (T))<=N b) h_i. $
Indeed expand $P$ in the dual basis. Every form used has $h_i>=h(P)$ and some term must have order at most $N b$. The coordinate power makes these sets nonempty. We claim uniformly in $b$ that
$ log R_N (b)=a_N (b)+O(log(N+1)). $ <precision-comparison>
For the upper bound keep only the corresponding basis terms in $T_N$.

*Reduction of the projected tensor.* For the lower bound form $W$ as in #result("J") with threshold $a=a_N (b)$. All subspaces and orthogonal projections defining $W$ have rational matrices, using the word bases. We use those same matrices over the valued field. Put $Z=(1-P_W)T_N$. A maximizing rational form kills $W$, so $nu(Z)<=N b$. Divide $Z$ by an entry of minimum order and reduce. The result is a nonzero invariant vector orthogonal to $W$.

If $R_N (b)=r$, the reduced vector belongs to the #link(<excluded-ranks>)[closure] of the sum of $W$ and the locus of partition rank at most $r$. Indeed before reduction the rescaled $Z$ differs from a point of this sum by an array of strictly positive order. That point is integral even if its summands have denominators. Every rational polynomial vanishing on the sum therefore vanishes on the reduced vector. These equations define the geometric closure over every field of characteristic zero by the polynomial substitution argument of #result("J"). Embed the finitely generated field of the reduced entries into $CC$. The exclusion proved there gives the lower bound in #link(<precision-comparison>)[the comparison].

*Passage to rates.* Products of rational forms give superadditivity of $a_N (b)$. Hence $G(b)=sup_N a_N (b)\/N$. By the #link(<weighted-rows>)[basis formula],
$ d_(N,s)=sup_(b>=nu(T))(a_N (b)-s N b). $
Truncation of the Smith terms as in #result("6.5") gives $log C_s (T_N)>=log R_N (b)-s N b$ for every $b$. This proves the two identities for $P_s$, including existence. The rational formulas show extension invariance.

Finally $G$ is nondecreasing, bounded and concave, by multiplying tests at different budgets and approximating mixing proportions by rational ones from the feasible side. Continuity at the left endpoint will give the last identity by supporting lines. Rescale to $nu(T)=0$, translating budgets accordingly. At zero, the rational tests are exactly those nonzero on reduction, giving the stated ordinary rate.

After extension lift the field generated by the reduced entries to a trivially valued subfield. Lift a transcendence basis and use Hensel's lemma for the remaining finite separable extension. Thus $T=T_0+E$ with $T_0$ in this subfield and $nu(E)>=eta>0$. If $v(P(T))<=N b$ for $0<b<eta\/2$, the Taylor expansion gives a rational partial derivative $Q$ of order $l<=N b\/eta$ nonzero at $T_0$. We have
$ h(Q)>=h(P)-N H((l\/N,1-l\/N))-l log dim V. $
Indeed on each cut restriction to $N-l$ slots removes $l$ boxes from the possible diagrams by the branching argument in Section 14. A derivative contracts those slots and intertwines the remaining permutations. The entropy of the original list is at most the average of the retained and removed list entropies plus the entropy of the choice of list. Use the one-cut coefficient description from #result("15.1"). Consequently $h(Q)<=(N-l)G(0)$ gives right continuity as $b$ decreases to zero, concluding the proof.
]

== The corresponding Frobenius error

Over $CC$ normalize $norm(T)_"F"=1$. The same polynomial tests apply at the infinite place. For each nonzero form of degree $d>0$ $P$ put
$ tau_e (P)= -frac(1,d) log norm(P)_e, quad
 c_T (P)=frac(1,d) log frac(norm(P)_"sym",abs(P(T))). $
The first norm is the matrix section norm with the *trivial* valuation and scale one, just as in #result("J"). The second is the ordinary Hilbert norm of the symmetric multilinear form polarizing $P$. In this formula absolute value is complex modulus. Omit forms vanishing at $T$. Write $tau(P)=min_e tau_e (P)$ in this subsection.

#theorem("17.4", [Frobenius precision])[
Take $0<delta_N<1$ with $-log(1-delta_N^2)=o(N)$ and $-log delta_N\/N arrow.r a in [0,infinity)$. Let $r_N$ be the minimum partition rank on the allowed cuts within Frobenius distance $delta_N$ of $T^(⊠ N)$. Then
$ lim_N frac(log r_N,N) = lim_(b arrow.r a^+) sup_(d,P:c_T (P)<=b) tau(P). $
At $a=0$ this equals $min_e h_e (T)$ in the entropy notation of #result("17.2"). At $a>0$ one can take $b=a$ directly. As $a$ increases to infinity the rate tends to the exact log rate of #result("J").
]
For singleton cuts this gives a polynomial description of the infinite-place precision curve in #citekey("YG"), Theorem 1.2.

#proof[
Write $g(b)$ for the supremum with budget $b$. It is nonnegative by using the linear form of inner product with $T$. The unnormalized scores are superadditive under products by the section norm inequality. The unnormalized cost is subadditive because the polarization of a product is an orthogonal symmetrization. Thus $g$ is nondecreasing and concave by rational mixing as in #result("17.3"), and continuous for $b>0$. Its supremum is the exact log rate by #result("J").

For a number $u$, let $L_N (u)$ be the space of forms in degree $N$ having $tau(P)>=u$, together with zero. The norm of the projection of $T^(⊠ N)$ onto their representing vectors is
$ max_(0!=P in L_N (u)) frac(abs(P(T)),norm(P)_"sym"), $
with zero for an empty maximum. For $b>a$ and $u>g(b)$ it is at most $exp(-N b)$. The component left after removing this projection has partition rank at most $"poly"(N) exp(N u)$ by the low components in #result("J"). Thus the upper limit is at most the proposed value.

For the lower bound when $a>0$, fix a form with $c_T (P)<a$. Write $N=m d+l$, $0<=l<d$. Multiply its $m$th power by $l$ copies of the unit linear form above. The product has score at least $u_N=m d tau(P)\/N$ and evaluation divided by symmetric norm at least $exp(-m d c_T (P))$. Take the subspace $W$ in #result("J") with threshold $N u_N$. The projection off $W$ therefore has norm at least this ratio, exponentially larger than $delta_N$. After subtracting the component in $W$ and normalizing, the #link(<excluded-ranks>)[distance bound] rules out any approximant of rank less than $exp(N u_N)\/"poly"(N)$. Take the supremum and use left continuity at $a$.

Finally for $a=0$ use the one-tensor estimate of #result("17.2"). On cut $e$ the squared singular values are product probabilities. For every fixed $eta>0$, sets of at most $exp(N(h_e (T)-eta))$ words carry exponentially small mass, by exponential concentration of the bounded single-letter information on its support. This contradicts the estimate if the log rate drops below the minimum entropy. Conversely at a cut attaining this minimum, keeping the Schmidt terms with information at most $N(h_e (T)+eta)$ gives exponentially small squared error. This last construction also bounds $g(b)$ by the minimum entropy plus $eta$ for all sufficiently small $b>0$, by the positive-budget case. This identifies the right limit and finishes the proof.
]

*Exponentially small retained mass.* There is a complementary formula when $-log(1-delta_N^2)\/N arrow.r z>0$ is finite. Write $p_e$ for the squared singular values of $T$ on cut $e$. Then
$ lim_N frac(log r_N,N)=min_e min_(q:D(q||p_e)<=z) H(q). $
Indeed by the one-tensor estimate of #result("17.2"), on some cut $O_k (r_N)$ words capture mass at least $(1-delta_N^2)\/C$. Conversely retaining words on one cut suffices if they capture $1-delta_N^2$.

For $p=p_e$ a type $q$ has at most $exp(N H(q))$ words of individual probability $exp(-N(H(q)+D(q||p)))$. Some type must supply the required exponent, since there are polynomially many. On a convergent subsequence with fixed cut this forces $D(q||p)<=z$ in the limit and gives the lower bound $H(q)+D(q||p)-z$ on the log rate, also bounded below by zero. Move $q$ toward a point mass on a most probable letter. The cross entropy $H+D$ cannot increase. Stop at $D=z$ or at the point mass. The resulting entropy is at most the larger of these lower bounds. For the reverse inequality take $D<z$ and use the full approximating type on that cut. Its probability is $exp(-N D+o(N))$ by Stirling. Mix with $p$ and take limits to include equality.

For a shared label $T=sum_i sqrt(p_i)e_i^(⊗ k)$ with positive probabilities, the positive-budget rate of #result("17.4") is $max_(q:D(q||p)<=2a) H(q)$. For the upper bound retain the types with $D<=2a+eta$ and then decrease $eta$ to zero. For the lower bound project all legs to one common type with $D<2a$. The squared norm retained is $exp(-N D+o(N))$, so the relative error tends to zero. The normalized projection has uniform spectra of rank $exp(N H(q)+o(N))$ on every cut. Apply #result("17.2") as above and take limits.

== All cuts separating two specified sites <terminal-cuts>

Here is a crossing family accessible in every characteristic. Fix sites $A,C$ of a nonzero $k$-tensor $T$ and take *all* $2^(k-2)$ cuts separating them. For $k>=4$ this family contains crossing cuts. For $k>=5$ no orientation satisfies the #link(<cut-differences>)[difference condition]. Indeed choose three distinct sites $j$ outside the pair. Among the three cuts isolating ${A,j}$, two must be oriented toward the same terminal. Their chosen sides cross and their differences contain neither terminal.

Write $Z=T^(⊠ N)$. Contract each of its other $k-2$ grouped legs with an independent vector of Gauss variables of order zero. Call the resulting matrix $M_N$, with Smith list $alpha^(N)$. Over the ground field use sums of ranks charged on the allowed cuts, for exact decomposition and for an error of order greater than $N b$, $b>=nu(T)$. For the Smith cost use a sum of $rho_s (Y)=sum_j exp(-s alpha_j (Y))$ on the respective cut matrices, in an exact decomposition.

#theorem("17.5", [Contraction to two sites])[
For infinite residue field each cost lies between the corresponding quantity below and $2^(k-2)$ times that quantity. For finite residue field allow a further factor $O_T (N+1)$ in the upper bound.
$ "rank" M_N, quad
 abs({j:alpha_j^(N)<=N b}), quad rho_s (M_N). $
For the Smith cost take an infimum. The exact rank bounds include border rank over the algebraic closure.

The three normalized log costs converge, independently of valued extension. For the first and third the limits are the suprema of the normalized logs of the corresponding matrix quantities. For the precision problem the limit is
$ g(b)=sup_(N>=1) max_(p dot alpha^(N)<=N b) frac(H(p),N), $
using probabilities on the finite Smith entries. The Smith rate is $sup_(b>=nu(T))(g(b)-s b)$.
]

#proof[
*Lower bounds.* Every allowed cut places the two remaining sites on opposite sides, so contraction acts by integral maps on that matrix. Use subadditivity, or for precision use that an error of order greater than $N b$ leaves the Smith entries through $N b$ unchanged. In the border case the minors of every contraction vanish above the rank bound, a closed condition.

*Mixed derivatives.* Factor $M_N=U D V$ by Smith elimination over the Gauss field, with $U,V$ integral and $D$ diagonal on the finite directions. For each of the contracted sites differentiate once, with respect to the variable of the desired coordinate. The combined derivative is that entry of $Z$, without factorials. Apply the product rule to $(U D)V$. A term where the derivatives on a subset $J$ hit $U D$ and the rest hit $V$ factors across the cut with $A$ and $J$ together. Column $j$ of the differentiated $U D$ has order at least $alpha_j^(N)$ and the other factor is integral. Indeed these derivations preserve every lower order bound, as in #result("8.11"). This proves all three upper bounds over the Gauss field, discarding terms of order above the budget for precision.

*Descent.* The factors are obtained by pivoting at successive entries of minimum order. The product of the first $i$ pivots up to sign is an $i$-minor of $M_N$. The algorithm uses only divisions by these pivots. Hence the factors and their indicated derivatives are rational expressions with denominators products of these minors. Specialize the variables to integral scalars keeping the Gauss orders of the selected minors. All lower bounds persist since polynomial numerators cannot decrease in order.

To do so avoid the zeros of the product of the reduced minors, each first divided by a coefficient of least order. The total degree is at most $(k-2) r(r+1)\/2$ with $r="rank" M_N$. For infinite residue field this is possible immediately. Otherwise pass to a residue extension of cardinality greater than this degree, of degree $O_T (N+1)$. Lift a monic irreducible polynomial defining it. On the resulting algebra the minimum coefficient order in the power basis is multiplicative by reduction of primitive factors, so this gives a valued field with the specified residue extension.

Project each term to the coefficient of one in that basis. On each paired column and row expand the column in the basis and fold the corresponding multiplication coefficients into the row. They are integral. This repeats each direction at most the extension degree times without decreasing its lower order bound. It fixes $Z$ and preserves the error, proving descent.

*Limits.* Specializing the covectors to products on separate groups of copies shows that every Smith prefix of $M_(N+L)$ is at most that of $M_N ⊗ M_L$, by the Gauss rule for minors. In particular rank and $rho_s$ are supermultiplicative by #result("2.2"). The first and third limits follow, with finite exponential bounds from the format and the least order $N nu(T)$.

The uniform law on orders at most $N b$ proves the precision upper bound. For the reverse bound fix a block length $n$ and a law $p$ of mean order strictly below $n b$. Take $j$ such blocks and fewer than $n$ remaining copies. In the product Smith lists the words of counts $j p+O(1)$, using a minimum order on the remainder, give $exp(j H(p)+o(j))$ entries of orders at most $N(b-delta)$ for some $delta>0$, where $N$ is the total length. By the prefix comparison the average over that many first entries of $M_N$ is at most $N(b-delta)$. Since none is below $N nu(T)$, at least a fraction $delta\/(b-nu(T))$ lie at or below $N b$. Approach equality of the mean by mixing in a minimum entry. At $b=nu(T)$ use only minimum entries, whose entire multiplicity persists by the prefix inequality.

Finally the Gibbs formula on each finite Smith list and interchange of suprema give the claimed transform.
]

Thus a single matrix sequence detects these three rates without a choice of tree. The conclusion assumes the whole family of separating cuts. For example the product rule for derivatives can put any subset of the differentiated sites on the same side as $A$.

= An optimizing tree <optimizer>

== Reduction to a single tree

A family is *laminar* if any two members are disjoint or nested. Each such family of cuts is realized on a tree. Take a vertex for each member and one for $I$, join each proper member to the smallest strict superset and place each site at the smallest vertex set containing it.

For a laminar family the exact and valued rates are computed by the largest tree functional via #result("6.2") and #result("6.5") with unit exponents and zero shifts. The question is whether combining summands from incompatible trees can lower the rate.

#theorem("K", [A tree attaining the unrestricted rate])[
Let $cal(E)$ satisfy the #link(<cut-differences>)[difference condition]. Let $R$ denote any of the following log rates for a nonzero tensor, at a fixed budget when applicable.

+ Exact or border partition rank in characteristic zero (#result("J")).
+ Valuation error of order greater than $N b$ in residue characteristic zero, $b>=nu(T)$ (#result("17.3")).
+ Frobenius error over $CC$ with exponent $b$ as in #result("17.4").
+ In either precision problem, the transform
  $ P_(s,cal(E))=sup_b (R_(cal(E))(b)-s b), quad s>0. $ <cost-transform>
  In residue characteristic zero this is the growth rate for the sum of Smith costs.

Then
$ R_(cal(E))=min_(emptyset != cal(L) subset.eq cal(E), cal(L) " laminar") R_(cal(L)). $ <tree-min>
In particular for unrestricted partition rank in characteristic zero it suffices to minimize over the finitely many tree topologies. Both for #result("J") and for the Smith costs of #result("17.3") some minimizing weight in the interpolation formula is supported on noncrossing cuts.
]

In residue characteristic zero this gives two explicit formulas. Allow edge lengths zero by continuity. With the same range of $cal(L)$ as above,
$ P_(s,cal(E))=min_(cal(L)) min_(w_e>=0,sum_(e in cal(L))w_e=1) Pi_(w,s)(T), $
so the unrestricted Smith cost is obtained by the lattice minimum of #result("A"). Furthermore
$ G_(cal(E))(b)=min_(cal(L)) max_((p,c) in cal(P)_(T,cal(L)), c<=b) min_(e in cal(L)) H(p_e), $
with the finitely many tree polytopes of #result("3.3"). It is eventually equal to the exact rate. The tree may depend on the tensor and the budget. Interpolation at a prescribed crossing weight still has the obstruction in #result("3.6").

Two consequences for the exact rate follow at once. In a fixed format $rho$ takes only finitely many values determined by which of a finite list of integral polynomials vanish. Indeed apply #result("3.3") to each tree before minimizing in the lengths. Nonvanishing can only enlarge the polytope in that formula, so the sets where the rate exceeds a given bound are Zariski open. Also $exp(rho)$ is supermultiplicative and superadditive for full direct sums. This holds equally for $exp(P_s)$ in residue characteristic zero. Both are minima of functions which are multiplicative and additive by #result("A"), using continuity at zero lengths.

*A change of tree.* Over $QQ((t))$ with $v(t)=1$, take the product of four matrices on the indicated pairs of sites,
$ T=(I_2)_(12) ⊠ (I_2)_(34) ⊠ D_(13) ⊠ D_(24), quad D="diag"(1,t,t). $
Write $x=min(b\/2,2\/3)$ and $h=H((1-x,x\/2,x\/2))$. The unrestricted precision curve is
$ G(b)=2 min(log 2,h). $
Indeed on each tree use budget $x$ on each copy of $D$ and zero on the other factors. By #result("6.4") the entropy targets add. A matrix factor contributes its entropy on every edge separating its ends, by the matrix formula and the support description there. The singleton targets are $log 2+h$. The targets on $12|34$, $13|24$ and $14|23$ are respectively $2h$, $2 log 2$ and $2h+2 log 2$. This gives the lower bound by #result("6.5") and #result("K"). The first two pair cuts separately give the matching upper bounds by the matrix formula. If $h<log 2$ the first split is necessary, and if $h>log 2$ the second is necessary. They cross. The same example over arbitrary valued fields is treated after #result("19.2").

*Proof strategy.* We use two complexes. The first resolves the sum of the low components on different cuts by intersections indexed by laminar families. The second assembles a polynomial test from different high components, one for each of these families. We prove the assertion for the transform itself. Passing from separate budgets to the transform requires care since a supremum over budgets need not commute with a minimum over trees.

== Low components on many blocks

Write $R(b)$ for either precision curve. Both are bounded, concave and continuous on their closed half-lines, so
$ R(b)=inf_(s>0)(P_s+s b). $
Thus the #link(<tree-min>)[tree formula] for the #link(<cost-transform>)[transform] implies it for both precision curves, since two infima commute. This includes the exact case at trivial valuation. Normalize $nu(T)=0$ or $norm(T)_"F"=1$. Fix $s>0$.

One inequality is immediate by inclusion of the cuts. Suppose for a contradiction that
$ P_(s,cal(E))<r<r'<min_(cal(L)) P_(s,cal(L)). $
Choose $r<t_S<r'$ strictly decreasing under proper inclusion in $cal(E)$.

Fix a large block size $m$. Write $V=limits(⨂)_(i in I) H_i$ with $H_i$ now the $m$th power of the space at $i$. Set $u=T^(⊠ m)$ and $D=dim V$. At $S$ the isotypic components for permutations of the $m$ slots on $H_S$ give a decomposition of $V$, with identity on the other sites. The projections are rational, orthogonal over $CC$ and integral in residue characteristic zero. Give a component of irreducible dimension $f_lambda$ the weight
$ w_S (lambda)=frac(1,m)log f_lambda. $

For each nonempty laminar $cal(L)$ the projections commute. There is a simultaneous component $U$ with $u_U!=0$ and
$ w_S (lambda_S)>r'+s beta_U\/m quad (S in cal(L)), quad beta_U=-log norm(u_U), $ <high-anchor>
using the maximum absolute entry in the valued case. Indeed choose a budget $b$ with $R_(cal(L))(b)>r'+s b$, taking $b>0$ in the complex case. Choose $a$ strictly between $r'+s b$ and this rate. Discard all simultaneous components with every weight above $a$. The remainder has rank on this family at most $"poly"(m) exp(m a)$ by the multiplicity bound of #result("J"). For all large $m$ the discarded part must therefore have norm at least $exp(-m b)$, by the definition of the rates (use error $exp(-m b)$ in #result("17.4")). Only polynomially many components occur. Thus one discarded component has $beta_U<=m b+O(log m)$, as required.

Now use $n-q$ blocks with $0<=q<=D$ and add the weights. For $c in RR$ let $E_S (c)$ be the space where the total weight is at most $n t_S+s c\/m$. We often suppress $c$. On the factors in $S$ alone its dimension is at most
$ p(m)^(n-q) exp(m n t_S+s c), $
where $p$ bounds the sum of multiplicities at any cut and the number of simultaneous components for any laminar family. Take $m$ so large that $log p(m)<m(t_R-t_S)$ for all $R subset.neq S$ in the family. The next lemma uses complex Hilbert spaces. Its rational matrices also give exactness after base change in characteristic zero.

#lemma("18.1", [Relations among cuts])[
For all large $n$ and every $c$ the following augmented complex is exact. In degree $j>=0$ take
$ C_j=limits(⊕)_(cal(L) " laminar", abs(cal(L))=j+1) limits(⋂)_(S in cal(L)) E_S $
over subfamilies of $cal(E)$. The differential is the alternating sum of inclusions on deleting one set, in any fixed ordering, with augmentation $C_0 arrow.r sum_S E_S$ by addition. Every boundary has a lift of norm at most a constant times its norm, uniformly in $n,c$ with the Hilbert norms. Both assertions persist on taking vectors symmetric in the blocks.
]
#proof[
Write $F_S=E_S inter (sum_(emptyset != R subset.neq S) E_R)^perp$. Use subsets $R in cal(E)$ throughout. As in #result("J"), the $F_S$ give the same sum on any subfamily closed under taking smaller members of $cal(E)$. Their projections are orthogonal for strictly nested sets and commute for disjoint sets. For overlapping incomparable $S,J$,
$ norm(P_(F_S) P_(F_J))=o(1). $ <cross-angle>
Indeed regard $F_S$ on its own sites, omitting the identity on the rest. For $R=S without J in cal(E)$ by the #link(<cut-differences>)[difference condition], its projector traced onto $R$ vanishes on the low space there and commutes with the product of the slot permutation groups. Its norm is thus at most
$ p(m)^(n-q) exp(m n(t_S-t_R))=o(1) $
by dividing the trace bound by the least dimension on the remaining components. The factors $exp(s c)$ cancel. The same holds on $J without S$. Apply the Cauchy–Schwarz calculation of #result("17.1") to the common indices. As in that proof the sum of any subcollection of the $F_S$ projections is bounded below by $1\/2$ on the sum of their ranges.

This proves the norm assertion at the augmentation. Indeed the addition map times its adjoint is the sum of the $E_S$ projections, which dominates that of the $F_S$ projections.

Induct on the number of sets, removing a maximal set $S$. Denote the remaining family by $cal(B)$. We have
$ E_S inter sum_(J in cal(B)) E_J =
 sum_(J in cal(B), J " compatible with " S) (E_S inter E_J), $ <intersection-equality>
where compatible means nested or disjoint. To see this, project a vector on the left off the sum for the strict subsets of $S$. The removed part lies on the right because $P_(E_S)$ commutes with the projections for these subsets. The remainder is in $F_S inter sum_(J in cal(B)) F_J$. Subtract its orthogonal projection onto the sum of the intersections $F_S inter F_J$ for $J$ disjoint from $S$. The resulting vector is killed by each disjoint projection, since it commutes with $P_(F_S)$. It is killed also by those for strict subsets. All other projections are small by #link(<cross-angle>)[the overlap estimate], so the lower bound on their sum forces this vector to be zero.

The members of $cal(B)$ compatible with $S$ are closed under taking smaller members of $cal(E)$, since $S$ was maximal. Thus they satisfy the same difference condition. By induction their complex is exact, also after applying $P_(E_S)$, which commutes with their projections. Thus the complex on the intersections $E_J inter E_S$ is exact with augmentation onto the #link(<intersection-equality>)[displayed intersection]. This gives the induction step. In degree zero cancel the coordinate at $S$ by boundaries from pairs using that equality. In higher degrees the terms of a cycle containing $S$, after deleting $S$, form a cycle in the intersection complex, including the augmentation condition in degree zero. Fill it there and reinsert $S$ to cancel these terms by a boundary, with the appropriate sign. The remaining cycle is filled by induction on $cal(B)$. The empty family starts the induction. All these lifts have a uniform norm bound by induction. The extra projections have norm at most one, the differentials are bounded by the number of faces, and the number of steps depends only on the family. Finally average preimages over block permutations.
]

== Polynomial tests at all thresholds

Let $A={ell in V^*:ell(u)=0}$. Use the degree-$n$ Koszul complex on $A$, with term
$ K_q="Sym"^(n-q)(V^*) ⊗ ⋀^q A $
in chain degree $q$. The differential $d$ removes each exterior factor in turn and multiplies by that linear form, with alternating signs. Place a copy of $K_q$ at each laminar family including the empty one. Take as horizontal differential $partial$ the alternating sum of identity maps to larger families obtained by adjoining one cut, starting at the empty family. It commutes with $d$. Horizontal degree is the size of the family.

For each $c$ take the quotient at $cal(L)$ by forms annihilating
$ "Sym"^(n-q) V inter limits(⋂)_(S in cal(L)) E_S (c) $
in the polynomial factor, pairing forms with symmetric tensors. Write $pi_c$ for passage to the quotient. At the empty family change nothing. In a simultaneous basis at a nonempty family this keeps exactly the monomials $x^alpha$ whose polynomial exponents satisfy
$ Lambda(alpha):=max_(S in cal(L)) Lambda_S (alpha)<=c, quad
  Lambda_S (alpha)=frac(m,s)(w_S dot alpha-n t_S). $ <monomial-level>
Here each $w_S$ lists the weights in the basis. Both differentials descend, since multiplication by a variable cannot lower any weight and increasing the family only adds constraints. The quotient horizontal maps are dual to those in #result("18.1"), tensored with the exterior identity. Hence the quotient rows are exact in all positive horizontal degrees.

*Norms.* Let $N_0$ be the symmetric Hilbert norm or the maximum coefficient norm in integral coordinates, using fixed norms on exterior spaces and quotient norms after applying $pi_c$. In either setting choose an isometric basis adapted to the simultaneous components. In residue characteristic zero we can use rational bases, since all rational changes preserve the lattice. A horizontal cycle at positive degree in the quotient has a lift with $N_0$ increased by a bounded factor independent of $n,c$. Over $CC$ use equality of the positive singular values for a map and its adjoint in #result("18.1"). In the valued case split the rational maps in rational bases. Tensor with the exterior identity.

On nonempty families define
$ M(y)=sup_(c in RR) exp(-c) N_0 (pi_c y). $
For a vector supported on one polynomial monomial this multiplies $N_0$ by $exp(-Lambda(alpha))$. Use maxima over the finitely many families, or equivalently Hilbert sums in the complex case up to a bounded factor. Both $partial$ and $d$ are bounded for $M$ wherever defined. Indeed they are bounded on each quotient for $N_0$, since multiplication by a fixed linear form is bounded on symmetric powers. Constants may depend on the fixed $m$.

#lemma("18.2", [A simultaneous estimate for the horizontal maps])[
At every positive horizontal degree $j$, for each $y$ there is $v$ of degree $j-1$ such that
$ M(y-partial v)<=C M(partial y) $
with $C$ independent of $n$.
]
#proof[
Put $B=M(partial y)$. In the quotient at $c$ the distance of $pi_c y$ from a boundary is at most $C_0 B exp(c)$ for some $C_0>=1$. Indeed lift its differential with the uniform bound and subtract. Moreover for $c'<c$ every boundary at $c'$ lifts to a boundary at $c$ with cost at most $C_0$ in norm, increasing $C_0$ if needed. Take a bounded preimage at $c'$, lift it isometrically at $c$ and take its differential.

Use thresholds separated by a fixed $L$ with $C_0 exp(-L)<=1\/2$, starting below all levels and ending above all levels in the row. Construct compatible boundaries approximating $pi_c y$ with errors at most $K B exp(c)$, where $K=2 C_0 (1+C_0)$. Given the preceding boundary, choose the first approximation at $c$ as above. Its discrepancy at $c-L$ from the preceding choice is a boundary of norm at most
$ C_0 B exp(c)+K B exp(c-L). $
Lift and subtract the discrepancy. The new error is at most $K B exp(c)$ by the choice of $L$. The final boundary has the form $partial v$ in the full row. Intermediate thresholds cost at most another factor $exp(L)$, proving the lemma.
]

== Contractions on a laminar family

On each simultaneous component use $beta=-log norm(u_"component")$, replacing infinity by one common finite value above all finite values for the families. The $beta$ are nonnegative and can only increase under refinement. Give every coordinate in a component the same $beta_i=beta$. Define $N_1$ as $N_0$ with each polynomial monomial norm multiplied by $exp(-beta dot alpha)$. Use a weighted maximum in the valued case and a weighted orthogonal basis in the complex case. The norm is independent of the adapted isometric basis. At the empty family $N_1=N_0$. Both differentials are bounded for $N_1$. For $partial$ refine the simultaneous basis first and use the increase in $beta$. For $d$ use nonnegativity.

#lemma("18.3", [Contraction with two norm estimates])[
On every nonempty laminar family there are maps $H$ raising the chain degree by one and $Q$ supported in chain degree zero with $d H+H d=1-Q$ and
$ N_1 (H y)&<=B_n N_1 (y), quad M(Q y)<=B_n N_1 (y), \
 M(H y)&<=B_n max(M(y),N_1 (y)), quad B_n=exp(n log p(m)+o(n)). $
]
#proof[
Choose an adapted isometric basis with at most one nonzero coordinate of $u$ per component. Over the valuation ring do this by elimination using an entry of minimum order. Write $a_i=x_i (u)$, using as index zero the nonzero coordinate in the #link(<high-anchor>)[chosen high component]. Thus $m(w_(S,0)-t_S)\/s>beta_0$ for every member of the family. Use exterior generators $x_i$ for $a_i=0$ and $x_i\/a_i-x_0\/a_0$ for $a_i!=0$, $i>0$. Changes of exterior basis cost at most a constant.

For $a_i=0$ the exponent plus exterior occurrence of $i$ is preserved by $d$. On any part with such a count positive, choose the first such $i$. Divide by $x_i$ and wedge its generator on the left, taking zero if already present. This homotopy has anticommutator with $d$ equal to the identity. It decreases weights by a bounded amount. Put $Q=0$ here. The cost of this homotopy in each norm is polynomial in $n$, since removing one variable changes the symmetric monomial norm by at most $sqrt(n)$ and the change of $beta dot alpha$ is bounded.

*The grid.* On the remaining part put $y_i=x_i\/a_i$, so every exterior generator is $y_i-y_0$. There are at most $p(m)$ variables. The full complex on this part is the cellular chain complex of all integer unit cubes contained in
$ z_i>=0, quad sum_(i>0) z_i<=n, $
including their faces. Indeed $y^alpha$ with exterior index set $J$ corresponds to the cube with lower vertex $(alpha_i)_(i>0)$ and directions $J$. The omitted exponent is $alpha_0=n-abs(J)-sum_(i>0)alpha_i$. The opposite faces multiply the monomial by $y_i$ and $y_0$, giving the signed differential.

Contract the grid to the origin in $n$ stages. At stage $l$ send each original vertex $z$ to the coordinatewise floor of $(1-l\/n) z$, updating one coordinate at a time. Each map on chains takes the image cube, or zero for a collapsed direction. For each update sweep the image cube in the changed direction, taking zero if that direction is already present or the sweep is degenerate. Orient from the new to the old position with the changed direction first. This gives a chain homotopy from identity to projection to the origin. Indeed in one coordinate the boundary of the interval is the difference of the endpoints, and the difference on an edge is the difference of the two endpoint sweeps. Tensoring with the unchanged coordinate maps gives the assertion with the exterior signs. All cubes stay in the grid since coordinates only decrease.

Here $Q$ is the projection to the origin, taking every vertex to the vertex with monomial $y_0^n$. Every visited cube is within bounded coordinate distance of the segment from the original lower vertex to zero. At a lower vertex the count $n-sum z_i$ differs from $alpha_0$ by at most $D$. Thus if an output exponent $gamma$ occurs in the homotopy on $alpha$, for some $0<=t<=1$ we have
$ gamma=(1-t) alpha+t n e_0+O(1). $
Choose $S$ attaining $Lambda(alpha)$ in #link(<monomial-level>)[the level formula]. Since $Lambda_S (n e_0)>n beta_0$, we obtain
$ Lambda(gamma)-beta dot gamma &>= Lambda_S (gamma)-beta dot gamma \
 &>= min(Lambda(alpha)-beta dot alpha,0)-O(1). $ <prism-inequality>

*Norm control.* In the $y$ coordinates, up to a constant for exterior factors,
$ N_1 (y^alpha)=N_0 (x^alpha), quad M(y^alpha)=exp(beta dot alpha-Lambda(alpha)) N_0 (x^alpha). $
The ordinary monomial norm is one in the valued case. Over $CC$ it is the inverse square root of a multinomial coefficient, between $p(m)^(-n\/2)$ and one, since only variables with nonzero evaluation occur here. The #link(<prism-inequality>)[inequality along the contraction] gives the asserted estimates term by term. For $Q$ use $Lambda(n e_0)>n beta_0$. There are polynomially many monomials and updates in $n$ for fixed $m$, the homotopy coefficients are integers of polynomial size, and each coordinate projection has norm at most one for both norms. Summation proves the bounds.
]

== Assembling one test

#proof(of: [#result("K")])[
Choose $ell in V^*$ with $ell(u)=1$ and norm one. Start with $y_0=ell^n$ on the empty family. We subtract a polynomial vanishing at $u$ to make the restrictions to the single cuts small in the norm $M$. Write $h$ for the largest cardinality of a laminar subfamily.

*Increasing the size of the family.* With #result("18.3") on each summand set
$ y_j=H partial y_(j-1), quad e_j=d y_j-partial y_(j-1), quad 1<=j<=h. $
Here $y_j$ has both horizontal and chain degree $j$. With $e_0=0$, we have
$ e_j=-Q partial y_(j-1)-H partial e_(j-1), $
by commutation and $partial^2=0$. Starting from $N_1 (y_0)=1$, these identities give
$ N_1 (y_j)+N_1 (e_j)+M(e_j)<=exp(j n log p(m)+o(n)). $
Indeed use boundedness of $partial,d$ for $N_1$ in the defining equations, then the two estimates for $M$ in the last identity. Each step uses the exponential factor only once.

*Decreasing the size.* We have $partial y_h=0$. Descend from $j=h$ to one. By #result("18.2") choose $v_(j-1)$ with
$ M(y_j-partial v_(j-1))<=C M(partial y_j). $
Replace $y_(j-1)$ by $y_(j-1)-d v_(j-1)$. Its vertical boundary is unchanged, and its new horizontal differential is
$ d(y_j-partial v_(j-1))-e_j. $
Thus at the end, since $d$ is bounded for $M$, we have
$ F=ell^n-d v_0, quad F(u)=1, quad M(partial F)<=exp(h n log p(m)+o(n)). $ <witness-estimate>

*Selecting one level.* In the symmetric tensors on $n$ blocks let $W_c$ be the sum of the symmetric parts of $E_S (c)$. By #result("18.1") at the augmentation, restriction of $F$ to $W_c$ has norm at most
$ exp(c+h n log p(m)+o(n)), $
uniformly in $c$, using #link(<witness-estimate>)[the singleton estimates]. Indeed a vector in the sum lifts with bounded norm, using rational splittings in the valued case.

Use integer levels from below the least to above the greatest, hence $O(n)$ levels for fixed $m$. Decompose $F$ into the successive differences of its projections onto the increasing $W_c$ in dual coordinates. Over $CC$ use orthogonal projections. Over the valued field use a rational basis adapted to this flag and keep the dual coordinates belonging to each initial segment. For some constant $C>0$ independent of $n$, some difference $F_c$ satisfies
$ abs(F_c (u))>=1\/(C n), quad N_0 (F_c)<=exp(c+h n log p(m)+o(n)), quad F_c (W_(c-1))=0, $
since $F(u)=1$.

*Returning to the original slots.* Put $P(X)=F_c (X^(⊠ m))$ in degree $m n$. This does not increase $N_0$, by symmetrization over $CC$ and integral substitution in the valued case. At every cut $S$ the form kills all symmetric components with
$ m n H(lambda\/(m n))<=m n r+s(c-1). $
Indeed their irreducible dimension is at most $exp(m n r+s(c-1))$. Restrict to the product of $n$ copies of $frak(S)_m$. Each constituent has product of irreducible dimensions no greater than this bound, so has total weight at most $n r+s(c-1)\/m$. Thus the original symmetric component lies in $E_S (c-1)$ since $r<t_S$, and $F_c$ vanishes there.

Write $h(P)$ for the least surviving entropy times the degree, over all cuts in $cal(E)$, using the trivial valuation. The #link(<section-norm>)[coefficient description] in #result("J") now gives
$ frac(1,m n)(h(P)-s log frac(N_0 (P),abs(P(T))))>=r-frac(s h log p(m),m)-o(1). $
The left side is bounded above by $P_(s,cal(E))$ by #result("17.4") in the complex case. In the valued case expand $P$ in a rational basis of the space of forms of score at least $h(P)$, extending it to a rational basis of all forms. Each coefficient has absolute value at most $N_0 (P)$. Hence some rational basis form has evaluation order at most $log(N_0 (P)\/abs(P(T)))$, giving the same upper bound by #result("17.3"). Take $n$ to infinity, then $m$ to infinity. This contradicts the choice of $r$ and proves #link(<tree-min>)[the formula].
]

= Changing the tree <comparisons>

== Resolving a vertex with four branches

First take four sites. Use all four singleton cuts and a subset $F$ of the three splits into pairs. Let $R_F (X;t)$ be the minimum sum of ranks with error of order greater than $t$. Write $R_F (N,b)=R_F (T^(⊠ N);N b)$, with subscript $0$ for no pair split and $i$ for just one. Thus $R_0$ is slice rank at the prescribed precision.

#lemma("19.1", [Separating the three pair terms])[
Suppose
$ X_(12)+X_(13)+X_(14)+sum_(a=1)^4 Y_a=E, quad nu(E)>t, $
where $X_(1 j)$ has rank $r_(1 j)$ on the split $1 j$ and $Y_a$ has rank $l_a$ on singleton $a$. After a Gauss extension each $X_(1 j)$ is a sum of slices up to error of order greater than $t$, with at most
$ sum_a l_a + r_(12)+r_(13)+r_(14) $
slices. For $X_(12)$ one can place the additional slices on sites $1,4,3$ in the respective numbers $r_(12),r_(13),r_(14)$.
]
#proof[
Quotient each leg by the column space of the corresponding $Y_a$ on that leg. Use integral bases with integral inverses, possible by Smith reduction on any spanning matrix. Apply the same maps to the error. On lifting back, the discrepancy is covered by the discarded slices. Thus assume all $Y_a=0$.

Contract site two against independent Gauss variables $z$ of order zero. Denote the resulting three tensors by $A(z),B(z),C(z)$ in the displayed order of splits. On sites $1,4,3$ respectively they have ranks at most $r_(12),r_(13),r_(14)$. Over the rational function field take integral quotient maps $P_1,P_4,P_3$ killing the respective column spaces. Then
$ P_1 A(z)=0, quad P_3 P_4 A(z)=P_3 P_4 E(z). $

Partial differentiation in a Gauss variable does not decrease order by the coefficient formula for the Gauss valuation and the quotient rule. Differentiate the second identity and then apply $P_1$. Both terms involving derivatives of $P_3$ or $P_4$ on the left vanish by the first identity. The right side still has order greater than $t$. The derivatives of $A(z)$ are the original slices of $X_(12)$ at site two. Thus
$ nu(P_1 P_3 P_4 X_(12))>t. $
Lift this last error by integral sections. The difference is covered by the three kernels. Permuting the sites proves the other assertions.
]

For any two families $F,H$ this gives, after valued extension,
$ R_(F inter H)(X;t)<=4(R_F (X;t)+R_H (X;t)). $ <four-meet>
Indeed subtract the decompositions and replace every pair term in the first with split outside $H$ by the lemma. Use a common extension. At trivial valuation this is a linear comparison in the setting of Karam #citekey("Kar"), Theorem 1.9, with all singleton cuts available. Two different pair splits have discrete common refinement, whose terms are already allowed as slices. Over an infinite field at trivial valuation one can specialize the rational functions away from their poles.

*Four branches.* More generally take a tree with a vertex incident to four edges, with sites on all four branches and none at the vertex. Allow every cut of this tree and the additional splits in $F$ pairing the branches. Each single resolution is a tree. The same #link(<four-meet>)[comparison] holds, with all the original cuts retained.

Indeed the original cuts each have a side $J$ within one branch $a$. To remove these terms group the indices by branch. On branch $a$ quotient by the sum, over its cuts, of the column space on $J$ tensored with the full space of the rest of the branch. This kills all the original terms from the two decompositions. Use #result("19.1") on the quotient spaces. Lift the new slices to the four incident cuts. Every discrepancy from the initial quotients is a sum of terms in the discarded spaces, so on each original cut its rank is at most the sum of the two original ranks there. All splittings used to lift errors are integral.

The argument also allows charging the rank on each original cut $e$ a factor $exp(N a_e)$ for arbitrary real shifts $a_e$. For the extra splits use zero shifts. It suffices that three of the four incident edges have $a_e<=0$. Indeed contract the remaining branch in #result("19.1"), permuting the labels for each term to be separated. All the extra slices then go to edges where they cost at most one per rank. Repeated cuts, if any, use the least charge.

Use $R_F$ also for the four branches and the shifts just described. Write $G_0 (b)$ and $G_i (b)$ for the tree log rates with no extra split and one extra split respectively, as in #result("6.5") with unit exponents.

#theorem("19.2", [When a split is necessary])[
In either setting, for $T!=0$ over any valued field at $b>=nu(T)$ at most one of the three $G_i (b)$ is strictly below $G_0 (b)$. If there is such an $i$, then for every $F$, including all splits,
$ lim_N frac(log R_F (N,b),N)=cases(G_i (b) & i in F, G_0 (b) & i in.not F). $
At fixed $b$ the error in the normalized log rate is $O(1\/sqrt(N))$, improving to $O(log(N+1)\/N)$ under the hypotheses for general trees in #result("6.5").

The same dichotomy of limits holds for the corresponding sums of Smith costs at fixed $s>0$, with the strict inequality now between the corresponding log costs of #result("6.2").
]
#proof[
For incomparable families $F,H$ the intersection has at most one split. Thus #link(<four-meet>)[the comparison] and extension invariance for trees give
$ lim_N frac(1,N) log max(R_F (N,b),R_H (N,b))=G_(F inter H)(b), $
using $G_emptyset=G_0$. This proves uniqueness and the result for families omitting $i$ by comparison with the family having just $i$, with the empty family immediate. The finite estimates for these families follow by the strict gap and the same comparison.

*Keeping the rank on the necessary split.* Suppose $i in F$. Write $A=R_F (N,b)$ and $B=R_i (N,b)$. In an optimal decomposition for $A$ replace each pair term other than $i$ by terms on the original cuts, using the difference from an optimal decomposition for $B$ in #result("19.1"). This keeps rank at most $A$ on split $i$ with total charge on the original cuts at most $4(A+B)$. Charge the pair rank a factor $exp(N delta)$ for $delta>0$. The resulting cost on the tree with split $i$ is at most
$ exp(N delta) A+4(A+B). $ <keep-pair>

Put $g=G_i (b)$ and $g_0=G_0 (b)>g$. We may assume $g>=0$. If $g<0$, the additional split cannot be used at any cost below one, giving $g=g_0$. In the common targets of #result("6.4") at budget $b$ there is a vector with all shifted entropies at least $g$ and another with all original shifted entropies at least $g_0$ and pair entropy nonnegative. Indeed the projection forgetting the pair has the original support function, by setting the internal length to zero. Mixing the second vector into the first with proportion $delta\/g_0$ gives, with $a_i=0$ initially,
$ G_b (a+delta e_i)>=g+delta (1-g\/g_0), quad 0<delta<g_0. $
Apply #result("6.5") to #link(<keep-pair>)[the cost]. Its lower bound before normalization is $N G_b (a+delta e_i)-O(u_N)$ in logs, where $u_N=sqrt(N)$ or $log(N+1)$ as in the statement. The estimates there are uniform in bounded shifts. In the interior the decrease of budget costs a uniformly bounded slope by concavity and the uniform bounds on shifted entropies. At the endpoint use #result("8.6") or #result("6.2"). We also have $log B<=N g+O(u_N)$. Taking $delta=C u_N\/N$ for a sufficiently large constant $C$ forces $log A>=N g-O(u_N)$. Since $A<=B$, this proves the precision assertion.

*Smith costs.* Normalize $nu(T)=0$. Write $P_i,P_0$ for the tree log costs, the suprema of $G_i (b)-s b$ and $G_0 (b)-s b$. If $P_i<P_0$, there are budgets where $G_i<G_0$ and $G_i (b)-s b$ approaches $P_i$. Indeed at a maximizing budget with equality of the curves, move a little toward a maximizer for the original tree. Concavity makes the original expression strictly larger than $P_i$ there. At a maximizing budget for the original tree the gap is always strict. This also proves uniqueness of the improving split. Use the precision limits at these strict budgets and the lower bound on the cost by $exp(-s N b) R_F (N,b)$ from Smith truncation. The matching upper bounds follow by using the indicated trees.
]

If all three rates equal the original rate this argument alone gives no lower bound of that size for a combination of the splits. For four sites and zero shifts, #result("K") covers this case as well in residue characteristic zero.

*The change of split over a local field.* Take the four matrices after #result("K") over any valued field with $v(t)=1$, for instance $t=l$ over $QQ_l$. The common singleton target $log 2+h$ already exceeds the smaller pair bound whenever $h!=log 2$. The tree with the cheaper split attains the smaller bound by the same matrix calculation. Thus #result("19.2") gives $2 min(log 2,h)$ again for the unrestricted rate. At the unique budget where $h=log 2$, use monotonicity and continuity from the two sides.

== An entropy inequality for changing the tree

Keep the unresolved vertex with four branches. Fix a common target $(h,b)$ on its tree in the sense of #result("6.4"). Write $h_a$ for the target on the edge incident to branch $a$. For each resolution $i$ define
$ c_i (h,b)=max{u: ((h,u),b) in cal(D)_(T,i)}, $
the largest entropy on the new edge consistent with the same targets and budget. The maximum exists by the projection property used in #result("19.2") and compactness in #result("3.3"). Let $i(p)$ denote the partner of $p$ in the split $i$.

#theorem("19.3", [Weak monotonicity for tree resolutions])[
For any valued field, distinct resolutions $i,j$ and any branch $p$, set $a=i(p)$ and $d=j(p)$. Then
$ c_i (h,b)+c_j (h,b)>=h_a+h_d. $ <tree-weak>
Equivalently, write $Pi_i (w,t;s)$ for the largest value with original lengths $w$, new length $t$ and scale $s$. For nonnegative lengths, $t>=u>=0$ and positive scales,
$ Pi_i (w,t;s)+Pi_j (w',u;s') >= Pi_i (w+w'+u(e_a+e_d),t-u;s+s'). $ <tree-exchange>
Here $e_a,e_d$ are the length coordinates at the vertex. At $t=u$ the tree on the right is unresolved.
]

For $i=12|34$, $j=13|24$ this bounds the sum of capacities below by both $h_2+h_3$ and $h_1+h_4$. Compare weak monotonicity and strong subadditivity of von Neumann entropy for the marginals of a single pure state #citekey("CSW"), Section 5. Here the two maxima are taken on different trees. The assertion does not require simultaneous realization by a single state.

The metric inequality is sharp. For the size-$m$ diagonal on all sites the value is total tree length times $log m$. Both sides have the same total length. For general tensors take $t=u$ and $s=s'$. Dividing lengths and scale on the right by two gives a midpoint inequality. The new edge disappears and each of the two indicated incident lengths gains $t\/2$ above its average.

#proof[
*One of two inequalities.* We first prove
$ c_i (h,b)>=h_a quad "or" quad c_j (h,b)>=h_d. $
Otherwise charge the original cuts by shifts $-h_e$ and the extra edges by $-h_a,-h_d$ respectively. By #result("6.5") the original log rate is nonnegative, whereas each resolved rate is strictly negative. Subtract decompositions on these two resolutions. Use #result("19.1") as in #link(<four-meet>)[the comparison], contracting branch $p$. The pair ranks on $i,j$ go to the incident cuts $a,d$, respectively, at exactly their former charges. The third pair term is absent. This would give a strictly negative log rate on the original tree after extension, a contradiction.

*Balancing the differences.* Write $D_i=h_a-c_i$ and $D_j=h_d-c_j$. If their sum is positive assume by symmetry $D_j>=D_i$. Take the $N$th power of the tensor with targets and budget multiplied by $N$. Tensor it with a wire of size $m$ between a site in branch $p$ and one in branch $a$. Add $log m$ to the targets along its original path. On the new edge this wire contributes zero in resolution $i$ and $log m$ in resolution $j$. These changes of the capacities are exact by the Minkowski formula in #result("6.4"). Indeed the wire translates the target region by its path vector, with zero budget, and the $N$-fold sum of a convex region is its dilation. The differences become
$ N D_i+log m, quad N D_j-log m. $
Choose $log m=N(D_j-D_i)\/2+O(1)$. Both are then positive, contradicting the first step.

*Duality.* For fixed $h,b$ use the two maximizing extensions on the left in #link(<tree-exchange>)[the metric inequality]. The #link(<tree-weak>)[entropy inequality] gives
$ t c_i+u c_j >= (t-u)c_i+u(h_a+h_d). $
Maximizing over $h,b$ gives the assertion by #result("6.4"). Conversely the same support description and separation give
$ c_i (h,b)=inf_(w>=0,s>0) (Pi_i (w,1;s)-w dot h+s b). $
Indeed a separating functional at a larger new entropy must have positive coefficient there since the original target is feasible. Allow scale zero by a limit. Apply the metric inequality with $t=u=1$, evaluate its right side at the fixed target and take the two independent infima.
]

== A single entropy region for the three resolutions

Keep a vertex with four branches and no site at the vertex. We now show that the three target sets of #result("6.4") are projections of one set, after downward closure. This will lead to a finite test for comparing the values of *all tensors* on four sites.

We need a metric observation which holds for any number of sites. If one tree has no larger distances between the marked sites than a second tree, its value at a fixed scale is no larger either. Indeed the map from the marked sites of the second tree to those of the first extends nonexpansively to the remaining vertices. Add one vertex at a time. Its image must lie in closed balls centered at the previous images, of radii the original distances to the new vertex. These subtrees meet pairwise and hence have a common point. To see the latter fact, root the tree and take the furthest among the nearest points of these subtrees to the root.

Evaluate an optimal representation on the second tree at the images in the first tree. The integral vertices have nonpositive values. The edge matrices have values at most their original costs since $L_(w,s)$ is nondecreasing in $w$, using $L_(0,s)=-s alpha_1$. The contractions at the images are integral. The assertion follows from #result("A") including invariance under valued extension.

In particular for positive lengths, every maximizing target in #result("6.4") satisfies the triangle inequalities in the three entropies incident to any trivalent vertex with no site. Increase one length by $epsilon$ while decreasing the other two by $epsilon$. No distance increases. Evaluating at the old target gives the triangle inequality.

*The four-party entropy cone.* Write $h_1,dots,h_4$ for the incident entropies and $x_i$ for the three pair entropies, with $x_(a b)=x_(c d)$ for complementary pairs. Use the nonnegative cone cut out by
$ x_(a b)<=h_a+h_b, quad x_(p a)+x_(p d)>=h_a+h_d $ <four-entropy>
for distinct indices. This is the familiar closed entropy cone for three quantum systems and a purifying fourth #citekey("Pip") #citekey("HHR"). We recall its elementary description to make the comparison independent of any realization theorem.

The cone is generated by six Bell pairs, the four-party GHZ state and a four-party perfect tensor, using entropy vectors up to scale. A Bell pair on $a,b$ has one on the cuts separating its ends and zero elsewhere. The GHZ vector has every coordinate one. The perfect tensor has incident coordinates one and pair coordinates two, as for the state in #result("15.3"). Indeed put
$ z=sum_a h_a-sum_i x_i. $
Use coefficients $z_+$ on the GHZ vector, $(-z)_+\/2$ on the perfect tensor vector and
$ (h_a+h_b-x_(a b)-z_+)\/2 $
on the Bell pair $a,b$. These are nonnegative by #link(<four-entropy>)[the inequalities], using the second on the complementary pair when $z>0$. Summing recovers all seven coordinates.

#prop("19.4", [Simultaneous extension of the entropy targets])[
Form a region of $(h,x,b)$ using all original edge targets $h$, three additional coordinates $x_i$ and the budget $b$. Require
$ ((h,x_i),b) in cal(D)_(T,i) quad "for each resolution " i $
and #link(<four-entropy>)[the cone conditions] on the seven indicated coordinates. Use nonnegative entropy targets. For each resolution the support formula for $Pi_i$ in #result("6.4") is unchanged on restricting to this region.
]
#proof[
Take positive lengths and scale on one resolution $i$, and choose a maximizing target. Its new coordinate is $x_i=c_i (h,b)$, and the two new vertices give the triangle inequalities just proved. Write the other coordinates initially as $c_j (h,b)$ and $c_k (h,b)$. All three satisfy the second inequalities of #link(<four-entropy>)[the cone] by #result("19.3"). Replace each by
$ x_(a b)=min(c_(a b), h_a+h_b, h_c+h_d), $
where $c_(a b)$ denotes the capacity for the split $a b|c d$. This does not change $x_i$.

To verify the second inequalities survive, all three original capacities dominate $abs(h_a-h_b)$ for their indicated pairs. For $i$ this is the triangle inequality. If $i=12|34$, for instance, $c_(13)>=h_1+h_4-c_(12)>=h_1-h_3$, and likewise for the other differences. The four incident entropies themselves satisfy $h_a<=sum_(b!=a) h_b$ by the two triangles. Thus capping still leaves each pair coordinate at least the corresponding absolute differences. Now if $x_(12)$ was lowered to $h_1+h_2$, then $x_(13)>=h_3-h_1$ gives $x_(12)+x_(13)>=h_2+h_3$, and $x_(13)>=h_4-h_2$ gives the other required bound. Relabel for all other cases. Lowering a target preserves feasibility. This extends the optimizer. Take limits for zero lengths.
]

Equivalently, projecting the region onto any one resolution and allowing smaller entropies gives its entire nonnegative target region. This follows by separation as in #result("6.4"). The extension concerns entropy inequalities only. It imposes no common set of eigenvectors on the three resolutions.

== Seven tests for all tensors on four sites

For four labelled sites let $d$ denote the distances in a metric tree, allowing coincident sites, and $W(d)$ the length of their spanning subtree. Write $Pi_(d,s)$ for its largest local functional.

#theorem("L", [Comparison of tree values])[
For every nonzero four-site tensor $T$ over any valued field there is a closed convex set $cal(C)_T$ of tuples $(r,q,b)$, $r in RR_(>=0)^6$, $q>=0$, such that for all tree metrics $d$ and $s>0$,
$ Pi_(d,s)(T)=max_((r,q,b) in cal(C)_T) (sum_(a<c) r_(a c) d_(a c)+q W(d)-s b). $ <distance-support>

Consequently for tree metrics $d,d^1,dots,d^l$ and positive scales $s=sum_j s_j$, the comparison
$ Pi_(d,s)(T)<=sum_j Pi_(d^j,s_j)(T) quad "for every " T $
holds if and only if
$ d_(a c)<= sum_j d_(a c)^j quad (a<c), quad W(d)<=sum_j W(d^j). $
It suffices to test the six wires of size two and the size-two diagonal on all sites. For $l<=2$ the distance inequalities alone suffice.
]
#proof[
Suppress unmarked vertices of degree two, represent marked vertices by leaves at distance zero if necessary and resolve any remaining four-way vertex by a zero length. Thus the three binary resolutions with nonnegative lengths exhaust the metrics.

Use #result("19.4") on the four-leaf star. For the purpose of maximizing on any one resolution $i$, the perfect tensor generator in the #link(<four-entropy>)[entropy cone] can be dropped. Replace it by two disjoint Bell pairs, both crossing $i$. They give the same four singleton coordinates and the same value two on $i$. The other coordinates can only decrease, which preserves feasibility on the other resolutions.

Define $cal(C)_T$ by requiring that the sum of the six Bell vectors with coefficients $r_(a c)$ and the GHZ vector with coefficient $q$, at budget $b$, belong to the simultaneous region. This is a closed convex condition. The contributing edge lengths for a Bell pair sum to the distance of its ends. The GHZ vector uses every edge. This proves #link(<distance-support>)[the support formula].

Use a maximizer on the left as a trial on each term of the right to obtain sufficiency. Necessity follows by evaluating the wires and diagonal using #result("2.1"). For the last assertion, each of the three tours of the four labels has length at least $2W(d)$ since it crosses every edge at least twice. At least two tours give equality, since only one can cross the internal edge four times. For two metrics on the right take a common minimizing tour and apply the six distance inequalities along it.
]

Three metrics already require the seventh test. Give the left star four unit arms and take on the right each of the three single splits of length one. Every pair distance is two on both sides, while the widths are four and three in total. Conversely to isolate a single distance test, prescribe a length-one split on the left separating a chosen pair. On the right put both chosen labels at the center of a star with two unit arms carrying the other two labels. Only the chosen distance fails.

== Polygon coordinates for tree values

For any number $k>=3$ of labelled sites fix a cyclic order. A tree fits the order if every edge separates cyclic intervals. Equivalently one can draw it in a disk with its leaves at the ordered labels, adding zero edges to make labels into leaves. Indeed one can root the tree at a label and order the descendant branches by their successive intervals. A chord below joins two *labels*. Nonintersecting chords may share endpoints.

#theorem("M", [Comparison in a common cyclic order])[
For every nonzero tensor $T$ over any valued field and any fixed cyclic order, there is a collection of pairs $(r,b)$, independent of lengths and scale, with $r$ nonnegative weights on nonintersecting chords, such that on all trees fitting the order
$ Pi_(d,s)(T)=sup_((r,b)) (sum_(a<c) r_(a c)d_(a c)-s b). $ <polygon-support>

Let $d^1,dots,d^l$ fit a common cyclic order, and let $d$ be *any* tree metric on the labels. At positive scales $s=sum_j s_j$ one has
$ Pi_(d,s)(T)<=sum_j Pi_(d^j,s_j)(T) quad "for every " T $
if and only if $d_(a c)<=sum_j d_(a c)^j$ for each pair.
]

For example, take a common tree and at any number of four-way vertices allow two chosen resolutions independently. These trees fit one cyclic order. At each vertex order the branches so the omitted split pairs opposite branches, then read the boundary order of the resulting drawing.

The coordinates used in the proof are related to the planar trees and triangulations in the tropical positive Grassmannian of rank two #citekey("SW"), Section 5. We give the metric argument explicitly.

#lemma("19.5", [Convexity in every triangulation])[
Take a triangulation $D$ of the polygon of labels. The $2 k-3$ distances on its sides and diagonals are coordinates on the trees fitting the order. Their domain is the convex cone of nonnegative data satisfying the triangle inequalities on every face. In these coordinates and $s>0$, $Pi_(d,s)(T)$ is jointly convex.
]
#proof[
*Coordinates.* Replace each triangle by its tripod. Glue along the full paths corresponding to the common sides, matching the endpoints. The dual graph of triangles is a tree, so each gluing is along a single path and gives a tree. A split off the gluing path still cuts off an interval. On that path the intervals containing one endpoint in the two polygons join into a single interval. This proves existence, with degenerate lengths also following by a limit.

For four labels $a,b,c,p$ in this order the distances satisfy the tropical Ptolemy identity
$ d_(a c)+d_(b p)=max(d_(a b)+d_(c p),d_(a p)+d_(b c)). $ <tropical-ptolemy>
Indeed the split pairing opposite labels cannot occur. Thus changing the diagonal determines the new length. Triangulations are connected by flips, as one can successively increase the number of diagonals incident to a fixed vertex until obtaining a fan. Every chord occurs in a triangulation. This proves uniqueness and continuity of all distances.

For each trivalent tree fitting the order the coordinate map on its lengths is linear and invertible. There are $2 k-3$ lengths and they are determined by the distances. For instance an internal length is half the difference of the larger and smaller four-point sums using one leaf in each branch at its ends. A pendant length follows from the three-point formula. The resulting cones meet along common contractions. Indeed after collapsing zero edges the spanned metric tree is determined by its labelled distances. One may recover it successively by attaching each new leaf to the span so far, at a distance given by the minimum of its three-point pendant lengths over pairs of old labels. The distances to the old labels determine the attachment point.

*Changing a resolution.* Convexity within one cone follows from #result("6.4"). An interior wall between two maximal cones contracts one internal edge, giving four branches in cyclic order. The two resolutions are the two interval splits. Of the two pairs of opposite branches at most one pair can be joined by a chord of $D$, since chords joining both pairs would intersect.

Add data from the two cones. Keep the difference of their internal lengths on the longer resolution. Add the smaller length to both edges of the opposite pair joined by a chord of $D$, choosing either pair if neither is joined. This is exactly the operation on the right in #result("19.3"). It preserves the sum of distances in $D$. Indeed, for the cancelled portions a path between adjacent branches crosses one of the splits, and a path between opposite branches crosses both. Only the distances across the unchosen opposite pair decrease. By uniqueness this gives the tree of the sum of the coordinates. The metric inequality of #result("19.3") gives subadditivity across the wall, hence convexity by joint homogeneity in distances and scale.

It follows that the restriction to a segment crossing walls one at a time is locally convex, hence convex. Approximate arbitrary segments by such segments in the interior of the cone and use continuity.
]

== From entropy targets to chord weights

#proof(of: [#result("M")])[
*One supporting function.* First take a positive trivalent tree fitting the order. Choose a maximizing target $(h,b)$ in #result("6.4"). At each internal vertex the three entropies are side lengths of a triangle by the metric observation before #result("19.4"). Assign nonnegative weights to paths through the tree so that the load on edge $e$ is $h_e$, with no interleaving endpoints on the circle.

To see this, first use rational entropies and multiply by a common even multiple of their denominators. Draw parallel strands along each edge in the required number. At a vertex with incident numbers $x,y,z$ connect $(x+y-z)\/2$ strands between the first two edges, and similarly for the other two pairs. Connect consecutive strands at the corresponding corners in the disk, with no intersections. No strand can close in a tree without turning back. Thus the resulting leaf paths give the required weights after division. Approximate real data by rational ones in the cone defined by the triangle inequalities, and take a convergent subsequence of the bounded path weights. The condition of no interleaving is closed.

Call the resulting weights $r_(a c)$. Their chords extend to a triangulation. We have
$ sum_e w_e h_e=sum_(a<c) r_(a c) d_(a c). $
Thus the expression in #link(<polygon-support>)[the supremum] is linear in these polygon coordinates and the scale. It supports the value locally because the same target remains feasible as the lengths and scale vary within this topology. By #result("19.5") it supports the value on the entire cone. Take all such supports. At zero lengths approximate by positive trivalent trees of one topology. The chord weights are bounded by the singleton log dimensions and the maximizing budgets by #result("3.3"), so equality extends by taking limits.

*An intermediate tree.* Put $D=sum_j d^j$ and suppose $d<=D$ entrywise. We claim that there is a tree fitting the common cyclic order with distances $d'$ satisfying
$ d<=d'<=D. $
Consider nonnegative combinations of interval split distances between these bounds, and minimize the sum of all pair distances. This is feasible using $D$ and compact since each split has a separated pair. Write $Z$ for a minimizer.

Suppose two splits with positive coefficients cross, giving four nonempty successive intervals $A,B,C,E$. The splits are $A B|C E$ and $B C|E A$, writing adjacent letters for unions. Subtract the same small amount from both and add it on the two cuts separating $A$ and $C$ respectively from the rest. This lowers just the distances between $B$ and $E$, by twice that amount. The alternative change with $B,E$ lowers just those between $A$ and $C$. Thus there must be tight pairs $a,c$ and $b,e$ across both opposite pairs of intervals.

Every interval split contributes to $Z_(a c)+Z_(b e)$ at least as much as to either other pairing. The two crossing splits together give strict inequality against both. Since the two terms on the left are tight and $Z>=d$, this gives
$ d_(a c)+d_(b e)>max(d_(a b)+d_(c e),d_(a e)+d_(b c)), $
contradicting the four-point condition for $d$. Hence the positive splits do not cross. Orient them away from one site to obtain a laminar family and use the corresponding tree for $d'$.

Finally apply the nonexpansive comparison to $d<=d'$ and the nonnegative chord formula to $d'<=D$, splitting the scale as stated. Necessity follows from the wires.
]

The common order matters even for two trees on the right. On five sites take unit lengths on splits $12,34$ for the first tree and $13,24$ for the second, with all other lengths zero. In each tree label five is at the center. The sums of distances are at least two on every pair. They dominate those of the five-leaf star with unit arms, but the widths sum to four and the star has width five. Its diagonal violates the comparison.

== The five-site cone at prescribed precision

The comparison for a single cut on the left and single cuts on the right has a further consequence without a cyclic order. Fix a budget $b>=nu(T)$ and put $x_S=x_(S^c)$ for the log rate at precision $b$ using just the cut $S$. If $alpha_j$ are the Smith orders of that flattening, then
$ x_S=max_(p:sum_j p_j alpha_j<=b) H(p), $
by the matrix formula and #result("6.5"). At trivial valuation this is the log flattening rank.

For five complex parties at trivial valuation Cohen #citekey("Coh"), Theorem 1, determines the cone of these log ranks. We use the combinatorial equivalence in that theorem between the eleven families of inequalities and the description by graphs. We show why the same cone occurs over an arbitrary valued field at every budget.

#theorem("19.6", [Five-site precision vectors])[
On five sites the vector $(x_S)_S$ is a coordinatewise maximum of at most fifteen cut functions of graphs with nonnegative edge weights. Each graph cut function sums the weights of edges separated by the cut. Conversely, at fixed field and fixed $b>=0$, the closed cone generated by the precision vectors of primitive tensors of arbitrary formats consists of all such maxima.

In particular, for fixed $b>=0$ and nonnegative $lambda_J$, the inequality
$ x_S<=sum_J lambda_J x_J $
holds on all primitive tensors if and only if every pair separated by $S$ is separated by cuts $J$ of total weight at least one.
]

#proof[
*Fractional covers.* In any number of sites, let subsets $J$ of $I$ cover each site of $I$ with total weight at least one. Then $x_I<=sum_J lambda_J x_J$. We give an argument even at finite powers.

For a tensor $X$ and threshold $t$ let $n_I (t)$ count the Smith orders at most $t$ on cut $I$. In integral Smith bases on the two sides, retain the $n_I (t)$ left vectors and reduce their span modulo the maximal ideal. This gives a subspace $U$ of the reduced tensor space on $I$ of dimension $n_I (t)$. For $J subset.eq I$ the column space of $U$ on $J$ has dimension at most $n_J (t)$. Indeed each retained vector is obtained by contracting $X$ on the complement of $I$ and dividing by a scalar of order at most $t$. Its contractions on $I without J$ are integral. In Smith coordinates on $J$, every entry beyond the retained directions therefore vanishes after reduction.

Order words lexicographically and take the possible leading words of elements of $U$. Their number is $n_I (t)$ by elimination. Their projections to $J$ are leading words of the corresponding contractions, obtained by fixing the complementary letters, hence number at most $n_J (t)$. For a uniform random leading word the sum of the weighted projection entropies dominates its entropy by the chain rule. Indeed each conditional entropy can only increase when conditioning on fewer preceding letters. This gives the desired inequality on logs for $n_I (t)>0$. Apply to $X=T^(⊠ N)$ and $t=N b$ and take limits.

*The two remaining families.* Label the sites $A,B,C,D,E$, using concatenation for subsets. All but (F9) and (F11) in #citekey("Coh"), Table I, are fractional covers after choosing sides. For (F4) cover $B C D E$ by $C D E$, $B D E$, $B C E$ with weights $1\/2$. For (F5) take all four triples of these sites with weight $1\/3$. For (F6) use $C D E$ with weight $2\/3$ and $B C,B D,B E$ with weights $1\/3$. The others use disjoint covers or the three unions of two blocks in a three-block partition, each with weight $1\/2$.

On the five-site star there is a feasible target at budget $b$ with
$ h_A+h_B>=x_(A B). $
Indeed keep just the arms $A,B$ of length one. Its metric dominates the unit split $A B$. Use the nonexpansive comparison before #result("19.4"), add $s b$ to each value and take the infimum over $s>0$. By the support formula of #result("6.4") and concavity in the budget this gives the maximum of $h_A+h_B$ at $b$, including the endpoint by compactness of the polynomial polytope. Set the other singleton targets to zero.

Group $D,E$ into one branch. By #result("19.3") applied at $p=C$,
$ x_(A C)+x_(B C)>=h_A+h_B>=x_(A B), $
giving (F9). For (F11) take $y$ to be the greatest target on $A E$ consistent with the same original targets and budget. The tree with $A E$ can be viewed as resolving the four branches $A,B,E,C D$, retaining the cut $C D$ with target zero. This extra cut makes no difference by projection. Thus
$ x_(B E)+y>=h_A+h_B. $
Now keep the target $y$ on $A E$. Resolve the four branches $A E,B,C,D$. The same inequality on these branches gives
$ x_(B C)+x_(B D)>=h_B+y. $
Here and above each conditional capacity is at most the unconstrained single-cut rate. Adding and using $x_A>=h_A$ proves
$ 2 x_(A B)<= x_A+x_(B C)+x_(B D)+x_(B E). $
This proves all eleven families. The graph description follows from the equivalence in #citekey("Coh").

*Realization and comparison.* For each graph replace weight $r$ by a wire of size $ceil(exp(N r))$ and multiply the wires. Take the full direct sum over the graphs. Each flattening has only zero finite Smith orders and its rank is the sum of the corresponding products of sizes. Divide the log rates by $N$ and take limits. This works over any field. The graph description defines a closed convex cone by the linear inequalities. Finally a cover of the separated pairs works on each graph, hence on their maximum. Testing one wire at a time gives necessity.
]

The comparison also applies to Smith costs with separate scales. Under the pair cover condition of #result("19.6"), for $s_J>0$ with $sum_J lambda_J s_J=s$ we have
$ L_(1,s)(M_S (T))<=sum_J lambda_J L_(1,s_J)(M_J (T)). $
Indeed rescale $T$ to be primitive. Subtract $s b$ at each budget and take suprema, using #result("6.5") and #result("6.2") for a single edge. The scale condition cancels the effect of rescaling. The pair cover condition is necessary by the same wire tests.

== One supporting entropy vector for all compatible cuts

Say that a cut is compatible with a tree if it crosses none of its positive edges. A tree $D'$ is compatible with $D$ if all its positive cuts are compatible with $D$. In the following result all the comparison trees may be chosen at once. Two of them can have crossing cuts.

A pure quantum entropy vector lists the von Neumann entropies on all subsets of the legs of a complex unit tensor. We use the closed convex cone generated by these vectors over all formats with the given labels. Write $D dot h=sum_e w_e h_(S_e)$ for the lengths and cuts of a tree.

#theorem("19.7", [A common support under refinement])[
Suppose the residue characteristic is zero. For every $T!=0$, tree $D$ and $s>0$ there are a vector $h$ in this cone and a real number $b$ such that
$ Pi_(D,s)(T)&=D dot h-s b, \
 Pi_(D',s')(T)&>=D' dot h-s' b $
for every tree $D'$ compatible with $D$ and every $s'>0$.
]
Thus any inequality $D dot h<=sum_j D^j dot h$ valid on pure states gives the comparison of tree values with scales adding up, provided every $D^j$ is compatible with $D$.

#proof[
At power $N$ use the finite group of slot permutations in #result("8.7"). It is split and its order is a unit. For any fixed tree consider the simultaneous isotypic components of $T_N=T^(⊠ N)$ on the positive cuts. With $f_lambda$ the irreducible dimensions one has
$ N Pi_(D,s)(T)
 = max_(Z!=0)(sum_e w_e log f_(lambda_e)-s nu(Z))+O(log(N+1)), $ <one-component>
where $Z$ runs over these components with shapes $lambda_e$. The lower bound with no error follows by using point masses in #result("8.7"). For the upper bound there are polynomially many components and each has rank at most $"poly"(N) f_(lambda_e)$ on the indicated cut, by the multiplicity estimate of #result("J"). Apply the rank bound and ordinary addition. For a tree of width zero take just $T_N$.

Choose a maximizing component $Z$ for $D$, divide by an entry of minimum order and reduce. Embed the field generated by the reduced entries over $QQ$ into $CC$ and normalize the result to a unit tensor $Y$. Let $h^(N)$ be its entropy vector divided by $N$ and $b_N=nu(Z)\/N$. On any cut, its reduced density operator commutes with slot permutations. Writing $p_lambda$ for the squared norms of the isotypic components of $Y$ on that cut gives
$ N h_S^(N)=sum_lambda p_lambda log f_lambda+O(log(N+1)). $
Indeed each block is scalar on the irreducible factor by Schur's lemma. The entropy of the block labels and the average entropy in the multiplicity spaces are both at most logarithmic. On the cuts of $D$ only the chosen shapes occur.

Now use the simultaneous decomposition of $Y$ for $D'$. For each nonzero component with projector $Q$, one has $nu(Q T_N)<=nu(Z)$. Indeed $Q$ has rational entries and commutes with the original projector by compatibility. The projection of the scaled $Z$ survives on reduction. Thus $nu(Q Z)=nu(Z)$ and the original projector is integral. Apply the lower bound of #link(<one-component>)[the component formula] to each such $Q T_N$, and average with the squared norms of the components of $Y$. The marginals give precisely the probabilities in the last display. It follows that
$ Pi_(D',s')(T)>=D' dot h^(N)-s' b_N-O(log(N+1)\/N), $
with equality up to this error for $D,s$. The vectors are bounded by the log dimensions of the original format and $b_N$ is bounded by the equality for $D,s$. A convergent subsequence works for every $D',s'$ since its choice involved only $D,s$.
]

== Testing refinements by shared labels

Represent all marks by leaves, appending zero edges as needed. Contract internal edges of length zero and suppress unmarked vertices of degree two. For a subset $A$ of at least two labels write $W_D (A)$ for the total length of its spanning tree.

#cor("19.8", [Vertices of degree at most five])[
In residue characteristic zero suppose the internal degrees of $D$ are at most five. Let each $D^j$ be compatible with $D$, and take positive scales $s=sum_j s_j$. Then
$ Pi_(D,s)(T)<=sum_j Pi_(D^j,s_j)(T) quad "for all " T $
holds exactly when
$ W_D (A)<=sum_j W_(D^j)(A) quad "for all " A. $
In particular for a five-leaf star on the left the trees on the right are arbitrary.
]
#proof[
For a subset $A$ write $delta_A (S)=1$ if $S$ separates two of its elements and zero otherwise. Then $D dot delta_A=W_D (A)$. The diagonal of size two on $A$ gives necessity.

For two leaves the assertion follows by the matrix formula and convexity. Otherwise work first at one internal vertex, grouping the sites by branch. A pure entropy cone vector on these branches is symmetric under complements, zero on the empty set and submodular by strong subadditivity #citekey("CSW"). There is a nonnegative combination of $delta_A$ on the branches with the same singleton coordinates and no larger value on any subset. One may add zero parties to reach five, since no positive term can use a party of singleton value zero.

Here is the finite verification. The cone of symmetric submodular functions on five labels vanishing at the empty set is the usual four-party outer cone after adjoining the purifying label. Taking one of the exchanged labels to be the purifier gives weak monotonicity. It has 76 extreme rays in eight orbits #citekey("Pip") #citekey("LW"). In the table the first two columns give singleton and lexicographically ordered pair coordinates as strings of digits. The last column lists sets for the required sum of cut functions, with repetitions indicated. Each representative satisfies submodularity with active rank fourteen in fifteen variables. This can be checked using the forty rows $h_(A i)+h_(A j)-h_A-h_(A i j)$ for $i<j$ and $A$ a subset of the other three of size at most one, using complements. The orbit sizes exhaust the count. No assumption on realization of the rays by states is needed.

#align(center)[#table(
 columns: (auto,auto,auto,auto), align: (center,center,right,left),
 inset: (x: 8pt, y: 2pt), stroke: (x: none, y: 0.35pt + rgb("#cdd9d9")),
 table.header([*Singletons*],[*Pairs*],[*Orbit*],[*Sets*]),
 [00011],[0011011110],[10],[45],
 [01111],[1111111111],[5],[2345],
 [01111],[1111222222],[5],[23, 45],
 [11111],[1111111111],[1],[12345],
 [11112],[2223223233],[5],[15, 25, 34],
 [11222],[2333333222],[10],[12, 34, 35, 45],
 [22233],[4433433334],[10],[12345 twice, 45],
 [23333],[5555444446],[30],[12345 twice, 23, 45])]

Apply this construction at each internal vertex to the vector of #result("19.7"). Across any internal edge the two lists of sets using the edge have equal total weight, the entropy on the edge. Match these lists by subdividing their weights. For each match join the two sets, removing the matched branch at each end. Equivalently contract the edge and use this list on the remaining incident branches, keeping also the sets that missed the edge. Each joined set uses at least one remaining branch on each side. Iterating gives a nonnegative sum $g$ of shared-label vectors on the leaves. On the original edges $g$ agrees with $h$. At a split of the branches at one vertex, the sets using that vertex contribute exactly its local cut sum. Every other set lies in one branch. Hence $g<=h$ on all compatible cuts, since each is an original cut or such a split. For the latter description, the spans of the two sides cannot share an edge and hence are disjoint or meet at one vertex.

We conclude $D dot h=D dot g<=sum_j D^j dot g<=sum_j D^j dot h$. Use #result("19.7") with the same budget on every term.
]

== Shared labels from linear subspaces

There is no restriction on the degree in the local step of #result("19.8") for the following class of set functions. Let $U_i$ be subspaces of a finite-dimensional vector space over any field, $U_S=sum_(i in S) U_i$, and write
$ l(S)=dim(U_S inter U_(S^c)). $

#lemma("19.9", [Preserving the singletons])[
There are subsets $A_1,dots,A_r$ of size at least two, with repetitions allowed, such that
$ g=sum_j delta_(A_j)<=l, quad g({i})=l({i}) " for every " i. $
One can take $r<=dim U_I$ where $I$ is the full label set.
]
#proof[
Replace $U_i$ by $U_i inter U_(I without {i})$. All the intersections in the formula for $l$ are unchanged. Indeed a vector common to the two sums gives a linear relation among the spaces and every component of the relation survives. Now each $U_i$ lies in the sum of the others.

If the spaces are nonzero in total, take a relation $sum_(i in B) v_i=0$, $0!=v_i in U_i$, of smallest support size $m$. Their span $L$ has dimension $m-1$, since a second independent relation on these vectors would eliminate an index. Each $U_i$ meets $L$ in dimension at most one. For $i in B$ expand in the basis omitting $v_i$. A two-dimensional intersection would supply a nonzero vector with one further coefficient zero, giving a shorter relation. For $i$ outside $B$ omit any one vector first, then use the same argument.

Take $A={i:U_i inter L!=0}$ and pass to the quotient by $L$. The drop of $l(S)$ is
$ dim(U_S inter L)+dim(U_(S^c) inter L)-dim L. $
The two intersections span $L$ since they contain the generating vectors between them. If $S$ splits $B$, the sum of the $v_i$ on one side is nonzero and belongs to both intersections. If $S$ splits $A$ but not $B$, one intersection is all of $L$ and the other is nonzero. Thus the drop is at least $delta_A (S)$ and is exactly this on singletons, since the images still lie in the sum of the other images. Induct in the quotient.
]

*Stabilizer tensors.* Fix a prime $p$ invertible in $O$. Over an algebraically closed valued extension choose a primitive $p$th root $zeta$. On site $i$ use the basis labelled by $x in FF_p^(n_i)$ and the operators
$ W_i (a,b)e_x=zeta^(b dot x) e_(x+a). $
In the direct sum of the local phase spaces take a maximal isotropic subspace $L$ for the sum of the forms $b dot c-d dot a$ on $(a,b),(c,d)$. A stabilizer tensor $T$ here is a primitive common eigenvector of the products of the $W_i$ specified by $L$. The products commute. Compare the entropy formula of Gross and Walter #citekey("GW").

#cor("19.10", [Stabilizer tensors on arbitrary refinements])[
For a tree $D$ of any degree and trees $D^j$ compatible with it, the comparison of #result("19.8") holds on all these stabilizer tensors exactly when its shared-label inequalities hold. Here $p$ need only be a unit.
]
#proof[
For $S subset.eq I$ put $n_S=sum_(i in S) n_i$, $L_S$ the part of $L$ supported on $S$, and $h_S=n_S-dim L_S$. Then $2 h_S$ is the function in #result("19.9") for the images of the dual coordinate spaces in $L^*$. Indeed the projection of $L$ on $S$ is the symplectic orthogonal of $L_S$ there, and $dim L=n_I$.

The image of the flattening on $S$ lies in the corresponding common eigenspace of $L_S$, of dimension $p^(h_S)$. There are $p^(dim L_S)$ possible eigenspaces, permuted transitively by the phase space operators. Indeed conjugation changes the eigenvalues on a basis by every list of $p$th roots. Each eigenspace is irreducible under the projection of $L$. To see this, the operators on $S$ labelled by all phase space vectors form a basis of the matrix algebra by Fourier inversion. The commutant of the projection is therefore spanned by those labelled by $L_S$, acting as scalars on each eigenspace. An endomorphism commuting on one eigenspace can be extended by zero on the others. Semisimplicity proves the assertion.

Absorb the inverse eigenvalues at one site. The resulting tuples generate a finite group of order a power of $p$, since shifts and diagonal phases commute up to $p$th roots and all eigenvalues have order a power of $p$. This group fixes $T$ and acts irreducibly on each cut image. Thus #result("8.7") gives $Pi_(D,s)(T)=(log p) D dot h$ on every tree. Apply #result("19.9") at each vertex, using the sums of subspaces on the respective branches. Give each set weight one half and join the lists as in #result("19.8"). Conversely a shared label of size $p$ is a stabilizer tensor. Use common shifts on its sites, phases summing to zero there and fixed basis vectors elsewhere.
]

#heading(level:1,numbering:none)[Questions left by the correspondence] <questions>

The noncrossing criterion concerns equality in every format. The construction of a height concerns a single tensor. These two levels suggest different questions about which measurements are sufficient.

== When do the local rules determine the height?

The main open question is uniqueness at a junction. By #result("7.10") one can test it using a common edge dimension and semistable reductions at every internal vertex. On a star, one test uses only the domain of the height. Fix the number of leaves and the residue characteristic. For a semistable tensor of equal local dimension over a trivially valued field, the uniform tuple has height zero. Must every choice of local functional keep that point at finite cost in the limiting filtered experiment?

#result("7.10A") makes this question precise. A positive answer even in the restricted test there would give uniqueness on those stars. The binary tripod calculation of #result("6.14") recovers the largest value from a family of measurements. It does not decide whether each individual measurement already equals that value.

== What can be computed from finitely many tests?

#result("6.19") gives a finite presentation for a fixed tree and format. An explicit list can be much harder to obtain than the formula for the value. For binary tripods the five orders in #result("6.12") suffice. A concrete next case is to exhibit a list for three ternary legs and to determine which orders are indispensable. Any such list must detect the variation in #result("6.15") even though the reduction and all unfiltered values stay fixed.

There is a separate issue of access to the tensor. If only filtered values are available, #result("6.21") rules out a universal procedure using finitely many such values on every unknown input. If the domain and the discrete value group are known, #result("6.22") instead gives a stopping rule.

== What survives a crossing at a fixed charge?

For two cuts #result("3.7") identifies the regularized polynomial value with the charged rank expression after optimizing over charges. For the two-wire tensor #result("12.1A") proves convergence at *each* prescribed charge. Whether this last conclusion holds for every tensor on a crossing pair remains open here. A maximizing sequence of charges can depend on the power, so convergence of the optimized expression alone does not settle the question.

]

// Both editions use the same bibliography entries.
#set page(header: running([References],companion: not foundation))
#heading(numbering: none)[References] <references>
#let arxiv(id) = link("https://arxiv.org/abs/" + id, [arXiv:#id])
#set text(size: 10.15pt)
#set par(justify: false, leading: 0.49em)
#bib("AHK")[R. Aharoni, R. Holzman and M. Krivelevich. #link("https://doi.org/10.1007/BF01844843")[_On a theorem of Lovász on covers in $r$-partite hypergraphs._] Combinatorica *16* (1996), 149–174.]
#bib("ALP")[J. Alman, B. Li and K. Pratt. _The edge of the asymptotic spectrum of tensors._ #arxiv("2604.01386"), Theorems 1.5–1.6.]
#bib("Alp")[J. Alper. _Adequate moduli spaces and geometrically reductive group schemes._ #arxiv("1005.2398"), Theorems 5.3.1 and 9.1.4.]
#bib("Ami")[O. Amini. _Logarithmic tree factorials._ #arxiv("1611.02142"), Section 1.]
#bib("AMN")[A. Acuaviva, V. Makam, H. Nieuwboer, D. Pérez-García, F. Sittner, M. Walter and F. Witteveen. _The minimal canonical form of a tensor network._ #arxiv("2209.14358"), Theorems 3.9–3.10 and 4.11.]
#bib("ATG")[OpenAI. _Simultaneous adelic comparison and arithmetic tensor geometry._ 14 Dec. 2026. #link("https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L122-L1208")[Sections A1–A4], #link("https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L3535-L3670")[D2], and #link("https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L5821-L5937")[F6].]
#bib("Ba")[S. Barez. _Tensor semistability and asymptotic slice rank over arbitrary fields._ #link("https://hexagonmath.org/pdf/2612.01299v1")[Hexagon 2612.01299v1], Theorems A and B and Lemmas 2.1, 4.1 and 5.2.]
#bib("BC")[J.-B. Bost and H. Chen. _Concerning the semistability of tensor products in Arakelov geometry._ #arxiv("1203.0216"), Proposition 4.2.]
#bib("BCF")[A. Botero, M. Christandl, T. C. Fraser, I. Leigh and H. Nieuwboer. _On quantum functionals for higher-order tensors._ #arxiv("2604.18283"), Section 1 and Definition 2.15.]
#bib("BCL")[J. Briët, M. Christandl, I. Leigh, A. Shpilka and J. Zuiddam. _Discreteness of asymptotic tensor ranks._ Discrete Analysis, 2025:15. #arxiv("2306.01718"), Problem 1.2 and Remark 6.11.]
#bib("BCLNWZ")[M. van den Berg, M. Christandl, V. Lysikov, H. Nieuwboer, M. Walter and J. Zuiddam. _The moment polytope of matrix multiplication is not maximal._ #arxiv("2503.22633"), Theorem 1.6.]
#bib("BDa")[B. Baily and A. Danelon. _Closedness of bounded strength and partition rank loci._ #arxiv("2610.28792"), Theorem 4.6.]
#bib("BE")[S. Boucksom and D. Eriksson. _Spaces of norms, determinant of cohomology and Fekete points in non-Archimedean geometry._ #arxiv("1805.01016"), Definitions 5.2, 7.2 and 9.6, Theorem A.]
#bib("BFG")[P. Bürgisser, C. Franks, A. Garg, R. Oliveira, M. Walter and A. Wigderson. _Efficient algorithms for tensor scaling, quantum marginals and moment polytopes._ #arxiv("1804.04739"), Theorem 2.4, Propositions 2.9, 2.11 and 2.15.]
#bib("BGM")[S. Boucksom, W. Gubler and F. Martin. _Differentiability of relative volumes over an arbitrary non-Archimedean field._ #arxiv("2004.03847"), Theorem A.]
#bib("Bha")[M. Bhargava. #link("https://annals.math.princeton.edu/wp-content/uploads/annals-v159-n1-p03.pdf#page=3")[_Higher composition laws I. A new view on Gauss composition, and quadratic generalizations._] Annals of Mathematics *159* (2004), 217–250, Section 2.1.]
#bib("BHMR")[M. Bate, S. Herpel, B. Martin and G. Röhrle. _Cocharacter-closure and the rational Hilbert–Mumford theorem._ #arxiv("1411.7849"), Section 1.]
#bib("BL")[P. Breiding and A. Lerario. #link("https://pbrdng.github.io/rag.pdf#page=95")[_Random algebraic geometry._] Theorem 5.18.]
#bib("BLT")[E. Briand, J.-G. Luque and J.-Y. Thibon. _A complete set of covariants of the four qubit system._ #arxiv("quant-ph/0304026"), Sections 2 and 3.]
#bib("BoC")[S. Boucksom and H. Chen. _Okounkov bodies of filtered linear series._ #arxiv("0911.2923"), Definition 1.7.]
#bib("Bun")[P. Buneman. _The recovery of trees from measures of dissimilarity._ Mathematics in the Archaeological and Historical Sciences, Edinburgh University Press (1971), 387–395.]
#bib("CD")[O. Chterental and D. Ž. Đoković. _Normal forms and tensor ranks of pure states of four qubits._ #arxiv("quant-ph/0612184"), pp. 17–19.]
#bib("Ch")[G. Chenevier. _The $p$-adic analytic space of pseudocharacters of a profinite group and pseudorepresentations over arbitrary rings._ #arxiv("0809.0415"), Theorem 2.12.]
#bib("CLZ")[M. Christandl, V. Lysikov and J. Zuiddam. _Weighted slice rank and a minimax correspondence to Strassen’s spectra._ #arxiv("2012.14412"), Section 1.4.]
#bib("CM")[A. Cohen and G. Moshkovitz. _Structure vs. randomness for bilinear maps._ #arxiv("2102.04657"), Lemma 2.3 and Proposition 2.4.]
#bib("Code")[OpenAI. _Arithmetic tensor geometry._ 11 Dec. 2026. #link("https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7056")[Appendix A].]
#bib("Coh")[O. I. Cohen. _The five-party Schmidt-rank cone and four-party Rényi-0 inequalities._ #arxiv("2612.33726"), Theorem 1 and Table I.]
#bib("Cro")[J. C. Álvarez Paiva and E. Fernandes. #link("https://ftp.gwdg.de/pub/misc/EMIS/journals/ERA-AMS/1998-01-013/1998-01-013.html")[_Crofton formulas in projective Finsler spaces._] Electronic Research Announcements of the AMS *4* (1998), 91–100.]
#bib("CSW")[M. Christandl, M. B. Şahinoğlu and M. Walter. _Recoupling coefficients and quantum entropies._ #arxiv("1210.0463"), Section 5.]
#bib("CVZ")[M. Christandl, P. Vrana and J. Zuiddam. _Universal points in the asymptotic spectrum of tensors._ #arxiv("1709.07851").]
#bib("CY")[H. Chen and Y. Yuan. _On the tensor product of semistable Hermitian adelic vector bundles over an adelic curve._ #arxiv("2611.28474"), Proposition 5.1.]
#bib("Der")[H. Derksen. _The $G$-stable rank for tensors._ #arxiv("2002.08435"), Sections 2 and 4.]
#bib("DF")[M. D’Anna and M. Fontana. #link("https://arxiv.org/abs/math/0605602")[_An amalgamated duplication of a ring along an ideal. The basic properties._] Section 2.]
#bib("DM1")[H. Derksen and V. Makam. _Polynomial degree bounds for matrix semi-invariants._ #arxiv("1512.03393"), Theorem 1.8.]
#bib("DM2")[H. Derksen and V. Makam. _Algorithms for orbit closure separation for invariants and semi-invariants of matrices._ #arxiv("1801.02043"), Section 2.2.]
#bib("EFF")[P. Erdős, P. Frankl and Z. Füredi. #link("https://users.renyi.hu/~furedi/PUBS3/furedi_042_erdos_frankl_1985_r-cover.pdf")[_Families of finite sets in which no set is covered by the union of $r$ others._] Israel Journal of Mathematics *51* (1985).]
#bib("EG")[OpenAI. _Euclidean geometry in the asymptotic spectrum of tensors._ 24 Nov. 2026. #link("https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex#L272-L493")[Sections 3.1–3.2], #link("https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex#L237-L270")[Lemma 2.3] and #link("https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex#L14-L47")[shifted crossing].]
#bib("EM1")[Y. El Maazouz. _The Gaussian entropy map in valued fields._ #arxiv("2101.00767"), Theorem 3.5.]
#bib("EM2")[Y. Elmaazouz. _How to tropicalize a non-Archimedean lattice._ #arxiv("2512.12127"), Theorem 1.10.]
#bib("FK")[V. Franjou and W. van der Kallen. _Power reductivity over an arbitrary base._ #arxiv("0806.0787"), Theorems 3 and 12, Propositions 6, 16 and 19 and Lemmas 23 and 25.]
#bib("GAL")[D. Goyeneche, D. Alsina, J. I. Latorre, A. Riera and K. Życzkowski. _Absolutely maximally entangled states, combinatorial designs and multi-unitary matrices._ #arxiv("1506.08857"), equation (11).]
#bib("GGW")[H. N. Gabow, M. X. Goemans and D. P. Williamson. #link("https://math.mit.edu/~goemans/PAPERS/GabowGoemansWilliamson-1998-SNDP.pdf#page=6")[_An efficient approximation algorithm for the survivable network design problem._] Mathematical Programming *82* (1998), 13–40, p. 18.]
#bib("Gill")[C. C. Gill. _Young module multiplicities and classifying the indecomposable Young permutation modules._ #arxiv("1203.6370"), Theorem 2(b).]
#bib("GNW")[C. Greene, A. Nijenhuis and H. S. Wilf. #link("https://sites.math.washington.edu/~billey/classes/561.fall.2021/past.articles/greene.nijenhuis.wilf.pdf")[_A probabilistic proof of a formula for the number of Young tableaux of a given shape._] Advances in Mathematics *31* (1979), 104–109.]
#bib("GoW")[G. Gour and N. R. Wallach. _Classification of multipartite entanglement in all dimensions._ #arxiv("1304.7259"), pp. 2–4 and 8.]
#bib("Gr")[M. Grenfell. _Shared-label prices in the asymptotic spectrum of tensors._ #link("https://hexagonmath.org/pdf/2612.03435v1#page=21")[Hexagon 2612.03435v1], Theorem 10.1.]
#bib("GW")[D. Gross and M. Walter. _Stabilizer information inequalities from phase space distributions._ #arxiv("1302.6990").]
#bib("HHM")[D. Haskell, E. Hrushovski and D. Macpherson. #link("https://math.mcmaster.ca/~haskell/papers/ACVF-elimimag.pdf#page=37")[_Definable sets in algebraically closed valued fields. Elimination of imaginaries._] Journal für die reine und angewandte Mathematik *597* (2006), Section 3.1.]
#bib("HHR")[T. He, V. E. Hubeny and M. Rota. _Inner bounding the quantum entropy cone with subadditivity and subsystem coarse grainings._ #arxiv("2312.04074"), p. 4.]
#bib("HI")[H. Hirai and M. Ikeda. _A cost-scaling algorithm for computing the degree of determinants._ #arxiv("2008.11388"), Section 4.]
#bib("Hir")[H. Hirai. _Convex analysis on Hadamard spaces and scaling problems._ #arxiv("2203.03193").]
#bib("HLWW")[Z. Huang, W. Liang, M. Wang and S. Wang. _Linking graphs and unique tensor factorization of matroids._ #arxiv("2612.07536"), Theorem 1.3.]
#bib("IQS")[G. Ivanyos, Y. Qiao and K. V. Subrahmanyam. _Constructive noncommutative rank computation is in deterministic polynomial time._ #arxiv("1512.03531"), Section 1.]
#bib("Kar")[T. Karam. _The interplay between bounded ranks of tensors arising from partitions._ #arxiv("2310.11356"), Theorem 1.9.]
#bib("Kem")[G. R. Kempf. _Instability in invariant theory._ #arxiv("1807.02890"), Theorem 6.]
#bib("KK")[K. Kaveh and A. G. Khovanskii. _Convex bodies associated to actions of reductive groups._ #arxiv("1001.4830"), Definition 3.3.]
#bib("KLP")[D. Kazhdan, A. Lampert and A. Polishchuk. _Schmidt rank and singularities._ #arxiv("2104.10198"), Theorem A.1.]
#bib("KMZ")[S. Kopparty, G. Moshkovitz and J. Zuiddam. _Geometric rank of tensors and subrank of matrix multiplication._ #arxiv("2002.09472"), Sections 3–4.]
#bib("Kos")[G. Köstenberger. _Weingarten calculus._ #arxiv("2101.00921"), Theorem 26 and Section 3.]
#bib("KPY")[L. Kühne, R. Pendavingh and G. Yashfe. _Von Staudt constructions for skew-linear and multilinear matroids._ #arxiv("2012.07361").]
#bib("KW")[M. Keyl and R. F. Werner. _Estimating the spectrum of a density operator._ #arxiv("quant-ph/0102027").]
#bib("LaM")[A. Lampert and G. Moshkovitz. #link("https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.90/LIPIcs.ITCS.2026.90.html")[_Slice rank and partition rank of the determinant._] ITCS 2026, Article 90, Theorem 3.]
#bib("LM")[J. M. Landsberg and M. Michałek. _A $2 n^2-log(n)-1$ lower bound for the border rank of matrix multiplication._ #arxiv("1608.07486").]
#bib("LT")[J.-G. Luque and J.-Y. Thibon. _The polynomial invariants of four qubits._ #arxiv("quant-ph/0212069"), equations (12)–(19).]
#bib("LW")[N. Linden and A. Winter. _A new inequality for the von Neumann entropy._ #arxiv("quant-ph/0406162"), p. 6.]
#bib("Mac")[M. Maculan. #link("https://webusers.imj-prg.fr/~marco.maculan/files/papers/roth_book#page=113")[_Diophantine applications of geometric invariant theory._] Chapter 3, Theorem 4.9.]
#bib("Mar")[D. Marker. #link("https://homepages.math.uic.edu/~marker/valued_fields.pdf#page=40")[_Model Theory of Valued Fields._] University of Illinois at Chicago, 2018, Theorems 4.4, 4.35 and Corollary 4.11.]
#bib("Mel")[T. Mellor. #link("https://doi.org/10.1016/j.apal.2005.05.014")[_Imaginaries in real closed valued fields._] Annals of Pure and Applied Logic *139* (2006), 230–279.]
#bib("MM")[OpenAI. _The matrix multiplication exponent is nine fourths._ 24 Nov. 2026. #link("https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/prices.tex#L238-L270")[Lemma 5.2].]
#bib("Nor")[The Stacks Project Authors. #link("https://stacks.math.columbia.edu/tag/0BXR")[Lemma 33.27.1, Tag 0BXR] and #link("https://stacks.math.columbia.edu/tag/031T")[Lemma 10.157.6, Tag 031T].]
#bib("Page")[D. N. Page. _Average entropy of a subsystem._ #arxiv("gr-qc/9305007").]
#bib("Pip")[N. Pippenger. #link("https://scholarship.claremont.edu/hmc_fac_pub/237/")[_The inequalities of quantum information theory._] IEEE Transactions on Information Theory 49 (2003), 773–789.]
#bib("PS")[J. Peetre and G. Sparr. #link("https://doi.org/10.1007/BF02417949")[_Interpolation of normed abelian groups._] Ann. Mat. Pura Appl. *92* (1972), 217–262, Section 5.]
#bib("Reb")[R. Reboulet. _Plurisubharmonic geodesics in spaces of non-Archimedean metrics of finite energy._ #arxiv("2012.07972"), Definitions 4.1.1 and 4.1.3, Section 5.1.]
#bib("RZ")[J. Richter-Gebert and G. M. Ziegler. #link("https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/RiGebertZiegler%3AOM-Handbook.pdf")[_Oriented matroids._] Handbook of Discrete and Computational Geometry, Chapter 6.]
#bib("SC")[S. Chen. _Tensor semistability from rectangular Specht lattices._ #link("https://hexagonmath.org/pdf/2611.00911v1")[Hexagon 2611.00911v1], Lemma 3.]
#bib("SDW")[K. Sakabe, M. L. Doğan and M. Walter. _Strassen’s support functionals coincide with the quantum functionals._ #arxiv("2601.21553").]
#bib("Sen")[S. Sen. _Average entropy of a subsystem._ #arxiv("hep-th/9601132").]
#bib("SPV")[S. Singh, R. N. C. Pfeifer and G. Vidal. _Tensor network decompositions in the presence of a global symmetry._ #arxiv("0907.2994").]
#bib("SW")[D. Speyer and L. K. Williams. _The tropical totally positive Grassmannian._ #arxiv("math/0312297"), Section 5.]
#bib("TS")[T. Tao and W. Sawin. #link("https://terrytao.wordpress.com/2016/08/24/notes-on-the-slice-rank-of-tensors/")[_Notes on the “slice rank” of tensors._] 24 August 2016, Corollary 2 and Proposition 4.]
#bib("Val")[The Stacks Project Authors. _Valuation rings._ #link("https://stacks.math.columbia.edu/tag/00IA")[Lemma 10.50.2, Tag 00IA].]
#bib("VZ")[P. Vrana and J. Zuiddam. _The asymptotic spectrum of tensors is connected._ #arxiv("2611.34664"), Theorems 1.9 and 3.1, Corollary 6.12.]
#bib("WDGC")[M. Walter, B. Doran, D. Gross and M. Christandl. _Entanglement polytopes. Multiparticle entanglement from single-particle information._ #arxiv("1208.0365"), Theorem 2, Figure 1 and Table S1.]
#bib("Win")[J. Winters. #link("https://hexagonmath.org/pdf/2612.05054v1")[_Contractibility of the asymptotic spectrum of tensors over arbitrary fields._] Hexagon 2612.05054v1, Theorem 1 and Lemmas 2–4.]
#bib("YG")[R. Yan and T. Gan. _Approximate slice rank at finite and infinite places._ #arxiv("2612.27001"), Theorems 1.1, 1.2 and 5.1, Section 3, Lemma 4.1 and Sections 4.2 and 6.3.]
#bib("YL")[K. Ye and L.-H. Lim. _Tensor network ranks._ #arxiv("1801.02662"), Theorems 8.3, 8.5 and 8.8.]
#bib("Zho")[H. Zhou. _Asymptotic spectral geometry and the complexity of tensors._ #arxiv("2611.38525"), Theorem 3.24 and Corollary 4.8.]
#bib("ZRL")[Z. Zhu, J. Ren and Q. Liu. _Sharp two-cut trade-offs and three-cut separations for restricted partition rank._ #arxiv("2612.31998"), Theorem 2.2.]
#bib("Zui")[J. Zuiddam. #link("https://staff.fnwi.uva.nl/j.zuiddam/diss/diss_v2.pdf#page=40")[_Algebraic complexity, asymptotic spectra and entanglement polytopes._] PhD thesis, University of Amsterdam, 2020 revision, Theorem 2.13 and Corollaries 2.14, 2.18.]
