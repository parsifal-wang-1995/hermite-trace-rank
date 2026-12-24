#set document(title: "Evaluation on finite fibers",
  description: "Application notes for Arithmetic tensor geometry and nonlinear algebra.",
  keywords: ("finite algebras", "real algebraic geometry", "likelihood equations"))
#let ink = rgb("#192b39")
#let teal = rgb("#006962")
#let muted = rgb("#536271")
#let warm = rgb("#884329")
#let stroke = rgb("#c2d3d0")
#let mist = rgb("#edf5f3")
#let paper = "https://github.com/parsifal-wang-1995/hermite-trace-rank/blob/main/paper.pdf"
#set page(paper: "a4", margin: (top: 24mm, bottom: 23mm, x: 24mm),
  header: [
    #set text(size: 9pt, fill: teal)
    #smallcaps[Evaluation on finite fibers] #h(1fr) #smallcaps[Application notes]
    #v(-4pt)
    #line(length: 100%, stroke: 0.5pt + stroke)
  ],
  footer: context [
    #set text(size: 9.5pt, fill: muted)
    #link(<contents>)[Contents] #h(1fr) #counter(page).display()
  ])
#set text(font: "Libertinus Serif", size: 12.15pt, fill: ink, lang: "en", hyphenate: true)
#set par(justify: true, leading: 0.79em, spacing: 1.22em)
#show link: set text(fill: teal)
#show heading.where(level: 1): set text(size: 19pt, fill: ink)
#show heading.where(level: 2): set text(size: 13.5pt, fill: teal)
#show heading.where(level: 2): set block(above: 14pt, below: 6pt)
#show math.equation.where(block: true): set block(above: 0.65em, below: 0.65em)
#let labeltext(body) = text(size: 9.3pt, tracking: 0.55pt, weight: "bold", fill: warm, body)
#let panel(body) = block(width: 100%, stroke: (left: 1.55pt + teal),
  fill: mist, inset: (x: 10pt, y: 8pt), breakable: false, body)
#let topic(number, area) = {
  pagebreak(weak: true)
  labeltext[#number #h(6pt) / #h(6pt) #area]
}
#let targets = (
  "Lemma 2.2": 5,
  "Lemma 2.3": 5,
  "Theorem A": 5,
  "Proposition 3.3": 10,
  "Proposition 4.3": 19,
  "Theorem 6.2": 26,
  "Theorem 6.12": 36,
  "Corollary 6.13": 38,
  "Corollary 3.4": 60,
  "Theorem 7.2": 90,
  "Theorem 7.3": 91,
  "Theorem 7.4": 94,
  "Lemma 7.6": 96,
  "Theorem B": 129,
  "Theorem 10.3": 133,
  "Proposition 10.4": 135,
  "Proposition 11.1": 136,
  "Proposition 11.3": 138,
  "Theorem E": 139,
  "Proposition 11.4": 140,
  "Theorem 11.5": 141,
  "Theorem 11.6": 143,
  "Theorem 11.13": 151,
  "Theorem 11.14": 152,
  "Theorem 11.15": 156,
  "Theorem 11.17": 162,
  "Corollary 11.18": 164,
  "Theorem 12.2": 173,
  "Theorem F": 175,
  "Corollary 12.4": 178,
  "Theorem 13.1": 179,
  "Corollary 13.6": 188,
  "Theorem 13.7": 188,
  "Theorem 13.8": 189,
  "Theorem 13.9": 192,
  "Theorem G": 193,
)
#show regex("((Theorem|Corollary|Proposition|Lemma|Definition) ([0-9]+[.][0-9]+[A-Z]?|[A-Z]))"): it => {
  link(paper + "#page=" + str(targets.at(it.text)), it)
}
#let nav(dest) = context {
  let where = query(dest)
  if where.len() == 1 { link(dest, [#counter(page).at(dest).first()]) }
  else { panic("Invalid destination " + repr(dest)) }
}
#let disc = math.op("disc")
#let tr = math.op("Tr")
#let rank = math.op("rank")
#let sig = math.op("sign")
#let idx = math.op("ind")
#let kerl = math.op("ker")
#let point-mark(x, y, color: ink, radius: 3.1pt) = place(top+left, dx: x - radius, dy: y - radius,
  circle(radius: radius, fill: color))
#let edge(x1, y1, x2, y2, color: muted, width: 0.95pt, dashed: false) = place(
  top+left, line(start: (x1,y1), end: (x2,y2),
  stroke: (paint: color, thickness: width, dash: if dashed { "dashed" } else { "solid" })))
#let mark(x, y, body, width: 38pt, color: ink, size: 10.5pt) = place(
  top+left, dx: x - width/2, dy: y, box(width: width, align(center, text(size: size, fill: color, body))))
#let three-actions = block(height: 99pt, above: 12pt, below: 8pt)[
  #mark(72pt,2pt,[*Line*], width:120pt, color:teal)
  #mark(224pt,2pt,[*Separate points*], width:144pt, color:teal)
  #mark(378pt,2pt,[*Tripod*], width:120pt, color:teal)
  #for x in (149pt,300pt) {edge(x,1pt,x,92pt,width:0.55pt,color:stroke)}
  #for x in (18pt,170pt,324pt) {
    edge(x,51pt,x+108pt,51pt)
    let l = if x == 170pt {[ $N$ ]} else {[$B$]}
    for a in (x,x+54pt,x+108pt) {
      let action = (x==18pt and a==x+54pt) or (x==170pt and a==x)
      if x==324pt and a==x+54pt {
        edge(a,51pt,a,31pt,color:warm)
        point-mark(a,31pt,color:warm)
        mark(a,17pt,[$B$],color:warm)
        mark(a+10pt,32pt,[$b$],color:warm)
        point-mark(a,51pt,radius:1.9pt)
      } else {
        point-mark(a,51pt,color:if action {warm} else {ink})
        mark(a,58pt,if action {[$B$]} else {l},color:if action { warm } else { ink })
      }
    }
    mark(x+27pt,35pt,if x==170pt {[$b$]} else {[$a$]},color:muted)
    mark(x+81pt,35pt,if x==170pt {[$w$]} else {[$c$]},color:muted)
  }
  #mark(72pt,79pt,[$B times B arrow.r B$],width:120pt)
  #mark(224pt,79pt,[$B times N arrow.r N$],width:124pt)
  #mark(378pt,79pt,[$B times B arrow.r B$],width:128pt)
]
#let costs = block(height: 132pt, above: 10pt, below: 3pt)[
  #let ln2 = calc.ln(2)
  #let x(t) = 52pt + 113pt * t
  #let y(t) = 9pt + (3*ln2 - t)*136pt
  #let regular(t) = {
    let r = calc.min(ln2,t)
    r + 3*calc.ln(1+calc.exp(-r))
  }
  #let evaluation(t) = 2*ln2 + calc.ln(1+calc.exp(-t))
  #for (v,l) in ((3*ln2,[$3 log 2$]),(calc.ln(6.75),[$log(27\/4)$]),(2*ln2,[$2 log 2$])) {
    edge(x(0),y(v),x(2.5),y(v),width:0.5pt,color:stroke)
    mark(24pt,y(v)-4.5pt,l,width:50pt,size:9.4pt)
  }
  #edge(x(0),y(3*ln2),x(0),y(2*ln2),width:0.6pt)
  #edge(x(ln2),y(regular(ln2)),x(ln2),y(2*ln2),width:0.7pt,color:muted,dashed:true)
  #for (fn,col) in ((evaluation,warm),(regular,teal)) {
    let seg = range(1,161).map(i=>curve.line((x(i/64),y(fn(i/64)))))
    place(top+left, curve(curve.move((x(0),y(fn(0)))),..seg, stroke:1.65pt+col))
  }
  #point-mark(x(ln2),y(regular(ln2)),color:teal,radius:2.8pt)
  #mark(397pt,y(regular(2.5))-4pt,[Regular action],width:118pt,color:teal)
  #mark(397pt,y(evaluation(2.5))-4pt,[Evaluation],width:118pt,color:warm)
  #for (v,l) in ((0,[$0$]),(ln2,[$log 2$]),(1.5,[$1.5$]),(2.5,[$2.5$])) {
    mark(x(v),y(2*ln2)+5pt,l,width:42pt,size:9.5pt)
  }
  #mark(367pt,y(2*ln2)+5pt,[$s h$],color:muted)
]
#let relations = block(height: 119pt, above: 14pt, below: 7pt)[
  #mark(102pt,0pt,[*Symmetric collision*],width:185pt,color:teal,size:11pt)
  #mark(334pt,0pt,[*Product of folds*],width:185pt,color:teal,size:11pt)
  #edge(102pt,35pt,43pt,98pt)
  #edge(43pt,98pt,161pt,98pt)
  #edge(161pt,98pt,102pt,35pt)
  #for (x,y) in ((102pt,35pt),(43pt,98pt),(161pt,98pt)) {
    edge(x,y,102pt,77pt,color:stroke,dashed:true)
    point-mark(x,y,color:teal)
  }
  #point-mark(102pt,77pt,color:warm,radius:4.2pt)
  #mark(102pt,19pt,[$+1$],color:teal)
  #mark(25pt,94pt,[$+1$],color:teal)
  #mark(179pt,94pt,[$+1$],color:teal)
  #mark(116pt,70pt,[$-3$],color:warm)
  #edge(220pt,0pt,220pt,107pt,width:0.5pt,color:stroke)
  #edge(302pt,34pt,366pt,34pt)
  #edge(302pt,98pt,366pt,98pt)
  #edge(302pt,34pt,302pt,98pt)
  #edge(366pt,34pt,366pt,98pt)
  #edge(302pt,34pt,366pt,98pt,color:stroke,dashed:true)
  #edge(366pt,34pt,302pt,98pt,color:stroke,dashed:true)
  #for (x,y,d,s) in ((302pt,34pt,-18pt,1),(366pt,34pt,18pt,-1),
                     (302pt,98pt,-18pt,-1),(366pt,98pt,18pt,1)) {
    let col = if s == 1 {teal} else {warm}
    point-mark(x,y,color:col)
    mark(x+d,y - 4pt, if s==1 {[$+1$]} else {[$-1$]},color:col)
  }
]

#labeltext[NONLINEAR ALGEBRA]
#v(5pt)
#heading(level: 1, text(size: 29pt, weight: "bold")[Evaluation on finite fibers]) <contents>
#v(2pt)
#text(size: 14pt, fill: teal)[Applications of #link(paper)[_Arithmetic tensor geometry and nonlinear algebra_]]
#v(8pt)

Two families of polynomial equations can have the same number of solutions, yet their roots can meet at different rates. The action of integral functions on the solutions gives a tensor that records these rates. We start with two roots and finish with real critical points in a covariance model.

#panel[
Let $O$ be a discrete valuation ring with fraction field $K$. Suppose the admissible fiber is finite flat and its generic algebra splits into distinct points $E$. Evaluation embeds its order $B$ in $N=O^E$. In a basis of $B$, write $v_i$ for evaluation at $i$. The action $B times N arrow.r N$ is
$ C(B)=sum_(i in E) v_i ⊗ e_i^* ⊗ e_i. $
The last two legs use the same point label. A projected order $B_S$ is the image in $O^S$. Write $d(S)$ for the determinant order of this image.
]

#v(5pt)
#table(columns: (9%, 82%,9%), inset: (x:4pt,y:5pt), stroke:none,
  fill: (x,y) => if calc.odd(y) {mist},
  table.header([*Part*],[*Question*],[*Page*]),
  [I],[#link(<two>)[What changes when the same three sites lie on a tripod or in the plane?]],[#nav(<two>) ],
  [II],[#link(<actions>)[Which measurements recover the order, and which give only colengths?]],[#nav(<actions>) ],
  [III],[#link(<stable>)[What changes under normalization?]],[#nav(<stable>) ],
  [IV],[#link(<limits>)[Which multiplicities survive a degeneration?]],[#nav(<limits>) ],
  [V],[#link(<real>)[What do real signs add to the tensor?]],[#nav(<real>) ],
  [VI],[#link(<likelihood>)[Can two samples agree on all colengths and have different Morse counts?]],[#nav(<likelihood>) ],
  [VII],[#link(<outlook>)[Which inverse problems need additional data?]],[#nav(<outlook>) ],
)

== Conventions
Result numbers refer to the paper. We use the log value $Pi$ of Theorem A, or its stated exponential. This functional is unique on a line and maximal on a tree. For a matrix $M$, $L_(a,s)(M)$ denotes the log value across length $a$ at scale $s$. We write $v$ for valuation, normalized to one on the uniformizer unless indicated. All logarithms are natural.

For rational equations, clear denominators on the admissible open set. Enforce $h!=0$ by adjoining $y h=1$. Otherwise the affine closure can add spurious solutions. In statistical models also check the real inequalities.

#topic("I", "THE RUNNING EXAMPLE")
= Two roots, three experiments <two>

Take the equation $X(X-z)=0$ with $h=v(z)>0$. Its integral functions give the order
$ B=O(1,1)+O(0,z) subset N=O^2. $
The generic algebra is $K^2$ and the special algebra is the dual numbers for every $h>0$. The length of $N\/B$ is $h$, the contact order of the roots.

#three-actions

The colored node is the algebra input. The other two nodes are the module and its output. In the first and third pictures $w=a+c$.

== Keep the action in the middle
Place $B times B arrow.r B$ on a line with the second input in the middle. If the total length is $w$, the log value is $w log 2$ for every $s>0$. The stable lattice in Proposition 11.1 of the paper can be taken to be $B$ itself.

== Act on the separate points
Put the algebra at one end, followed by the module and the output at successive distances $b,w$. The evaluation matrix has Smith orders $0,h$. Exchanging coordinates preserves $B$, so the unique optimal coordinate shifts agree modulo constants. Proposition 11.3 gives
$ Pi(B times N arrow.r N)=w log 2+b log(1+exp(-s h\/b)). $
Relative to independent points at the same sites, the loss is $s h\/2+O(s^2)$.

== Give the algebra input a separate arm
Keep the two module sites at distance $w=a+c$ and put the algebra on a third arm of length $b$. Use the regular module $B$ at both endpoints. At fixed $b>0$ the first-order term in $s$ is again $-s h\/2$, since the discriminant is $z^2$ up to a unit. At $b=0$ that term vanishes.

#panel[
Set $b=s t$ and subtract $w log 2$ before dividing by $s$. The limiting answer for *both* modules is
$ R(t)=t log(1+exp(-h\/t)), quad h=-t log(exp(R(t)\/t)-1). $
A single positive ratio determines the contact order. This is the simplest case of Theorem E.
]

== Can the tripod be drawn as a triangle?
Put the normalized action on an equilateral triangle of side one. Let $G_s$ be its log value less $log 2$. Theorem 7.2 gives $-log(G_s)\/s arrow.r 2 h\/sqrt(3)$ for any simultaneous plane functional. On the matching tripod the limit is $2 h$. The two observations measure the same contact order divided by different distances to the opposite segment.

#pagebreak()
#labeltext[I   /   A COMPLETE CALCULATION]
= The change of optimal order <transition>

Take $lambda=z-1$ in Corollary 6.13. Since $v(z)>0$, $lambda$ is a unit and $v(1+lambda)=h$. This identifies the regular action with the binary tripod of Theorem 6.12. For positive lengths $(w_1,w_2,w_3)=(a,b,c)$ define
$ p_i (r)=frac(1,1+exp(-r\/w_i)), quad sum_(i=1)^3 p_i (r_*)=2. $
The sum increases from $3\/2$ to $3$, so $r_*$ is uniquely determined.

#panel[
With $r=min(s h,r_*)$, the value of regular multiplication is
$ r + sum_(i=1)^3 w_i log(1+exp(-r\/w_i)). $
For equal unit arms the transition occurs at $s h=log 2$. The value thereafter is $log(27\/4)$, the value of the special multiplication at those lengths.
]

#costs

== Why the formula stops changing
Over an extension with all real orders take $u=h-r\/s$ and the candidate intermediate order $B_u$ with basis $1=(1,1)$ and $e=(0,z_u)$, $v(z_u)=u$. Use $B_u$ at all three incidences. The input orders are $0,r\/s$ on each arm and the output orders are $-r\/s,0$. Their matrix costs give the displayed value.

For $r>0$ the more probable coordinate on each input is the unit and on the output it is $e$. In the multiplication table the entries $1 dot 1=1$, $1 dot e=e$, $e dot 1=e$ have exactly two of these more probable coordinates. Their leading coefficients persist in every basis adapted to the dual flags. Indeed each allowed lower triangular substitution can replace a more probable coordinate by a less probable one, and there is no term with three more probable coordinates.

If $sum_i p_i=2$, give the entry missing coordinate $i$ mass $1-p_i$. These masses certify the local criterion of Proposition 4.3. If the sum is smaller, $u=0$ and the reduction is split. In that case uniform marginals are feasible in every basis because split multiplication is an integral diagonal in the residue field. The vector $(p_1,p_2,p_3)$ lies on the segment from $(1\/2,1\/2,1\/2)$ to a vector in $[1\/2,1]^3$ of sum two. To see this, normalize the three nonnegative excesses over $1\/2$ to sum to $1\/2$. Mixing the two laws completes the test. The leaves have full residue rank.

#pagebreak()
#labeltext[I   /   WHAT THE AMBIENT GEOMETRY CHANGES]
= The same three distances <angle>

Take $X(X-2)=0$ over $ZZ_((2))$ with $v(2)=1$. Use the two modules of the #link(<two>)[running example]. The regular module is the order $B$ itself and the normalization is $N=O^2$. All three pairwise distances are one. In both pictures $W=3\/2$.

#block(height:114pt,above:8pt,below:7pt)[
  #mark(106pt,2pt,[*Tripod*],width:114pt,color:teal)
  #mark(339pt,2pt,[*Plane*],width:114pt,color:teal)
  #edge(221pt,3pt,221pt,109pt,width:0.5pt,color:stroke)
  #for (x,y) in ((70pt,73pt),(142pt,73pt),(106pt,37pt)) {
    edge(x,y,106pt,73pt,color:if y==37pt {warm} else {ink})
    point-mark(x,y,color:if y==37pt {warm} else {ink})
  }
  #point-mark(106pt,73pt,radius:2pt)
  #mark(86pt,50pt,[$1\/2$],color:warm)
  #mark(106pt,95pt,[Distance to the segment $=1\/2$],width:205pt,size:10pt)
  #edge(303pt,85pt,375pt,85pt,color:ink)
  #for x in (303pt,375pt){
    edge(x,85pt,339pt,22.646pt,color:ink)
    point-mark(x,85pt)
  }
  #edge(339pt,22.646pt,339pt,85pt,color:warm,dashed:true)
  #point-mark(339pt,22.646pt,color:warm)
  #edge(339pt,54pt,361pt,45pt,color:warm,width:0.5pt)
  #mark(380pt,40pt,[$sqrt(3)\/2$],color:warm,width:43pt)
  #mark(339pt,95pt,[Distance to the segment $=sqrt(3)\/2$],width:218pt,size:10pt)
]

The colored site carries the parameter. Define the loss as $W log 2$ less the log value. The four limits of the loss divided by $s$ as $s arrow.r 0^+$ are exact.

#table(columns:(41%,29%,30%), stroke:(x:none,y:0.5pt+stroke), inset:6pt,
  align:(left,center,center),fill:(x,y)=>if y==0{mist},
  [*Action*],[*Tripod*],[*Plane*],
  [Regular],[$1\/2$],[$0$],
  [On the normalization],[$1\/2$],[$1\/3$])

== Why the two entries on the right differ
The regular action reduces to multiplication in the group algebra of the group of order two. Theorem 12.2 gives zero loss for every scale in the plane.

On the normalization, the order is generated by the constant and the sign character. Its evaluation matrix has Smith orders $0,1$. Theorem F weights their mean by the fraction of a half circle occupied by the exterior angle. This gives $(1\/2)(2 pi\/3)\/pi=1\/3$.

== A check at finite scale
At $s=1$ the tripod losses for the largest functional are approximately $0.08495$ and $0.28311$ in table order. The planar loss on the normalization is approximately $0.22513$. To reproduce the last number use Corollary 12.4 with
$ L(t)=t log 2-t log(1+exp(-1\/t)), quad
 D_1=2 integral_0^(pi\/3) J(sin theta) dif theta. $
Here $theta$ runs through half the exterior angle starting at its edge. The function $J$ is
$ J(r)=frac(1,pi) integral_0^(pi\/2) sin phi (2 L(t)-frac(1,1+exp(1\/t))) dif phi, quad t=r sin phi. $
The endpoints use continuous limits. By Theorem 13.1 the same integral applies over $RR[[z]]$ to $X(X-z)=0$ with $v(z)=1$. For contact order $h$ use $s h$ as the scale.

#pagebreak()
#labeltext[I   /   REGULAR MULTIPLICATION]
= The transition for any number of roots <regular>
#block[
#set text(size:11.55pt)
#set par(leading:0.69em,spacing:1.08em)

Let $B=O[X]\/product_(i=1)^q (X-x_i)$ for $q>=2$ distinct integral roots of common contact $h>0$. Translate one root to zero. Put $d=q-1$ and fix positive arm lengths $w_i$ for $1<=i<=3$. On $0,dots,d$ give leg $i$ probabilities $p_(i j)(r)$ proportional to $exp(-r j\/w_i)$. The sum of their means decreases strictly from $3d\/2$ to zero. Write $r_*$ for the unique value at which this sum is $d$.
#panel[
With $r=min(s h,r_*)$ the largest tree value of regular multiplication is
$ d r+sum_(i=1)^3 w_i log sum_(j=0)^d exp(-r j\/w_i). $
For $s h>=r_*$ this holds for every tree functional, even for unequal contacts of minimum $h$.
]

== The lattice giving the bound
Pair the output with a third input by taking the coefficient of $X^d$ in the product. The pairing matrix is anti-triangular with ones on its anti-diagonal. For a scalar $b$ of order $r\/s$ use roots $x_i\/b$ at the junction. Put the diagonal with entries $b^j$ on each arm and multiply by $b^(-d)$ overall. Substitution gives the original tensor, so the cost gives the stated upper bound. The preferred order on each leg is by increasing degree.

== Once the value is constant
Extract minimum total degree as in Theorem 7.3. This gives the tensor of ones on $i+j+k=d$, zero elsewhere. By #link("https://arxiv.org/pdf/1608.05740#page=3")[Pebody’s coupling theorem] its support admits the three marginals at $r_*$. This also gives the test of Proposition 4.3. In adapted bases a row of degree $j$ represents a polynomial of degree exactly $j$, so the entries of total degree $d$ survive.

For the assertion about every functional, write $H_i$ for the three marginal entropies. In $N$ copies, add a wire of size $ceil(exp(N H_i))$ opposite each leg $i$. The support is tight, meaning there are injective integer weights on each leg summing to zero on the support. Use the degree in each slot, subtracting $d$ on one leg, and give each wire label opposite signs at its ends. Combine these integer weights in a sufficiently large base. Taking independent uniform wire labels gives all three entropies $N sum_i H_i+O(1)$. #link("https://arxiv.org/pdf/1805.09096#page=6")[Strassen’s diagonal extraction] bounds the asymptotic log size of a diagonal obtainable by coordinate projections from below by the least of these entropies. All coefficients on the support are one. Apply the sum law to that diagonal. Deduct $sum_i (sum_(j!=i) w_j)(N H_i+O(1))$ for the wires. After division by $N$ the bound is $sum_i w_i H_i$, the stated value by the mean condition.

== Which information is lost?
Thus for arbitrary contacts the large-scale value depends only on $q$ and the three lengths. For common contact the graph up to this constant value is strictly decreasing in $s h$, since the derivative in $r$ is $d$ minus the sum of the means. One observation below the transition determines $h$. On the normalization in the plane a single observation at a noncollinear triangle always determines $h$ by Theorem 13.1.

For equal arms $w_i=1\/3$ this is also the rate in Theorem 6.2 with $xi_i=1$ and no shifts. Indeed the top coefficient pairing makes the tensor symmetric in all three legs. The value is convex in the lengths by Proposition 3.3, so averaging their permutations minimizes it.

]

#pagebreak()
#labeltext[I   /   BEFORE THE TRANSITION]
= Why the three probabilities fit <fit>
#block[
#set text(size:11.45pt)
#set par(leading:0.66em,spacing:0.96em)
For $s h<r_*$ the common contact gives distinct rescaled roots on reduction. In adapted bases the junction tensor is evaluation of three polynomial bases against nonzero weights at these $q$ points, since the interpolation weights are the inverses of the root polynomial derivatives. We verify the marginals of Proposition 4.3 in each such basis. The leaves have full rank.

First take two uniform marginals and a third uniform on the first $m$ degrees, $m<=q$. The determinant of the matrix of slices with variables on those $m$ degrees is a nonzero scalar times the product of the $q$ evaluation linear forms. Give these variables arbitrary costs. The cheapest monomial in the product costs the sum of the separate minima by multiplicativity of initial forms. This is at most $q$ times the mean cost, since on every $m$ points the evaluation minor is invertible and thus admits a matching to the $m$ degrees. Average over these subsets. Some determinant term gives that monomial, using each row and column once. Thus for arbitrary costs on all three legs the minimum on the support is at most the prescribed mean. Apply separation.

== Splitting a decreasing law
Write each $p_i$ as a mixture of uniforms on the first $m$ indices, with masses $m(p_(i,m-1)-p_(i,m))$, taking $p_(i,q)=0$. Let $b_i$ be the mass on $m<q$ in leg $i$. For these three random lengths $m_i$, $sum_i bb(E)(q-m_i)<=d$ since the degree mean for length $m$ is $(m-1)\/2$. If $sum b_i<=1$ the preceding case suffices.

Otherwise put $z_0=max((sum_i b_i-1)\/2,max_(i<j)(b_i+b_j-1))$. For $z_0<=z<=1$ retain the first $z$ units of mass of each law in order of increasing $m$, allowing fractions. The unused masses on $m<q$ sum to $sum_i (b_i-z)_+<=1-z$, hence can be mixed with two uniform legs as above. It suffices that at $z=z_0$ the three retained conditional means of $q-m$ sum to at least $d$. At $z=1$ the sum is at most $d$. Continuity gives equality at some $z$. The three retained degree laws there are decreasing with means summing to $d$, as required by Pebody.

If $z_0<=min_i b_i$, each retained mean is at least $d\/3$. Indeed the masses for $m<q$ are proportional to $m x^(m-1)$ with $0<x<1$, so the mean of $m-1$ is at most $2(q-2)\/3$ by comparison with weights $m$.

Otherwise $z_0=b_i+b_j-1$ for two legs. For either of these let $A(z)$ be the retained mean of $(m-1)\/d$, $0<z<=b=b_i$ on the chosen leg. We claim
$ A(z)<=frac(3-2 b+z,4). $
At $z=z_0$ the two bounds sum to one, which is enough. On an interval ending in index $m$, comparison with weights $1,dots,m$ gives $A(z)<=2(m-1)\/(3d)$. Thus $z A'(z)=(m-1)\/d-A(z)>=A(z)\/2$. It follows that $A(z)<=sqrt(z\/b) A(b)$. The tangent to the square root at $z=b$ reduces the claim to $A(b)<=(3-b)\/4$.

For this last estimate write $x=exp(-t\/q)$, $e=1-b$, and $mu$ for the original degree mean. Since $2 mu\/d=e+b A(b)$, we need $8 mu\/d<=2+3e-e^2$. Put $g(t)=1\/t-1\/(exp(t)-1)$, decreasing by $2sinh(t\/2)>=t$. The geometric sum gives
$ mu\/d=frac(q g(t)-g(t\/q),q-1)<=g(t), quad e=frac(q(exp(t\/q)-1),exp(t)-1)>=frac(t,exp(t)-1). $
Use these bounds in $2+3 e-e^2-8 mu\/d$ and multiply by $t(exp(t)-1)^2$. The coefficients through degree three vanish. For $k>=4$ the coefficient times $k!$ is $(k-8) 2^k+4k+16+3 k(k-1)>=0$, proving the estimate.
]

#topic("II", "ORDERS AND THEIR MEASUREMENTS")
= The action and the scalar table <actions>

By Theorem 7.3 the value of $C(B)$ on any tripod is forced by its value on a line. Keep the three legs distinct. For two split orders of equal rank, an integral restriction from $C(B)$ to $C(B')$ exists exactly when $B' subset.eq B$ after a permutation.

To see the converse to the immediate inclusion construction, write a restriction as three integral maps $P,Q,R$. All are invertible over the field because the three flattenings have full rank. Contraction of the first leg gives the full diagonal matrix space. Each $(Q e_i)(R e_i)^"T"$ must therefore be rank-one diagonal. The two maps are scaled permutations with the same permutation. After relabelling, $B' subset.eq u B$ for an integral coordinate vector $u$. The unit of $B'$ forces $u^(-1) in B subset.eq O^E$, so all $u_i$ are units. The polynomial $product_i (X-u_i^(-1))$ has unit constant term and implies $u in B$. Hence $u B=B$. Inclusions in both directions force equality by colength.

== What is retained by one line experiment?
Use sites $0,a,1$ in function, module, output order with $0<a<1$. Put $Z_s (S)=exp Pi(C(B_S))$. By Theorem E the labelled readings at any fixed scale give exactly the projected colengths $d(S)$. This includes every projected Smith list, since its first $j$ entries sum to the smallest $d(U)$ on $j$-subsets. The same information has a direct probability interpretation.

#panel[
Over $ZZ_p$ take a Haar-uniform random integral function in $B$. In a lattice basis its coefficients are independent uniform $p$-adic integers. For its evaluations $X_i$ and integer thresholds $y_i$, Proposition 11.4 gives
$ -log_p bb(P)(v(X_i)>=y_i " for all " i)=max_S (sum_(i in S)y_i-d(S)). $
Include the empty set. The left side is the classical #link("https://arxiv.org/abs/2101.00767")[Gaussian entropy polynomial] evaluated at $y$.
]

For the two-root order of contact $h$, write $X_1=U$, $X_2=U+p^h V$ with independent uniform $U,V$. At a common nonnegative threshold $l$ the probability is $p^(-max(l,2l-h))$. It drops by a factor of $p$ per step up to $h$ and by $p^2$ after that. The change recovers the contact. Over $RR[[z]]$ one can use the set of possible valuation vectors directly.

== Two observations of the same label
Take three labels and $w=b_1=b_2=1$ in Theorem 7.3. The extra branches record in basis vectors whether the label is one and whether it is three. Each contributes the entropy of its bit by the matrix rule and the Gibbs formula. Thus with binary entropy $h$, maximize $H(p)+h(p_1)+h(p_3)$. Symmetry gives $p_1=p_3=x$ and differentiation gives $(1-2x)(1-x)=x^2$. The value is $5 log((1+sqrt(5))\/2)$.

#pagebreak()
#labeltext[II   /   A LOSS OF INFORMATION]
= Three sheets can hide a parameter <ambiguity>

Work over $O=QQ[[z]]$. For a list $x=(x_1,dots,x_n)$ of distinct rational numbers take the order $B_x=O[z x] subset O^n$, with products taken coordinatewise. It is the coordinate ring of $product_i (X-z x_i)=0$. A basis is given by the rows $z^j x^j$ with $0<=j<n$.

On any $m$ columns the top $m$ rows give a Vandermonde determinant of order $binom(m,2)$. Every other row choice has at least this order. Therefore
$ d(S)=binom(abs(S),2), quad alpha(B_S,O^S)=(0,1,dots,m-1). $
All the labelled readings of the previous page agree, simultaneously for every scale and interior site. In fact, whenever the subset colengths within $S$ depend only on size, the coordinate optimization is symmetric and convex. Averaging the shifts makes them constant. It follows that
$ Z_s (S)=m^(1-a)(sum_(j=1)^m exp(-s alpha_j\/a))^a. $

== An integral difference
Modulo $z^2$ every element of $B_x$ is $c bold(1)+z(d bold(1)+e x)$ for rational $c,d,e$. Hence $B_x=B_y$ after relabelling forces $y=d bold(1)+e x$ with $e!=0$ for $n>=2$. This relation also suffices. The triples $(0,1,2)$ and $(0,1,3)$ differ because only the first contains a midpoint. No such ambiguity occurs for two sheets, where every order consists of pairs congruent modulo a single power of the uniformizer.

#panel[
Take $a=1\/2$ and $exp(-2s)=1\/2$. Both squared readings are $3(1+1\/2+1\/4)=21\/4$. Append the same evaluation row $z(0,1,2)$ to each set of generators. The first reading is unchanged. In the second case the three rows $bold(1),z(0,1,3),z(0,1,2)$ span $O bold(1)+z O^3$. The new squared reading is $3(1+1\/2+1\/2)=6$.
]

This last operation uses a specified vector in the common coordinate space. It tests more than the labelled subset data. The distinction also explains why taking more scales on the original subsets cannot resolve the ambiguity.

== What a triangle detects
For a split monogenic order with roots $z_i$, each pair has contact $h_(i j)=v(z_i-z_j)$. The first planar loss of its normalized action at parameter angle $beta$ gives $(pi-beta)h_(i j)\/(2 pi)$ on that pair by Theorem 13.1. Thus the pairs recover all $d(S)=sum_(i<j, i,j in S)h_(i j)$ by the Vandermonde determinant. In fact one scale suffices on the pairs. For the two triples above, Theorem 13.1 gives identical normalized values on every triangle at every scale. The affine parameter is still missing.

#topic("III", "LATTICES AND NORMALIZATION")
= Distance to stability <stable>

Let $B$ act on a vector space of dimension $n$. Fix a lattice $L$, without requiring stability, and read $L times B arrow.r L$ at $0,a,1$. Write $b=1-a$ and $P_s$ for the log value. Fractional entries are allowed. Proposition 11.1 minimizes over stable lattices $J$, including shifts with real orders.

For the relative Smith list $alpha=alpha(L,J)$ and its mean $overline(alpha)$ set
$ d_2 (L,J)^2=sum_j (alpha_j-overline(alpha))^2, quad
 d_infinity (L,J)=max alpha-min alpha. $
These distances ignore homotheties. Write $cal(S)_B$ for the set of stable classes, and take the infimum over that set for distance to stability.

#panel[
$ P_s=log n quad &<==> quad B L subset.eq L, \
 lim_(s arrow.r 0^+) frac(2 n a b,s^2)(P_s-log n) &= d_2 (L,cal(S)_B)^2, \
 lim_(s arrow.r infinity) frac(P_s-log n,s) &= d_infinity (L,cal(S)_B). $
]

For each $J$ the costs in the two directions use opposite lists, so the mean cancels. Jensen gives the lower bound with equality precisely for a constant list. At small scale the two log sums give the displayed quadratic coefficient. This expansion is uniform along minimizers. A fixed stable comparison bounds the excess by $O(s^2)$. For the centered exponents $u_j=-s(alpha_j-overline(alpha))\/a$ this implies $sum_j (exp(u_j)-1-u_j)=O(s^2)$. Each term is nonnegative and quadratic near zero, so the centered orders stay bounded. At large scale the cost differs from $s d_infinity (L,J)$ by a quantity between zero and $log n$, uniformly in $J$.

== The algebraic meaning
For regular multiplication the equality test recovers the embedded order from the family of all tested lattices,
$ B=⋂_(L:P_s (L)=log n){x:x L subset.eq L}. $
The inclusion from left to right is the test. For the other direction $L=B$ is one of the lattices, and $1 in B$. For a monogenic order in the Laurent series setting the stable lattice condition is the one defining an affine Springer fiber. See #link("https://arxiv.org/pdf/1602.01451#page=24")[Yun’s lectures]. The metric minimization also permits nonintegral shifts.

#pagebreak()
#labeltext[III   /   CHANGING THE MODULE]
= Which replacements lower every value?

Let $B$ be an order and $C$ a full fractional $B$-ideal. Put $P_C (A)=Pi(A times C arrow.r C)$ with sites in the indicated order on a line. Write $d_U (V)=d(V)-d(U)$. Use a common algebraically closed extension with all real orders for the lattice tests below.

#panel[
For all full inputs $A$, positive gaps and scales, $P_C (A)<=P_B (A)$ holds exactly when every full fractional $B$-ideal $I$ satisfies
$ d_C (C I)>=d_B (I). $
For finite residue fields the analogous integral determinant inequality is the supermultiplicativity of the ideal norm with one factor fixed. See #link("https://arxiv.org/abs/1810.02238")[Marseglia].
]

For necessity, put $A=I$ and move the first site onto the second. The error is at most the shrinking length times the log of the first dimension by Theorem B. The resulting matrices have image lattices $I C$ and $I$. Compare their first-order terms at scale zero.

For sufficiency take the minimizing stable lattice $I$ for $P_B (A)$. Apply the determinant condition also to $I+z^u B$ for every real $u$. Its product with $C$ is $C I+z^u C$. Thus the sums of Smith orders truncated above at $u$ are at least as large for $(C I,C)$ as for $(I,B)$. By the positive-part comparison in Lemma 2.2 the second matrix cost cannot increase. Use $I,C I$ before and after the middle input in the trial for $P_C (A)$.

If $C$ is a proper overorder satisfying the condition, equality is impossible. An optimal trial would require $I=C I$ by stability. But then $d_C (I)=d_B (I)+d_C (B)>d_B (I)$, giving a strict cost improvement.

== Full split normalization
In a split algebra let $C=O^n$. Choose one $x in I$ attaining the least order on every coordinate by finite avoidance. Then $C I=x C$ and $x B subset.eq I$, which proves the determinant condition. Thus normalization strictly decreases every reading when it enlarges $B$. This conclusion concerns both module legs. It can fail for an intermediate order.

== A loss visible on the tensor square
Let $B=O[X]\/(X(X-z^h))$ with $h>0$ over a complete discrete valuation ring. The single-copy cost in Theorem 11.5 is $C_s (B)=2$. In $B ⊗ B$ write $x,y$ for the two generators. The points $(0,0)$ and $(0,z^h)$ have vanishing ideals
$ I=(x,y), quad J=(x,y-z^h), quad I inter J=(x), quad I J=(z^h x,x y). $
The quotient $(I inter J)\/(I J)$ has length $h$. Projecting the two inputs as in Theorem 11.5 gives
$ C_s (B ⊗ B)<=3+exp(-s h)<4. $
The normalized first loss tends to $h\/2$ under powers. This agrees with the tripod on page #nav(<two>).

#pagebreak()
#labeltext[III   /   A REVERSAL]
= Why intermediate orders are different

Use the character basis $1,x,y,x y$ of functions on $(ZZ\/2)^2$ over a ring with residue characteristic different from two. Products of characters add their indices. The following rows give exponents of a diagonal lattice in this basis.
#align(center)[
  #table(columns: 5, inset: (x: 12pt, y: 6pt), stroke: none, align: center,
    fill: (x,y) => if calc.even(y) {mist},
    [*Order*],[$1$],[$x$],[$y$],[$x y$],
    [$A$],[0],[1],[2],[2],
    [$B$],[0],[1],[1],[1],
    [$C$],[0],[1],[0],[1])
]
The exponents are subadditive, so these are orders with $A subset B subset C subset O^4$. Use gaps $a,b$ with $a+b=1$, and put $q=exp(-s\/a)$, $Z_D=exp P_D (A)$. Then
#panel[
$ Z_B &=1+3^b (1+2 q)^a, \
 Z_C &=2^b ((1+q)^a+(1+q^2)^a). $
]

The translations of the four sheets preserve all three lattices. By uniqueness the optimal intermediate ideal is fixed up to homothety, hence fixed by finite order. Character projection makes it diagonal. For $D=B$ or $C$ put its exponents equal to $D_j+u_j$, with $u_0=0$. Stability requires $u_(i+j)<=u_i+D_i+D_j-D_(i+j)$. In $X_j=exp(-s u_j\/a)$ the objective becomes
$ (sum_j q^(A_j-D_j)\/X_j)^a (sum_j X_j^(a\/b))^b. $
For $B$, under the necessary bounds $X_j>=1$ its minimum has $X_x=(3\/(1+2q))^b$ and $X_y=X_(x y)=1$. The logarithmic derivatives have the required signs, and the full stability inequalities hold. For $C$ the unit $y$ forces $X_y=1$ and $X_x=X_(x y)$. The minimum uses $X_x=((1+q)\/(1+q^2))^b$.

At $q=0$ the difference $Z_B-Z_C$ is strictly negative by strict concavity. At $q=1$ it is zero with negative derivative. Exactly one crossing lies in between. With $l=(1+2q)\/3$, $u=(1+q)\/2$ and $v'=(1+q^2)\/2$, the derivative divided by $a l^(-b)$ is $2-(l\/u)^b-2q(l\/v')^b$, strictly decreasing since $l\/u$ and $q l\/v'$ increase.

#topic("IV", "MULTIPLICITY AND CONTACT")
= Two limits of one derivative <limits>

For the character lattice $Gamma$ of Theorem E let $mu_i$ be the relative multiplicities. Group the characters that become equal after reduction and let $tau$ be the list of total masses of these groups. These are the relative multiplicities in the special fiber of the module. Indeed an element separating the distinct residue characters has a characteristic polynomial whose corresponding roots coalesce with their full multiplicities on reduction.

== A formula using only subsets
Give each nonempty set $S$ a mass $lambda_S>=0$, requiring $sum_(S:i in S) lambda_S=mu_i$. Put $p_j=sum_(abs(S)>=j) lambda_S$. Then $p$ is a decreasing probability vector. With $H(p)=-sum_j p_j log p_j$,
$ R_mu (t)=max_lambda (t H(p)-sum_S lambda_S d(S)). $
To derive this, use the Gibbs formula on the Smith orders in Theorem E. The difference $p_j-p_(j+1)$ multiplies the smallest order of a $j$-minor. Distribute that difference over the $j$-subsets. At a minimum over shifts $y$ the coefficient vector of $y$ can be taken to be zero by the supporting hyperplane condition. This is exactly the set of marginal constraints above.

#panel[
Order the generic masses decreasingly, write $P_j={1,dots,j}$ and append a last zero to the list. Then
$ lim_(t arrow.r 0^+) R_mu (t)\/t &= H(tau), \
 lim_(t arrow.r infinity)(t H(mu)-R_mu (t)) &= sum_j (mu_j-mu_(j+1)) d(P_j). $
]

For the second assertion, the first $k$ entries of $p$ sum to $sum_S min(k,abs(S))lambda_S$, at least the mass on $P_k$. Thus $p$ majorizes $mu$. The entropy maximum forces $p=mu$, and equality in all prefix inequalities forces the nested choice $lambda_(P_j)=mu_j-mu_(j+1)$. Compactness gives the limiting deficit.

At the other end only zero-cost subsets matter. They contain at most one character in each reduction group by the Chinese remainder theorem. The same majorization now applies to the group masses. Lift the nested group subsets by choosing representatives in proportion to their within-group frequencies. This attains the stated entropy.

#pagebreak()
#labeltext[IV   /   CURVE SINGULARITIES]
= Normalization, ramification and the critical locus

Let $A$ be the complete local ring of a reduced complex curve, finite flat of rank $n$ over $CC[[z]]$. Write its normalization as $N=limits(⊕)_i CC[[u_i]]$, with $z=u_i^(e_i)$ on each of $r$ branches. Let $Delta=dim_CC (N\/A)$. After a common splitting extension keep $v(z)=1$. Form the action of $A$ on all $n$ geometric sheets and write $Z_s=exp Pi$ for the unit-length line reading, function input first.

#panel[
$ -2 Z'_0=v(disc A)=2 Delta+n-r=mu_"curve"+n-1. $
Here the Milnor number is that of the total curve. For a curve of critical points it must be distinguished from the length $n$ of the central critical algebra.
]

The determinant of the split evaluation matrix has order $v(disc A)\/2$. The initial derivative follows from Proposition 11.3 by Jensen and the trial of equal shifts. The change of basis from $A$ to $N$ contributes twice the quotient length to the discriminant. Each normalized branch contributes $e_i-1$ by differentiation of $u_i^(e_i)-z$. The last equality uses the #link("https://arxiv.org/pdf/1903.03661#page=52")[Buchweitz–Greuel formula] $mu_"curve"=2 Delta-r+1$.

== When the points are critical points
Suppose the family is a finite flat local complete intersection cut out in smooth relative coordinates by as many equations as variables, and its generic points are simple. Let $J$ be its relative Jacobian determinant. In a gradient system it is the determinant of the Hessian. The trace dual satisfies
$ A^∨={f:"Tr"(f A) subset.eq O}=J^(-1) A. $
See the Stacks Project on #link("https://stacks.math.columbia.edu/tag/0BWB")[the complete intersection different] and #link("https://stacks.math.columbia.edu/tag/0BW0")[the Dedekind different]. Taking determinant orders after splitting gives $v(disc A)=sum_i v(J_i)$.

More can be read from the labelled colengths. The determinant order lost on deleting sheet $i$ is the least order of a function supported there. Equivalently its negative is the smallest projected order of the trace dual at $i$. Hence $v(J_i)=d(E)-d(E without {i})$. This individual order is available without knowing the leading sign of $J_i$.

== The same discriminant at all primes
For $ZZ[X]\/(X^n-1)$ the integral power basis has multiplication given by cyclic addition. On a tripod the first losses at the primes sum to $(log n)\/2$, since the discriminant has absolute value $n^n$ and we take $v_p (p)=log p$. Each of the three cut entropies is $log n$. The correction in Theorem G contributes another $(log n)\/2$. This gives exactly the logarithm of the Frobenius norm, since there are $n^2$ unit entries. The calculation shows equality with nonzero losses.

#pagebreak()
#labeltext[IV   /   CENTERING BY THE JACOBIAN]
= A second variation and a Hilbert function <center>

In the complete intersection situation, lower the order of each evaluation coordinate by $v(J_i)\/2$, allowing a finite ramified extension. Write $P$ for the resulting lattice, $beta$ for its Smith list in the coordinate lattice, and $Y_s$ for its exponential line reading with gaps $a,1-a$.

The duality formula on the previous page gives $P^∨=u P$ for a diagonal vector of units $u$. Hence $beta_j=-beta_(n+1-j)$. The second variation has a short metric proof.
#panel[
$ Y_s=n+frac(s^2,2 a) sum_j beta_j^2+O(s^3). $
]
Indeed, in the coordinate minimum of Proposition 11.3 normalize the shifts $y$ to have sum zero. The linear terms cancel. At second order one minimizes
$ frac(d_2 (P,D(y))^2,a)+frac(sum_i y_i^2,1-a). $
The first term is convex in $y$ by comparing the quadratic terms in Lemma 2.3. Duality makes it even. Thus zero minimizes both terms. As in the distance calculation, the comparison with zero bounds the shifts of optimizers and justifies the uniform expansion.

In particular the distance in Theorem 11.6 is attained at this shift and $sigma^2=sum_j beta_j^2\/n$. This gives the correction to the maximum Tor length in every residue characteristic. For two roots of contact $h$ it gives $sigma=h\/2$.

== Counting in the original branch coordinates
Write $c_i$ for the exponent of the conductor on branch $i$. The branch shift is $w_i=(c_i+e_i-1)\/(2e_i)$ since $A:N=J N^∨$. For real $x>=0$ let $H_x$ be the complex dimension of the image of $A$ on the branches truncated modulo
$ u_i^(max(0,ceil(e_i (w_i-x)))). $
Then
$ abs({j:beta_j < -x})=H_x-H_(x+1), quad
 sum_j beta_j^2=4 integral_0^infinity min(x,1) H_x dif x. $
To check the first identity use $z=pi^L$ with $L$ divisible by all $e_i$ and all shift denominators. At a grid point $x$ the image length of $P$ modulo $pi^(-L x)$ is $sum_j max(0,-L(x+beta_j))$. Decompose the base change into $pi^h A$ for $0<=h<L$. The surviving coefficients on a branch have degree less than $e_i (w_i-x-h\/L)$, and coincident powers separate by the characters of the roots of unity. The length is $sum_(h=0)^(L-1) H_(x+h\/L)$. Subtract the next grid value. Both counts are constant between grid points with their left endpoints included. Symmetry and integration give the second identity.

#topic("V", "REAL ALGEBRAIC GEOMETRY")
= Real roots and real stationary points <real>

For a finite-dimensional real commutative algebra $A$ let $M_a$ denote multiplication by $a$. Form
$ B(a,b)=tr(M_(a b)), quad T(a,b,c)=tr(M_(a b c)). $
The signature of $B$ counts the distinct real points. If $R_K$ denotes ordinary tensor rank over $K$, the same integer is $3 R_CC (T)-2 R_RR (T)$, where the first rank uses complexification.

#align(center)[
  #table(columns:4, align:center, inset:(x:13pt,y:6pt), stroke:none,
    fill:(x,y)=> if calc.even(y) {mist},
    [*Component*],[$sig(B)$],[$R_CC (T)$],[$R_RR (T)$],
    [One real point],[1],[1],[1],
    [One conjugate pair],[0],[2],[3])
]

Nilpotents are killed by trace. The quotient is $RR^r times CC^q$, with positive multiplicity weights in the trace. The nondegenerate trace pairing on this quotient identifies the cubic with the multiplication tensor up to invertible changes. Real rank is at most $r+3q$ by the three-product formula for complex multiplication. The #link("https://epubs.siam.org/doi/10.1137/S0097539703438277")[Alder–Strassen bound] gives at least $2(r+2q)-(r+q)$. Complex rank is the dimension $r+2q$ by the diagonal decomposition and a flattening. This calculation needs only classical trace and rank theory.

== The index is an extra question
For a simple real critical point in local coordinates let $idx(x)$ be the number of negative Hessian eigenvalues. For the real points of a nearby fiber put $M(u)=sum_x u^(idx(x))$. In the finite flat complete intersection setting of Part IV the form
$ (f,g) mapsto tr(M_(f g\/J)) $
is perfect on the order. Its signature is constant through the collision. A real sheet contributes the sign of $J$ and a conjugate pair contributes zero. Hence $M(-1)$ is conserved between the two real sides, for points in this germ. The polynomial $M(u)$ can change.

For an unramified real section the change of parity of $idx(x)$ is the order of its Hessian determinant modulo two. The deletion formula in Part IV supplies that order. Absolute signs still require orientation information.

== A family of rows recovers the signs
Split a local collision over $CC[[z]]$ on one real side, with $z>0$. Write $J_i=j_i z^(h_i)+dots$. Append the row $r_i=a_i z^(h_i-1)$ to evaluation at the first site of the line in Part II. By Theorem 7.4 the value is unchanged exactly when $r in A$. By trace duality this means $sum_i r_i f_i\/J_i$ is integral for every $f in A$. All $f_i$ have the same constant term and the unit is available. Thus the test is
$ sum_i a_i\/j_i=0. $
Testing all $a$ recovers the reciprocal leading coefficients up to scale. Given the real sheet labels, their signs give $abs(M(-1))$. This uses the whole family of marked rows.

#pagebreak()
#labeltext[V   /   SIGNATURE AND HEIGHT]
= What the centered lattice controls

Let $m_0$ be the number of zero orders among the centered Smith orders $beta$ in Part IV. These are determined by the labelled colengths with the prescribed half-Jacobian shifts. For a real analytic critical germ on a smooth relative chart, take all complex sheets in the splitting and assume the nearby critical points are simple.

#panel[
$ abs(M(-1))<=m_0, quad M(-1) ≡ m_0 space ("mod "2). $
]

On a chosen real side, split using a positive parameter and keep conjugation on the sheet coordinates. After the half-order shifts the diagonal pairing with coefficients $1\/J_i$ has unit coefficients in the new ambient coordinates. The real residue pairing has signature $M(-1)$. Leading vectors at level minus one uniformizer step of the centered lattice form a totally isotropic space, because before rescaling their pairings are integral. The dimension is the number of negative Smith orders. Conjugation preserves this space. Its real form has dimension $(n-m_0)\/2$ by symmetry, so each inertia count is at least that large. This proves both claims.

== The limitation of valuations
Consider
$ F_±(x,y)=x^3\/3-z^2 x plus.minus (y^3\/3-z^2 y). $
The stationary schemes and all Hessian determinant orders agree. On the section $(z,z)$, the plus sign changes index two to zero through $z=0$. The minus sign keeps index one. Knowing the entire valuation table does not determine an integer index.

== A way to retain the critical values
For a local finite flat presentation $A=O\{x_1,dots,x_k\}\/I$ in characteristic zero by a generically simple complete intersection, the possible stationary heights form the subalgebra
$ P=kerl(d\:A arrow.r Omega^1_(A\/O)). $
Indeed a representative can be made stationary by subtracting a combination of the equations exactly when its relative differential vanishes in $A$. The conormal map $I\/I^2 arrow.r A^k$ is injective by generic invertibility and flatness. Thus the stationary lift is unique modulo $I^2$. A separate test is needed to see if the derivatives generate the whole ideal.

== One signed test per pair
After splitting as on page #nav(<real>), impose zero on all nonreal sheets. For two real sheets $i,j$, seek a vector supported there with orders $h_i-1,h_j-1$ and both leading coefficients positive. It exists exactly when $j_i,j_j$ have opposite signs by $a_i\/j_i+a_j\/j_j=0$. The vector with just those two leading monomials is real. Given the orders from Part IV, $r-1$ such sign tests with a fixed reference sheet recover $abs(M(-1))$ for $r>=1$ real sheets. Changing the trace-dual generator can only reverse all signs together, since a unit has the same nonzero constant on all sheets.

#topic("VI", "LINEAR COVARIANCE MODELS")
= A collision at positive data <likelihood>

Take diagonal covariances with positive entries $y_i$, constrained by one linear equation. Divide the coordinates into groups $I,J$ of sizes $p,q$ with odd $p>=3$ and $q>=1$. Up to the usual positive factor the Gaussian negative log likelihood with diagonal data $a_i$ is
$ F(y)=sum_i (log y_i+a_i\/y_i), quad
 sum_(i in I) y_i=sum_(j in J) y_j. $
Use $a_i=1$ on $I$ and $a_j=T\/q$ on $J$. We study just the germ at
$ T_0=2 p+p^2\/q, quad y_I=2, quad y_J=2 p\/q. $
Set $tau=T-T_0$ and $n=p+q$. The multiplier equations are $a_i=y_i-lambda d_i y_i^2$ with $d_i=1$ on $I$ and $-1$ on $J$. Put $t=4 lambda$ and $z_i=1-2 lambda d_i y_i$. Then
$ z_i^2=1-t quad (i in I), quad sum_(i in I)z_i+q sqrt(1+T t\/q)=n. $
At the center $t=1$ and the positive square root on $J$ is forced.

== A finite algebra in sign coordinates
Eliminate $t=1-z_1^2$, taking $1 in I$, and solve
$ T=frac((n-sum_(i in I)z_i)^2-q^2,q(1-z_1^2)). $
The remaining equations $z_i^2=z_1^2$ describe the union of lines $z_I=h sigma$ with $sigma in {plus.minus 1}^p$ modulo simultaneous reversal. Over the power series ring in $z_1$ the quotient is free with a squarefree basis in the other variables. It splits after inverting $z_1$, so this description misses no embedded part.

Write $M=sum_i sigma_i$ over $I$. Along a line,
$ tau=-2 n M h\/q+O(h^2). $
For odd $p$, $M$ never vanishes. All $2^(p-1)$ lines give real analytic sheets on both sides. The all-positive class $o$ marks the symmetric sheet. Finite flatness follows from the finite normalization and the absence of parameter torsion.

For a set $S$ of lines let $H_S (j)$ be the rank of degree-$j$ homogeneous evaluation on their directions. Truncation in $tau$ agrees with truncation in $h$ on each branch. Thus $sum_(j=0)^(l-1) H_S (j)=sum_i (l-alpha_i)_+$, and $H_S (j)$ counts the projected Smith orders at most $j$.

#pagebreak()
#labeltext[VI   /   A LABELLED INVERSE]
= Four sheets determine an index <sheet-index>

Choose representatives with last sign positive. The directions form the affine bit cube of dimension $p-1$. Homogeneous degree $j$ restricts to degree at most $j$ in the bits. No three distinct vertices are collinear.

Four affinely dependent vertices form a rectangle. To check this, flip bits to put one vertex at zero and call two others $x,y$. If all three nonzero patterns $(1,0),(0,1),(1,1)$ occur along their coordinates, the only bit vectors in their real span are $0,x,y$. Otherwise the two independent bit coordinates allow exactly four vertices, forming a rectangle with disjoint varying blocks. The product of the two bits completes interpolation in degree two.

#panel[
At $a=1\/2$ and $exp(-2s)=1\/2$ the line reading of Part II gives
#align(center)[
#table(columns:3, stroke:none, inset:(x:10pt,y:5pt),
  [*Four labels*], [*Smith orders*], [*$Z_s (S)^2$*],
  [Rectangle],[$0,1,1,2$],[$9$],
  [Independent],[$0,1,1,1$],[$10$])
]
Every smaller set of a given size has the same list. The difference of one is a direct test of the affine dependence.
]

For two vertices at Hamming distance $l$, count the rectangles containing them. They may be opposite corners, by splitting their differing positions into two nonempty blocks. Or they may be adjacent corners, with a second varying block outside those positions. The total is
$ 2^(l-1)+2^(p-1-l)-2. $
This determines $d=min(l,p-l)$ by symmetry and strict monotonicity on the first half. Counting rectangles through the marked $o$ and the given label therefore gives its distance from symmetry.

Choose the representative with $d$ minus signs, so $M>0$. The ambient diagonal Hessian entries are $z_i\/y_i^2$. Those on $J$ are positive. On $I$ their signs are the signs of $h sigma_i$. Restriction removes one negative direction precisely when the squared value of the normal for this form, $sum_i y_i^2\/z_i=4M\/h+O(1)$, is negative. The two Morse indices are consequently
$ (idx_(tau<0),idx_(tau>0))=(d,p-1-d). $
The same argument starts directly from the affine dependence table. The placement theorem explains why these dependencies can be read from the scalars.

#pagebreak()
#labeltext[VI   /   THE LIMIT OF THE INVERSE]
= Equal readings with different Morse counts <two-folds>

Consider two copies of the four-variance model $y_1+y_2+y_3=y_4$. Write $s(T)=(1,1,1,T)$ for a sample block, using $s(T)$ only on this page. The product objective is the sum of the two block objectives.

== A symmetric collision
Use samples $s(15+tau)$ and $s(14)$. Keep the four local sheets of the symmetric collision in the first block. In the second keep the symmetric minimum with $y_I=23\/12$ and $y_4=23\/4$. The index formula gives the Morse polynomials $1+3u$ below and $3u+u^2$ above. Both have value $-2$ at $u=-1$.

== Two simultaneous folds
For $x>1$ a nonsymmetric stationary branch has
$ y=(1+x,1+1\/x,1+1\/x,3+x+2\/x), quad T(x)=7+2x+6\/x. $
Substitution gives $lambda=x\/(1+x)^2$. Since $T(x)-T(sqrt(3))=2(x-sqrt(3))^2\/x$, use $x=sqrt(3)+tau$ and samples $s(T(x))$, $(1+tau)s(T(x))$. The second scaling just rescales the variances and adds a constant to the objective. In each block use the fold with first coordinate large. The two local ratios $x,3\/x$ separate to order one.

In coordinates eliminating $y_4$ the unscaled Hessian determinant is
$ frac(2 x^4 (x-1)^2 (x^2-3),(x+1)^8 (x+2)^2). $
Only one ambient entry can be negative. Each fold gives one minimum and one index-one point, so the product has Morse polynomial $(1+u)^2$ on both sides. Its value at $-1$ is zero.

#panel[
The two experiments give the same unweighted and centered evaluation readings on every labelled subset at every positive scale, on a line or in the plane. The absolute alternating counts are *two* and *zero*.
]
Indeed each fold order is the order of two points of contact one. Their product has basis $1,tau x_1,tau x_2,tau^2 x_1 x_2$ in bit coordinates, with Smith list $0,1,1,2$ and its initial segments on smaller sets. The symmetric collision has the same lists. On every sheet both full Hessian determinants have order two. Thus the half-order shifts agree as well.

== Regular multiplication in the plane
The two experiments still agree on all subsets. On at most three sheets both orders equal $O bold(1)+tau O^S$ by inclusion and colength. On four sheets both special fibers over $CC$ are $CC[X,Y]\/(X^2,Y^2)$. For the product this is immediate. At the symmetric collision the tangent dimension is two and the length four, so the maximal ideal has cube zero. Eliminating $z_3$ to first order gives $z_1^2=z_2^2=-2 z_1 z_2$. The resulting quadratic form is nonsingular. Its two isotropic lines give the generators $X,Y$. Apply Theorem 12.2 to the full orders.

#pagebreak()
#labeltext[VI   /   WHAT THE ACTION RETAINS]
= The missing information is a relation <relation>

Take the two families on the previous page. Their orders sit inside the four coordinate series over $RR[[tau]]$. In each case the space of possible coefficients of $tau$ in an evaluation vector has dimension three. The coefficients of its unique relation are shown at the four points in each diagram, up to a common scaling and permutation.
#relations

In the first family these coefficients are affine evaluations on the four vectors $sigma\/M$. Indeed $h=-q tau\/(2n M)+O(tau^2)$, and varying a common function of $tau$ supplies the constant term. The symmetric vector $(1,1,1)\/3$ is the centroid of the other three vectors, which have one negative sign. In the second family the points are a square, so its two diagonal sums are equal.

== Why all planar evaluations agree
Both orders contain $tau^2 O^4$ by the Smith list. Use $x=sigma_1\/M$, $y=sigma_2\/M$ for the symmetric collision and the two bit coordinates for the folds. Matching the constant and linear terms gives the order $O[tau x,tau y]$, since quadratics complete interpolation. No three points in either picture are collinear. By Corollary 13.6 both full normalized values are twice the same two-point value. The proper projected orders coincide, and centering shifts all sheets equally.

Even the sets of valuation vectors agree by Proposition 11.4. Append $tau(1,1,0,0)$ with the first two labels adjacent in the square. By Theorem 7.4 only the square value stays fixed. The other order grows to $O bold(1)+tau O^4$, changing the squared line reading on page #nav(<sheet-index>) from nine to ten.

== How the signs enter
Write the Hessian determinants as $J_i=j_i tau^2+O(tau^3)$. Subtract the common constant term from any evaluation vector. By the trace duality of Part IV its trace after division by $J$ has no coefficient of $tau^(-1)$. The vector $(1\/j_i)_i$ is therefore the relation just calculated, up to a common factor. The imbalance of its signs gives the absolute alternating count.

Both have two centered zero orders. Only the symmetric family attains the bound of Part V.

== Statistical context
For likelihood equations of linear covariance models see #link("https://arxiv.org/abs/1909.00566")[Sturmfels, Timme and Zwiernik]. For reciprocal maximum likelihood degree in diagonal models see #link("https://arxiv.org/abs/2011.14182")[Eur, Fife, Samper and Seynnaeve]. The local quantity studied here records real indices across a specified collision.

#pagebreak()
#labeltext[VI   /   A FIXED THREE-DIMENSIONAL MODEL]
= Two intervals in one covariance model <six>

Can we separate the two index counts by choosing extra rows in advance? The following model shows the obstruction even when a later test can depend on all earlier answers. We use six diagonal variances and three linear coordinates $r,r x,r y$. Write
$ a&=(-2,-1,0,1,1,1), quad b=(0,0,0,0,1,-1), \
 Y_i&=r(1+a_i x+b_i y). $
The collision is at the identity. Take a shape parameter $0<abs(t)<1\/2$ and an arc parameter $tau$. The diagonal sample entries are $6 w_i$, where
#panel[
$ w&=(1\/18,1\/6,1\/2,1\/9,1\/12,1\/12) \
 &+t\/108 (-1,3,-3,1,0,0) \
 &+tau\/12 (0,0,0,-2,1,1) \
 &+frac(t(1+t)tau,24)(0,1,-2,1,0,0). $
]
They are positive for $abs(tau)<1\/10$. The weights sum to one and their means of $a,b$ vanish.

== Profiling over the scale
Put $l_i=a_i x+b_i y$ and $S=sum_i w_i\/(1+l_i)$. The normalized negative log likelihood is $log r+S\/r+sum_i log(1+l_i)\/6$. Its scale minimum is at $r=S$, adding a positive Hessian direction. Up to a constant the remaining function has expansion
$ log S+frac(1,6)sum_i log(1+l_i)
 =-frac(1,6) (frac(t x^3,3)+x y^2-tau (frac(t(1+t)x^2,2)+y^2))+O_4, $
where $O_4$ starts in total degree four in $x,y,tau$. To verify, sum $(w_i-1\/12)l_i^2+(1\/18-w_i)l_i^3$ through degree three. The linear terms vanish.

== The four sheets
Put $(x,y)=tau(X,Y)$, divide the two derivatives by $-tau^2\/6$ and set $tau=0$. The equations are
$ t X(X-1-t)+Y^2=0, quad 2Y(X-1)=0. $
Their solutions in label order are
$ (0,0), quad (1+t,0), quad (1,t), quad (1,-t). $
The Jacobian determinants computed on the next page are nonzero, so all four lift to simple analytic sheets. The initial quadrics of the central gradient, $t x^2+y^2$ and $2 x y$, have no common projective zero. They form a regular sequence, so the central length is four. Indeed cancellations of lowest terms in a combination come from the single Koszul relation and can be removed successively. The relative gradient algebra is finite and flat over $RR[[tau]]$, since the parameter is regular in this complete intersection. The four lifts exhaust the germ.

#pagebreak()
#labeltext[VI   /   A LIMIT OF SCALAR MEASUREMENTS]
= Which experiments can see the signs? <queries>

At the four solutions the Jacobian determinants of the two displayed equations are
$ 2t(1+t), quad 2t^2 (1+t), quad -4t^2, quad -4t^2. $
The profile Hessian determinants start with these numbers times $tau^2\/36$. The signs hold on both sides of $tau=0$.
#align(center)[
  #table(columns:3,align:center,inset:(x:13pt,y:5pt),stroke:none,
    fill:(x,y)=>if calc.even(y) {mist},
    [*Parameter*],[*Hessian determinant signs*],[$M(-1)$],
    [$-1\/2<t<0$],[$(-,+,-,-)$],[$-2$],
    [$0<t<1\/2$],[$(+,+,-,-)$],[$0$])
]

All triples of directions are affinely independent. The evaluations of $1,x,y,x^2$ have determinant with leading coefficient $-2t^2 (1+t)$ at order four. These functions give a basis, since modulo $tau$ the two leading quadrics leave precisely these four standard vectors in the associated graded algebra. In particular the Smith list is $0,1,1,2$ and the order contains $tau^2 O^4$. The order is thus specified by equal constants and one relation on the four linear coefficients, with normal vector
$ (2t,2,-1-t,-1-t). $
At the center over $CC$, the squares of $x plus.minus y\/sqrt(t)$ vanish and the two generators are independent. The argument on page #nav(<relation>) now applies. For each action separately, regular or normalized, the readings on every subset are constant across this family at all planar placements and scales.

== Keeping the entire family of tests
Append the evaluation row $tau(1,c,0,0)$ at a leaf. Theorem 7.4 gives unchanged value exactly for $c=-t$. Its equality set as $c$ varies determines $t$. For the two specified inputs $t=plus.minus 1\/3$ the single choice $c=1\/3$ suffices.

#panel[
Given only scalar answers on trees or in the plane, even countably many such row tests cannot determine the alternating count for every admissible real $t$. This includes adaptive choices based solely on previous answers.
]

Corollary 3.4 applies to every tensor expression over $RR(t)((tau))$. In each query fix the local functional independently of $t$ once the previous answers are given. The weights and the model are rational in $t$. All sheet coefficients are rational in $t$ as well, since at each step implicit lifting solves a linear system with the displayed nonzero determinant. Thus outside a countable exceptional set the entire sequence of answers is constant. Both parameter intervals still contain admissible points. One can even supply the unmodified planar readings above for free.

This claim concerns access through the stated scalar tests. The entries of the actual sample or a signed Hessian measurement provide additional data.

#pagebreak()
#labeltext[VI   /   FROM A GERM TO A MODEL]
= How general are these likelihood collisions? <realization>

#panel[
Fix $k,M>=1$. A single rational linear space of diagonal covariances, of dimension $k+1$ and containing the identity, realizes every real analytic germ $f(x,u)$ in $k$ state variables with an isolated critical point of complex Milnor number at most $M$ at the origin of the central fiber. Use positive diagonal samples varying analytically with $u$. Allow analytic changes of state coordinates preserving $u$, an additive function of $u$, a positive constant factor and one extra positive square.

We need only $O_k ((M+1)^k)$ variances. The construction matches all small jets of degree $d=M+1$ in fixed coordinates. For this stronger requirement the order of growth is optimal.
]

The construction uses moments, finite determinacy and analytic deformations. The tensor comparison enters after realization, through the critical algebra over the parameter ring.

== Remove the scale
Choose $n$ rational points $v_i$ in $RR^k$. Write $l_i=v_i dot x$ and $y_i=r(1+l_i)$, linear in $r,r x$. For samples $n w_i$ with $w_i>0$, $sum_i w_i=1$, put
$ S_w=sum_i frac(w_i,1+l_i), quad B=product_i (1+l_i)^(-1\/n). $
The normalized objective $log r-log B+S_w\/r$ has scale minimum at $r=S_w$. The difference $log h+1\/h-1$, $h=r\/S_w$, is a positive square in a local analytic coordinate. Up to a constant the profile is $F_w=log(S_w\/B)$.

== Matching the moments
For Dirichlet weights with parameters $1\/n$ let $X$ denote the weighted mean of the points. Then $B=bb(E)(1+X dot x)^(-1)$. Expand using the moments $product_i (1\/n)_(a_i) \/ j!$ of weight monomials of degree $j$, with rising factorials. We need strictly positive weights on the same points integrating the law of $X$ through degree $d$.

First use a product grid in the unit cube with coordinates $y=(1+cos theta)\/2$ at $theta=(j+1\/2)pi\/m$, $0<=j<m$, $m>d$. The uniform grid and independent arcsine coordinates have the same moments through degree $d$, by summing cosines. By taking logarithms of $B$, its coefficients through degree $d$ use only those uniform grid moments. We can therefore use the Dirichlet mean for the continuous base instead. On pages #nav(<arc-density>)–#nav(<jetproof>) we prove positivity for $m>=C_k d$. This gives $n=m^k$ points.

One can find the grid without knowing $C_k$. Starting at $m=d+1$, test strict feasibility of the linear moment equations with the algebraic grid coordinates. After success, perturb to nearby rational points as on page #nav(<jetproof>).

#pagebreak()
#labeltext[VI   /   THE CONTINUOUS MEAN]
= The density near the boundary <arc-density>

#panel[
Let $x_i=(1+cos theta_i)\/2$ with $0<=theta_i<=pi$. For the continuous mean below the density in $theta$ is bounded above and below by positive constants times
$ delta=min_i min(x_i,1-x_i). $
The constants depend on $k$. Even though the coordinate means are dependent, it is the nearest face that controls the density.
]

Starting with one, take masses $P$ by repeatedly breaking off an independent uniform fraction of what remains. For independent points with independent arcsine coordinates in $[0,1]$, let $X$ be their mean with these masses. Its #link("https://www.pdmi.ras.ru/~natalia/papers/mk.pdf")[Markov–Krein transform] is the one on page #nav(<realization>) with the uniform average of $log(1+l_i)$ replaced by the corresponding integral. Indeed approximate the base by increasingly fine grids. In a finite Dirichlet vector, choose an index with probabilities equal to its masses. Removing this size-biased choice leaves an independent renormalized Dirichlet vector with the remaining parameters. The selected mass has beta parameters $1+1\/n,1-1\/n$ by weighting its density. Any fixed number of successive fractions thus tend to independent uniforms, the selected labels tend to independent draws and the expected remaining mass tends to $2^(-j)$ after $j$ draws. Thus the size-biased lists converge in distribution in $ell^1$. Choosing one mass by size and sorting the renormalized remainder passes to this limit. Indeed truncate the choice to the first $j$ masses and then let $j$ tend to infinity. The chosen mass is uniform, independent of the sorted remainder, which has the law of sorted $P$.

For one coordinate $Y$ this gives
$ bb(E)(t+Y)^(-1)=exp(-integral_0^pi log(t+(1+cos theta)\/2) frac(dif theta,pi))
 =frac(4,(sqrt(t)+sqrt(1+t))^2). $
Differentiate the logarithm and match at infinity. This is the transform of the density $8 sqrt(y(1-y))\/pi$ on $[0,1]$, by the same integral of a reciprocal. In particular $bb(E)Y^(-4\/3)<infinity$.

== Estimating the density
For the lower bound let the first remaining mass be $u<delta\/2$. Conditional on the tail, $X=(1-u)V+u X'$ with $V$ an independent arcsine product. In each coordinate the two gaps to the endpoints change by at most a factor two. The conditional density at $x$ is at least a constant times that of $V$, uniform in angles. The event has probability $delta\/2$.

For the upper bound select the largest mass. In the size-biased formula take the mass $a=1-u$ with $u$ uniform and independent tail masses $P'$. Keep $a>=u L$ and weight by $1\/a$, where $L>=J$ are the largest two tail masses after normalization. This counts the unique largest mass once. Here $a>=L\/2$. The variable $1\/L$ has all finite moments, since $L<r$ forces any fixed number of initial fractions to be below $2r$ for small $r$. Also $bb(E)J^(-t)<infinity$ for $t<1$ by retaining the first two masses.

#pagebreak()
#labeltext[VI   /   POSITIVE CUBATURE]
= The grid size <grid-size>

Condition on $u,P'$. The coordinates are independent. Write $Y'$ for one coordinate of the tail mean and $bb(E)'$ for conditional expectation. Uniformly in $r$,
$ bb(E)' abs(r-Y')^(-1\/2) <= C L^(-1\/2) J^(-epsilon), quad epsilon=1\/(16 k). $
Indeed convolve the two scaled arcsine densities with $abs(x)^(-1\/2)$ truncated at two, treating larger distances separately. Young’s inequality with reciprocal exponents $(1+epsilon)\/2,1-epsilon,(1+epsilon)\/2$ gives the bound by scaling. The remaining variables only translate the kernel.

The density in the angle corresponding to $0<y<1$ is
$ frac(sqrt(y(1-y)),pi) bb(E)' frac(1_(0<z<a),sqrt(z(a-z))), quad z=y-u Y'. $
Read the integrand as zero outside the indicated interval. This density is at most $C L^(-1) J^(-epsilon)$. Split at $z=a\/2$. On the first half bound $sqrt(y\/z)$ directly for $y>=2u$ and use the convolution estimate at $r=y\/u$ otherwise. Reflect for the other half.

For the coordinate nearest the boundary take $y=delta$ by reflection. If $a<2delta$ insert the factor $2delta\/a$ in the bound. Otherwise $a-z>=a\/2$ and integration in $u$ with the tail fixed uses
$ integral_0^1 1_(u Y'<delta) sqrt(delta\/(delta-u Y')) dif u<=2delta\/Y'. $
The product of all remaining factors, including $1\/a$, is bounded by $C_k L^(-k-3) J^(-k epsilon)$ with finite fourth moment. Hölder’s inequality with $bb(E)(Y')^(-4\/3)<infinity$ proves the upper bound.

== Sampling on the angle grid
Extend the density evenly to the torus. It is comparable to $w(theta)=min_i sin^2 theta_i$. For a trigonometric polynomial $P$ of degree at most $d$ per coordinate,
$ integral abs(P) d^(-2)<= C_k integral abs(P) w. $
Indeed delete strips of width $c_k\/d$ about the zeros of the sines. They carry at most half the unweighted integral for small $c_k$, by the one-variable bound of the supremum by $2d+1$ times the mean absolute value.

Let $P_0$ sample $P$ at the nearest grid point on each cell. We have
$ integral abs(P-P_0) w <= C_k d\/m integral abs(P) (w+d^(-2)). $
To see this, reproduce $P$ by the Fourier multiplier $chi(j\/d)$ with $chi$ smooth, compactly supported and one on the unit cube and its reflections. The kernel gradient at displacement $z$ is bounded by $C_k d^(k+1)(1+d abs(z))^(-k-4)$ by finite differences of the coefficients. Indeed take $k+4$ differences in the largest coordinate, each gaining $1\/d$, and divide by the corresponding power of $abs(1-exp(i z_j))$. This bound persists up to constants within $O_k (1\/m)$ of $z$. Integrate using $w(y+z)<=2w(y)+2 abs(z)^2$.

#pagebreak()
#labeltext[VI   /   PRESERVING THE PARAMETERS]
= From positive weights to equivalence <jetproof>

For $m$ a sufficiently large constant times $d$ we obtain, with $mu$ the angular law and $P$ a real polynomial in the cube coordinates of total degree at most $d$,
$ integral abs(P-P_0) dif mu<=frac(1,3) integral abs(P) dif mu. $
Thus the error $integral (P-P_0) dif mu$ is a linear functional of the sampled values of norm at most $1\/2$ in the discrete $L^1$ norm with cell masses. Extend it to all grid functions by Hahn–Banach. Add the correction to the cell masses. Each weight lies between one half and three halves of its cell mass. Fold the reflected cells back to the cube.

Small rational perturbations of the grid preserve positive solvability. The moment matrix has full row rank by interpolation, so correct a small discrepancy on a fixed basis of columns. Both the matrix and the new target moments vary continuously. At rational points the equations are rational, hence admit positive rational weights.

Varying the weights at mass one gives all small jets of $F_w$ with zero constant term by the geometric series and invertibility of the logarithm on jets. Conversely $n>=binom(d+k,k)$ by dimension. For $k=1$ even $m=d+1$ suffices. Use weights $2 sin^2 theta_j\/m$ by the density on page #nav(<arc-density>) and cosine exactness through degree $2m-1>=d+2$.

== Central fiber
Take $d=M+1$. Match the jet of $g=lambda(f(x,0)-f(0,0))$ for small $lambda>0$. With $J(g)$ the gradient ideal and $frak(m)$ the maximal ideal, length at most $M$ gives $frak(m)^M subset.eq J(g)$. The remainder $R=F_w-g$ belongs to $frak(m)^(M+2)$. Hence $R=b dot nabla g$ and $nabla R=C nabla g$, with $b$ vanishing to order two and $C$ to order one. Along $g+v R$, $0<=v<=1$, the analytic vector field $-(I+v C)^(-"T") b$ cancels the derivative in $v$. Its flow removes the remainder exactly.

== Varying the sample
After that coordinate change write $G(x,p)$ for the profile at nearby weights, with $G(x,0)=g(x)$. The sample derivatives and one span the gradient quotient of $g$. Write $lambda(f(x,u)-f(x,0))=sum_i u_i h_i (x,u)$ and put $H=G+sum_i v_i h_i$. By #link("https://webhomes.maths.ed.ac.uk/~v1ranick/papers/greuel.pdf#page=82")[local analytic finiteness] and Nakayama's lemma,
$ h_i=c_i+sum_j b_(i j) partial_(p_j)G + X_i dot nabla_x H, $
where $c_i,b_(i j)$ depend on parameters alone. Use $v=(1-r)u$, $p'_j=sum_i u_i b_(i j)$, $x'=sum_i u_i X_i$ from $r=0$ to one. The derivative of $H$ is $-sum_i u_i c_i$. These flows preserve $u$ and stay near the positive sample after shrinking the germ. This proves the local statement. The extra square preserves the index, and the analytic coordinate changes preserve the critical algebra and multiply the Hessian determinant by a unit.

#pagebreak()
#labeltext[VI   /   THE NUMBER OF VARIANCES]
= Matching all plane jets <design>

#panel[
For $k=2$ a fixed rational model of the form on page #nav(<realization>) can match every sufficiently small profile jet through any fixed degree $d>=1$ with zero constant term using exactly
$ N=binom(d+2,2) $
diagonal variances. This number is minimal for matching all such jets in the fixed coordinates. The normalized data have only $N-1$ parameters, and the map to the jets is polynomial.
]

We need $N$ points giving invertible evaluation and strictly positive weights matching $B$ through degree $d$. Let $m$ be the least odd integer greater than $d$ and $l=floor(d\/2)+1$, so $m l=N$. Take the vertices of a regular $m$-gon at each of $l$ positive radii, with the same angular positions on each circle.

== Choosing the radii
Let the squared radii range over $0<=r_1<=dots<=r_l=1$. As on page #nav(<realization>) use the Dirichlet average $X$ of the vertices, allowing repeated points. Write $mu$ for the law of $norm(X)^2$. Its support is $[0,1]$ since the outer polygon contains the origin and the Dirichlet law has full support on the simplex.

Take the monic polynomial $P$ of degree $l-1$ orthogonal to lower degrees for $(1-u) dif mu(u)$. Its roots are simple and interior. Otherwise multiplying by the factors at interior sign changes contradicts orthogonality. The ordered roots followed by one define a continuous self-map of the closed simplex of squared radii. Indeed moments are continuous and the Gram matrix is positive definite. Take a Brouwer fixed point.

These radii give Gauss–Radau quadrature. Interpolation at the $r_i$ integrates polynomials of degree at most $2 l-2$ exactly, by division by $(u-1)P(u)$. The weights are positive by applying exactness to squared cardinal polynomials. Spread each weight evenly on its circle. Writing $z=x+sqrt(-1)y$, both laws annihilate $z^a overline(z)^b$ for $a!=b$ and $a+b<=d$ by rotation. The remaining moments agree by quadrature.

== Invertibility
Group the same monomials by $a-b$ modulo $m$. Within a group all exponents $a+b$ are distinct by parity, since $m$ is odd and $d<m$. Residue zero gives $l$ powers. For $1<=j<m$, differences $j,j-m$ give $1+floor((d-j)\/2)$ and $1+floor((d-m+j)\/2)$ powers. Their sum is $l$ since $d=m-1$ or $m-2$. Angular Fourier inversion leaves a generalized Vandermonde matrix on the positive radii in each group, invertible by Descartes’ rule of signs. Small rational perturbations preserve invertibility and positivity of the unique moment solution, now rational by the expansion of $B$. The jet argument on page #nav(<jetproof>) finishes the construction.

#pagebreak()
#labeltext[VI   /   SHARPNESS IN ALL DEGREES]
= All counts allowed by the centered bound <sharp>

#panel[
For every $n>=2$ one rational three-dimensional linear covariance model admits positive sample arcs with rational polynomial entries with $n^2$ simple real critical sheets at a collision. The entire labelled colength table is the same, $m_0=n$, and the possible $abs(M(-1))$ include *every* integer between zero and $n$ congruent to $n$ modulo two. We can use $binom(n+3,2)$ variances.
]

== A family of polynomials
Choose a rational monic polynomial $h$ of degree $n+1$ with simple real roots and distinct critical values. Start with distinct rational roots. Under $h(u) mapsto h(u)+delta u$, the derivatives of the critical values at $delta=0$ are the distinct critical points. A small rational $delta$ separates these values while preserving the simple real roots. Write $a_i$ for the $n$ critical points and $h_i=h(a_i)$. The minima are negative and the maxima positive.

Let $c$ range from below all minima to zero, excluding the critical values. With a large positive integer $L$ put
$ F=x^(n+1)(h(y\/x)-c)+L tau integral_0^x product_(j=1)^(n-1)(v-j tau) dif v. $
The first term denotes its polynomial expansion. Put $x=tau X$, $y=tau Y$ and divide the gradient by $tau^n$. Since the second component is $X^n h'(Y\/X)$, all solutions satisfy
$ Y=a_i X, quad G_i (X)=(n+1)(h_i-c)X^n+L product_(j=1)^(n-1)(X-j)=0. $
At $X=0$ the second component forces $Y=0$, where the first is nonzero. For sufficiently large $L$, uniformly on the bounded parameter interval, $n-1$ simple roots stay near the integers. The last is real, simple and large. The first roots are analytic through $c=h_i$ by the implicit function theorem applied after division by $L$, and the last is meromorphic by the sum of the roots.

== The signs
The determinant of the scaled Jacobian is $h''(a_i) X^(n-1) G_i'(X)$, by differentiation along the line. At the small roots near $j$ its sign is that of $h''(a_i)(-1)^(n-1-j)$. Their total cancels, since either $n$ or $n-1$ is even. At the last root its sign is that of $h''(a_i)(h_i-c)$, using that the root is extreme. The sum therefore starts at zero for even $n$ and one for odd $n$, drops by two at every minimum and ends at $-n$.

#pagebreak()
#labeltext[VI   /   SHARPNESS IN ALL DEGREES]
= Passing the example to a covariance model <lift>

Use page #nav(<design>) with $d=n+1$. In $S_w$ match the jet of $B+epsilon F$ through this degree for a small positive rational $epsilon$. Then the profile $log(S_w\/B)$ has total jet $epsilon F$ in $x,y,tau$ since $B(0)=1$ and $F$ is homogeneous. The inverse evaluation matrix, with the multinomial factors from the geometric series, gives weights polynomial in $c,tau$ over $QQ$. They stay positive for bounded $c$ and small $tau$ by positivity at $epsilon=0$.

Substitute $x=tau X,y=tau Y$ and divide the gradient by $epsilon tau^n$. We get the previous system up to terms of order at least one in $tau$. Thus the sheets lift analytically with the indicated signs. Their series coefficients are meromorphic near the whole closed parameter interval by successive implicit solution.

== Checking the lattice
The two leading forms of the central gradient have degree $n$ and no common projective zero, since that would require $h_i=c$. The proof of Theorem 13.9 gives a monomial basis whose evaluations become invertible on reduction after removing $tau^j$ in degree $j$. Hence the Smith orders have generating polynomial
$ (1+u+dots+u^(n-1))^2. $
All Hessian determinants have order $2(n-1)$, so centering subtracts $n-1$. Exactly $n$ entries become zero.

Choose the same basis off the finitely many zeros of a nonzero basis determinant. Each projected minor is identically zero or has a first nonzero coefficient meromorphic near the compact interval. Outside finitely many poles and zeros all projected colengths are constant. Each sign interval still contains rational parameters.

== What the plane sees
Divide the first leading form by $c$ and specialize at infinity. Up to constants we get
$ X^n, quad X^n h'(Y\/X), $
with leading monomials $X^n,Y^n$ for $Y$ first. Fix a plane functional and exclude a countable set of $c$. On the whole fiber, Theorem 13.9 gives $W log(n^2)$ for regular multiplication. The normalized log value is twice that of $n$ roots of contact one at the same sites, simultaneously on all noncollinear triangles.

Take a sequence of scales tending to zero with a fixed functional at each scale. Outside the union of the exceptional sets, at parameter angle $beta$ the first losses are
$ 0 quad "and" quad (1-beta\/pi)(n-1). $
The corresponding tripod coefficient is $n-1$ for both actions by the Smith list above.

For any prescribed countable adaptive experiment of Corollary 3.4 we may also arrange identical answers. Here the real parameters can depend on the experiment, since the combined exceptional set can be countably infinite.

#topic("VII", "INVERSE PROBLEMS")
= Two-dimensional endpoints <outlook>

How much of the polynomial list in Proposition 3.3 is needed in a given format? Suppose the two endpoints on a line have dimension and flattening rank two. The middle slices are matrices $T_j$. Divide the tensor by an entry of least valuation $A$, and in the normalized tensor let $L,R$ be the second endpoint Smith orders. Write $D$ for the least coefficient valuation of $det(sum_j X_j T_j)$ with independent variables. The two flattenings are named in row, column order.

#panel[
With gaps $a,b>0$, $a+b=1$, put
$ x=min(L,max(D-R,a D)), quad y=D-x. $
The original value is
$ -s A+a log(1+exp(-s x\/a))+b log(1+exp(-s y\/b)). $
]

To see the role of $D$, put the slice containing the unit into diagonal form $(1,c)$ and clear the first entries of the other slices. They now have the form
$ mat(0,v_j;u_j,d_j). $
Write $U,V$ for the least orders of the $u_j,v_j$ and $H$ for the least order among $c$ and the $d_j$. Then
$ L=min(U,H), quad R=min(V,H), quad D=min(H,U+V). $
The determinant uses the product of two linear forms whose coefficient valuations add. No cancellation with the terms involving the distinguished variable is possible. In particular $max(L,R)<=D<=L+R$. Row orders $(0,x)$ and column orders $(0,y)$ leave an integral tensor after division, proving the upper bound.

For the converse take any integral representation in Smith coordinates. Write $r$ for the sum of the two minimum orders, and $X,Y$ for the spreads. By testing entries, endpoint minors and the determinant polynomial,
$ r<=0, quad 2r+X<=L, quad 2r+Y<=R, quad 2r+X+Y<=D. $
Put $p=1\/(1+exp(s x\/a))$, $q=1\/(1+exp(s y\/b))$. Then $r+p X+q Y<=p x+q y$. For $p=q$ use the last constraint. For $p>q$ we have $x=L$, so combine the first, second and fourth with coefficients $1-2p,p-q,q$. The remaining case is symmetric. The Gibbs inequality at these probabilities gives the claimed lower bound.

#pagebreak()
#labeltext[VII   /   MULTIPLICATION AND EVALUATION]
= Four sheets with the same minor orders <four>

Over $QQ[[z]]$ take $x=(1,2,3,4)$. For $epsilon=0,1$ form the lattice $B_epsilon$ with basis
$ 1, quad u=z^2 x, quad b=z^3 (x^2+epsilon x^3), quad c=z^4 x^3. $
Each is an order. Indeed $u^2=z b-epsilon c$, and the other products of two nonunit vectors belong to $z B_epsilon$ since the lattice contains $z^4 O^4$. Modulo $z$ the product $u^2=-epsilon c$ is the only possible difference.

#panel[
Both have Smith orders $0,2,3,4$ and discriminant valuation $18$. On every subset of size $0,1,2,3,4$ the projected colength is respectively $0,0,2,5,9$. For three rows the leading minor is the Vandermonde times $1+epsilon sum_i x_i$ on those rows. For four rows it is the Vandermonde, after removing the column powers of $z$.

All the labelled evaluation values of Theorem E therefore agree. Regular multiplication on a tripod with three arms of length one distinguishes them. Theorem 11.13 gives arbitrarily large gaps in growing ranks.
]

== Measuring the difference

Index the basis from zero. The two reduced supports are
$ S_0={(0,i,i),(i,0,i):0<=i<=3}, quad S_1=S_0 union {(1,1,3)}. $
For either support take a probability distribution with marginal entropies $h_i$. Every tree functional on the original multiplication tensor is at least $sum_i h_i$. Here is the argument.

By Lemma 7.6 it suffices to work on the reduction. Both supports are tight with weights $0,1,3,2$ on each input and their negatives on the output. In power $N$ add a wire of size $ceil(exp(N h_i))$ between the two legs other than $i$, for each $i$. The product support stays tight by using separate digits for the weights. Give the new labels independent uniform laws. Every marginal now has entropy $N sum_i h_i+O(1)$. By #link("https://arxiv.org/pdf/1709.07851#page=32")[Strassen’s tight support theorem] the log asymptotic subrank is at least their minimum. Multiply by the width three and subtract the wire costs to get the bound after division by $N$.

Put $r=(sqrt(153)-11)\/16$, $A=(1+r)\/2$ and $B=(1-r)\/6$. Use mass $r$ at $(0,0,0)$ and $B$ at each other entry of $S_0$. The input lists are $p=(A,B,B,B)$ and the output list is $q=(r,2B,2B,2B)$. Since $A r=2B^2$, the product $p_i p_j q_k$ equals $A^2 r$ throughout $S_0$. Thus the entropy sum is $M=-log(A^2 r)$.

For $s>=log(A\/B)$ the value on $B_0$ equals $M$. For the upper bound in Theorem A take diagonal orders $-log p_i\/s$ on both inputs and $(-log q_k-M)\/s$ on the output. The center remains integral. The required extra order outside $S_0$ is at most one for nonzero output index and two for index zero, where all such coefficients are divisible by $z^4$.

For $B_1$ mix in a small mass at $(1,1,3)$. The derivative of the entropy sum is $log(A^2 r\/(2 B^3))=log(A\/B)>0$. Hence its log value is strictly larger at every such scale.

#pagebreak()
#labeltext[VII   /   BOUNDARIES OF THE RESULTS]
= Choosing the observation <boundaries>

== All tensor powers and the real signs
For the orders on page #nav(<four>), the tensor square gives projected colengths nine and eight on the labels $(i,5-i)$. Theorem 11.14 gives the general recovery result.

On page #nav(<queries>) take $t=plus.minus a$ with $0<a<1\/2$ transcendental. The absolute alternating counts are two and zero. Every projected colength in every power agrees, since each minor is polynomial in $tau$ with rational functions of $t$ as coefficients. In the common extension of Theorem 11.14 the residue field cannot be ordered. The ratio of the first two coefficients of the normal recovers a nonzero square on one path and a negative square on the other.

== Reading a threshold from signs
Put $v=(1,-t,0,0)$, $w=(0,0,1,-1)$. The sign vector $(+, +, 0, 0)$ at order one occurs exactly for $t<0$ (Theorem 11.15). In the square take all orders at least one. The coefficients at order one are
$ F_(i j)=A+B v_i+C w_i+D v_j+E w_j. $
Require $F_(1 2)=F_(1 3)=F_(2 1)=F_(3 1)=0$ and $F_(2 2)>0$. The solutions are positive multiples of $(1-t,-1,t,-1,t)$. Hence $F_(4 4)$ gives the sign of $1-3t$. Any rational threshold can be tested in some power by Theorem 11.17. Each power has only finitely many outcomes. See Corollary 11.18 for a sharp bound.

== A function with its critical scheme
Write the gradient as a matrix times generators of a complete intersection ideal. For a minimal list of the same size, generation is equivalent to invertibility of the matrix at the closed point by Nakayama’s lemma. Real inertia can depend on this matrix.

For a sum of signed primitives of $G_i (x_i)=product_j (x_i-r_(i j))$ with distinct real roots, the $i$th Hessian sign at the $j$th of $n_i$ ordered roots is the chosen sign times $(-1)^(n_i-j)$.

== An algebra or a family of matrices
Let $epsilon$ with $epsilon^2=0$ act by $z^h E_(2 1)$ on $O^2$, with $h>=0$. The semisimplification and mixed derivatives agree with the zero action of $epsilon$. Place the parameter one unit beyond a module site. Theorem 7.2 recovers $h$ from the decay rate.

At one placement and scale vary both lattices, keeping the same module lattice at both ends. By Theorem 10.3 equality for all choices gives integral conjugacy on any prescribed lattice. For general families see Proposition 10.4.

== More than one contact order
For $0,z^3,z,z+z^3$ the Smith list $0,1,4,5$ has gaps $1,3,1$. Theorem 13.7 recovers this tree from one triangle over all scales. Theorem 13.8 gives the first loss even for uneven branching.

== Questions left open
Is the largest tree functional unique on every tree? What determines the full planar value for uneven root clusters?
