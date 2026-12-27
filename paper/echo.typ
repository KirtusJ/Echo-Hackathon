#let blue = rgb("#9dd9ff")
#let gold = rgb("#ffde55")
#let dim = rgb("#7fa6bc")
#let faint = rgb("#395569")
#let showface = "Space Grotesk"
#let mono = "IBM Plex Mono"
#let prose = "Source Sans 3"
#let base = "https://github.com/KirtusJ/Echo-Hackathon"
#let repo(file, body) = link(base + "/blob/main/" + file, body)
#let small(body, c: blue, sz: 9pt) = text(font: mono, size: sz, tracking: .6pt, fill: c,body)
#let heading(body, sz: 33pt) = block(width: 100%,above: 0pt,below: 12pt)[
  #set par(leading:.46em)
  #text(font: showface, size: sz, tracking: -.68pt, body)
]
#let sub(body) = block(above: 16pt, below: 7pt, inset:(top:3pt))[#text(font:showface,fill:blue,size:16pt,body)]
#let lead(body) = block(above: 0pt,below: 14pt,inset:(top:3pt,bottom:4pt))[
  #set par(leading: .61em)
  #text(size:15.4pt,fill:blue,body)
]
#let figcap(body) = block(above: 4pt, below: 7pt)[#text(fill:blue,size:10.6pt,body)]
#let pull(body) = block(width:100%,above:13pt,below:12pt, inset:(left:14pt,top:3pt,bottom:3pt),stroke:(left:1.65pt+gold))[
  #set par(leading: .56em)
  #text(size:14.1pt,body)
]
#let eq(body) = block(width:100%,above:13pt,below:13pt,inset:(y:2pt))[
  #align(center)[#text(size:16pt,fill:white,body)]
]
#let seal(file, names) = {
  v(1fr)
  line(length:100%,stroke:.55pt+faint)
  v(4.5pt)
  repo("Echo/"+file+".lean",small(file+".lean",c:gold,sz:8.8pt))
  h(1fr)
  text(font:mono,fill:blue,size:8.4pt,names)
}
#let item(tag,body) = block(width:100%,above:11pt,below:11pt,inset:(y:2pt))[
  #grid(columns:(86pt,1fr),gutter:11pt,small(tag,c:gold,sz:9.5pt),[ #body ])
]
#let rule() = line(length:100%,stroke:.55pt+faint)
#let pic(name,w:100%) = image("plates/"+name+".png",width:w,alt:"ECHO "+name+" illustration")
#let start(section,title,deck:none) = {
 pagebreak(weak:true)
 block(width:100%,above:0pt,below:19pt)[#small(section,c:gold,sz:9.2pt)]
 heading(title)
 if deck != none { lead(deck) }
}
#set document(title:"ECHO · The geometry of a returning signal",author:"ECHO · Ontology Hackathon",keywords:("Fictional ontology","Operational geometry","Lean","Reversible signals"))
#set page(width:600pt,height:810pt,margin:(x:48pt,top:65pt,bottom:58pt),fill:black,
 header:context if counter(page).get().first()>1 [
    #small[ E C H O ] #h(1fr) #small(c:dim,sz:8.2pt)[A FICTIONAL ONTOLOGY]
 ],
 footer:context if counter(page).get().first()>1 [
    #small(c:dim,sz:8.4pt)[ONTOLOGY HACKATHON   /   02] #h(1fr) #small(c:white,sz:9.5pt)[#if counter(page).get().first() < 10 [0]#counter(page).display("1")]
 ])
#set text(font:prose, size:13.2pt, fill:white, lang:"en", hyphenate:false, kerning:true)
#set par(leading:.64em, spacing:1em, justify:false)
#show math.equation: set text(font:"STIX Two Math")
#show strong: set text(fill:blue,weight:"semibold")
#show link: set text(fill:blue)
#show raw: set text(font:mono,size:9.7pt,fill:blue)

#place(top+left,dy:-24pt,small[ONTOLOGY HACKATHON    /    ROUND 02])
#place(top+right,dy:-24pt,small(c:gold)[27 DEC 2026])
#place(top+center,dy:12pt,pic("one"))
#place(top+center,dy:127pt,pic("front",w:434pt))
#place(top+left,dy:577pt)[#heading(sz:28pt)[The geometry of a returning signal]]
#place(top+left,dy:625pt)[#text(size:15.5pt,fill:blue)[An experiment in fictional ontology at a single spatial point.]]
#place(top+left,dy:694pt)[#small(c:gold,sz:8.6pt)[ONE SITE     /     TWO REAL SAMPLES     /     EIGHT SPLITS]]
#place(top+right,dy:694pt)[#link(base,small(c:white,sz:8.6pt)[SOURCE ↗])]
#pagebreak()
#start("01    /    FINDING", [What came back?], deck:[The recovered pair is (3, 4), exactly the launch pair. Between those readings a single signal occupies 256 distinguishable histories.])
#grid(columns:(.95fr,1fr),gutter:20pt,
 [
   #sub[The construction]
   The spatial set has exactly one point. A clock, a writable register and a rule for delaying a branch let that point carry a growing number of alternatives.

   A network made of two fixed dividers, sign changes and quarter-turns can approximate any normalized pure preparation of the chosen finite size. Its reverse tests the overlap with that preparation.
 ],
 [#pic("tree")])
#pull[The same machine admits incompatible answers to “how far apart?” One family of tests gives a cube. Another puts every pair of distinct basis addresses at distance one.]
#sub[The claim that fails]
A point alone determines none of this machinery. A real wave machine at one site reproduces the interference patterns and correlation scores. The equations give deterministic output weights. No single click, independent laboratory or empirical world follows from them.

#sub[How to read the evidence]
The white equations refer to the model. Yellow labels identify a test or a limit. Each technical page links to the Lean source nearest its argument. The film shows a depth-eight run and separate experiments. The illuminated curves on the cover are an artistic projection of terminal phases.
#seal("Link","out_step   /   final_echo   /   from_devices")

#start("02    /    PREMISES", [What can a point carry?],deck:[The singleton has topological dimension zero. Its temporal degrees of freedom, storage capacity and state-space dimension are different quantities.])
#item("S0   SITE", [One spatial address, integer time and one real sample per tick on the line. A finite packet can carry two real numbers. The receiver writes into a separate register.])
#rule()
#item("S1   CLOCK", [A bounded bilateral solution of a fixed second-order recurrence serves as a carrier. The selected example repeats after four ticks. A separate gate opens and closes the packet envelope.])
#rule()
#item("S2   PATHS", [Each coherent fork sends one arm through an integral delay. A stage uses the same delay on every prefix. We demand a full interval of occupied slots with no collisions. Wires and storage are real resources of this fiction.])
#rule()
#item("S3   CONTROL", [Scheduled gates may address arms, reverse a sign, mix two real quadratures in parallel and preserve all unused ports. The two installed dividers have squared fractions $1/2$ and $1/3$. The same clock phase reference is available to every arm.])
#rule()
#item("S4   READ", [One common response function is tested on all real amplitudes. It must be nonnegative, calibrated, ordered on the positive axis, invariant under a tick and balanced in the two experiments on pages 12–13.])
#rule()
#item("S5   RETURN", [Undo the controls in reverse order. Compare both signed samples and every difference output. A copy of an unknown state may not be silently discarded.])
#pull[Remove time and storage and keep a constant scalar on the same point. That model satisfies the spatial premise and has no branches, probes or clicks.]
#seal("Kit","Tests   /   fixed_detector")

#start("03    /    THE CARRIER", [What forces a clock?], deck:[Suppose the only primitive signal is a real sequence. Before choosing a quarter-turn, ask which recurrences can sustain a nontrivial oscillation forever.])
#eq[$s_(t+2) = p s_t + q s_(t+1), quad t in ZZ$]
Fix real constants $p,q$. Demand the existence of just one solution bounded over *both* directions of time with $s_2 != s_0$. Within this class of recurrences, the exact answer is
#eq[$p = -1, quad -2 < q < 2.$]

#sub[Why two independent directions appear]
Put $D=s_0 s_2-s_1^2$. If $D=0$, departure forces $s_0 != 0$. The ratio $r=s_1/s_0$ is a characteristic root. The residual $s_(t+1)-r s_t$ obeys a first-order recurrence and vanishes at zero. It vanishes everywhere, including in the degenerate recurrence. A nonzero bilateral geometric signal bounded in both directions needs $r=plus.minus 1$, contrary to departure.

With $D != 0$, the trace and its shift span the sample plane. Each pair therefore has a bounded bilateral extension. Under a tick the determinant of two trajectories scales by $-p$, so $abs(p)=1$. If $p=1$, a growing mode or a mere swap remains. For $p=-1$, the endpoints $abs(q)=2$ permit linear growth and the exterior admits a growing mode.

#sub[Four exact samples, under the same assumptions]
#eq[$p = (s_2^2-s_1 s_3)/D, quad q=(s_0 s_3-s_1 s_2)/D.$]
The reconstruction assumes the recurrence and the global bound. A four-sample observation cannot establish either. Small $abs(D)$ also makes numerical identification hazardous.
#seal("Oscillator","one_trace   /   hankel_ne_zero   /   identify")

#start("04    /    COMPLEX STRUCTURE",[A phase from two samples],deck:[The elliptic clock conserves a quadratic quantity that can be read from three samples. This also proves sufficiency of the stable branch.])
Let $c=q/2$, $h=sqrt(1-c^2)>0$. For consecutive samples $(a,b)$ the forward step is $T(a,b)=(b,-a+q b)$. Then
#eq[$ Q(a,b)=a^2+b^2-q a b = (h a)^2+(b-c a)^2. $]
Substitution shows $Q(T z)=Q(z)$ and $Q(s_t,s_(t+1))=s_(t+1)^2-s_t s_(t+2)$. Positive definiteness and invertibility bound all integer iterates. The initial pair $(1,0)$ gives a departure. Write $K=(T-c I)/h$. The recurrence gives $K^2=-I$. Among real linear operators commuting with the tick, only $K$ and $-K$ square to $-I$.

#grid(columns:(1fr,193pt),gutter:17pt,
 [
  #sub[The choice used on screen]
  Two successive two-tick reversals, $s_2=-s_0$ and $s_3=-s_1$, select $q=0$. We orient the sample plane by a *backward* tick, $J(a,b)=(-b,a)$. One forward shift would give the opposite sign.

  A real-linear map commuting with $J$ has matrix $mat(u,-v;v,u)$. Under $(a,b) ↔ a+i b$ it multiplies by $u+i v$. With many such modes the commuting maps are general complex matrices.
 ], [
   #v(12pt)
   #pic("clock")
   #figcap[The four backward shifts of $(3,4)$ all have power 25.]
 ])
#pull[This is a conditional complex structure. At $q=-1$ the tick has period three. No integer delay implements a quarter-turn there, even though the algebra contains one.]
#seal("Oscillator","trace_clock   /   clocks_iff   /   no_delay_quarter")

#start("05    /    TEMPORAL GEOMETRY",[How a time slot gets an address],deck:[Open a window on the carrier. Each transmitted frame contains four samples $(a,b,-a,-b)$. Every branch is now an alternative arrival time at the same spatial site.])
At stage $j$ one arm waits $d_j$ whole frames. The other passes immediately. Delays are nonnegative integers and shared across a stage. For a path $S$ choosing the delayed arms, its arrival is
#eq[$A(S)=sum_(j in S) d_j.$]
#sub[The packing theorem]
Demand coverage of slots $0,…,2^n-1$. There are exactly $2^n$ subsets. Coverage alone leaves no collision or extra arrival. For $n>0$ this forces the delays, up to order, to be
#eq[$1, 2, 4, …, 2^(n-1).$]
Start with the empty selection filling only zero. Suppose $k$ selected delays have total $2^k-1$ and fill every slot up to that total. Reaching $2^k$ requires an outside stage. Its delay is at most $2^k$ and cannot be smaller, since its singleton would duplicate an existing arrival. Adjoin it. This doubles the packed block. Conversely binary expansion gives every required slot. At depth zero the list is empty.

#sub[Where the deduction breaks]
If a delay can depend on the prefix, the four paths can arrive in order $0,3,1,2$. Use root delay 1 and second delays 3 and 1. The shared-stage conclusion is then unavailable.

A nonzero finite train cannot obey the unbroken four-tick law forever. The window, frame clock and buffer are essential. Even a packed train can hide which stage supplied each binary place.
#seal("Delays","schedule_iff   /   needs_envelope   /   permutation_blind")

#start("06    /    COMPLETE CLEAN CIRCUIT",[Every gate has an inverse],deck:[At depth $n$ the full register consists of one input and $2^n-1$ detail ports. Preparing them all blank selects one trajectory in a reversible network.])
#eq[$ H(u,v)=((u+v)/sqrt(2),(u-v)/sqrt(2)), quad H^2=I.$]
#item("01   SEED", [Start with $z=(3,4)$ at one site and blank auxiliaries. The zero-depth run is the identity.])
#item("02   SPLIT", [For $k=0,…,n-1$, pair each of the $2^k$ active modes with a blank. Apply $H$, then apply $J$ to the right output. Append the branch bit. Assign the most significant delay first in the film.])
#item("03   APEX", [Slot $a$ holds $2^(-n/2) J^(w(a)) z$, where $w(a)$ is its number of set bits. All leaves have equal power. The clean experiment reads no path into an unmodelled register.])
#item("04   UNDO", [For $k=n-1,…,0$, undo the right tick on each sibling pair and mix with $H$. Retain the sum for the next level and a difference for the corresponding original blank. A frame controller may instead undo all path ticks before the timed collection.])
#item("05   CHECK", [Require every difference to be $(0,0)$ and the root to be exactly $z$. The identity holds for every finite depth. The general balanced tree is invertible on source plus details. For $n>0$ this fixed tree with blank details cannot produce every leaf array by varying the root alone.])
#pull[Each direction visits $2^n-1$ forks. Adding a bit doubles the address capacity. It also consumes auxiliary ports. Spatial dimension stays zero.]
#seal("Exact","step   /   clean   /   scar")

#start("07    /    AN ACTUAL RETURN TIME",[The earliest common return],deck:[Recovering the source means running a causal device. Nothing in the model moves a signal into its own past.])
Let $R$ be the stages already undone. Complement each original wait by delaying its early sibling on the return. A path $S$ then sits at time $A(S union R)$. Two signals coincide exactly when they agree outside $R$. After the last stage all paths meet at
#eq[$ L=sum_j d_j=2^n-1 " frames". $]
The latest original arrival is already at $L$. In the full-frame idealization the complementary waits attain this common alignment time. Dedicated lines need $L$ frame positions per direction in this construction. That count is an implementation cost, without a memory optimality claim.

#sub[All scalar ticks, including silence]
A controller with the known schedule can undo $J^(w(a))$ on each received frame. The checked scalar receiver waits one further tick for the second quadrature. With zero-based sample indices, its four returning samples begin at $4L+1$. For $n=8$ the exact trace is

#grid(columns:(1fr,1fr,1fr,1fr),gutter:10pt,
  ..((1021,3),(1022,4),(1023,-3),(1024,-4)).map(pair => [
    #line(length:100%,stroke:.8pt+blue)
    #small(c:blue)[TICK #pair.at(0)]
    #v(3pt)
    #text(font:showface,size:34pt)[#pair.at(1)]
  ])
)
#v(7pt)
All other output samples are zero. The output register overlaps the last incoming frame (ticks 1020–1023). Each frame is read from its first pair. Its redundant tail is ignored. This receiver suffices on encoded inputs. We do not prove its extra tick necessary. Stage order is invisible here because permuting bits preserves their sum.
#seal("Delays","film_echo   /   serial_causal   /   serial_echo")

#start("08    /    AN ADVERSARIAL RETURN",[A pulse in the wrong port],deck:[Flip the sign of every leaf in the first right subtree. A verifier that sees only power cannot distinguish the two acquisitions.])
#grid(columns:(1fr,1fr),gutter:15pt,small[CLEAN  /  256 PORTS],small(c:gold)[HALF-TURN  /  128 CHANGED])
#v(8pt)
#pic("signs")
#figcap[Each clock hand carries a signed amplitude. Both arrays have total power 25. The highlighted lower half in the second array differs by a half-turn.]
#sub[Where the signal went]
The two halves return internally without error. At the root, after undoing the right tick, the final pair is $(z/sqrt(2),-z/sqrt(2))$. The sum cancels. The difference is $z$. No power has disappeared.

#grid(columns:(1fr,1fr),gutter:21pt,
 [#small[CLEAN RETURN] #v(3pt)
  #text(size:16pt)[Source $(3,4)$ \ Root detail $(0,0)$]],
 [#small(c:gold)[FAULT RETURN] #v(3pt)
  #text(size:16pt)[Source $(0,0)$ \ Root detail $(3,4)$]])
#v(10pt)
All 254 other detail outputs are zero. A receiver told about the fault can undo it. The failed claim was perfect recovery by the *unchanged* receiver. Folding signs, swapping equal-power addresses and dropping the detail are explicit rejection tests in the replay.
#seal("Link","in_step   /   final_echo   /   diagnosed")

#start("09    /    GEOMETRY I",[Which histories are near?],deck:[Prepare an equal coherent pair of paths. Put a minus sign on each arm whose chosen bit is set, then recombine. The difference port knows whether the two answers agree.])
For a nonzero probe $z$ and bit replies $b,c$, the difference amplitude is $((−1)^b−(−1)^c)z/2$. It is zero on agreement and $plus.minus z$ on disagreement. Summing both powers instead gives $Q(z)$ in every case.

#grid(columns:(1fr,230pt),gutter:15pt,
 [
  #sub[Count the positive answers]
  Test each coordinate once with equal weight. For nonzero excitation the count is exactly Hamming distance. The power law is unnecessary here. A detector need only be silent at zero and positive at both $z$ and $-z$.

  With a silent source, every distance is zero. A parity-only detector confuses $00$ and $11$.
 ],[
  #v(9pt)
  #pic("map")
  #figcap[From the all-zero word, 70 of the 256 histories differ in four bits. A vertex is a history. A line joins two that differ in one bit.]
 ])
#sub[What is unique?]
A separating menu of $m$ binary tests gives an injection of $2^n$ words into $2^m$ answers, so $m>=n$. At equality the code is bijective. Thus a minimum-length menu gives a cube up to relabelling. On *named* histories only coordinate permutations and independent bit complements preserve all distances.

Replace the second answer by the exclusive-or of the first two. The code stays invertible but the pair $00,10$ moves from distance one to two. Append parity as an extra test instead, and even the abstract space changes. Every old unit edge now has length two. No unit edges remain for $n>0$.
#seal("History","detector_iff   /   rigidity   /   extra_probe_obstruction")

#start("10    /    LOCALITY",[One slot can cross the cube],deck:[Chronological order and probe distance disagree most sharply at a binary carry. The two adjacent frames below are as far apart as possible in the eight-cube.])
#v(4pt)
#grid(columns:(94pt,1fr),rows:2,gutter:12pt,align:horizon,
  small(c:gold)[SLOT 127],text(font:mono,size:34pt,tracking:3pt)[01111111],
  small(c:gold)[SLOT 128],text(font:mono,size:34pt,tracking:3pt)[10000000])
#v(7pt)
#rule()
#sub[The price of a local operation]
Let a controller output, at slot $A(S)+L$, the independent input carried at $A(p(S))$. Such a causal route exists for arbitrary input frames exactly if
#eq[$ A(p(S)) <= A(S)+L quad "for every" S. $]
If it fails, change just the future input. The observed prefix remains unchanged, but the requested output must change. If it holds, a controller can store the prefix and read the required entry when due.

Toggling bit $i$ costs worst-case latency $d_i$. With stage-uniform packed delays the least uniform allowance at positive depth for *all* routes moving by at most one bit is therefore $2^(n-1)$ slots. At depth eight this is 128. Arbitrary routes may reuse data. Permutations already force the bound. A known train could be predicted.

#sub[A conditional light cone]
If each update reads only a vertex and its unit neighbours, agreement of two inputs on a radius-$k$ ball forces agreement at the centre after $k$ updates. Induct on $k$ using the triangle inequality. Complementing every bit is an allowed lossless permutation if that separate locality rule is removed. It can jump distance $n$ at once.
#seal("Delays","middle_carry   /   routing_iff   /   local_latency")

#start("11    /    RESPONSE I",[One input and a third],deck:[Two fixed devices can constrain an entire response function. The word “fixed” concerns the divider ratios. Their tests still range over a continuum of inputs.])
Write $F(a,b)$ for one port's nonnegative reading. Set $F(1,0)=1$. On the positive real axis require a nondecreasing response. Write $w(x)=F(sqrt(x),0)$ for $x>=0$. Conservation at the one-third divider says
#eq[$w(3x)=w(x)+w(2x).$]
#sub[1   Bound the response ratio]
Set $g(x)=w(x)/x$ for $x>0$. For $a>0$, a function with this recursion, nonnegative on $[a,3a]$, is nonnegative above $a$. Extend the interval by factors of $3/2$, using the two children $t/3,2t/3$. Apply this to $w(3)t-w(t)$ on $[1,3]$. For $0<x<=1$, apply it to $3 x w(t)-t w(x)$ on $[x,3x]$ and evaluate at 1. Hence $g$ is bounded.

#sub[2   Recover doubling]
Both $g$ and $D(x)=g(2x)-g(x)$ obey $3f(3x)=f(x)+2f(2x)$. If $M=sup D>0$, a parent within $epsilon/3$ of $M$ forces both children within $epsilon$. Choose a sufficiently close parent and descend $n$ levels. For some $u>0$ all increments $D(2^j u)$, $0<=j<n$, exceed $M/2$. Summation contradicts boundedness. Repeat for $-D$. Thus $w(2x)=2w(x)$.

#sub[3   Squeeze between scales]
Tripling follows. Calibration fixes $w$ on $2^j 3^k$ for all integer exponents. These scales are dense on the positive axis because no positive powers of two and three coincide. Order traps $w(x)$ at $x$. The recursion fixes zero.
#pull[This is a functional equation over all amplitudes. Finite numerical agreement is strictly weaker.]
#seal("FiniteMenu","third_forces_half   /   scale_between   /   one_iff")

#start("12    /    RESPONSE II",[Killing the mixed term],deck:[Tick symmetry alone leaves room for an anisotropic detector. A second test admits two occupied inputs. Page 25 shows what it can do on its own.])
Let $J(a,b)=(-b,a)$, $r=1/sqrt(2)$. Require $F(J z)=F(z)$. Put $z=(a,b)$ and $v=(0,c)$. The second test is
#eq[$ F(r(z+v)) + F(r(z-v)) = F(z)+F(v). $]
The third-divider test fixed $F(0)=0$. With $v=0$ we now have $2 F(r z)=F(z)$. The tick fixes both axes from the positive one. Define $g_a(b)=F(a,b)-a^2-b^2$. Subtraction of the known terms gives
#eq[$g_a(b+c)+g_a(b-c)=2g_a(b).$]
#sub[Why Jensen pathologies do not survive]
Since $g_a(0)=0$, the function is odd. Interchange $b,c$ in the identity and add to obtain additivity. For $a>0$, tick symmetry gives $g_a(a)=g_a(-a)$, so $a$ is a period. On $[0,a)$ nonnegativity and oddness bound $abs(g_a)$ by $2a^2$. Reduce $n b$ modulo the period. Boundedness of $n g_a(b)$ for every $n$ forces zero. Two ticks cover negative $a$.
#eq[$F(a,b)=a^2+b^2.$]
#sub[Where a tempting proof breaks]
The maximum of the two squared components survives tick symmetry and every real scalar split. It gives one at $(1,1)$ instead of two. It fails the occupied-port test. Conversely the power function passes the full list.

An alternative test retains nonnegativity and calibration. Assume full phase symmetry and use only orthogonal inputs $(a,0),(0,b)$ with unknown common gain $k$ on their sum and difference. Exactly the responses $d+(1-d) Q$, $0<=d<=1$, pass, subject to $d=1$ or $k^2=1/2$. A silent blank fixes $d=0$.
#seal("Kit","Tests   /   axis   /   fixed_detector")

#start("13    /    NEGATIVE CONTROLS",[Two false shortcuts],deck:[These are tests with a blank second input. Neither counterexample passes the full two-input balance law.])
#sub[Only halving, even with monotonicity]
For intensity $x>=0$, take
#eq[$B(x)=sup_(j in ZZ) min(2^j,2x-2^j), quad f(x)=(x+B(x))/2.$]
Each tent rises with slope two and then stops. Their supremum stays between zero and $x$. The intensity response $f$ is calibrated, doubles when $x$ doubles, and its secant slopes lie in $[1/2,3/2]$. Yet $f(3/2)=5/4$. This violates the third test despite passing every equal split.
#v(6pt)
#align(center)[
 #box(width:436pt,height:105pt)[
  #let px(x) = (16+x*95)*1pt
  #let py(y) = (95-y*21)*1pt
  #place(line(start:(px(0),py(0)),end:(px(4),py(4)),stroke:1pt+blue))
  #let pts = ((0,0),(.25,.25),(.375,.3125),(.5,.5),(.75,.625),(1,1),(1.5,1.25),(2,2),(3,2.5),(4,4))
  #for i in range(1,pts.len()) {
    let (a,b) = pts.at(i - 1)
    let (x,y) = pts.at(i)
    place(line(start:(px(a),py(b)),end:(px(x),py(y)),stroke:1.65pt+gold))
  }
  #for i in range(5) {
    place(dx: px(i)-3pt,dy:py(0)+3pt,small(str(i),sz:7.6pt))
  }
  #place(dx:18pt,dy:4pt,small[POWER])
  #place(dx:18pt,dy:21pt,small(c:gold)[HALVING CONTROL])
 ]]
#figcap[Intensity along the horizontal axis. The first quarter-unit is compressed into its endpoint chord. The yellow segments beyond it are exact.]
#sub[Only rational squared fractions]
Set $w(x)=x$ on rational inputs and $x/2$ on irrational inputs. A nonzero rational factor preserves irrationality, so this rule passes every rational squared fraction. It is phase invariant and nonnegative. It fails axis order. The density of the test menu cannot replace that missing assumption.
#seal("Carrier","dyadic_gap   /   rational_insufficient   /   quadrature_iff")

#start("14    /    CONTROLS",[What the two gates can build],deck:[Separate a tunable mathematical construction from its implementation. A dial in a proof may require an arbitrarily long sequence of fixed gates.])
A real reflection acts on two modes in parallel on both samples.
#eq[$ M(c,s)(u,v)=(c u+s v, s u-c v), quad c^2+s^2=1. $]
Install only the balanced $H$ and the third divider $B=M(1/sqrt(3),sqrt(2/3))$. A sign on the second input followed by $B$ rotates the two ports by $phi=arccos(1/sqrt(3))$. Applying this twice gives $alpha=2 phi$ with $cos alpha=-1/3$.

#sub[Infinite order from a small integer recurrence]
Put $A_n=3^n cos(n alpha)$. The cosine addition law gives
#eq[$A_0=1, quad A_1=-1, quad A_(n+2)=-2 A_(n+1)-9 A_n.$]
For $n>0$, $A_n$ has residue $-1$ modulo three. Hence $cos(n alpha)$ cannot be one. The ratio $alpha/(2 pi)$ is irrational. The standard density theorem for the subgroup generated by $alpha$ and $2 pi$ now supplies simultaneous approximations to both components of every unit dial.

#sub[Finite means finite]
Conjugation by the arm sign gives the inverse rotation. A final sign on the input side yields the desired reflection. Each integer $k$ specifies a finite word with dial $(cos(k alpha),sin(k alpha))$. These words form a useful dense subfamily. They do not exhaust the available circuits. No gate count at a requested precision follows from the density proof.
#pull[Universality of a coordinate limit says nothing yet about the cost of acquiring a frame or programming a switch.]
#seal("Dials","arm_sign   /   made   /   limits")

#start("15    /    PURE PREPARATIONS",[A tree and its missing operation],deck:[Choose one unit vector as the target. The tunable tree can make it exactly. This leaves a great deal of freedom in principle, but the wiring prohibits some transformations.])
#grid(columns:(1fr,196pt),gutter:13pt,
 [
  #sub[Build from the leaves up]
  At each fork, take the Euclidean norms of the two target subtrees. Divide each by their joint norm to obtain the dial. When both vanish use $(1,0)$. Recurse until the root receives the unit source.
  #sub[Give each leaf its phase]
  Apply $H$, a right tick, $M(c,s)$, a second right tick, then $H$. Starting at $(z,0)$ this returns $((c+i s)z,0)$. The auxiliary port is blank again.
 ],
 [#pic("fork")
  #figcap[Branch shape is a drawing convention. The clock hands encode phases.]]
)
#sub[Reverse it to ask a question]
For any normalized target $x$ on $N=2^n$ histories there is a tunable preparation using $N-1$ fork dials and $N$ phase dials. On input $y$, running its inverse returns the following complex number to the root.
#eq[$⟨ x,y ⟩ = sum_j overline(x_j) y_j.$]
The other outputs hold the residual power. Substitution of finite dials into this tree gives a single sequence of preparations converging to $x$. For each fixed $y$ their root readings converge to $abs(⟨ x,y ⟩)^2$.

#sub[An impossible request]
At depth $n>=2$ excite only a left-subtree detail input. A single outward tree yields zero on the right half. Swapping left and right detail subtrees before applying a tree can give nonzero power there. Thus even this simple input permutation cannot always be absorbed into its settings.
#seal("Projection","filter   /   same_ray   /   no_swap")

#start("16    /    GEOMETRY II",[A distance made of readings],deck:[Forget how the bits were named. For two unit signals, take the supremum of the difference in their root readings over the family of filters built from finite words.])
Write $W_p(x)$ for the return power of filter $p$. Let $c=⟨ x,y ⟩$. The sharp result is
#eq[$ Delta(x,y) = sup_p abs(W_p(x)-W_p(y)) = sqrt(1-abs(c)^2). $]
This is the familiar pure-state trace distance. It is a pseudometric on normalized signals. Two signals have zero distance exactly when one is a common unit phase times the other. It is therefore a metric on rays.

#sub[Upper bound without a measurement postulate]
Let $d=sqrt(1-abs(c)^2)>0$, $m=1+d$ and $z=m x-overline(c)y$. Direct expansion gives $norm(z)^2=2d^2 m$. For a unit test template $f$ put $A=⟨ f,x ⟩$ and $B=⟨ f,y ⟩$. Then
#eq[$ abs(m A-overline(c)B)^2-abs(m B-c A)^2=2d m (abs(A)^2-abs(B)^2). $]
The first square is bounded by $norm(z)^2$ by the root energy identity. Drop the subtracted square, divide by $2d m$ and repeat with the inputs exchanged. This bounds the absolute reading gap by $d$.

#sub[Sharpness]
Use $z/norm(z)$ as the ideal filter. The difference of its two squared overlap magnitudes is $d$. More explicitly the numerator is $d^2(m^2-abs(c)^2)$ and the common denominator is $2d^2 m$. The approximating finite filters reach this value in the limit. If $d=0$, the common-phase result handles the remaining case.
#pull[Distinct basis addresses are orthogonal. Every such pair has distance one here, even when the bit-probe distance is eight.]
#seal("Supremum","gap_identity   /   sharp   /   formula")

#start("17    /    TWO MODES",[A sphere, with no spatial radius],deck:[For two modes a second description of the ray metric can be drawn. The sphere labels states, not locations.])
#grid(columns:(1fr,229pt),gutter:13pt,
 [
  #sub[Three contrasts]
  Write $u=a+i b$, $v=c+i d$. The difference of balanced output powers is $X$. Turn the first arm by $J$ before mixing to obtain $Y$. Compare the two uncombined inputs for $Z$.

  $X=2(a c+b d)$

  $Y=2(a d-b c)$

  $Z=a^2+b^2-c^2-d^2$
 ],[
   #pic("sphere")
   #figcap[The yellow curve follows a changing pair in the film. It is an illustrative control sequence.]]
)
#sub[Coverage and ambiguity]
With $S=abs(u)^2+abs(v)^2$, expansion gives $X^2+Y^2+Z^2=S^2$. Every unit sphere point $(x,y,z)$ has a lift. Divide $(1+z,x+i y)$ by $sqrt(2(1+z))$ unless $z=-1$. At that pole take $(0,1)$. Exact coverage here concerns the state space and tunable preparation. Fixed words suffice in the closure.

For normalized signals the three readouts agree exactly when a common phase relates the inputs. If $r,s$ are their sphere vectors,
#eq[$2 abs(⟨ u',v' ⟩)^2=1+r dot s, quad Delta(u',v')=norm(r-s)/2.$]
Here $u',v'$ denote the two complete normalized preparations. A common sign is invisible to these tests. Returning the *signed* source therefore requires a stronger check than returning to its ray.
#seal("Optics","readout   /   fibres   /   onto   /   overlap")

#start("18    /    THE CORRELATION TEST",[Two bits at one site],deck:[Create two occupied modes with matched phases. A balanced split on the first bit followed by exchanging slots 10 and 11 prepares $(1,0,0,1)/sqrt(2)$ in binary order.])
The first address analyser is identity or $H$. The second has rows $(c,plus.minus s)$ and $(minus.plus s,c)$ with $c^2+s^2=1$. Separate address actions commute. This is a statement about array indices. The apparatus is global.

#sub[An explicit comparison]
Set $h=1/sqrt(2)$ and take the ideal reference $c=4/5,s=3/5$. For each choice of settings the output vector below has unit power. Its two marginals are uniform. With outcome signs plus for bit zero and minus for bit one, $E$ is the even power minus the odd power.
#v(5pt)
#grid(columns:(76pt,1fr,57pt),rows:5,gutter:(8pt),align:(left+horizon,left+horizon,right+horizon),
 small[SETTINGS],small[SIGNED OUTPUTS   /   00, 01, 10, 11],small[CORR.],
 [00],[$h(4,-3,3,4)/5$],[$7/25$],
 [01],[$h(4,3,-3,4)/5$],[$7/25$],
 [10],[$(7,1,1,-7)/10$],[$24/25$],
 [11],[$(1,7,7,-1)/10$],[$-24/25$])
#v(7pt)
#rule()
#eq[$S=E_(0 0)+E_(0 1)+E_(1 0)-E_(1 1)=62/25.$]
For any preassigned four signs $L_0,L_1,R_0,R_1$, exactly one of $R_0+R_1$ and $R_0-R_1$ vanishes. The CHSH sum is therefore $plus.minus 2$. A single nonnegative normalized mixture of such tables obeys $abs(S)<=2$.
#pull[The displayed intensities violate this table bound. The same four real amplitudes also constitute a classical wave realization. No distant detections were produced.]
#seal("Bell","path_sum   /   intensity_law   /   joint_bound")

#start("19    /    EXACT VERSUS IDEAL",[Why 2.48 is out of reach],deck:[The reference score of 2.48 is exact in the tunable comparison. It is impossible as a raw score in the finite repertoire with a unit basis input and blank ports.])
#sub[The obstruction]
Write out every real sample separately. A layer has entries from zero, signs and the signed square roots of $1/2, 1/3, 2/3$. For each entry $x$, $(6x)^2$ is an integer, so $6x$ is an algebraic integer. Addition and multiplication preserve algebraic integrality.

After $L$ layers, $6^L$ times every coordinate is an algebraic integer. If a coordinate is a rational $a/b$ in lowest terms, $b$ must divide $6^L$. In particular the coefficient $4/5$ cannot occur. The same reasoning with products excludes a two-sample power of $16/25$ and a raw sum of signed powers equal to $62/25$. Extra real inputs or arbitrary division would change this statement.

#sub[An attainable replacement]
Choose identical records and four applications of the third reflection, interleaved with signs, per second-analyser rotation. Take opposite directions for the two settings. At twice the angle $alpha$ of page 15,
#eq[$ c=-7/9, quad s=-(4sqrt(2))/9, quad c^2+s^2=1. $]
This is a finite device. The first analyser, address preparation, routing and binary signs are additional operations. The score is
#eq[$ S=2(c^2-s^2)+4c s=(34+112 sqrt(2))/81>2. $]
#v(5pt)
#grid(columns:(1fr,1fr),gutter:20pt,
 [#small(c:gold)[FIXED GATES] \ #text(size:33pt,font:showface)[2.3752] \ #text(size:10pt)[Rounded. The exact expression is above.]],
 [#small[IDEAL REFERENCE] \ #text(size:33pt,font:showface)[2.4800] \ #text(size:10pt)[Exact with the additional real setting.]])
#seal("FiniteTest","implemented   /   four   /   finite_witness")

#start("20    /    RECORDS",[How much returns?],deck:[Use the same preparation parameters in two separate trials. One recombines paths. The other measures correlations between two address bits.])
Let real unit record vectors $p,q$ accompany the two alternatives. Their signed overlap $v=p dot q$ lies in $[-1,1]$. For the main comparison take $0<=v<=1$. If the inverse acts only on the paths, the unwanted output carries
#eq[$D=norm(p-q)^2/4=(1-v)/2.$]
The intended output carries $1-D$. Orthogonal records divide the power equally. Zero residual requires identical records for this fixed recombination. A negative overlap can also encode a known relative phase.

#grid(columns:(1fr,229pt),gutter:16pt,[
 #sub[Correlation trial]
 Real path coefficients $a,b$ give weight $norm(a p+b q)^2=a^2+b^2+2v a b$. The reference settings therefore give
 #eq[$S=(14+48v)/25.$]
 For $0<=v<=1$ the reference has a common table iff $v<=3/4$, or $D>=1/8$. For either sign the test is $abs(v)<=3/4$, or $1/8<=D<=7/8$. The threshold belongs to these settings.
],[
 #v(4pt)
 #pic("scores")
 #figcap[Blue is the tunable reference. Yellow is the supremum over rotations. The dot pair marks 25% loss. The dashed line is 2.]
])
#sub[Retuning]
With the first analyser fixed as before, the general score is $2(c^2-s^2)+4v c s$. The vector $(c^2-s^2,2c s)$ has unit length. Align it with $(1,v)$ to obtain the tunable maximum $2sqrt(1+v^2)$. A sequence of finite circuits approaches that value. Every positive overlap permits a strict violation at some finite setting.
#seal("Retune","fixed   /   eighth   /   signature   /   envelope")

#start("21    /    THE QUANTIFIERS",[Every fixed list can fail],deck:[For every positive overlap there is a finite test that rules out a common sign table. There is no single finite menu of these four-setting tests that works for every positive overlap.])
For one unit dial put $a=c^2-s^2$, $b=2v c s$. The four correlations are $a,a,b,-b$ and each marginal is uniform. Applying the bound on page 19 with and without interchanging the right settings gives $abs(a+b)<=1$ and $abs(a-b)<=1$. Together these require
#eq[$ abs(a)+abs(b)<=1. $]
#sub[Why this is sufficient]
For each assignment of signs $(L_0,L_1,R_0,R_1)$ assign the following weight. The inequality ensures that all sixteen are nonnegative.
#eq[$ w=cases((1-abs(b)+a L_0 R_0)/8 & "if" R_0=R_1, (abs(b)+b L_1 R_0)/8 & "otherwise"). $]
Summing gives one. Sorting assignments by each output pair gives exactly $(1+E)/4$ per matching pair and $(1-E)/4$ per mismatching pair at correlation $E$. This constructs a common table for all four settings at that dial.

#sub[Why a finite list fails]
If $c s=0$, that device has a table for every $v$. Otherwise the positive number $(1-abs(a))/(2 abs(c s))$ is its overlap allowance. Take the minimum of 1 and all allowances from nonzero products. It remains positive. A finite rotation produces a record with positive overlap smaller than this bound. Every listed dial then has a table, yet another finite rotation violates the bound for those very records.
#pull[A #link(base+"/issues/3#issuecomment-8129226648")[stronger coupling] works across passing dials. Draw independent fair signs $L_0,L_1$ and one independent uniform $U$ on $[0,1)$. For every admissible right column $(a,b)$ use $+1$ if $2U<1+a L_0+b L_1$, else $-1$. The conditional mean gives both correlations. This step is by hand.]
#seal("FiniteList","exact_test   /   common_radius   /   finite_records")

#start("22    /    THE OBSERVER",[Can a memory survive the echo?],deck:[A flag can report that the machine ran. Retaining information about the unknown input while returning every possible signal is a stronger demand.])
Use finite real arrays, real dot products and product tags. A fixed operation $U$ preserves inner products. The ready state $b$ has unit norm. Suppose two unit signals $x,y$ return perfectly with unit tags $p,q$.
#eq[$U(x ⊗ b)=x ⊗ p, quad U(y ⊗ b)=y ⊗ q.$]
Preservation implies $⟨x,y⟩=⟨x,y⟩⟨p,q⟩$. A nonzero overlap forces the tags to agree. For a device restoring *all* states the balanced superposition connects even orthogonal inputs. For the two-state argument with purely imaginary complex overlap, a compatible lifted tick commuting with $U$ suffices. The real universal result needs no such lift.

#sub[Quantifying the obstruction]
For nonexact restoration let $epsilon_x,epsilon_y$ be Euclidean distances from the desired product outputs, in the full real array. Inner-product preservation and Cauchy–Schwarz bound the error below.
#eq[$epsilon_x+epsilon_y >= abs(⟨x,y⟩)(1-⟨p,q⟩).$]
Now suppose $x,y$ are orthogonal and restored exactly with those tags. Set $z=(x+y)/sqrt(2)$ and $v=⟨p,q⟩$. The best product approximation to the actual joint output, while insisting on the same signal $z$, has squared error
#eq[$ min_(norm(t)=1) norm(U(z ⊗ b)-z ⊗ t)^2 = 2-sqrt(2+2v). $]
For orthogonal tags this is $2-sqrt(2)$. Normalizing $p+q$ attains the minimum unless the sum vanishes, when any unit tag works. A controlled permutation may retain distinct tags on the orthogonal code alone. Its full inverse erases the correlation. Neither case creates an enduring observer of every unknown input.
#seal("Recorder","universal   /   tradeoff   /   attained   /   unmark")

#start("23    /    EVENT SELECTION",[What would make a click?],deck:[Power is a number at each port. A single event selecting one port is a different object. Try to add one, and account for the resources it uses.])
Feeding the unit port and a blank into the actual third divider gives powers $1/3$ and $2/3$. No deterministic selector with at most $k$ independent fair bits can select the first port with precisely that probability. Pad an early stop by ignored coin flips. Every event then has probability $m/2^k$, and 3 does not divide $2^k$.

#sub[One conditional sampler]
Read two new fair bits at a time. Assign 00 to the first port, 01 or 10 to the second, and 11 to a retry. After $m$ pairs the exact masses are
#eq[$ ((1-4^(-m))/3, (2(1-4^(-m)))/3, 4^(-m)). $]
#grid(columns:(70pt,1fr,1fr,1fr),row-gutter:9pt,
 small[PAIRS],small[FIRST],small[SECOND],small(c:gold)[PENDING],
 [1],[$1/4$],[$2/4$],[$1/4$],
 [2],[$5/16$],[$10/16$],[$1/16$],
 [3],[$21/64$],[$42/64$],[$1/64$])
#v(9pt)
The pending mass tends to zero. The infinite all-11 sequence is the unique input that never resolves. The same-prefix calculation gives convergence for every real payoff on the three alternatives.

#sub[What remains missing]
The coin supply, independence and interpretation as an exclusive report are added assumptions. The map from the full input to just the click also merges 01 and 10 with an identical suffix. No inverse on the click alone can restore both inputs. Reversible bookkeeping must preserve their distinction somewhere.
#seal("Clicks","no_bounded   /   masses   /   unique_exception   /   no_click_inverse")

#start("24    /    REOPENED CLAIM",[Can we remove one divider?],deck:[Yes for the response theorem, given sufficiently many coherent inputs. The #link(base+"/issues/1#issuecomment-8128563107")[outside detector review] and a separate proof challenge both reached this simplification.])
Keep calibration, nonnegativity, tick symmetry and order on the nonnegative real axis. Specify a silent blank $F(0,0)=0$. Retain just the balanced mixer at the known gain $r=1/sqrt(2)$ and the test on page 13 for all $z$ and $v=(0,c)$, including $c=0$.
#sub[What two occupied inputs buy]
With $v=0$ the test eliminates the gain. With $z=(0,b)$ the tick then gives the following equation for $f(x)=F(x,0)$.
#eq[$ f(b+c)+f(b-c)=2f(b)+2f(c). $]
Take $b=0$ to obtain evenness. Put $b=n x,c=x$ and induct on $n$ to find $f(n x)=n^2 f(x)$. Clearing denominators fixes $f(q)=q^2$ on the rationals. On the nonnegative axis $sqrt(f(x))$ preserves weak order and fixes the rationals, so it is the identity. Page 13 now removes the mixed term. Conversely power passes every test.
#sub[Two ways to falsify an overstatement]
#item("NO SILENCE", [The constant reader $F=1$ passes all remaining conditions. Blank-input conservation at zero would itself imply silence.])
#item("ONE PORT", [The continuous response on page 14 passes the equal split with a blank. Supply $(0,1)$ and $(0,1/2)$ together and its input sum $5/4$ becomes $19/16$ at the outputs.])
#pull[One gate is a count of devices. Verifying its balance on a continuum of precisely prepared amplitudes remains an infinite assumption.]
#seal("OneGate","one_gate   /   half_and_mix   /   dyadic_control   /   constant_control")

#start("25    /    FINITE RESOLUTION",[Rounding can hide the effect],deck:[The quantifiers on page 22 concern exact real numbers. Consider a reader that rounds each intensity separately to the nearest multiple of $1/N$, with ties going to an even numerator.])
Let $N=2^b$, $b>=3$, and $L=N/4$. Write $R(x)$ for the nearest integer with the same tie rule, and $Q(x)=R(L x)/L$. Since $L$ is even, $R(L plus.minus y)=L plus.minus R(y)$. Thus entries $(1 plus.minus E)/4$ round to $(1 plus.minus Q(E))/4$. The totals and the uniform marginals survive in this special family.

#sub[Which rounded tables exclude common signs?]
Take $A=abs(c^2-s^2)$ and $B=abs(2v c s)=abs(v) sqrt(1-A^2)$. By page 22 a violation requires $Q(A)+Q(B)>1$. The last rounding boundary below 1 is $u=1-1/(2L)$.
#eq[$ exists " a violating setting" quad <=> quad (N-1) v^2 > 1. $]
For necessity choose $j=R(L A)-1$, so $0<=j<L$. Set $x=(j+1/2)/L$. Then $A>=x$ and $B>=1-x$. Equality in both would round the two complementary ties to a sum of exactly one. At least one inequality is strict. Thus
#eq[$ v^2 > (1-x)/(1+x) >= (1-u)/(1+u) = 1/(N-1). $]
Conversely if this holds, take $A$ just above $u$. The second coordinate remains strictly above $1-u$. The first rounds to 1 and the second to a positive number. This open interval also contains a finite rotation by density.
#pull[The rule describes arithmetic rounding after an ideal measurement. It models neither repeated trials nor an experimental error distribution.]
#v(1fr)
#rule()
#repo("review/probe.md",small(c:gold)[READOUT TEST]) #h(1fr) #repo("Echo/Resolution.lean",small[ANALYTIC BOUND])

#start("26    /    AN EXACT STRESS TEST",[More digits can hide a signal],deck:[More displayed digits can hide a violation that was visible one step earlier. The rounded score can cross the boundary several times.])
Use the angle $alpha$ from page 15. The record angle is $88 alpha$ and the analyser angle is $-23 alpha$. Then $v=cos(88 alpha) approx 0.06048089$ and the exact score is about $2.00342744$. Computing every intensity before rounding gives the following reports.
#v(6pt)
#grid(columns:(65pt,1fr,128pt),row-gutter:13pt,
  small[BITS],small[EXCESS ABOVE 2],small(c:gold)[SCORE],
  ..((8,0,[2]),(9,1,[$129/64$]),(10,0,[2]),(11,.25,[$513/256$])).map(row => (
    text(font:mono,size:13pt)[#row.first()],
    box(width:91%,height:13pt)[
      #place(top+left,dy:6pt,line(length:100%,stroke:.55pt+faint))
      #if row.at(1)>0 {place(top+left,dy:5pt,line(length:row.at(1)*100%,stroke:3pt+blue))}
      #place(top+left,dx:row.at(1)*100%-3pt,dy:2pt,circle(radius:3.6pt,fill:gold))
    ],
    row.last()
  )).flatten())
#v(7pt)
#figcap[Bar length represents $S-2$. The full scale is $1/64$. A point on the left edge is an exact tie with the common-table bound.]
#sub[How the calculation was attacked]
For a word of length $k$ compute $(cos k alpha,sin k alpha)=(u,w sqrt(2))/3^k$ by updating $(u,w)$ to $(-u-4w,2u-w)$ from $(1,0)$. Negate the sine for negative exponents. Integer comparisons settle rounding without floating-point threshold decisions.

For record exponents 83 and 88, sweep the 241 integers from $-120$ to $120$ at each of four resolutions. At eight bits the first retains 4 of 20 exact exclusions. The second loses all 18. An independent boundary check visits 32,766 cuts for 3 through 16 bits.
#pull[At two bits $L$ is odd. Exact correlations $(1/2,1/2,1/2,-1/2)$ admit a common table. Rounding $3/8$ to $1/2$ and $1/8$ to zero fabricates a score of four.]
#v(1fr)
#rule()
#repo("review/probe.py",small(c:gold)[EXACT ARITHMETIC]) #h(1fr) #repo("review/probe.json",small[1,928 TABLES])

#start("27    /    EXECUTABLE UNIVERSE",[A run without images],deck:[One implementation expands a recursive tree of unbounded signed integers in Lean. Another runs flat arrays in Humboldt. They compare every address, both quadratures and every unused output.])
#sub[One integer pair per active address]
Store an integer numerator and count traversals of balanced gates. After $k$ traversals divide by $(sqrt(2))^k$ to recover the amplitude. Outbound, replace $z$ by $(z,J z)$ in numerator units. On return replace siblings $x,y$ by
#eq[$ x+J^(-1)y, quad x-J^(-1)y. $]
At return step $j$ from depth $n$, the denominator is $(sqrt(2))^(n+j)$. Retain the difference with its own denominator. After all $2n$ traversals divide the root numerator by $2^n$. This explains why a very large integer can still mean exactly three.
#v(3pt)
#grid(columns:(1.1fr,1.2fr,1.2fr),row-gutter:10pt,
 small[DEPTH 18],small[ROOT NUMERATOR],small(c:gold)[LAST DETAIL],
 [Clean],[(786432, 1048576)],[(0, 0)],
 [Right half negated],[(0, 0)],[(786432, 1048576)])
#v(8pt)
#sub[What was compared]
At depths 0 through 12, testing both runs whenever the fault exists gives 25 streams and 81,830 signed rows. Each trace has $5 dot 2^n-3$ signed rows plus one final receipt. At depths 0 through 18, the faster route emits only a final receipt, 37 runs in all. Depth 18 has 262,144 terminal modes. The bound belongs to this implementation.

The test rejects five deliberate changes, including a sign reflection, exchanging equal-power addresses and suppressing the returning detail. The recursive proof covers all natural depths for its stated circuit.
#seal("Exact","conservation   /   step   /   clean   /   scar")

#start("28    /    INDEPENDENT CHECKS",[Three ways to miss a fault],deck:[A passing tree identity can coexist with a wrong clock, a bad graph or a misleading image. Each needs a separate test.])
#item("01   TIME", [A Python event simulator with delay lines checks 65,749 scalar ticks across 25 trials. It reproduces the trace digests and the two film inputs. Change all 512 redundant samples in a depth-eight run. The reader cannot see the changes.])
#pull[Start one tick late. The source comes back as $(4,-3)$. Every detail is still blank. A perfect dark-port test can miss a clock error.]
#item("02   GRAPH", [Simulate dark-port probes from address labels to build a graph. This is separate from the film trajectory. Canary's reachability routine agrees with the query distance on all 4,096 ordered pairs at depth six and 256 distances from zero at depth eight. A short offset buffer triggers a contract failure. An invalid target index is silently skipped. Validate the graph separately.])
#rule()
#item("03   FILM", [Decode all 4,290 frames of the UHD master. Compare 631 pairs of corresponding outward and returning views in a fixed crop reduced to grayscale. The mean difference is 0.096 on the 0–255 scale, versus 5.80 after a one-second shift. After removing each image mean, exact alignment beats all eight tested offsets on 623 of 631 master pairs. A black return and a uniform blinking substitute both fail.])
#v(4pt)
At native resolution, check 1,024 signed strokes at 43 seconds, 512 phase marks at 103 seconds and four root symbols at 106 seconds. All pass. Packet timestamps and durations are checked against the exact 30 Hz grid. These tests can detect visible sign faults at those instants. They cannot certify the mathematical meaning of every frame.
#v(1fr)
#rule()
#repo("review/stream.md",small(c:gold)[TIMED READER]) #h(1fr) #repo("review/replay.json",small[GRAPH]) #h(1fr) #repo("review/encoded.json",small[PIXELS]) #h(1fr) #repo("review/reversal.json",small[ALIGNMENT])

#start("29    /    CLOCK CHALLENGE",[Who can certify the return?],deck:[A signed equality in the simulator is stronger than agreement of all readings available to a particular observer. What if the observer lives inside the clock?])
Let $T$ shift every mode by the same tick. A query on state $x$ returns an answer $a$ and a residual state $y$. Assume
#eq[$ q(x)=(a,y) quad => quad q(T x)=(a,T y). $]
Power readout after a commuting processor has the required invariance. Require the residual update also to commute. Allow the next query to depend on every previous answer. Induct down a terminating decision tree. Both trials take the same branch, their new states are related by $T$, and they finish with identical transcripts and verdicts.

#sub[An explicit adversary]
Rotate every four-sample frame cyclically by one place. The resulting frames remain valid. The receiver produces $J^(-1)(3,4)=(4,-3)$ with zero details. Even frame validation misses this attack. A literal stream shift, in contrast, can expose malformed boundaries.

#sub[A terminal comparison]
Supply a trusted $z$ that did not experience the fault. A balanced comparison of the return $x$ with $z$ gives difference power $norm(x-z)^2/2$. It is 25 under the one-tick attack. For complete readout split $x=(a,b)$ and a known $p=(c,d)$ against two blanks. Compare one pair, tick the second reference arm, then compare the other pair. The two power differences are
#eq[$ (a c+b d, b c-a d). $]
With $p=(1,0)$ these are both signed samples. A common tick of both inputs is still invisible. These four terminal readings consume the return. No unknown input has been copied.
#seal("Reference","blind   /   cannot_verify   /   late_power   /   recover")

#let issue(n,txt,fragment:"") = link(base + "/issues/"+str(n)+fragment,txt)
#start("30    /    LAUNCH CHALLENGE",[The cost of a second start],deck:[One switched launch is a premise. Could the very same pulse response serve arbitrary starts on one passive linear line? An outside reviewer found a sharp obstruction.])
Write $N=2^n$, $u_j=i^(w(j))$ for the unit phases over slots $0<=j<N$, zero elsewhere. The one-pulse response is $u/sqrt(N)$. At lag $k$ the unnormalized correlation is
#eq[$R_n(k)=sum_(j=0)^(N-k-1) overline(u_(j+k)) u_j.$]
If $k$ is odd and $n>0$, there are an odd number of Gaussian units. The sum of the real and imaginary parts is odd. For an even lag pair adjacent indices, using $u_(2j)=u_j$ and $u_(2j+1)=i u_j$, to get $R_n(2m)=2R_(n-1)(m)$. Thus every overlapping lag $0<k<N$ has nonzero correlation.
#sub[Superposition fails the energy test]
Choose the second phase $p$ to make $Re(p R_n(k))>0$. Energy two then produces more than two on the named line. At half a window, $R_n(N/2)=-i N/2$. Taking $p=i$ yields three. Reversing that sign yields one. Extra output ports cannot absorb the excess in the first experiment.
#pull[Disjoint starts at least $N$ frames apart suffice for an isometry on that input subspace. This limit concerns one unchanged code and linear device.]
#sub[How far from passive?]
If each unit column has waveform error at most $epsilon$, the triangle inequality gives $sqrt(3)<=sqrt(2)+2epsilon$. Requiring the second response to vanish before its launch raises the lower bound from 0.1589 to 0.1669. The linked derivation and exact replay cover the distinction.
#v(1fr)
#rule()
#issue(6,small(c:gold)[OUTSIDE AUDIT   /   06]) #h(1fr) #repo("review/launch.md",small[8,178 OVERLAPPING LAGS])

#start("31    /    WIRING CHALLENGE",[How to catch a hidden swap],deck:[Assume one fixed unknown permutation between the signed leaves and their receiving ports. We trust the upstream masks and the downstream labels. How many runs certify the wiring?])
In the clean run address $j$ has phase $i^(w(j))$, where $w$ counts set bits. At depth eight the largest class of identical samples has 72 members. The half-turn attack on page 9 distinguishes only the most significant bit. Even after both runs, 4,032 individual swaps remain invisible. Exchanging addresses 1 and 2 is one.

#sub[The exact price in binary signs]
After $r$ extra trials, each with a choice of sign on every branch, at most $2^r$ patterns distinguish one equal-sample class. Therefore $r>=7$. Seven suffice. Check the high bit, then bits zero through five. Any two surviving addresses differ at most in bit six. A change of that bit rotates the clean pair, making the difference visible.
#v(6pt)
#grid(columns:(105pt,1fr,1fr),row-gutter:9pt,
  small[SIGN RUNS],small[FREE SWAPS],small(c:gold)[WHAT CHANGED],
  [0],[8,128],[Clean alone],
  [1],[4,032],[Existing half-cut],
  [2],[1,984],[Add bit zero],
  [6],[64],[Through bit four],
  [7],[0],[Through bit five])
#v(8pt)
#sub[Every positive depth]
Write $C_j$ for the four counts grouped by weight modulo four. Then $C_0-C_2+i(C_1-C_3)=(1+i)^n != 0$. Some class exceeds $2^(n-2)$. Thus $n-1$ sign runs beyond clean are necessary, and testing any $n-1$ bit positions suffices. The model permits full signed observation. Unknown mixing, changing faults and intensity-only returns lie outside the guarantee.
#v(1fr)
#rule()
#issue(4,small(c:gold)[OUTSIDE AUDIT   /   04]) #h(1fr) #repo("review/geometry-response.md",small[REPLAY AND ARGUMENT])

#start("32    /    CONTROL CHALLENGE",[An exact peak using a blank],deck:[An outside reviewer supplied a shorter route to the optimum at unit record overlap. The extra resource is a reusable port, even though it begins and ends empty.])
Write $S="diag"(1,i)$, $omega=(1+i)/sqrt(2)$. The phase loop on page 16, with the middle reflection set to $H$, multiplies the input by $omega$ and returns its blank. Run it on the second data mode to get $T="diag"(1,omega)$. Applying $J^3$ multiplies that arm by $-i$, changing $omega$ to its conjugate.
#eq[$ B_0=S H T^dagger H S^dagger, quad B_1=S H T H S^dagger. $]
Rightmost actions go first. For a real input row $(a,b)$ the difference of the two outgoing powers is
#eq[$ Delta_y(a,b)=(a^2-b^2+(-1)^y 2 a b)/sqrt(2). $]
Set $r=1/sqrt(2)$. For the first address setting zero, subtract the two contrasts for $(r,0)$ and $(0,r)$. For setting one, subtract those for $(1/2,1/2)$ and $(1/2,-1/2)$. They give
#eq[$ (E_(0 0),E_(0 1),E_(1 0),E_(1 1))=(r,r,r,-r), quad S_"score"=2 sqrt(2). $]
#sub[Why the earlier obstruction survives]
The earlier word test uses real rotations generated by signs and the third divider. The balanced loop here synthesizes a complex phase with a blank. It realizes the same intensity axes as an optimal real-angle analyser. No claim equates the raw signed amplitudes. A true inverse must undo those phases too.

#issue(3,[Circuit proposed in the independent grounding audit.],fragment:"#issuecomment-8128637289") The Lean check covers the loop on one mode, its real-row contrasts and the score. The apparatus reports all four powers in a common device.
#seal("Peak","available   /   contrast   /   settings   /   score")

#start("33    /    CONDITIONING",[The price of conditioning],deck:[The forbidden ratio on page 20 is attainable on selected outputs. The same outside review supplied a lossless three-layer circuit whose unused outputs account for the apparent contradiction.])
Let $R(x,y)=(-y,x)$ permute two modes with a sign. The third divider $B$ acts on two pairs in parallel as $C=B ⊗ I$. Choose $d=-1$ for setting zero, $d=1$ for setting one. Start with the input pair $x$ and a blank pair.
#eq[$W_d=C "diag"(I,-d R) C "diag"(d R,I) C.$]
First omit the factor $1/sqrt(3)$ at each divider. After two dividers and both controlled routings the first pair is $(2I+d R)x$. The other is $sqrt(2)(I+d R)x$. Restoring the factors after the final divider gives
#eq[$ W_d (x,0)=(((4 I+3d R)x)/sqrt(27),sqrt(2/27)x). $]
#v(4pt)
#box(width:100%,height:15pt)[
 #place(top+left,rect(width:25/27*100%,height:15pt,fill:blue))
 #place(top+right,rect(width:2/27*100%,height:15pt,fill:gold))
]
#figcap[Blue retains 25/27 of the power. #h(1fr) #text(fill:gold)[Yellow bypasses 2/27.]]
#sub[Three distinct statements]
Within the retained pair, normalizing yields $(4 I+3d R)/5$. For the equal-address input the conditional score is $62/25$. Assign the bypass its original labels and its own score is 2. The full first-round result is then
#eq[$25/27 dot 62/25+2/27 dot 2 = 22/9.$]
Sending only the bypass through further rounds at the same setting gives $62/25-(12/25)(2/27)^k$ after $k$ rounds, with distinct output pools. No finite round has the excluded raw value.
#v(1fr)
#rule()
#issue(3,small(c:gold)[OUTSIDE AUDIT   /   03],fragment:"#issuecomment-8128827927") #h(1fr) #repo("claims/README.md",small[COMPONENT CERTIFICATES])

#start("34    /    TRUST BOUNDARY",[What the machines checked],deck:[Each theorem has explicit hypotheses. The proof checker, arithmetic verifier and simulator answer different questions.])
#sub[Lean 4.19.0 with pinned Mathlib]
The library has 31 modules and one explicit import root. A fresh sequential replay compiles from source, checks import coverage and records the axiom dependencies requested in the files. The 316 printed reports use at most propositional extensionality, classical choice and quotient soundness.

A theorem that every balanced input has a specified response does not establish the presence of such an instrument. The rounding theorem treats scaled correlation magnitudes. Translation from individually rounded cells and the extension to a dense family are separate arguments on page 26.

#sub[Splendida and the cost of a missing witness]
The order receiver checks externally supplied statements against their evidence. The arithmetic set returns 49 proofs and 11 refutations. It rejects 60 altered statement bindings and 60 altered proofs or counterexamples. One example of the latter type of claim is that recovering equal coordinate magnitudes must mean recovering the signed pair.
#eq[$2x=1 quad => quad 4x^2=1 quad (x in RR).$]
Lean proves this implication. The Splendida producer reports an inconclusive search. Its feasibility witness must have integer coordinates even for the real domain. The premise has no such point. A failed search is evidence about this instrument.

#pull[The simulator, implementation of the order checker, mathematical prose and rendering pipeline have separate trust assumptions. No proof verifies all of them as a single program.]
#v(1fr)
#rule()
#repo("review/kernel.json",small(c:gold)[LEAN RECEIPT]) #h(1fr) #repo("review/receiver.json",small[ORDER RECEIPT]) #h(1fr) #repo("claims/README.md",small[CLAIM REGISTER])

#start("35    /    ADVERSARIAL CLAIM REVIEW",[What survived the review?],deck:[The strong claim was that a zero-dimensional channel forces geometry and physical quantum mechanics. The single constant scalar on a point already defeats that implication.])
#item("G1   GROUND", [Retain the strong question and a weaker existence question. Compare the candidate with reconstruction, wave optics and operational geometry. Freeze the initial proposal before choosing a visual identity.])
#rule()
#item("G2   CASE", [Use a clock, windows, storage, reversible gates, calibrated readings and chosen controls. In this domain the conditional construction exists. Treat each added structure as a separate cost.])
#rule()
#item("G3   ATTACK", [Try an anisotropic reader, hidden sign, shifted clock, silent signal, alternative probe basis, common sign table and a classical wave implementation. Test the physical interpretation separately.])
#rule()
#item("G4   BUILD", [Replace a tunable benchmark by an attainable word. Prove a smaller detector theorem. Track the intact record as well as its dark power. Keep the failed finite menu and the finite precision limit.])
#rule()
#item("G5   CHECK", [Match signed integer runs, check the arithmetic certificates and compare the rendered trials. Reopen the launch, phase and reachability claims in response to outside challenges.])
#rule()
#item("G6   FIND", [Accept the conditional signal construction. Reject necessity from a point. Withhold a derivation of physical quantum mechanics. A classical field at one site gives the same power statistics.])
#v(1fr)
#rule()
#repo("review/commission.md",small(c:gold)[COMMISSION]) #h(1fr) #repo("review/responses.md",small[CHALLENGES]) #h(1fr) #repo("review/quality.md",small[QUALITY REVIEW])

#let z29 = "https://github.com/KirtusJ/From-Prephysical-Hypotheses-to-Physical-Models/blob/c4a3b314c081640463c177d93b62db3d65b98f4a/edition/PROGRAM/registers/ONTOLOGY_GATE_MAP.json"
#let gate(id,parents,title,body)=block(width:100%,above:9pt,below:10pt,inset:(y:2pt))[
 #grid(columns:(92pt,1fr),gutter:10pt,[
  #small(c:gold)[#id   OPEN] \
  #text(size:10.4pt,fill:blue)[#parents]
 ],[
   *#title* \
   #body
 ])
]
#start("36    /    Z29 GATE MAP    1 OF 2",[From a site to a composition],deck:[The physical research programme lists thirteen open obligations. Each entry gives its direct predecessors and what this fiction buys or assumes. All thirteen stay open for physics.])
#gate("P0","Root","Primitive selection",[One site, time, linear recurrence and memory are posited. Neither the singleton nor a consistency rule selects that whole package.])
#rule()
#gate("P1","From P0","Operational event structure",[Ports, switching times and queries are supplied. A query yielding a real number does not supply an exclusive stochastic event.])
#rule()
#gate("P2","From P1","State and effect spaces",[Finite arrays and calibrated power readings arise with the register. No derivation of the full convex state space or all allowed effects is claimed.])
#rule()
#gate("P3","From P2","Transition geometry",[Bit queries and coherent filters give inequivalent distances. No principle privileges the cube, the ray metric or spatial distance.])
#rule()
#gate("P4","From P3","Phase and complex structure",[A stable clock selects a complex structure up to sign. ECHO starts from temporal data independently of P3. That bypass leaves the physical dependency unresolved.])
#rule()
#gate("P5","From P2, P4","Probability rule",[Balanced tests and order give squared response. Exclusive clicks need another rule. A supplied coin tape shows its cost.])
#rule()
#gate("P6","From P5","Composition",[Address pairs and real product tags are built into the calculation. There is no independent derivation of subsystem composition, entanglement or laboratory separation.])
#v(1fr)
#rule()
#link(z29,small(c:gold)[SOURCE REGISTER   /   Z29]) #h(1fr) #small[DIRECT PREDECESSORS SHOWN]

#start("37    /    Z29 GATE MAP    2 OF 2",[From dynamics to a world],deck:[A formal theorem may address one part of an obligation without passing it. An open predecessor stays visible even when a later analogy works unusually well.])
#gate("P7","From P6","Dynamics",[Each specified circuit has a lossless inverse on the full register. An external schedule selects the circuit, its start, the intervention and the time of reversal.])
#rule()
#gate("P8","From P7","Space, causal and clock structure",[Frame clocks and a conditional causal speed bound are available. There is no derived spacetime dimension, relativistic cone or autonomous spatial background.])
#rule()
#gate("P9","From P7","Classical Hamiltonian mechanics",[Preservation of a quadratic form is insufficient. ECHO supplies no derivation of a classical phase space, Hamiltonian flow or macroscopic observables.])
#rule()
#gate("P10","From P3, P9","Quantitative limit",[The density and rounding bounds quantify approximation of a specified device. They give no controlled classical limit of a physical theory.])
#rule()
#gate("P11","From P8, P10","Empirical correspondence",[All data were generated under the chosen rules. There is no fitted scale, material apparatus, independent observation or tested identification with nature.])
#rule()
#gate("P12","From P11","Integrated claim",[The signal returns under the stated contract. The claim that a physical world with observers has been derived is unsupported.])
#pull[The two maps serve different purposes. Pages 6–9 specify each transition in the executed signal circuit. These pages preserve every obligation in the external research programme.]
#v(1fr)
#rule()
#link(z29,small(c:gold)[SOURCE REGISTER   /   Z29]) #h(1fr) #small[13 OBLIGATIONS   /   15 DEPENDENCIES]

#let paper(id,label) = link("https://arxiv.org/abs/"+id,[#label #h(3pt) #text(font:mono,size:9pt,fill:gold,id)])
#start("38    /    LITERATURE    1 OF 2",[Which structure was given?],deck:[The readings below shaped specific tests. Links open primary records. Recent manuscripts are identified by arXiv number.])
#sub[What does it cost to start with complex numbers?]
#paper("0907.0909","Goyal, Knuth and Skilling") develop amplitude rules from a framework that includes number pairs. We started from a scalar recurrence and audited how two samples acquire a shared quarter-turn.

#paper("2504.02808v3","Hoffreumon and Woods") examine locality in real representations. #paper("2607.05865","Bang, Cho and Baek") study hidden complex structure in a distinct quotient construction. They prompted separate tests for a preferred operator, allowed effects and composition. Choosing coordinates alone settles none of these.

#sub[Which measurements are available?]
#paper("quant-ph/0306179","Caves, Fuchs, Manne and Renes") consider generalized measurements. #paper("1611.00613","Hall") challenges a projective qubit argument. These differences motivated our explicit detector family and the counterexamples on page 14.

#paper("2605.23217v2","Nakahira") works within a causal operational probability framework and adds local equivalence and purification. Our circuit begins with none of that stochastic structure. This is one reason we stop at powers.

#sub[What does the sphere represent?]
#paper("1206.0630","Müller and Masanes") connect directional assumptions to spatial dimension. #paper("2408.16655","Wang") studies estimation of pure-state trace distance. Our contrast formula matches that distance. The plotted sphere represents two-mode states. No space of physical directions is inferred.
#v(1fr)
#rule()
#repo("review/sources.md",small(c:gold)[EXTENDED SOURCES AND VERSIONS])

#start("39    /    LITERATURE    2 OF 2",[Which experiment was done?],deck:[A score computed from sixteen intensities is a different experiment from one that collects events at separate stations. The distinction survives exact algebra.])
#sub[Switching and memory]
#paper("1403.4007","Motes and colleagues") explicitly use temporal encoding and optical loops. #paper("2612.35526","Rytter and Andersen") study which transformations fit a particular loop architecture. We therefore separate arbitrary state preparation from universal routing in a single pass.

#paper("2610.26587","Brambilla, Tosini and Perinotti") analyse local measurement in quantum cellular automata. Testing every global bit sign in ECHO already presumes broad access. A causal cone needs a local update rule.

#sub[Records and interference]
#link("https://doi.org/10.1103/PhysRevLett.77.2154")[Englert (1996)] prompted the distinction between scanned visibility and signed contrast at a single port. #paper("1907.07043v3","D'Ariano, Perinotti and Tosini") examine disturbance in a wider operational setting. Our tag bound applies to a real inner-product-preserving map with specified product targets.

#sub[Power tables and event data]
#paper("2602.14508","Ghose") discusses Bell-like states in classical optics. #paper("1508.05949","Hensen and colleagues") report a separated experiment with spins. #paper("1108.2468","Zhang, Glancy and Knill") study statistical tests against local realism. Our arithmetic rounding experiment has no trial data or statistical significance level.
#pull[The literature search was targeted. We used primary records and abstracts for scope, then derived the claims made here on their own assumptions. No assertion of priority follows.]
#v(1fr)
#rule()
#repo("review/sources.md",small(c:gold)[REVIEW BASIS]) #h(1fr) #link(base+"/issues",small[OUTSIDE CHALLENGES])

#start("40    /    THE FILM",[How to watch the experiment],deck:[The silent film lasts 143 seconds. One screen second is thirty frames. The simulated clock uses integer samples. The two times are deliberately different.])
#item("00:00–00:16", [The carrier. The ordered pair $(3,4)$ determines four samples. Watch the backward tick rotate the phase by a quarter turn.])
#rule()
#item("00:16–00:49", [Divergence. Each fork opens a new alternative arrival. Orientation encodes phase. The terminal grid is the same signed train in a different layout.])
#rule()
#item("00:49–01:13", [Two geometries. Sign comparisons define a cube on addresses. A separate two-mode experiment yields a sphere. Neither drawing is an embedding of a material universe.])
#rule()
#item("01:13–01:38", [Two analyser settings. The first score comes from the fixed word. The later reference graph compares a tunable device with its envelope. The auxiliary-assisted peak on page 33 is a further experiment.])
#rule()
#item("01:38–01:48", [A fault. The two equal-power inputs disagree on half their signs. A dark source and a bright difference port reveal the error.])
#rule()
#item("01:48–02:23", [Clean inverse. Return to the original trial. Unmix every pair, retaining all residuals. The final check compares the signed register with its initial value. The epilogue closes the display.])
#v(1fr)
#rule()
#link(base+"/tree/main/release",small(c:gold)[SCREENING COPY]) #h(1fr) #small[3840 × 2160    /    30 Hz    /    12 CHAPTERS]

#start("41    /    THE BOUNDARY",[What ends when it returns?])
#align(center)[#pic("back",w:64%)]
#v(7pt)
At the beginning there is one address and a clock. At maximum separation there are 256 timed alternatives. At the end the original pair is back at that address. The detail ports are empty.

The schedule, the phase standard and this description still exist outside the returned signal. If an observer and every record also reset exactly, no new evidence of the completed lap can remain in their final state.
#pull[In ECHO, a geometry can appear in the questions an observer can ask. A point alone never chose those questions.]
#v(1fr)
#rule()
#link(base,small(c:gold)[ECHO   /   SOURCE AND EVIDENCE]) #h(1fr) #small[FICTIONAL ONTOLOGY   /   2026]
