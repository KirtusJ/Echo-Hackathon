#let ink=rgb("#191817")
#let stock=rgb("#F6F3EB")
#let sun=rgb("#B8341F")
#let air=ink
#let pale=rgb("#49423E")
#let soft=rgb("#4D413A")
#let smoke=ink
#let display="Bodoni Moda"
#let mono="IBM Plex Mono"
#let prose="Inter"
#let brand="../../brand/vermilion/"
#let home="https://github.com/KirtusJ/Echo-Hackathon"
#let git(p,txt)=link(home+"/blob/main/round3/"+p,txt)
#let tag(txt,col:air,sz:8.3pt)=text(font:mono,size:sz,fill:col,tracking:.68pt,txt)
#let big(txt,sz:30pt,col:ink,wt:400)=text(font:display,size:sz,fill:col,weight:400,tracking:-.04em,txt)
#let section(a,t)={
  pagebreak()
  block(above:0pt,below:12pt)[#tag(a,col:sun,sz:9pt)]
  block(above:0pt,below:19pt)[#big(t,sz:30pt)]
}
#let subtitle(t)=block(above:13pt,below:6pt)[#big(t,sz:15.5pt,col:air,wt:590)]
#let deck(t)=block(above:0pt,below:13pt)[#set par(leading:.57em);#text(size:13pt,fill:air,t)]
#let note(t)=block(above:7pt,below:6pt)[#set par(leading:.5em);#text(size:9.5pt,fill:pale,t)]
#let mathline(t,sz:15pt)=block(width:100%,above:10pt,below:12pt,inset:(y:2.5pt))[#align(center)[#text(size:sz+1pt,fill:ink,t)]]
#let accent(title,t)=block(width:100%,above:17pt,below:5pt,inset:(left:12pt,y:3pt),stroke:(left:1.5pt+sun))[
  #set text(size:10.7pt)
  #tag(title,col:sun,sz:8.4pt)  #h(8pt) #t
]
#let line1()=line(length:100%,stroke:.65pt+smoke)
#let source(a,b)={
  v(1fr)
  line1()
  v(3pt)
  tag(a,col:soft,sz:7.8pt)
  h(1fr)
  text(size:9.5pt,b)
}
#let ref(n)=git("First/"+n+".lean",n+".lean")
#let still(n,w,h)=block(width:w,height:h,clip:true)[#place(center+horizon,image("plates/"+n+".jpg",height:h*1.48,alt:"Density field at pilot step "+n))]
#let sides(a,b)=grid(columns:(1fr,1fr),gutter:30pt,a,b)
#set document(title:"ECHO III · The first second",author:"ECHO · Ontology Hackathon",keywords:("Fictional cosmology","Radiation","Acoustics","Lean","Adversarial claim review"))
#set page(width:720pt,height:516pt,margin:(x:42pt,top:63pt,bottom:42pt),fill:stock,
  header:context if counter(page).get().first()>1 [
    #box(baseline:3pt,image(brand+"identity/seal.svg",width:14pt,alt:"ECHO")) #h(3pt) #tag[ECHO     /     THE FIRST SECOND]
    #h(1fr) #tag[A FICTIONAL ONTOLOGY]
    #h(16pt) #tag(col:sun)[#if counter(page).get().first() < 10 [0]#counter(page).display()]
    #v(2.5pt)
    #line1()
  ])
#set text(font:prose,size:11.45pt,fill:ink,lang:"en",hyphenate:false,kerning:true,tracking:-.12pt)
#set par(leading:.62em,spacing:.94em,justify:false)
#show math.equation: set text(font:"STIX Two Math")
#show link: set text(fill:sun)
#show strong: set text(fill:ink,weight:700)

#place(top+left,dy:-24pt,image(brand+"identity/signature.svg",width:123pt,alt:"ECHO"))
#place(top+right,dy:-17pt,tag("A FICTIONAL ONTOLOGY      /      III",col:ink,sz:9pt))
#place(top+left,dy:17pt,line1())
#place(top+right,dx:36pt,dy:32pt,image(brand+"art/form-0.jpg",width:359pt,alt:"Decorative vermilion form. This illustration is independent of the simulation."))
#place(top+left,dy:85pt,tag("THE BIG BANG     /     0 TO 1 SECOND",col:sun,sz:9pt))
#place(top+left,dy:120pt,big([The first],sz:73pt))
#place(top+left,dy:195pt,big([#emph[second]],sz:76pt))
#place(top+left,dy:313pt,block(width:274pt)[
  #set par(leading:.51em)
  #text(size:13pt)[A reversible signal carries a radiation field. Can the field tell us where it began?]
])
#place(bottom+left,dy:-21pt,line1())
#place(bottom+left,tag("27 DEC 2026    /    ONTOLOGY HACKATHON",col:ink))
#place(bottom+right,tag("VERMILION    /    COVER ART",col:sun))

#section("01    /    HOW TO READ THE FILM","There is no centre to the expansion.")
#sides([
  #still("0096",303pt,171pt)
  #v(5pt)
  #tag("0.0096074 s",col:sun,sz:10pt) #h(1fr) #tag("STEP 0096",col:soft)
  #v(6pt)
  A camera moves through a periodic patch of ideal radiation. The entire patch expands. The bright regions follow *sound in the fluid*. The opening card marks a singular boundary. There is no finite scene to photograph there.
],[
  #still("1536",303pt,171pt)
  #v(5pt)
  #tag("1.0000000 s",col:sun,sz:10pt) #h(1fr) #tag("STEP 1536",col:soft)
  #v(6pt)
  Yellow marks positive comoving density contrast and *blue* negative. Several depths contribute to a ray. Apparent size changes with the lens. Read the physical box size, sound horizon and contrast on the lower scale.
])
#source("ONE CONTINUOUS SHOT    /    40 s    /    SILENT", [#git("src/volume.frag","Volume shader")  #h(7pt)  #git("src/edition.py","Vermilion pass")])

#section("02    /    THE SIGNAL","A point with an internal clock.")
#sides([
  #deck[Give a single spatial site an internal clock and a finite bank of rotating pairs. Supply one frequency and one curvature coefficient per mode.]
  In sine–cosine order let $R_h$ advance angle by $h$. Launch the pilot $(u,v)$ and every mode $X_i$ at $(0,1)$. Use exactly the same action at every step.
  #mathline[$(u',v')=R_h (u,v) quad X_i'=R_(omega_i (u'-u)) X_i$]
  The modal increments telescope. After $j$ steps, $s=j h$, $u=sin s$, $v=cos s$ and the $i$th bank angle is $omega_i u$. Any signed steps compose by addition. Use $-h$ to reverse.
],[
  #tag("THE CLOCK COST",col:sun)
  #v(7pt)
  Choose $h=pi/3072$ and read $t=u^2$ in seconds. Each reading occurs once on $0≤s≤pi/2$. A second of proper time is a calibration. Motion in the auxiliary angle supplies no such unit.
  #subtitle[What gets lost at the turn]
  At $s=pi/4$ and $3pi/4$, all modes and $u$ agree. Add $pi/4$ and the readings become 1 and 0. Removing $v$ destroys prediction. A half turn resets the visible bank while reversing the pilot. A full turn resets both.
  #note[Untwisting each pair by $-omega_i u$ makes the mode data constant. The bank carries prescribed information. The initial coefficients remain free data.]
])
#v(10pt)
#image("clock.svg",width:100%,alt:"Pilot directions from launch through one full cycle. Only the first quadrant is filmed.")
#source("EXACT REAL ACTION    /    THE FILM STOPS AT A QUARTER TURN",[#ref("Pilot")   #h(9pt) #ref("Channel")])

#section("03    /    THE BACKGROUND","Why time zero is a boundary")
#sides([
  #deck[Choose a spatially flat FLRW metric, zero cosmological constant and a single perfect fluid with $p=rho c^2 / 3$.]
  Write $t$ for the numerical proper time in seconds. $rho$ is mass-equivalent density and $H$ the expansion rate. In SI values, with $G>0$, impose
  #mathline[$dot(a)=H a, quad H^2=(8 pi G rho)/3, quad dot(rho)=-4H rho.$]
  Require a continuous scale factor with $a(0)=0$, $a(1)=1$, positive between the endpoints. Require density continuous for $0<t≤1$. Apply the differential laws on the interior.
],[
  #tag("A BRANCH TEST",col:sun)
  #v(8pt)
  Differentiation fixes $rho a^4$. Thus $((dif (a^2))/(dif t))^2$ is constant. By the mean value theorem on $[0,t]$, each secant $a(t)^2/t$ has that same squared value. Positivity and the final scale fix the sign and magnitude.
  #mathline[$a=sqrt(t), quad H=1/(2t), quad rho=3/(32 pi G t^2).$]
  Density diverges toward zero time. Shifting $t$ by a positive constant can regularize density only at the cost of the prescribed zero scale. The radiation equations supply no physical state at zero.
  #note[The explicit solution fixes $H(1)$ by continuation. The general interior hypotheses alone leave that endpoint value free.]
])
#accent("AT ONE SECOND")[The expansion rate is 0.5 per second and density is about $4.47 times 10^8$ kg/m³. A comoving volume loses energy through radiation pressure as it expands.]
#source("HOMOGENEOUS SOLUTION   /   MASS DENSITY IN kg m⁻³", [#ref("Background")   #h(10pt) #link("https://pdg.lbl.gov/2025/reviews/rpp2025-rev-bbang-cosmology.pdf","PDG §22")])

#section("04    /    LINEAR ACOUSTICS","Which wave survives the boundary?")
#sides([
  Put $c_s=c/sqrt(3)$. In units with one second as reference, the comoving sound distance is $r=2c_s sqrt(t)$ and the physical sound horizon is $a r=2c_s t$. For wavenumber $k>0$, let $q=k r$.
  #subtitle[Input from the ideal fluid]
  Use adiabatic scalar perturbations and zero anisotropic stress. For potential $Psi$ take primes in $q$ and supply the comoving constraint.
  #mathline[$Psi'' + 4/q Psi' + Psi = 0, quad Delta=-2q^2 Psi.$]
  This gives $Delta''+(1-2/q^2)Delta=0$. At small $q$, specify $Psi arrow.r -2z/3$ for the primordial curvature amplitude $z$.
],[
  #tag("THE NORMALIZED SOLUTION",col:sun)
  #v(10pt)
  #mathline[$Delta(z,q)=4z (frac(sin q, q)-cos q).$]
  The two kernel solutions are $K=frac(sin q, q)-cos q$ and $P=frac(cos q, q)+sin q$. Their Wronskian $K'P-K P'$ is one. Every solution on the positive axis is a linear combination. Since $q P arrow.r 1$, finite contrast rules out the pole. The normalization fixes the remaining multiple.
  #subtitle[What Lean excludes]
  The constrained density cannot recover an arbitrary value assigned to $Psi$ at zero. A limit and continuity would fix it. Use $K(0)=0$ by continuity.
])
#accent("WHY THE SIGN MATTERS")[At a cosine crest a positive mode starts overdense. The factor $frac(3(sin q-q cos q),q^3)$ belongs to the transfer function. An extra spherical window would change the measured field.]
#source("ONE REAL COMPONENT    /    PRESSURE AND GAUGE SUPPLIED",[#ref("Waves")  #h(10pt) #ref("Potential")])

#section("05    /    THE CONTINUUM","A vanishing fraction can hide a divergence.")
#sides([
  #tag("FROM MODES TO SPACE",col:sun)
  #v(7pt)
  Let $theta_i=b_i dot x + phi_i$, $k_i=norm(b_i)$ and $D=sum_i Delta(z_i,k_i r) cos theta_i$. This finite cosine sum also represents real fields built from conjugate Fourier pairs.
  #mathline[$partial_r^2 D - nabla^2 D = 2/r^2 D, quad r>0.$]
  Lean differentiates in sound distance and along each supplied spatial axis. The identity uses the Euclidean dispersion relation. For each mode the same detector is $-4 r partial_r S$, with $S$ the supplied angular mean
  #mathline[$S=z/2 integral_(-1)^1 cos(theta + k r mu) dif mu.$]
],[
  #tag("AT A FIXED LOCATION",col:sun)
  #v(7pt)
  With $omega_i=2 c_s k_i$, the coefficient of $t$ is
  #mathline[$B=sum_i (4z_i omega_i^2)/3 cos theta_i.$]
  The estimate below holds for every nonnegative $t$. The coefficients here are fractions.
  #mathline[$abs(D-B t)≤ t^2 sum_i (4abs(z_i)omega_i^4)/30.$]
  Although $D arrow.r 0$, the absolute excess $rho D$ scales like $1/t$ if $B ≠ 0$. A finite limit requires $B=0$. If this cancellation occurs, the estimate ensures bounded excess. These are pointwise statements about the linear model.
])
#accent("HOW SMALL IS SMALL?")[Since $abs(K)≤2$, $abs(D)≤8sum_i abs(z_i)$. Inserting the Fourier magnitudes numerically gives a conservative 0.00310 fractional bound for this realization. This estimate does not control nonlinear corrections.]
#source("FINITE DICTIONARY   /   DIFFERENTIATION BEFORE SAMPLING",[#ref("Channel")  #h(10pt) #ref("Acoustic")])

#section("06    /    ATTACK ON GEOMETRY","Can the signal count dimensions?")
#sides([
  #deck[Selected frequencies and signed histories do not determine the ambient space. An explicit rival keeps both.]
  Split the first coordinate of a three-dimensional wavevector between two axes, assigning it wholly to one or the other for each mode. Read the rival field on the diagonal $(x,x,y,z)$. Each dot product and every wavevector length agrees with the initial description.
  #subtitle[Four directions can matter]
  For positive amplitudes and zero phases, these four routed vectors span the larger space. At small positive radius every weight is positive, so no nonzero line through the peak stays at its maximum.
],[
  #tag("ONE ROUTING     /     ORIGINAL   →   RIVAL",col:sun)
  #v(8pt)
  #mathline[$(1,0,0) &arrow.r (1,0,0,0) \
      (0,1,0) &arrow.r (0,0,1,0) \
      (0,0,1) &arrow.r (0,0,0,1) \
      (1,1,0) &arrow.r (0,1,1,0)$]
  #subtitle[What would separate them]
  The diagonal stretches one direction by $sqrt(2)$. Calibrated distances can reveal it. A *complete* cubic first shell counts $2d$ signed vectors. Squared radius 7 occurs in four dimensions and fails in three. Completeness of the chosen grid says little about any unobserved modes.
  #note[This rival concerns selected signal data. It supplies no alternative four-dimensional fluid dynamics.]
])
#accent("A MOVABLE ORIGIN")[Relabel $x'=x-b$ and shift each supplied phase to $phi_i'=phi_i+b_i dot b$. Every angle is unchanged. An absolute origin would require an external reference.]
#source("SPECTRAL IDENTIFIABILITY   /   CONDITIONAL ON PROBE ACCESS",[#ref("Geometry")  #h(8pt) #git("review/geometry.md","Challenge")])

#section("07    /    A LOCAL SOURCE?","Could one front reach both places?")
#image("front.svg",width:100%,alt:"Two possible front diameters compared with the larger shortest distance between opposite sites in comoving kilometres.")
#v(9pt)
#sides([
  Place A at a corner of the periodic cube and B half a period away in each direction. Their shortest comoving separation is $sqrt(3)L/2$. Any ball containing both has radius at least $sqrt(3)L/4$. The midpoint attains it. Lean allows a separate winding vector for each path.
  #note[Red shows diameter at the best possible centre. Both the light and the sound fronts fall short in these tests.]
],[
  #tag("NOMINAL TIMES    /   CONTRAST IN ppm",col:sun)
  #v(7pt)
  #grid(columns:(1fr,1fr,1fr),row-gutter:6pt,
    [Time],[A],[B],[0.25 s],[−9.522],[+0.908],[1.00 s],[+8.745],[−1.387])
  #v(10pt)
  Allow 0.01 ppm about the unrounded readings. A disturbance required to vanish beyond the indicated front cannot fit both sites at that time. The clock and the limiting comoving source position are stipulated.
])
#accent("THE CATCH")[We measured a globally filtered field. Keeping only selected waves can give a local source a nonlocal appearance. The support test applies to a response required to vanish outside its front.]
#source("COMOVING DISTANCES   /   THE INTERNAL SITE HAS NO SPATIAL COORDINATE",[#ref("Front")   #h(8pt) #git("review/origin.md","Data and premises")])

#section("08    /    THE INVERSE QUESTION","A small cluster can imitate the entire band.")
#sides([
  #deck[Permit real weights of either sign, with no bound on magnitude. Place $M=356 thin 636$ point masses on a very short line in box coordinates.]
  #mathline[$x_j=j delta (1,89,7921), quad delta=10^(-13).$]
  Every site, from $j=0$ through $M-1$, is within 0.001 periods of the origin. Label each retained integer mode by
  #mathline[$p(n)=n_x+89n_y+89^2 n_z.$]
  All coordinates lie between −44 and 44. Balanced base 89 makes the labels distinct. The phase separation is tiny but nonzero.
],[
  #tag("THE INTERPOLATION",col:sun)
  #v(8pt)
  Set $beta_n=exp(-2pi upright(i) delta p(n))$. The $M$ nodes are distinct because $abs(delta p(n))<1/2$. A polynomial of degree below $M$ interpolates arbitrary target values $A_n$ there.
  #mathline[$sum_(j=0)^(M-1) w_j beta_n^j=A_n.$]
  For conjugate-paired data, uniqueness makes the weights real. They reproduce every retained coefficient. Every subsequent linear mode transfer therefore gives the same band-limited movie input.
  #note[In the single-precision input one pair misses conjugacy by $1.43 times 10^(-14)$ ppm or less. Averaging with the conjugated partner restores symmetry and preserves the exact real readout for paired transfers. No weights were computed.]
])
#accent("WHAT WAS PUT IN")[The line uses a prescribed spectrum, direction, Fourier rule and many unknowns. Zero spacing forces constant coefficients. The construction does not generate a universe from a featureless point.]
#source("EXACT FINITE INTERPOLATION   /   NO WEIGHT VECTOR WAS NUMERICALLY SOLVED",[#ref("Local") #h(10pt) #git("review/local.md","Challenge")])

#section("09    /    THE PRICE OF LOCALITY","Small support can require enormous weights.")
#sides([
  #tag("THE SPECIFIED LINE AT THE ORIGIN",col:sun)
  #v(7pt)
  Call the first three positive $x$-axis curvature coefficients $A_1,A_2,A_3$. Their second difference has measured magnitude *0.55293 ppm*. For $b_j=exp(-2pi upright(i) j delta)$, the corresponding synthesized difference is
  #mathline[$sum_j w_j b_j (1-b_j)^2.$]
  Every chord $abs(1-b_j)$ is at most $2.25 times 10^(-7)$. Allow 0.01 ppm of complex error per moment. At least 0.51 ppm remains from 0.55 ppm. For weights in fractional units the triangle inequality forces
  #mathline[$sum_j abs(w_j) > 10^7.$]
],[
  #tag("ANY ORDINARY BOUNDED SEED",col:sun)
  #v(7pt)
  Use the continuous Fourier integral on a unit-volume cell. A seed confined within 0.001 periods per axis occupies at most $8 times 10^(-9)$ of the box. Each Fourier magnitude is bounded by this fraction times any uniform bound on the seed magnitude.
  #subtitle[One coefficient suffices]
  We measure about 0.3564 ppm at mode $(−1,0,1)$. Require at least 0.35 ppm in the fit. The seed bound is at least *43.75* in fractional units.
  #note[This integral bound fails for point sampling. A single node of height 0.7340032 in a normalized $128^3$ transform gives 0.35 ppm at every frequency. It misses the other observed magnitudes.]
])
#accent("MOVE THE CENTRE")[A single atom has constant Fourier magnitude. The second and third amplitudes differ by more than 0.18 ppm. Even after translation and 0.01 ppm error per amplitude, $2 abs(A_2)-abs(A_1)-abs(A_3) ≥ 0.113$ ppm. With the same maximum $x$ offset, any finite cluster needs total absolute weight above 2.2 million.]
#note[Lean checks exact fractions for four input coefficients and four grid values. Extraction and GPU arithmetic remain outside Lean.]
#source("POST-EXPOSURE TEST    /    THE PHASE-INDEPENDENT BOUND IS WEAKER",[#ref("Cost") #h(6pt) #ref("Price") #h(6pt) #ref("Readings") #h(6pt) #ref("Site")])

#section("10    /    A FIXED DETECTOR","One compression, then a change of sign.")
#image("trace.svg",width:100%,alt:"Signed contrast in one fixed comoving cell, with global RMS in black. Times in seconds on a nonlinear clock.")
#v(5pt)
#sides([
  The vermilion trace peaks near *170.4 ppm* at 0.01651 s. The same location later falls below the mean. The black trace measures the global root mean square by summing modal power. Horizontal spacing is uniform in pilot angle.
],[
  Take 96 signed Gaussian packets and a seeded random field in a periodic cube. Use $128^3$ grid sites and retain $0<norm(n)≤44$. A mode has $k=2pi norm(n)/L$ and $L=960 thin 000$ km. The data describe one chosen realization.
])
#source("769 READINGS    /    BOUNDARY AND EVEN STEPS",[#git("paper/figures.py","Plot") #h(9pt) #git("src/physics.py","Initial conditions")])
#section("11    /    TRY TO BREAK THE FIELD","Two ways to test the same detector")
#sides([
  #tag("01    /    REAL SPACE",col:sun)
  #v(6pt)
  Remove the seeded random component. Average the radial derivative of the Gaussian packets over a sphere with polar quadrature and equally spaced azimuths. Multiply by $-4r$. This calculation bypasses the Fourier kernel.
  #subtitle[Where it agreed]
  Across 12 voxels and nine times the relative $L^2$ discrepancy was $3.16 times 10^(-7)$. All 82 signs above 0.02 ppm agreed. Reversing the sign gave 2.00 relative error. Using radius proportional to $t$ gave 1.30.
  #note[This is a packet-only test. Quadrature, periodic images and the omitted high modes have separate errors.]
],[
  #tag("02    /    FULL PRODUCTION FIELD",col:sun)
  #v(6pt)
  Rebuild the packet spectrum analytically. Regenerate the random component with a separate transform convention. Use $4 q j_1(q)$ with the spherical Bessel function in double precision and the direct sine clock.
  #subtitle[What would fail]
  Require relative $L^2$ error below $5 times 10^(-5)$ and no reversed sign at reference magnitude above 0.01 ppm. Compare signed grid values before shading or compression.
  #note[Challenge on 26 grids. Halving the step gave a worst relative error of $2.46 times 10^(-6)$ or less. Doubling it failed at $4.30 times 10^(-4)$ despite zero sign errors. We infer no convergence rate.]
])
#accent("RESULT")[We matched 769 grid hashes. Across the 768 positive times, the worst relative error was below $1.71 times 10^(-6)$ and the peak error below 0.0000514 ppm. All 1,606,260,637 resolved signs agreed.]
#source("NUMERICAL AGREEMENT   /   NO VERIFIED FLOATING-POINT ENCLOSURE",[#git("proof/shell.json","Sphere test") #h(9pt) #git("review/trajectory.json","All grids")])

#section("12    /    THE CAMERA","When a bright edge lies")
#sides([
  #still("0032",303pt,139pt)
  #v(5pt)
  #tag("STEP 0032   /   REPAIRED VIEW",col:sun)
  #v(6pt)
  With 160 depth samples instead of 640, the 99th percentile of the largest channel change was 17 levels. Our chosen limit was 15. Doubling to 320 brought it to 5. At step 8 a mixed ray even changed the sign of its red–blue difference.
],[
  #tag("THE DISPLAY RULE",col:sun)
  #v(6pt)
  Divide contrast by the larger of the RMS and 0.1 ppm. Highlight layers near ±2.02 on this scale. Gradients, artist-selected light, attenuation and glow make the layers legible. The transparency illustrates an opaque plasma. We compute no photon paths.
  #subtitle[Rebuild the opening]
  We recomputed steps 2 through 144 at 320 samples per ray. All 72 grid hashes matched. The worst tested 99th percentile fell to 11. On returning to 160 samples at step 146, mean RGB in the cropped thumbnail dips 0.157 levels. Nearby steps all rise.
  #note[The comparison uses fixed 768 × 432 views without labels. The 640-sample result is another estimate. The first timed grid has nonzero contrast but the display threshold leaves its central view black.]
])
#source("NATIVE 3840 × 2160   /   24 FRAMES PER SECOND",[#git("review/optics.md","Optical tests") #h(8pt) #git("review/transition.md","Dip") #h(8pt) #git("review/vermilion.json","Encoded checks")])

#section("13    /    THE COMPUTATION","How one field becomes 960 frames")
#sides([
  #tag("01    /    EVOLVE",col:sun)
  #v(6pt)
  An Intel UHD GPU advances 356,636 signed lattice labels, including conjugate partners. The CPU sends the pilot increment. Modal pairs live on the GPU in cosine–sine order, reversed from the notation in the proof.
  #subtitle[The launch problem]
  Near zero the kernel subtracts nearly equal numbers. Below $abs(q)=1/4$, evaluate an eighth-degree series. Lean bounds its exact truncation error by $2.4 times 10^(-13)$. The actual shader uses single precision.
  #note[Native trigonometry accumulated larger phase errors on a packet trial. Short rotation polynomials and explicit normalization reduced them. Numerical return remains inexact.]
],[
  #tag("02    /    EXPOSE",col:sun)
  #v(6pt)
  Every second step, three inverse Fourier passes produce the 3D contrast. A cubic midpoint reconstruction enlarges the display grid to $256^3$. Each camera ray integrates one instantaneous volume. The viewport changes with the pilot.
  #subtitle[What the clock shows]
  Five seconds mark the boundary. The first timed frame reads 4.2 microseconds. The nominal endpoint differs from the numerical one by less than $1.1 times 10^(-13)$ s. It is held for three extra seconds. The clock advances nonuniformly. A narrow line below the readouts tracks proper time.
  #note[Front-to-back colour accumulation, shading and bloom change apparent brightness. The global RMS on the display comes from CPU spectral power. It is independent of the lens.]
])
#accent("ENCODED CHECK")[All 960 frames decoded at the scheduled times. Every one of the 840 timed frames matched its intended clock. The worst mean absolute colour error on a reduced frame was about 2.69 levels out of 255.]
#source("OPENGL 4.3    /    QUICK SYNC H.264    /    1,536 STEPS", [#git("proof/baseline/device.py","GPU control")  #h(8pt) #git("src/modes.comp","Mode shader")  #h(8pt) #git("review/decode.py","Decoder")])

#section("14    /    ADVERSARIAL CLAIM REVIEW","What survived the review")
#let gate(n,t,s)=block(above:9pt,below:9pt,inset:(y:4.5pt))[
  #grid(columns:(34pt,115pt,1fr),gutter:10pt,
  tag("G"+n,col:sun,sz:11pt),big(t,sz:13.3pt,col:air),[#set text(size:11.1pt);#s])
]
#gate("1","Grounding")[Keep the strong question. Can a spatially pointlike channel supply its own clock, geometry, matter and observations? Label the ontology as fiction.]
#gate("2","Faithful case")[The pilot and an assumed mode dictionary realize a normalized linear solution with a unique proper-time reading on a chosen quarter turn.]
#gate("3","Challenge map")[Remove the direction bit, shift the time origin, select the pole solution or change the probe geometry. Each exposes a necessary assumption.]
#gate("4","Cross-checks")[Lean covers thirteen modules with 145 printed axiom queries. Splendida accepted five polynomial proofs and three counterexamples. All 16 altered inputs were rejected.]
#gate("5","Judgment")[The grid and clock passed their tests. A local depth test failed. Refinement reduced the error. Mixed colours can still conceal a density sign.]
#gate("6","Verdict")[The conditional radiation model survives. The attempt to supply a physical state at zero fails. No spatial dimension, measurement rule or physical bounce follows from the pilot alone.]
#source("EXPOSED INTERNAL REVIEW   /   NO EXTERNAL CERTIFICATION", [#git("review/quality.md","Independent QA")  #h(9pt) #git("review/decision.md","Decision record")])

#section("15    /    EXTERNAL CHALLENGES","A power reading can hide a reversed field.")
#sides([
  #tag("THE SHARED CONTEXT",col:sun)
  #v(7pt)
  Give two solvers opposite seeds. Their fields should be negatives of each other. On the original code, alternating calls in a single OpenGL context produced the *same* field at step two. One solver had all 575,024 resolved signs wrong. Both power readings looked right.
  #subtitle[What changed]
  Constructing the second solver displaced the first solver's storage buffers. Rebinding all three buffers before every step, including hidden steps, fixed the error. On Intel hardware, both call orders then agreed with the isolated runs.
  #note[The film uses one solver. We kept its original source and replayed the field after the fix. All 769 grid hashes match.]
],[
  #tag("A STRONGER ORIGIN CHALLENGE",col:sun)
  #v(7pt)
  An auditor used 261 complex curvature moments. On each of three parallel lines, combine 87 modes with normalized alternating binomial weights. If the source lies within $r$ periods of $x=a$, each weight in the spatial integral is bounded by
  #mathline[$abs(sin(pi (x-a)))^86 ≤ (pi r)^86.$]
  For $r=0.001$, matching the selected complex inputs within 0.01 ppm each requires total absolute weight above $3 times 10^207$, conditional on the rounded data and numerical checks.
  #note[This demands phases. Page 10 uses only three magnitudes for the translated case. The 261-moment estimate is a separate computational argument outside Lean.]
])
#accent("ANOTHER MISSED ERROR")[Halving the first response in the packet test could pass a pooled score. We added the first filmed step and required each positive sample time to pass separately.]
#source("ISSUES 12, 16 AND 17    /    POST-EXPOSURE TESTS",[#git("review/isolation.json","Shared context") #h(9pt) #git("review/independent-moments.md","Moments") #h(9pt) #git("proof/shell2.json","Launch")])

#section("16    /    SOURCES AND LIMITS","What we borrowed from physics")
#let paper(url,txt,descr)=block(above:10pt,below:12pt,inset:(y:4pt))[
  #link(url,big(txt,sz:14pt,col:air))
  #v(4pt)
  #set text(size:10.8pt)
  #descr
]
#sides([
  #tag("EQUATIONS",col:sun)
  #paper("https://pdg.lbl.gov/2025/reviews/rpp2025-rev-bbang-cosmology.pdf","Particle Data Group  ·  Big-Bang Cosmology")[2025 review, §22. Friedmann dynamics, continuity and the constant-radiation approximation. The #link("https://physics.nist.gov/cuu/Constants/Table/allascii.txt","NIST table") gives $c$ and a measured central value of $G$.]
  #paper("https://arxiv.org/pdf/1904.00984#page=17","Young, Musco & Byrnes  ·  2019")[Equations 20–22. Compare the transfer normalization with #link("https://arxiv.org/pdf/2009.08268#page=2","De Luca, Franciolini & Riotto, equation 8"). We use the local contrast and omit the ball average.]
  #paper("https://arxiv.org/pdf/2612.11403#page=3","Musco & Riotto  ·  December 2026 preprint")[Equations 12, 15, 17, 43 and Appendix A. The shell-derivative identity motivates an independent spatial check. ECHO draws no inference about collapse.]
],[
  #tag("WHERE THE IDEALIZATION BREAKS",col:sun)
  #paper("https://arxiv.org/pdf/2010.06193#page=4","Abe, Tada & Ueda  ·  Equation 9")[A varying equation of state or sound speed changes the potential equation. ECHO fixes both. It omits QCD thermodynamics, entropy sources and anisotropic stress.]
  #paper("https://arxiv.org/abs/1803.01038","Saikawa & Shirai  ·  Thermal history")[Changing relativistic species affect the background. See also #link("https://arxiv.org/abs/2001.04466","Escudero on neutrino decoupling"). No temperature calibration, origin mechanism or quantum gravity is modeled.]
  #paper("https://ieeexplore.ieee.org/document/468400/","Max  ·  Direct volume rendering")[The display uses emission and absorption as visual conventions. The material model has no spectral or observational calibration.]
])
#note[For clustered Fourier samples see #link("https://arxiv.org/abs/1809.00658","Batenkov et al.") and the #link("https://arxiv.org/abs/2610.24670","Diab–Batenkov preprint"). The bounds on page 10 follow from the triangle inequality and the stated support assumptions.]
#source("TITLES LINK TO SOURCES   /   27 DEC 2026", [#link(home+"/tree/main/round3","Source and release") #h(12pt) #link("https://github.com/KirtusJ/acr-protocol","ACR protocol")])
