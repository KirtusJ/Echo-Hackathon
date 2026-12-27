# What can an observer distinguish?

**Internal non-author review.** These analytical checks cover [Fold](Fold.lean), [Probe](Probe.lean), [History](History.lean) and [Channel](Channel.lean). I did not rerun the compiler or sweep, or check publication and correction status. A single scalar history has not selected the film's geometry.

## A finite view hides a shortcut

Fix the launch, six port identities, opposite pairing, scatterer, clock and alignment $P(x,y,z)=x+75y+5625z$. Each jump costs one hop. A line ball contains between $2r+1$ and $11250r+1$ addresses at radius $r$, giving linear growth against the cubic graph's third-power growth.

The only nonzero kernel vectors of taxicab length at most 76 are
$\pm(75,-1,0)$ and $\pm(0,75,-1)$. Indeed $x$ must be a multiple of 75. If $|x|=75$ only one unit remains. If $x=0$ then $y=-75z$. This proves injectivity through radius 37 and preserves every labelled edge internal to that ball, since $37+1+37<76$.

**The induced graph does not determine ambient distances.** At hop 36 the two live $x$ tips are 72 edges apart cubically. Their images are four hops apart via $+1,+1,+1,-75$. This shortcut exits the observed ball. The earliest strict discrepancy for a distance query is radius 20. Opposite tips then have distances 40 and 36, using 35 positive unit steps and one jump of −75. For radius at most 19, lifting a strictly shorter line path and subtracting the cubic displacement would give a nonzero kernel vector of length at most $37+38$. The same bound proves both stated line distances are minimal.

## Four different observation windows

By linearity, summing the cubic fans over each fibre commutes with scattering. Transport shifts the fibres by the specified jumps. Therefore a detector at $P(v)$ reads the sum over all lifts, even after collisions. The table uses direct address queries, without the decoder's radius-37 mask. The first extra contribution in each test arrives on a new shell, where all traces are positive.

| Available exact reading | First discrepancy | Detector $v$ and an extra lift |
|---|---:|---|
| Expanding field of live sites | 38 | $(-37,1,0)$ and $(38,0,0)$ |
| Fixed archive box $[-36,36]^3$ | 39 | $(-36,1,0)$ and $(39,0,0)$ |
| Fixed taxicab ball of radius 36 | 40 | $(-35,1,0)$ and $(40,0,0)$ |
| Origin alone | 76 | $(0,0,0)$ and all four shortest kernel vectors |

The length-76 bound gives the first, third and fourth lower bounds. For the box, some coordinate of any nonzero kernel vector has magnitude at least 75. Each origin alias has 76 shortest paths, each worth $3^{-75}$. Thus the excess is $912/3^{76}$, independently of Probe's doubling calculation. At hop 38 the four merged pairs each have scaled traces 3 and 114. The scaled sum of squared traces rises by $4·2·3·114=2736$ while port power is unchanged. Probe counts possible endpoints including silent fans. No movie threshold establishes these exact counts.

The first loss at 38 concerns a fixed sitewise decoder. For any finite radius $r$, choosing radix $2r+3$ in advance preserves the induced view by the same argument. Each fixed choice eventually fails. Freeze the alignment, channels, access to external paths and readout precision before comparing models.

## What a binary score buys

Write $(k,l,a)$ for pulse count, pause count and the number of ordered pulse-before-pause pairs. With repeatable access to a word $w$, the scores of $w,w0,1w$ are $a,a+k,a+l$. This recovers the triple. Prepending requires control over preparation. Suffix-only experiments recover $(k,a)$, sufficient when the length is known. Across lengths, the empty word and a lone pause remain indistinguishable, yet prepending 1 gives distinguishable words 1 and 10. This future-only quotient cannot inherit unrestricted concatenation.

At fixed length these triples are exactly binary 2-binomial classes. The other pair counts are $kl-a,\binom{k}{2},\binom{l}{2}$. Their known count is $V(n)=\binom{n+1}{3}+n+1$. [Rigo and Salimov, Lemma 4](https://orbi.uliege.be/bitstream/2268/178703/1/binomial_TCS_final.pdf#page=5). One unprobed score has only $\lfloor n^2/4\rfloor+1$ possible values, by the most balanced row. Summing full record layers through $n$ gives $\binom{n+2}{4}+\binom{n+2}{2}$. A chamber correspondence also exists, but a layer bijection alone supplies no cross-layer transport. [Golafshan, Theorem 2 at dimension three](https://arxiv.org/abs/2606.23426).

**A lost bit matters.** Words 1001 and 0110 merge at $(2,2,2)$ with different last symbols. Parents 100 and 011 share exactly one child. Equal positive normalized branching would give the outputs of these orthogonal inputs inner product $1/2$. No phase can cancel a lone overlap. Reversible coherent branching needs extra structure.

## The conditional geometry

Concatenation adds the two triples and a cross term $kl'$ in the last coordinate. This embeds the positive records $M$ into the integer Heisenberg group $H$ by allowing all integer triples. A stronger uniqueness claim holds **if** the group faithfully contains all of $M$ and is generated by it.

For any $g=(u,v,w)$ in $H$, take $b=(t,t,\lfloor t^2/2\rfloor)$. For large $t$, both $b$ and $gb$ satisfy the positive record bounds, since the last coordinate of $gb$ is $t^2/2+O(t)$ and the upper bound is $t^2+O(t)$. Thus every element is a right fraction $ab^{-1}$. Common right multiples follow from $x^{-1}y=ab^{-1}$, giving $xa=yb$. Any faithful monoid embedding $f$ into another group extends by $ab^{-1}\mapsto f(a)f(b)^{-1}$. For equal fractions $ab^{-1}=cd^{-1}$, take $br=ds$. Then $ar=cs$, proving independence of the representative. Substituting a right fraction for the middle product $b^{-1}c$ proves multiplicativity. Faithfulness gives trivial kernel and generation gives surjectivity.

**Finite-data falsifier.** For tests of total length at most $N$, including both contexts, reduce every coordinate modulo $m>\max(N,\lfloor N^2/4\rfloor)$. Every tested word retains its exact triple in the standard residues. Yet the resulting group has only $m^3$ elements. It merges $m$ pulses with the empty word. Append a pause and the integer model gives scores $m$ and zero. Faithfulness across all lengths is essential.

Unrestricted inverse moves and unit costs for both generators and their inverses are further postulates. Integer balls contain the positive layers through radius $n$ and lie in the box $|x|,|y|\le n$, $|a|\le n^2$. Thus growth has exponent four.

For this finitely generated, two-step nilpotent group, the large-scale limit is the real Heisenberg group with the horizontal $\ell^1$ Carnot metric. [Breuillard, Corollary 1.7 and §9.1](https://www.cmls.polytechnique.fr/perso/breuilla/PolGrowth22.pdf#page=40). In these coordinates horizontal paths satisfy $da=x\,dy$. From the identity, length $L$ bounds $|x|+|y|$ by $L$ and $|a|$ by $L^2$. Moving first in $y$, then $x$, then around a signed square gives the converse bound $|x|+|y|+4\sqrt{|a|}$. Hence the limit has the topology of $\mathbb R^3$. Changing the moves or costs can change the metric. The algebra does not select a physical space.

## Two independent predictions for the four-port control

* Adding the score of the reversed word counts every unlike pair once, giving $kl$. The [symmetric control](Control.lean) loses the central coordinate. In the ordered [growth test](Growth.lean), the largest absolute central coordinate above $(0,0)$ within radius $n$ must be $\lfloor\lfloor n/2\rfloor^2/4\rfloor$. A closed horizontal walk with $m$ positive horizontal and $j$ positive vertical steps has width at most $m$, so $|\sum x\,\Delta y|\le mj$. Balanced rectangles attain the bound.
* At length four the plane has 36 closed walks. Eight oriented unit squares end at nonzero central height in the ordered case. The other 28 contain a cancelling pair and close in both. For the four-port scatterer the return trace is $C_4/8-2C_2+4$, by iterating the scalar recurrence, with $C_i$ the closed-walk counts. Since $C_2=4$, the predicted returns scaled by $2^4$ are **+8 in the plane and −8 in the ordered group**. Both values and the ordered height of 64 at radius 32 agree with [Growth.csv](Growth.csv).
