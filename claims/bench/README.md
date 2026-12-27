# Four modes · Splendida checks

These 17 real polynomial claims were transcribed separately from the Lean proof by the same exposed reviewer. Each receiver statement has its own same-stem evidence file. Check with `splendida-order check envelope.spo1 envelope.spe1`, substituting each pair in turn. Expect **15 PROVED** results with exit 0 and **two REFUTED** results with exit 2. The latter files contain SPX1 counterexamples. A proof with zero summands means that the polynomial reduced identically to zero.

## Fixed settings

* `row-00` through `row-11` start from the [signed paths](../../review/bell.md) with occupied inputs $u/\sqrt2,w/\sqrt2$. Each compares two ways of computing 100 times a linear combination of four powers. The free coefficients $a,b,c,d$ select any output or the correlation with $(1,-1,-1,1)$. At $u=w=1$ the four correlations are $(7,7,24,-24)/25$.
* `relative-sign` averages the two possible relative signs with weights $(1\pm v)/2$. Only cross terms gain a factor $v$. For $0\le v\le1$, `fixed-statistic` gives $S=(14+48v)/25$. The signed plan in `plan` has $S^2=4$. Convex averaging gives $S\le2$, so `fixed-bound` requires $v\le3/4$.
* For the converse use the four plan classes in the linked review. Their per-plan weights scaled by 200 are $p=32-24v$, $q=18-24v$, $r=48v$, and zero. In `plan-weights` choose each coordinate vector to test nonnegativity. For a particular equal or unequal output pair the scaled sums are $2p+r,2q+r$ at the identity analyser and $p+q+2r,p+q$ at the balanced analyser, swapped for setting 11. `plan-marginals` checks all four sums using free coefficients. Twice the first two sums together gives 200.

## Changing the analyser

`tunable` expands twice the statistic for a direction $(c,s)$. On the unit circle, $S=2(c^2-s^2)+4vcs$. The hand certificate `envelope` reduces $4(1+v^2)-S^2$ to $4(v(c^2-s^2)-2cs)^2$. Choose $r=\sqrt{1+v^2}$. The nonzero direction $(r+1,v)$ achieves $2r$ after normalization by `envelope-sharp`. For $0<v\le1$, `adaptive-norm` and `adaptive-gap` give a simpler direction $(16-v^2,8v)/(16+v^2)$ with $S>2$.

* `false-intrinsic` refutes even the claim that $v\le1/2$ prevents a violation. The integer witness $(c,s,w)=(3,1,2)$ encodes the direction $(3,1)/\sqrt{10}$ and $v=w/4$. It gives $S=11/5$.
* `false-whitening` refutes scaling every correlation by $v$. At zero visibility the statistic remains $14/25$.

Homogeneous directions avoid requiring irrational feasibility coordinates. The checker validates the displayed polynomial translations. The circuit interpretation, grouping of sign plans, convex averaging and normalization arguments must also be checked. No experimental conclusion follows.
