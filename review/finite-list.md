# A finite list of settings can miss positive overlap

Fix any finite list of real unit pairs $(c,s)$. **One pair of records with positive overlap passes every listed four-setting test.** A further finite word gives a strict violation for those same records. Each listed test gets its own common sign distribution. The statement imposes no single distribution across different angles.

## Exact boundary at one angle

Write $v=\langle p,q\rangle$ for the overlap of the unit records. The four correlations are $a,a,b,-b$ with $a=c^2-s^2$ and $b=2vcs$. Both bit marginals are uniform. For each specific output pair the weight is $(1+E)/4$ for matching bits and $(1-E)/4$ otherwise, where $E$ is that setting's correlation.

The original sign bound gives $|2(a+b)|\le2$. Exchanging the two right settings gives $|2(a-b)|\le2$. Together they require $|a|+|b|\le1$. This condition is sufficient too. For each plan of signs $(L_0,L_1,R_0,R_1)$ use the following weight.

| Plan class | Weight per plan |
|---|---|
| $R_0=R_1$ | $(1-\lvert b\rvert + aL_0R_0)/8$ |
| $R_0\ne R_1$ | $(\lvert b\rvert + bL_1R_0)/8$ |

The weights are nonnegative under the stated condition, sum to one and reproduce all sixteen entries. The [Lean proof](../Echo/FiniteList.lean) checks this in `all_entries`, `criterion`, `readout` and `exact_test`. In particular it handles either sign of the overlap and either direction of the tilt. Taking $c=4/5$, $s=3/5$ recovers the earlier $3/4$ cutoff for nonnegative overlap.

## Where a finite menu fails

For $cs\ne0$ the positive number

$$
\delta(c,s)=\frac{1-\lvert c^2-s^2\rvert}{\lvert 2cs\rvert}
$$

is the largest allowed absolute overlap. On an axis use 1 because $b=0$ at every visibility. Take the minimum over the list and 1. The result remains positive even with repetitions or an empty list. Every smaller positive overlap passes every listed test. See `one_direction` and `common_radius`.

One could supply a pair of arbitrary real vectors in this interval. A stricter challenge is to generate both vectors from the finite kit. Let $\theta$ be the [fixed rotation angle](../Echo/Dense.lean). Using [density of the finite words](../Echo/Dials.lean), target cosine halfway into the interval and choose a finite integer $m$ with $0<\cos(m\theta)<\delta$. Use the initial vector $(1,0)$ on one path. The word for $m$ supplies $(\cos(m\theta),\sin(m\theta))$ on the other. This requires independently routing the two paths.

`record_word`, `small_word` and `finite_records` establish that construction and apply [the finite witness theorem](../Echo/FiniteTest.lean) to the resulting records. The new violating direction cannot have appeared in the list. The proof gives existence without a numerical search rate. It concerns four-setting sign tests in this family. A direct measurement of overlap or another experiment need not share this limitation.

Lean 4.19.0 accepted the module. Its nine printed axiom reports listed only `propext`, `Classical.choice` and `Quot.sound`.
