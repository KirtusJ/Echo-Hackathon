# ECHO · Four settings at one site

**Question 5 in the [commission](commission.md).** For the fixed analysers below, a common distribution over the four hypothetical output bits can reproduce all the observations exactly when the nonnegative visibility is at most $3/4$. A circuit using only classical real amplitudes gives the entire family, including the violation at full visibility. These conclusions coexist because the circuit does not supply four simultaneous binary answers.

The exposed Bell reviewer received the target numbers before doing the calculation. My opening objection in Lattice was that a reversible address permutation cannot justify cloning and that a classical wave circuit might pass the proposed test. [The Lean argument](../Echo/Bell.lean) starts from a unit input and blank modes. The target values enter only as comparisons.

## Preparing and undoing the state

Order the modes as 00, 01, 10, 11. Write $h=1/\sqrt 2$ and let $H$ act by $(u,v)\mapsto h(u+v,u-v)$. Apply it on the first bit, then exchange modes 10 and 11.

$$
(1,0,0,0)\longmapsto (h,0,h,0)\longmapsto(h,0,0,h).
$$

The exchange sends $(u,0,v,0)$ to $(u,0,0,v)$. It repeats a basis label when the second bit starts blank. In the balanced case the resulting two-by-two amplitude array has determinant $1/2$. Any product of two vectors has determinant zero. Even this one input therefore defeats the claim that the operation copies an arbitrary state into two independent factors. See `split`, `route_label` and `no_product`.

The first analyser $A_x$ is the identity at $x=0$ and $H$ at $x=1$. The second $B_y$ has rows $(4,s)/5$ and $(-s,4)/5$, with $s=3$ at $y=0$ and $s=-3$ at $y=1$. Each acts across its own address bit for every value of the other. The circuit requires addressable modes, a permutation, coherent addition and a choice of mixer. The two analysers commute and preserve the two-port norm. Reversing the second analyser swaps its setting. The other steps invert themselves. `reverse_circuit` restores the entire input before any square readout, including all three blanks.

## Signed audit

For outputs $a,b$ the amplitude is $h(A_{x,a0}B_{y,b0}+A_{x,a1}B_{y,b1})$. The observed weights are its squares. The table uses the same address order throughout.

| $xy$ | Amplitudes | Weights × 100 | $E_{xy}$ |
|---|---|---|---|
| 00 | $(4,-3,3,4)h/5$ | 32, 18, 18, 32 | $7/25$ |
| 01 | $(4,3,-3,4)h/5$ | 32, 18, 18, 32 | $7/25$ |
| 10 | $(7,1,1,-7)/10$ | 49, 1, 1, 49 | $24/25$ |
| 11 | $(1,7,7,-1)/10$ | 1, 49, 49, 1 | $-24/25$ |

Here $E$ sums equal-bit weights and subtracts unequal-bit weights. The weights sum to one and each bit has marginal weights $(1/2,1/2)$ at every setting. The first two rows show why checking intensity alone cannot verify the inverse. See `path_sum`, `intensity_law`, `normalized`, `marginal_first`, `marginal_second` and `chsh_value`.

## Breaking the interference and finding the boundary

Let $I$ be the coherent readout and $I_0$ the sum after squaring each path separately. Equivalently, average the original readout and the one obtained after flipping the sign of the 11 input to the analysers. This cancels the cross term exactly. The first two rows keep their weights. The last two become uniform. See `sign_average` and `incoherent_law`.

For $0\le v\le 1$ put $P_v=vI+(1-v)I_0$. Equivalently the two sign choices receive weights $(1+v)/2$ and $(1-v)/2$. This prescription changes only the last two correlations, multiplying each by $v$. Lean proves nonnegativity, normalization and both uniform marginals throughout the interval. The statistic is

$$
S=E_{00}+E_{01}+E_{10}-E_{11}=(14+48v)/25.
$$

A common plan assigns four signs $L_0,L_1,R_0,R_1$. Each setting reads its own output without consulting the opposite setting. The combination $L_0(R_0+R_1)+L_1(R_0-R_1)$ is always $2$ or $-2$. A single distribution over the sixteen plans therefore gives $|S|\le 2$. At $v=1$ the circuit gives $62/25$, ruling out every such mixture. At $v=0$ it gives $14/25$.

For the converse, assign each plan the following weight. There are four plans per class.

| Condition | Weight per plan |
|---|---|
| $R_0=R_1$ and $L_0=R_0$ | $(32-24v)/200$ |
| $R_0=R_1$ and $L_0\ne R_0$ | $(18-24v)/200$ |
| $R_0\ne R_1$ and $L_1=R_0$ | $6v/25$ |
| $R_0\ne R_1$ and $L_1\ne R_0$ | $0$ |

These sum to one. At $v=3/4$ the second class reaches zero. Above it the bound rules out **every** alternative set of nonnegative weights. At or below it the witness reproduces all sixteen entries. Thus mere failure to violate the bound has been strengthened to an explicit construction for this family. Changing the analysers changes the test. See `deterministic`, `convex_bound`, `no_common_table`, `visible_chsh`, `witness_correct` and `visibility_threshold`.

## Scope of the result

The classical rival uses four co-located signed wave modes with a common phase reference. Feed the real amplitudes through the mixers above and report all four normalized powers. A weighted average of two runs with opposite relative signs between paths realizes any stated visibility. This is an exact mathematical implementation. No optical apparatus was built. The circuit computes a distribution for each setting pair using joint modes. It supplies neither separate trials at distant sites nor two independently recorded clicks. Even uniform marginals alone cannot establish those properties. The [source record](sources.md) distinguishes the optical comparison from the physical Bell experiment.

The Lean module treats the square as the readout rule. It makes no inference from a power fraction to a stochastic record. Its headline declarations were checked in Lean 4.19.0 with the repository's Mathlib revision. The printed dependencies were `propext`, `Classical.choice` and `Quot.sound`. This check applies to the specified operations and the mathematical sign model.
