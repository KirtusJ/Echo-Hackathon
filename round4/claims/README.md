# Planar control · What the first return identifies

This folder documents the **planar triangular-lattice control**. [Return.lean](Return.lean) and [Rival.lean](Rival.lean) use the transport in [Scatter.lean](../proof/Scatter.lean). The film uses the [three-dimensional cubic walk](../cube/README.md), with a [separate Lean model](../proof/Cubic.lean). The section on the cubic walk below distinguishes its formal results from the arguments that carry over by hand.

At the source, the exact signed sum is **6, 0, −4** at hops 0, 1 and 2. The last number is the most negative return possible at hop two under the assumptions below. Among real linear local laws meeting those assumptions, only Echo attains it. The name `second` in [Return.lean](Return.lean) refers to the second hop, the first opportunity for a signal to return.

## Assumptions and planar proof

Use the [specified lattice, ports and transport](../proof/Scatter.md). The initial field has six amplitudes of **one each** at the origin and zero elsewhere. The graph, port labels, launch and normalization are inputs. In this fictional model a point of support already has six channels. The argument derives no geometry from a dimensionless signal.

Apply one fixed local law $L$ at all vertices and both hops. For every real input $a$ assume that it preserves $S(a)=\sum_d a_d$ and $P(a)=\sum_d a_d^2$. Write $C(a)_d=S(a)/3-a_{\bar d}$ for Echo, with $\bar d=d+3\pmod 6$. Write $h$ for the exact signed sum at the origin after two hops.

1. Zero power forces zero output. For the launch, $P-2S+6=\sum_d(a_d-1)^2=0$ forces all six outgoing amplitudes to remain one. Transport leaves a separate unit vector $e_i$ at each neighbour. Here $e_i$ denotes a six-component port input, distinct from a spatial displacement.
2. The only returning ports are the six opposites. Thus $h=\sum_i L(e_i)_{\bar i}$. For $v=L(e_i)$, both $S(v)$ and $P(v)$ are one. Expanding the square gives $\lVert v-C(e_i)\rVert^2=2v_{\bar i}+4/3$.
3. Sum these six identities. [Return.lean](Return.lean) proves the following formula and its consequences.

$$
\sum_i\lVert L(e_i)-C(e_i)\rVert^2=2(h+4).
$$

The left side is nonnegative, so $h\ge -4$. At equality all six columns agree. **Real linearity** now matters. If $L(a)=\sum_i a_iL(e_i)$ for every input, the columns determine the law. Neither rotational symmetry nor an involution was assumed. With exact conservation and $h\le -4+\delta$, the squared column error is at most $2\delta$. This estimate alone supplies no rounding bound.

## Two challenges on the planar control

| Rival | Checks it passes | What distinguishes it |
| --- | --- | --- |
| [Alternating reflection](Rival.lean) with $w=(1,-1,1,-1,1,-1)$ and $L(a)=a-w(w\cdot a)/3$ | Real linearity, involution, signed sum, power, both signed coordinate moments and the same first launch | Every opposite entry of the matrix is $+1/3$. The first return is **+2**. |
| [Switched law](Return.lean) using $C$ for $P\le6$ and identity above 6 | Involution, signed sum, power and **every signed port at every hop** of this launch | Input $(3,0,0,0,0,0)$ has power 9 and breaks agreement. The law is nonlinear. |

The two planar coordinate moments test only two weights. The alternating vector itself changes sign under reversal of the port direction. Echo preserves that odd moment. The reflection sends $w$ to $-w$, changing its moment on this input from $6$ to $-6$.

Total power stays six on the designated trajectory. No site can reach the upper branch of the switched law. Even access to the complete trajectory cannot establish the missing linearity assumption. The exact extremum is a mathematical diagnostic within the stated class. A rounded frame or an image of brightness cannot certify it.

## What carries over to the cubic walk

**Lean results for the selected cubic law.** [Cubic.lean](../proof/Cubic.lean) proves preservation of the three axial moments (`signed_x`, `signed_y`, `signed_z`), total power six (`state_energy`), an empty origin at every odd hop (`origin_odd`) and a first return of $-2/3$ per port, with trace $-4$ and local power $8/3$ (`return_port`, `first_return`). In particular, a persistent origin marker cannot represent continuous occupation. The cubic parity rule depends on the graph. A triangular walk admits closed paths of length three.

**Analytic extension of the planar proofs.** The cubic walk also has six distinct first neighbours, each with exactly one opposite port leading back. The same launch and conservation assumptions therefore give the same formula for $h$. The column calculation uses only six real components. This transfers the lower bound, equality criterion under real linearity and stability estimate to the cubic walk. The switched law also agrees at every hop by induction, since a site cannot exceed total power six. In this folder Lean formalizes the general identification, the alternating reflection's first return and the switched law's full trajectory agreement for planar transport only.

**The alternating rival fails the cubic moment test.** In cubic port order $(+x,+y,+z,-x,-y,-z)$ the signed moments are $(a-d,b-e,c-f)$. On $e_0$ the alternating reflection gives $(2,1,-1,1,-1,1)/3$. Subtracting each opposite pair changes the moments from $(1,0,0)$ to $(1/3,2/3,-2/3)$. Its first return is still $+2$. The two planar moment checks cannot establish cubic moment preservation.

**A cubic counterexample by hand.** Even the three axial moments together with signed sum, power and involution leave choices. Take $v=(1,-1,0,1,-1,0)$ and $R(a)=a-v(v\cdot a)/2$. Since $v\cdot v=4$, this is a real linear reflection, hence an involution preserving power. The components of $v$ sum to zero and agree across opposite pairs, so the correction preserves the signed sum and all three axial differences. Four opposite entries of $R$ are $-1/2$ and two are zero, giving $h=-2$. This example is an analytic check outside the Lean and Splendida files.

## Native Splendida Order evidence

Lean has priority. The 17 pairs below are independent, hand-written arithmetic checks. Each `.spo1` fixes a universal claim over reals. The matching `.spe1` contains either a proof with an integer feasibility witness or a checked refuting point. In the local Echo identities the inputs are $(a,b,c,d,e,f)$ in port order and outputs are $(u-d,u-e,u-f,u-a,u-b,u-c)$. Usually $3u=S$. The terms $X=a-c-d+f$ and $Y=b+c-e-f$ are **planar** signed coordinate moments. The `moments`, `rival-moments` and `false-moments` statements use these two weights. The other pairs check algebra independent of the spatial embedding. None verifies a transport implementation.

| Pair name | Receiver verdict | Checked statement or witness |
| --- | --- | --- |
| `charge`, `power` | Proved | $S$ and $P$ are unchanged when $3u=S$. |
| `moments` | Proved | The sum of squares of changes in $X,Y$ vanishes even for arbitrary $u$. |
| `involution` | Proved | Two successive applications restore the first coordinate. Cyclic relabelling covers the other five. |
| `trace` | Proved | $6P-S^2\ge0$ by the 15 pairwise squared differences. |
| `edge` | Proved | $x>0$ and $3y=x$ imply $y>0$. This addresses a single transmitted term. |
| `launch` | Proved | $S=P=6$ implies $-(a-1)^2\ge0$. Permuting coordinates gives the launch result. |
| `distance`, `minimum` | Proved | Write $q=3L(e_0)$ with opposite entry $d$. Given $S(q)=3,P(q)=9$, the squared distance to $(1,1,1,-2,1,1)$ is $6(d+2)$ and $d\ge-2$. |
| `total` | Proved | For the six scaled opposite entries $q_i=3L(e_i)_{\bar i}$ with sum $3h$, the scaled distances sum to $18(h+4)$. |
| `rival-power`, `rival-moments`, `rival-involution` | Proved | For the alternating reflection, power is preserved, changes in $S,X,Y$ vanish and the first coordinate returns after two applications. |
| `false-sign` | Refuted | $1,-1$ have the same square and different signs. |
| `false-power` | Refuted | Replacing $u=S/3$ with $u=S$ takes power from 1 to 5 on $e_0$. |
| `false-charge` | Refuted | $u=0$ preserves power on $e_0$ while reversing the signed sum. |
| `false-moments` | Refuted | $(2,1,-1,1,-1,1)$ has the same $S,P,X,Y$ as $3e_0$, but its opposite entry is $+1$, away from the minimum $-2$. |

## Replay and negative tests

Use Lean 4.19.0. Run from `round4` with `round4` itself, [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and its dependencies on the Lean import path. Keep ASCII and LF line endings on both Splendida files in each pair. The [Splendida Order format and build instructions](https://github.com/KirtusJ/Splendida/blob/229b72d5b2b566f139eb50a7de7455df45afa2bc/docs/order.md) match the receiver used here. Substitute the actual executable path for `splendida-order` if needed.

```text
lean -o proof/Scatter.olean proof/Scatter.lean
lean -o claims/Return.olean claims/Return.lean
lean claims/Rival.lean
lean --run claims/Check.lean splendida-order
```

The Lean files print their axiom dependencies. The local replay used at most `propext`, `Classical.choice` and `Quot.sound`. [Check.lean](Check.lean) uses only Lean's standard library and the named receiver. It requires the expected exit status **and** verdict. The independent statement stays fixed throughout each replay. Here are individual invocations for a proof (exit 0) and a genuine refutation (exit 2).

```text
splendida-order check claims/minimum.spo1 claims/minimum.spe1
splendida-order check claims/false-moments.spo1 claims/false-moments.spe1
```

Recorded replay yielded **13 proofs, 4 refutations and 34 rejected mutations**. Every altered input had to return exit 1 and its specific rejection reason.

* Changing the embedded real domain to integers broke statement binding in all 17 pairs.
* Appending a nonzero premise multiple or a positive constant broke 11 polynomial identities. In the two premise-free equalities a reference to a missing premise failed syntax checking.
* Replacing each counterexample with a feasible point satisfying the goal invalidated all four refutations.

The tested Windows receiver had SHA-256 `1982d45c7655fd2924d29fe2164db9b9dd827eef68de2ff58d420ad85fcde7fe`. The checker validates its inputs under its own arithmetic rules. Transcription, compiled code, binary64 data and film compositing remain separate checks. See the [planar machine replay](../model/README.md) and the [cubic machine replay](../cube/README.md).
