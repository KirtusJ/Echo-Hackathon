# What 36 hops can tell us about dimension

**The complete signed record admits a second explanation.** A walk indexed by a single integer, with six labelled long jumps, gives exactly the same six amplitudes at every stored position and hop after a fixed readout. This is a statement about the model's exact real arithmetic. It does not assume a visual similarity or a numerical tolerance.

[Fold.lean](Fold.lean) imports the [cubic model](../proof/Cubic.lean). It tests which conclusions depend on knowing the lattice in advance.

## The alternative law

Keep six incoming ports at each integer $i$. At hop zero the integers are silent except for six unit entries at zero. Use jump lengths

$$
(j_0,\ldots,j_5)=(1,75,5625,-1,-75,-5625).
$$

With the same opposite port $\bar d=d+3\bmod 6$, the integer walk computes

$$
L_{n+1}(i,d)=\frac{1}{3}\sum_e L_n(i-j_d,e)-L_n(i-j_d,\bar d).
$$

The update takes integer addresses and port values as its only inputs. Gather each output from its destination and apply the same local scatterer to undo it (`retreat_advance`, `advance_retreat`). This alternative requires six labelled ports, long jumps and a decoder that knows the target coordinates. Each jump costs one hop, even when it spans 5,625 integers.

## Why the entire record agrees

Read a triple $v=(x,y,z)$ at integer address

$$
P(v)=x+75y+5625z.
$$

Every cubic step adds exactly its line jump (`P_step`). On the box $[-37,37]^3$ the encoding is injective (`injective_box`). A difference in $z$ contributes at least 5,625, while both lower digits together vary by at most $74+75\cdot74=5624$. With $z$ fixed, a change in $y$ exceeds all possible variation of $x$. The radix is the width of this box. The recorded half-width of 36 leaves one extra layer for checking neighbours.

Let $A_n(v,d)$ denote the cubic amplitude. For $0\le n\le37$ and **every** triple in that box,

$$
L_n(P(v),d)=A_n(v,d).
$$

Every nonzero line site lifts to a cubic site of Manhattan distance at most $n$ (`lift_live`). For the induction step, suppose a line donor contributes to a target at $P(v)$. Lift the donor and follow its labelled edge. The lifted target stays inside the box, so injectivity forces the target to be $v$. There is no extra donor hidden at an address outside the observed cube. Applying the same scatterer proves `equality`. Its specialisation `flagship` covers every archived location at every hop through 36, including all silent entries. `support_iff` excludes additional live line sites.

`local_adjacency` checks that any labelled edge from the archive to the extended box is present in one description exactly when present in the other. A fixed decoder reads $P(v)$ for $r(v)=|x|+|y|+|z|\le37$ and returns a zero fan outside. `full_field` proves equality as entire fields. `observed_history` then covers every deterministic function of the 37 decoded fields at hops 0 through 36. This statement allows a scalar or visual summary of the history, while assuming access to all ports and the fixed coordinate dictionary.

## The first failure for an expanding window

A nonzero displacement in the kernel of $P$ needs at least 76 cubic steps (`least_relation`). The vector $(75,-1,0)$ attains this bound (`relation_witness`).

At hop 38, $(38,0,0)$ and $(-37,1,0)$ have distance 38 and share address 38. Both are reached. The positive $x$ port at the former carries $3^{-37}$, while the latter has zero in that port. The line reads $3^{-37}$ there (`actual_disagreement`). No single fan read at address 38 can serve both sites. `sharp_window` proves the endpoint 37 exactly for this assignment.

At **every hop**, including after this failure, the line amplitude is the sum over all triples assigned to that address (`line_pushforward`).

$$
L_n(i,d)=\sum_{v:P(v)=i} A_n(v,d).
$$

This set of triples is called a fibre. It is infinite, but only finitely many terms can contribute at a given hop. The scatterer is linear, so it commutes with these finite sums. A translation along port $d$ bijects the fibre at $i-j_d$ with the fibre at $i$. This gives a second proof route that explains the later mixing.

Only the two triples above can reach address 38 at hop 38 (`preimages38`, `folded_pair`). The collision also changes what a scalar monitor sees. The exact readings in the table multiply the signed sum by $3^{38}$ to clear denominators.

| Hop 38 reading | Scaled signed sum | Lean check |
|---|---:|---|
| Cubic $(38,0,0)$ | 3 | `east_exact` |
| Cubic $(-37,1,0)$ | 114 | `west_exact` |
| Line $38$ | 117 | `folded_trace` |

Even a scalar lookup using only that one address cannot agree with both triples (`no_scalar_readout`). The mismatch is specific to this readout. The two triples are outside the fixed archive box. The detector in this test follows the expanding set of reachable sites. A fixed box, a single detector at zero and a global distance query have different observation windows. See the [numerical probe](Probe.md) and [independent analysis](Challenge.md) for those distinctions.

## A global distinction without port labels

The infinite graphs are different even if one is free to choose a new assignment of the six directions at every site. Every cubic site in $[-100,100]^3$ is within 300 hops of zero. The cube has $201^3=8{,}120{,}601$ sites. Any map preserving adjacency sends each such site to within $300\cdot5625$ integer units of the image of zero. That interval contains only $3{,}375{,}001$ addresses. The pigeonhole principle rules out an injective adjacency-preserving map (`no_global_embedding`). In particular the graphs are not isomorphic.

## What survives the challenge

At every positive hop the support in the **assigned** cubic coordinates spans three dimensions, as established in `Echo.Cubic.not_planar`. The alternative shows why that fact alone cannot identify the underlying infinite graph from this finite record. The reader of the line values supplies the cubic interpretation. Even a local adjacency match leaves room for shorter paths that leave the observed region. Direct measurements of ordinary jump lengths, global adjacency beyond the window, or a restriction to nearest-neighbour line dynamics would change the test.

The equality concerns exact real states. It establishes no guarantee about the binary64 solver, an encoder or the empirical origin of space. Separate floating-point implementations would need their own numerical comparison.

## Replay

Use Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Include the `round4` directory, compiled Mathlib and its dependencies in `LEAN_PATH`. From `round4` run

```sh
lean -j2 -o proof/Cubic.olean proof/Cubic.lean
lean -j2 -o postmortem/Fold.olean postmortem/Fold.lean
```

The module ends with axiom reports for all its theorems. The local recursion setting on the counting proof gives Lean room to check the finite cardinality expressions.
