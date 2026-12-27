# ECHO IV  /  Where would a third dimension come from?

**Post-mortem · 27 December 2026 · Fictional ontology · Disposition: retain the film as a cubic control. Keep spatial emergence open.**

A pulse followed by a pause can leave a different record from a pause followed by a pulse. If that difference accumulates, a loop can return both event counts to zero while leaving a measurable residue. **That residue is the best candidate we found for a third coordinate.** Its cost, its relation to the clock and even its existence depend on what the channel remembers.

[Signed counterexample](Probe.md) · [Proof against the released update rule](Fold.md) · [Independent mathematical challenge](Challenge.md) · [Experiment table](Growth.csv) · [Replay](Replay.md) · [Original release](../README.md)

## G1 · What the film settled

The first fifth of a model second contains 36 transport steps. The revised camera and key help a viewer read sign and depth. The occupied launch site empties after one step and later receives reflections. A fixed coordinate origin still exists in the equations. Emptying a site, changing the projection or increasing render resolution cannot remove the geometry assumed by the update rule. The six port labels, their opposite pairing and **where each port leads** are different choices. In the film the last choice already supplies three commuting translations. [Released model](../proof/Cubic.md) · [Release review](../review/decision.md).

For the next model, start with a branching history and an experiment that can tell two histories apart. Derive the states before drawing them. Specify which dimension we mean before counting anything.

## G2 · A construction with no input lattice

Start from the empty word. At each tick a history can continue with a pulse $X$ or a pause $Y$. A pause is a recorded event. The history is ordered. Give the channel a **single** scalar response $A(w)$, the number of pairs of positions with a pulse earlier and a pause later. Intermediate events are allowed. This is a chosen memory law. Divergence by itself supplies none of it.

Assume repeatable preparation and exact readout. Merge two histories precisely when every prefix and suffix experiment gives equal responses. Three experiments suffice. Write $p$ for pulse count, $q$ for pause count and $a$ for the response.

$$
a=A(w),\qquad p=A(wY)-A(w),\qquad q=A(Xw)-A(w).
$$

Conversely, concatenating histories has the following rule, since every earlier pulse pairs with every later pause across the join.

$$
(p,q,a)(r,s,b)=(p+r,q+s,a+b+ps).
$$

The triple therefore predicts every context. This establishes its sufficiency and the exact equivalence relation. It says nothing about the minimum number of machine registers. The construction is the binary case of a known correspondence between scattered pair counts and positive words in a free class-two nilpotent group. [Lejeune, Rigo & Rosenfeld](https://arxiv.org/abs/2001.11732). The application here is to a channel with a specified probe protocol. We claim no new group or classification theorem.

**What the observer must be able to do matters.** With only future inputs, the empty word and a single pause have the same response to every continuation. Prepending a pulse distinguishes them. If the clock supplies the length, $q=n-p$ is already known. These qualifications block an inference of three independent spatial coordinates at a fixed time. [Channel.lean](Channel.lean).

### When a loop has somewhere new to go

Now make an extra postulate. Allow inverse operations, retain all distinctions between positive histories at arbitrary lengths, use only the group they generate, and count every generator or inverse as one step. The product extends to integer triples with inverse $(-p,-q,pq-a)$. In this completion the pulse and pause act by right multiplication. Follow one loop.

| Operation | $p$ | $q$ | $a$ |
|---|---:|---:|---:|
| Begin | 0 | 0 | 0 |
| $X$ | 1 | 0 | 0 |
| $Y$ | 1 | 1 | 1 |
| $X^{-1}$ | 0 | 1 | 1 |
| $Y^{-1}$ | 0 | 0 | 1 |

The loop commutes with all other moves. Repeating it and reversing it gives every integer central offset. No third generator was added. The [reviewer's fraction argument](Challenge.md#the-conditional-geometry) explains why faithfulness and generation pin down this group. Neither assumption follows from a finite signal.

| Question | Answer for this completion |
|---|---|
| How many independent horizontal controls? | Two. The four ports include inverses. |
| What is the topology at finite resolution? | Discrete, topological dimension zero. |
| What is the topological dimension in the large-scale limit? | **Three**. The real Heisenberg group has the topology of real three-space. |
| How fast do metric balls grow? | Fourth power. Doubling the horizontal scale multiplies attainable loop area by four. |
| Does this give ordinary isotropic Euclidean space? | No. Central displacement of size $h$ costs on the order of $\sqrt{\lvert h\rvert}$ steps. |

The passage to the continuum uses a scaling theorem with a specified word metric. The limit here carries a horizontal taxicab norm. [Duchin & Mooney, Theorem 2 and surrounding discussion](https://arxiv.org/pdf/1106.5276#page=4). The [analytical review](Challenge.md) gives explicit bounds for the topology. Our Lean work stops short of the scaling theorem.

### An exact obstruction to ordinary translations

Suppose each record acts by a fixed translation and concatenation adds those translations. For **any** additive commutative target, including ordinary Euclidean translations in any dimension, $f(xy)=f(x)+f(y)$ implies $f(xyx^{-1}y^{-1})=0$. Every central offset is such a commutator. Therefore $f(p,q,a)=f(p,q,0)$ and no such readout is faithful. [Translation.lean](Translation.lean) checks all three claims. This leaves position-dependent moves, noncommuting actions and other rules available. The order effect we gained is exactly what a translation-only interpretation would discard.

## G3 · Break the claim in two ways

**First, give the film a rival.** Put addresses on the integers with jumps of $\pm1,\pm75,\pm5625$, each taking one tick. Keep the scatterer, launch and port identities. Align a cubic site to $x+75y+5625z$. The shortest relation between different displacements costs 76 steps. The induced labelled view and every signed fan agree through hop 37. We compared **1,978,242 signed entries** through hop 36, including zeros. The rival has linear asymptotic growth. It deliberately encodes a local cubic neighbourhood using long jumps. It is a counterexample to identification from these observations, with no independent ruler.

The first distinction depends on the instrument. Ambient distance queries can detect a shortcut at radius 20. A growing field first merges locations at 38. The origin alone first differs at 76. Extending the film to 38 would reject this fixed rival. Increasing the radix can hide the effect for any preassigned finite duration. [Exact tests and detector definitions](Probe.md) · [All-time fibre sum](Fold.md).

**Second, change only what the binary channel remembers.** Taylor proposed counting both temporal orders. Set $S(w)=A(w)+A(\operatorname{reverse}(w))=pq$. The same probes now recover only two counts. The reversible completion is the integer plane. The words $XY$ and $YX$ separate in the first experiment and merge in the second. Thus the additional direction comes from preserving an order effect. [Control.lean](Control.lean).

Even that effect could be finite memory. For total tested length at most 36, including probes, reduction of all coordinates modulo 325 preserves every observed positive triple. The resulting group is finite. A second obstruction is reversibility. The histories $XYYX$ and $YXXY$ coincide at $(2,2,2)$. Erasing the incoming label loses the parent. A coherent equal-branch evolution on those merged records fails the orthogonality test in [Challenge.md](Challenge.md#what-a-binary-score-buys). Inverse group moves alone do not fix this.

## G4 · What ran

The positive histories with $p+q=n$ realize every integer $0\le a\le pq$. Summing $pq+1$ over the possible pulse counts gives $(n^3+5n+6)/6$ classes on a layer. Layer 36 has **7,807**. Across lengths zero through 36 there are **74,518** distinct two-sided records, compared with **703** in the symmetric control. Cubic layer growth counts possible records on a clock slice. It is a poor substitute for measuring spatial distances. [History.lean](History.lean) · [Channel.lean](Channel.lean) · [Rigo & Salimov, Lemma 4](https://orbi.uliege.be/bitstream/2268/178703/1/binomial_TCS_final.pdf#page=5).

For a signal test on the two completions we kept four equally weighted initial arrivals. Each outgoing value is half the sum of arrivals minus the opposite arrival. We propagated signed integers scaled by $2^n$ through step 12 and explored all addresses through radius 32. This is a **new four-port experiment**. The six-port movie remains unchanged.

| Completion | Return at 2 | Return at 4 | Ball at 8 | Ball at 16 | Ball at 32 |
|---|---:|---:|---:|---:|---:|
| Both temporal orders | −2 | **+½** | 145 | 545 | 2,113 |
| Pulse before pause | −2 | **−½** | 1,793 | 27,905 | 446,969 |

Eight oriented unit squares close only in the plane. Each contributes one eighth to its step-four return. A power-only reading at that site would miss the sign change. The first return sign difference separates these rules under this launch. It cannot certify a dimension. [Code](Growth.lean) · [Raw integers](Growth.csv) · [Independent path count](Challenge.md#two-independent-predictions-for-the-four-port-control).

## G5 · What changed under review

* Taylor's first check used tagged paths, including cancellations. At hop 38 the **accumulated balls** have 76,153 and 76,149 sites. The **exact-length domains** have 39,559 and 39,555. Tracking lit pixels would answer neither question. The proof and signed transport reviewers separately checked the address fold and the full fan comparison.
* Taylor's second check removed time ordering from the detector while preserving the histories. This motivated the symmetric Lean control and the four-port test. Taylor ran through the local Tailorbird relay with a delegated assistant. These were internal challenges.
* The non-author reviewer separated ambient distances from induced adjacency, challenged the group completion with finite residues, and checked the four-step result analytically. The [review](Challenge.md) identifies its scope. The coordinating author compiled and replayed both experiments. [Evidence boundaries](Replay.md).

## G6 · Disposition and next test

**Retain** ECHO IV as a precisely specified example of transport on supplied geometry. **Advance conditionally** the order-sensitive channel as an example of deriving a noncubic state space. **Leave open** a spatial interpretation independent of the clock, the origin of the memory law, and reversible coherent branching. No physical cosmology or quantum mechanics follows.

Before another rendering, give Taylor blinded output from ordered, symmetric and finite-memory channels. Freeze the allowed probes, the cost of each action, signed precision and the hidden memory bounds. Ask the proof team to derive the equivalence classes from those probes. Ask a separate simulation team to predict loop closure and return signs without seeing coordinates. Have a reviewer vary the memory bound and remove prefix access. Report ties. A reversible model must preserve distinguishability of inputs and pass the overlap test before it earns a quantum interpretation. For a Euclidean claim require an independent spatial clock slice and a derivation of its distances, growth and directional symmetry.

This review follows the [ACR protocol](https://github.com/KirtusJ/acr-protocol) with explicit assumptions, countermodels, replay and scoped decisions. Literature checks were targeted. We made no systematic priority or publication-status assessment.
