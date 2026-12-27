# ECHO · Which geometry survives a change of tests?

Exposed mathematical review for [the commission](commission.md), questions 2, 4 and 6. The author of this report also wrote [the Lean proofs](../Echo/History.lean). The claim tested here is that a solitary channel fixes the geometry of its histories and guarantees reversal. E0 licenses narrower conclusions. Its geometry depends on access, and its inverse acts on a specified, enlarged register.

## What the experiment buys

At a fixed depth $n$, histories are all binary words of length $n$. Prepare one signed two-component mode $z$ and a blank, then apply the balanced map

$$
B(u,v)=((u+v)/\sqrt2,(u-v)/\sqrt2).
$$

On two distinct paths apply the signs selected by one predicate evaluated on each history, then apply $B$ again. A selected sign reversal takes two common-clock quarter turns in the algebra. Phase alignment, conditional control and coherent access to an arbitrary pair are supplied. The same experiment comparing a label with itself still uses two paths.

* **Readout.** For bits $b,c$ the output equals $((-1)^b z,0)$ on equality and $(0,(-1)^b z)$ otherwise. A power detector produces a positive difference signal exactly for a mismatch with a nonzero source. Summing both powers always returns the original power. See `two_ticks`, `probe_ports`, `port_test` and `aggregate_blind`.
* **Minimal detector.** At a fixed source, classifying all four bit pairs by a positive difference-port reading is equivalent to three conditions on the response $R$. They are $R(0)\leq 0$, $R(z)>0$ and $R(-z)>0$. For a nonnegative detector the first means zero baseline. This part of the argument uses neither a square law nor a probability interpretation. See `detector_iff` and `detector_hamming`.
* **Count.** Test each bit once and count positive responses. For a nonzero source with power readout this gives Hamming distance, including symmetry, separation, the triangle inequality and the bound $n$. Complementation attains $n$. Zero excitation gives the identically zero function. At depth zero the space has one word. See `measured_hamming`, `measured_metric` and `unrestricted_jump`.
* **Blind pairs.** With a missing slot, the all-false word and the word supported at that slot give identical signed observations against the all-false reference on every retained bit. A parity test alone confuses 00 with 11. These are exact failures, even if both output quadratures are available. See `omission_alias` and `parity_alias`.

## A sharp distinction between two notions of uniqueness

Take a fixed list of $m$ binary predicates on the $2^n$ histories. The detector counts disagreements with unit weight. The resulting code $f$ must be injective for zero distance to imply equality. Then $2^n\leq 2^m$. At $m=n$ the code is bijective, so the abstract metric space is the full Boolean cube. This is a counting argument about the available histories and chosen test family. See `minimal_menu`.

**Distances between named histories are more demanding.** The exact recodings preserving every such distance are coordinate permutations with optional independent bit complements. The image of the all-false corner fixes the complements. Its unit neighbors identify the permuted axes. Comparing distances to the endpoints of each edge from that corner reads the corresponding bit, which forces the recoding everywhere. See `rigidity`. Replacing test $j$ by its XOR with distinct test $i$ is invertible and doubles the distance from the origin to the $i$-th unit word. The abstract cube persists under the new naming. See `shear_reversible` and `shear_stretches`.

**One redundant test changes even the abstract space.** Keep every bit and append parity with the same weight. The distance is now Hamming plus one for unequal parity. It remains a metric. No history is one step from the all-false word. Every one-bit change also changes parity. Any distance-preserving map into the old cube would be injective, hence onto by equal finite sizes, yet every old vertex has a unit neighbor at positive depth. At odd depth the diameter also grows to $n+1$. See `augmented_metric`, `augmented_gap`, `extra_probe_obstruction` and `augmented_diameter`.

## Admitting motion is a separate choice

For fixed $n$, allow one tag to change or none. Exactly the histories at distance at most $k$ can be reached in $k$ steps. Correct one discrepancy at a time and wait if needed. If each next signal at a word depends only on the previous signals there and at unit neighbors, agreement of two initial fields throughout the radius-$k$ ball forces agreement at its center after $k$ updates. This statement allows time dependence and nonlinear updates. See `local_iff`, `local_speed`, `reachable_iff` and `propagation`.

A single reversible complement can instead cross the diameter. The comparison experiment already assumes control over distant pairs. The growth tree changes depth. Neither a program for the experiment using only local gates nor a speed connecting different depths is supplied. These are the distinctions motivated by the graph-dynamics and local-measurement comparisons in [the source record](sources.md).

## The full register and a failed shortcut

At depth $n$ the tree has $2^n$ output modes. The input has one root mode and one detail at each internal node, giving $2^n-1$ details. Each mode holds two real quadratures. A circuit implementing the recurrences uses one balanced gate in each direction per internal node in $n$ layers with ideal parallelism. Counting modes gives no finite bit budget for arbitrary real amplitudes. Separate direct comparisons of $n$ predicates use $n$ coherent preparations, $2n$ balanced gates and $2n$ controlled signs. This count excludes routing, predicate evaluation and readout. See `leaf_cost` and `register_cost`.

1. The two-port map preserves total power and squares to the identity. Induction on the binary tree proves both inverse identities on arbitrary signed data when all details are kept. A blank input gives every leaf amplitude $2^{-n/2}z$. Reversal returns the source and every blank, including at depth zero. See `mix_preserves`, `mix_twice`, `split_power`, `gather_power`, `gather_split`, `split_gather`, `equal_split` and `full_echo`.
2. Apply an unaccounted half-turn to exactly the right half of the prepared leaves at any positive depth. Every individual power is unchanged. The uncorrected inverse returns a dark root and the entire source in the root detail, with all deeper details blank. See `fault_invisible` and `phase_defect`. For a nonzero source this disproves a return criterion based only on the full list of output powers. The total signed state still carries the information.

## Check and boundary

Lean 4.19.0 accepted `Echo/History.lean` with the [recorded Mathlib version](sources.md). The 31 printed dependency checks each listed a subset of `propext`, `Classical.choice` and `Quot.sound`. An earlier attempt to prove the augmented metric by arithmetic alone left a Boolean case open. The final proof checks the discrete triangle inequality directly on the eight Boolean triples, then adds it to Hamming's inequality.

This construction treats histories as controllable labels. It supplies no derivation of those labels from a singleton, no model of noisy discrimination, no irreversible readout and no physical identification of space, time or individual detections.
