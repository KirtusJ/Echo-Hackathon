# ECHO · When the clock supplies an address

Exposed review of a proposed extension to [E0](commission.md). The same contributor wrote [the Lean module](../Echo/Delays.lean) and this account. The construction is deterministic. It has one spatial site. A single real sample is transmitted at each tick. A synchronized clock, memory, stage-dependent routing and a finite emission envelope are additional resources.

## The packing theorem

At each of $n$ coherent splits one branch continues immediately and one after an integral delay $d_i$ in slots. All forks of stage $i$ use the same delay. Each path $S$ records the subset of delayed choices. Its time is

$$
A(S)=\sum_{i\in S} d_i .
$$

**Covering all slots from 0 through $2^n-1$ forces the delays to be exactly $1,2,4,\ldots,2^{n-1}$ in some order.** Conversely, every order works. Even allowing zero candidate delays gives the same answer. At depth zero the empty path arrives at slot zero.

1. There are exactly $2^n$ paths. One witness for each required slot exhausts them, ruling out collisions and out-of-range times.
2. Initially the empty selection of stages fills just slot zero. Suppose some selected stages fill through $2^k-1$ and have that total delay. Any path arriving at $2^k$ uses an outside stage. Its delay is at most $2^k$, since all delays are nonnegative. Any smaller value duplicates a slot already filled, using the outside stage alone.
3. Append this forced delay. The old block and its translate fill through $2^{k+1}-1$. Repeating the argument produces each power. They are distinct, so the list of stages giving them is a permutation. The same translated-block argument proves sufficiency.

See `gapless_packed`, `gapless_binary`, `binary_gapless` and `schedule_iff`. The equivalence is established without sorting the stages. The branch set is recovered from the occupied binary positions of the slot counter and the known permutation. `decode_arrival` and `arrival_decode` prove both directions using Mathlib's finite binary expansion identity in [Colex.lean](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Combinatorics/Colex.lean).

**A failure if delays vary within a stage.** At depth two, give the first fork delay one. Give its early child delay three and its late child delay one. Paths 00, 01, 10, 11 arrive at 0, 3, 1, 2. Coverage survives and no stagewise additive representation fits. See `switched_counterexample`.

## A pulse needs an envelope

One frame consists of four scalar samples $(a,b,-a,-b)$. Whole-frame delays preserve the orientation of both quadratures. For the readout test we allow a separately supplied pair at every path. Exactly one path contributes to each slot and the first two samples recover both components. After $4\cdot 2^n$ ticks the stream is silent. See `sample`, `recover` and `quiet`.

A global trace satisfying $f(t+2)=-f(t)$ has $f(t+4q)=f(t)$ for every natural $q$. A nonzero finite train cannot satisfy that global law. The switched envelope is essential. In the unmodulated equal split, every occupied slot has the same pair. Reading that pair alone cannot distinguish histories. Timing, including a shared origin, supplies the addresses. See `period_alias`, `needs_envelope` and `equal_train`.

The forward recurrence starts at one pulse. A balanced gate with a blank second input sends its first output immediately and its second through a delay line. After any subset of stages, the occupied slots are the subset sums of those stages. This slot set and its translate by the next delay are disjoint. Intermediate sets may be sparse. Thus a shared delay can serve every active fork at that stage. The resulting signal agrees with the [History register](history.md) including silent slots. See `slots_step`, `unique_branch`, `first_pulse`, `branch_step`, `launch_train` and `train_matches`.

## When may a reverse gate fire?

Let $R$ be the stages already reversed. At each reversed stage the previously early branch waits. The new clock time is

$$
A(S)+A(R\setminus S)=A(S\cup R).
$$

Consequently two paths coincide precisely if they agree outside $R$. At the next gate the early child waits $d_i$ and the late child waits zero. See `aligned_time`, `coincide_iff` and `pair_time`.

When every stage is reversed, the common time is $D=2^n-1$. Any nonnegative waits aligning all paths at a time $T$ require $T\geq D$. Each wait must equal the complementary delay plus the same slack $T-D$. This is a bound for aligning all paths, with ideal same-slot arithmetic. See `common_time` and `optimal`.

The collector fires the same balanced gate at these pair times and keeps its difference output as a detail train. Its recovery list is the reverse of the launch order. Each successive local clock starts after the wait just incurred. For arbitrary stage permutations the collector is causal in whole frames. For the prepared signal, induction gives one source pulse at $D$, silence everywhere else and a zero detail at every stage and time. See `receive_step`, `collect_causal` and `full_timed_echo`.

## The signed film trajectory

For input $z$ let $J(a,b)=(-b,a)$. Turning the delayed child once at each fork sends

$$
x_S = 2^{-n/2} J^{|S|} z .
$$

The instantaneous pair can now depend on the number of delayed choices modulo four. The clock and a known permutation give $S$ by decoding. `modulate_branch` and `coded_launch` show that the rotation on every delayed branch produces exactly the same prepared data as a final framewise modulation. Undo that rotation before collection. `coded_train`, `coded_causal` and `coded_echo` establish the frame identity, absence of dependence on future frames and return at every time.

**Even a perfect recording loses the stage names.** At clock slot $a$, the exponent of $J$ is the number of set bits of $a$. Reassigning the binary delays to stages preserves that count and therefore the entire scalar trace of this preparation. Starting at depth two, distinct stage assignments exist. Distinguishing them requires an intervention or a separate wiring record. See `arrival_bits`, `population_code` and `permutation_blind`.

For integer input pairs the exact trajectory is traversed in the outward order. `follow_emit` and `exact_stream` identify every normalized tree leaf, serialized by arrival time, with this signed stream. `film_echo` combines the direct per-branch preparation and clock-controlled return with all blank detail trains. These are mathematical statements about [Exact.emit](../Echo/Exact.lean). File readers, frame interpolation, and the video encoder are separate checks.

A framewise operation may need the second quadrature to produce its first sample. The explicitly serialized receiver waits one extra tick. `serial_causal` proves dependence only on present or past scalar samples. `serial_echo` gives the four source samples starting at tick $4D+1$, with silence at every other output tick. This is a sufficient delay for this receiver. The launch assumes that the initial signed pair is prepared before emission.

## Two different locality tests

At positive depth the central slots $2^{n-1}-1$ and $2^{n-1}$ are chronological neighbors differing in every bit. Conversely, switching one bit can move a payload half a window. See `middle_carry` and `neighbor_bound`.

The discrepancy has a sharp operational consequence. Suppose a deterministic processor must copy the arbitrary input frame of $p(S)$ into the output slot of $S$ with a common lag $L$, for each path. Causality means that changing any future input sample cannot change the present output. Such a processor exists exactly when

$$
A(p(S))\le A(S)+L \qquad \text{for every }S.
$$

If this fails, change just the first component of the required future payload. The first requested output sample must change although the input up to that time is unchanged. Conversely, an indexed read of a stored sample implements each request whenever the inequality holds. See `routing_iff`.

Flipping bit $i$ is an involution moving each word one Hamming step. It costs exactly $d_i$ slots of lag. The least uniform lag supporting every route selecting a source within one step is $2^{n-1}$ for $n>0$. See `toggle_latency` and `local_latency`. The quantifier allows a different processor for each route. It assumes arbitrary independent payloads. An equal train does not by itself witness the lower bound. Unrestricted copying need not be lossless.

## What the implementation must supply

* **Frames and switching.** A complete preparation uses $2^n$ frames of four scalar ticks each, a known time origin, one prepared pair and one logical blank input at each of $D$ active splits. The signed trajectory adds one quarter turn at each active split. A full recovery uses $D$ active two-port gates with $D$ detail events distributed over $n$ stage streams. The formulas keep signed quadratures and use exact arithmetic.
* **Storage.** Dedicated stage delay lines of lengths $d_i$ require $D$ frame positions in each direction, hence $2D$ in a simultaneous two-bank implementation. Each frame position can store two real amplitudes. This count excludes counters, switching, gate temporaries and archival output. It describes one allocation. No minimal memory claim is made.
* **Control.** An $n$-bit in-window counter plus an end marker suffices to name slots. The stage wiring or a stored permutation maps the bits into stage order. Reading all $n$ tag bits and counting set bits modulo four takes at most $n$ single-bit inspections per slot with such wiring. The decoder in Lean specifies a finite-set map. No runtime theorem about that expression is assumed.
* **Scope.** One scalar on the transmission line admits many internal registers and potentially several active gates at the same clock instant. The model budgets no duration for arithmetic or switching. It gives a reversible prepared trajectory with an explicit control rule. The timing argument does not generate the controller, clock or physical spatial extension from the carrier equation.

## Checked boundary

Lean 4.19.0 accepted `Echo/Delays.lean` with dependencies `Echo.History`, `Echo.Exact` and the [recorded Mathlib version](sources.md). All 50 printed axiom reports named subsets of `propext`, `Classical.choice` and `Quot.sound`. The clock order versus graph order test addresses the locality question raised in the [source record](sources.md). The estimates for delay-line allocation, inspection cost and simultaneous switching are circuit accounting. The proofs establish mathematical equalities and causal dependencies in the specified model.
