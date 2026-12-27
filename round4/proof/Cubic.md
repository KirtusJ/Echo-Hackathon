# ECHO IV · The cubic impulse

The [Lean model](Cubic.lean) starts at one occupied site on the infinite graph $\mathbb Z^3$. That site has six internal ports, each with amplitude $+1$. The lattice, port labels and adjacency already exist at hop zero. The impulse reveals what can be reached on the graph. A point by itself does not supply a dimension, an orientation or a clock.

## What changes in three dimensions

The port index runs through $+x,+y,+z,-x,-y,-z$, in that order. Denote these unit steps by $e_d$ and put $\bar d=d+3$ modulo six. Let $A_n(v,d)$ be the real signed amplitude arriving in direction $d$ and $S_n(v)=\sum_d A_n(v,d)$ its site trace. The update sends

$$
A_{n+1}(v+e_d,d)=\frac{S_n(v)}3-A_n(v,\bar d).
$$

The colour key encodes the sign of the site trace. The model assigns no probabilities.

The first hop places a positive unit on each of the six axial neighbours. In fact, at **every positive hop** no proper affine plane contains the sites with nonzero trace (`not_planar`). If all such sites obey $ax+by+cz=q$, the opposite $x$ tips force $a=q=0$ and the $y,z$ tips force $b=c=0$. A camera can put several of these sites on top of one another in an image.

Every edge flips the parity of $x+y+z$. At hop $n$, a site of the wrong parity has all six ports exactly zero (`parity`). This makes the launch site empty on every odd hop (`origin_odd`). At hop two each of its six incoming ports is $1/3-1=-2/3$. The centre's trace is $-4$, its local squared sum is $8/3$ (`return_port`, `first_return`). Projection and occlusion can obscure the centre in the film. These readings are available in the [off-screen audit](../review/volume.md).

## The limiting octahedron

For a site $v=(x,y,z)$ let $r(v)=|x|+|y|+|z|$. Each step raises this number by at most one. Every nonzero site admits a neighbour one unit closer to the origin. These facts characterize the shortest path (`first_arrival`). At hops $n<r(v)$ all six amplitudes are exactly zero (`outside`).

For $m=r(v)>0$ the signed trace at first arrival is

$$
S_m(v) = \frac{m!}{|x|!\,|y|!\,|z|!}\,3^{1-m}.
$$

To see why, consider a site on a newly reached shell. No signal has previously left it, so the reflected part of every arriving contribution vanishes. Each shortest path contributes one unit on its first edge and one third of the incoming amplitude at each further hop. The ordering of the $|x|, |y|, |z|$ axial steps accounts for the multinomial factor. Lean proves this equality directly after multiplying through by the factorials, in integer arithmetic (`multinomial`). Every new site has a strictly positive trace. On the six axis tips just one port contributes and gives the smallest value $3^{1-m}$ (`tip`, `full_front`). Interior sites may cancel.

Two checks on the final shell use the integer trace $T_m=3^m S_m$.

| Site at hop 36 | Exact $T_{36}$ | Approximate $S_{36}$ | Lean check |
|---|---:|---:|---|
| $(0,0,36)$ | $3$ | $1.999\times10^{-17}$ | `axis_probe` |
| $(12,12,12)$ | $10\,154\,195\,287\,563\,600$ | $0.067652$ | `diagonal_probe` |

The eight diagonal directions can therefore be far brighter than the tips. The twelve line segments mark the edges of the reachable octahedron. The guide can extend into regions where a numerical threshold hides the true signal.

## Conservation and reversibility

For the local family $B_d=c\sum_i A_i-A_{\bar d}$, preserving the signed sum for every input forces $c=1/3$. Preserving only the sum of squares permits $0$ as well (`charge_iff`, `power_iff`). The selected map preserves the three signed axial moments at each scattering and applying it twice gives the identity. Transport translates a separate field for each direction. Gather along those edges and then scatter to reverse one step (`undo_step`, `step_undo`).

The total signed sum and the total sum of squares are both six at every hop (`signed_total`, `state_energy`). Every individual amplitude has magnitude strictly below three (`port_bound`). Negating the initial field reverses every sign but leaves every squared amplitude unchanged (`sign_blind`). Squared measurements alone cannot test the signed simulation.

## Independent signed recurrences

Writing $P_n(v,d)=3^n A_n(v,d)$, the exact integer evolutions are

$$
\begin{aligned}
T_{n+2}(v) &= \sum_d T_{n+1}(v-e_d)-9T_n(v),\\
P_{n+2}(v,d) &= T_{n+1}(v-e_d)-3T_n(v)+9P_n(v,d).
\end{aligned}
$$

The initial values are six unit ports at the origin and then a scaled value of three at each axial neighbour in its outward port. All other initial entries are zero. `exact_scaled` and `port_scaled` identify these recurrences with the real solution. `port_sum` proves that the integer ports sum to the integer trace. A scalar trace by itself does not uniquely specify an arbitrary input fan.

## An observed mismatch in exact zeros

Reflecting the entire walk pairs $(v,d)$ with $(-v,\bar d)$. The two signed amplitudes are equal (`inversion`). Every active port therefore has a distinct active partner, including at the origin (`active_even`). The number of nonzero ports is even at every hop.

The floating-point [inspection table](../cube/inspect.csv) has the following odd counts.

| Hop | Nonzero binary64 ports |
|---:|---:|
| 21 | 37,085 |
| 23 | 48,713 |
| 27 | 78,757 |
| 28 | 87,481 |
| 36 | 186,693 |

Consequently the stored zero pattern, as counted by the inspector, differs from the exact zero pattern at **each** of those hops (`odd_count_mismatch`). Even a tiny rounding remnant at an exact zero counts as active. This contradiction measures no amplitude error and identifies no individual port. Even counts at other hops do not establish agreement. The finding depends on the reported counts. This proof module does not read the archive.

The independent [integer replay](../review/volume.md) goes further. It reports 1,943 nonzero residuals at mathematically zero ports across the run, with the correct sign at all 1,770,882 exact nonzeros. The two checks agree. A strict zero comparison is sensitive to residuals even when a sign check over the nonzeros passes.

## Finite implementation and presentation

* The [dense kernel](../cube/cube.rows) restricts donors to $|x|,|y|,|z|<36$. Restricting them further to $r(v)<36$ gives the same exact trajectory through hop 36 (`radius36`, `both_donor_sets`). Every source that could reach the last shell is still inside. The predecessor of a nonzero port satisfies the distance and parity tests in [inspect.rows](../cube/inspect.rows) (`predecessor_valid`). One extra hop would lose all six nonzero axis tips (`cropped_short`).
* Starting from the last complete port field, gathering first and trimming after each inverse step recovers the initial field (`boxed_reverse`). The statement concerns exact arithmetic. It gives no estimate of accumulated reversal error with binary64 data.
* The archive addresses are ordered by hop, shifted $z$, shifted $y$, shifted $x$, direction. All three shifts are $+36$. There are $37\cdot73^3\cdot6$ eight-byte words and 690,894,192 bytes. `address` and `unique_address` bound the indices and exclude collisions. `origin_address`, `push_address` and `donor_addresses` check the kernel's start, port increments and interior bounds.
* The [renderer](../Space.lean) narrows its $z$ and $y$ ranges to the remaining hop budget, then takes every second $x$. `scan_iff` and `scan_paths` identify the selected sites exactly with the endpoints of length-$n$ walks. The rule includes every possible nonzero reading. Geometric reachability alone does not establish a nonzero reading.
* The model clock assigns [sample index](../Flight.lean) $k=0,\ldots,720$ the hop coordinate $k/20$ and time $t_k=(k/720)^2/5$ seconds. The 720 intervals span 30 seconds of playback at 24 fps, apart from any holds. Consecutive samples differ by $(2k+1)/2{,}592{,}000$ model seconds. The off-screen seven-place rounded value increases strictly and differs from the rational assignment by at most $5\times10^{-8}$ seconds (`clock_delta`, `endpoints`, `digits_increasing`, `display_accuracy`).
* Only integer hops are states of this discrete model. The [on-screen key](../Guide.lean) labels each sign and the reach limit. Motion along the first six links, interpolation, changes of scale and perspective, occlusion and brightness thresholds are presentation choices. A pixel is not a calibrated amplitude.

## Replay

[Cubic.lean](Cubic.lean) is independent of the older planar proof modules. It reuses their six-port algebra but defines its own vertices, edges and update. Use Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` with the compiled libraries for Mathlib and its dependencies on `LEAN_PATH`. From `round4` run

```sh
lean -j2 -o proof/Cubic.olean proof/Cubic.lean
```

The file ends with one axiom report per theorem. These results cover exact mathematical objects and the stated indexing formulas. They do not verify compilation, file I/O, executable loops, binary64 error bounds, individual pixels or a physical interpretation.
