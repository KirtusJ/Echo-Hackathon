# The first arrival

The pale outline tracks the furthest possible reach of the six-port walk. On integer hops every site on that outline actually receives a signal in the exact model. The outline marks a graph distance. Its brightness is a drawing choice.

[Horizon.lean](Horizon.lean) imports the [scattering law](Scatter.lean). Both concern the fictional ECHO lattice. Its six directed edges, the six unit amplitudes at the origin, and the scattering rule are inputs. The proof derives the front from them. It gives no account of how a point would acquire spatial neighbours in nature.

## Why the shape is hexagonal

For axial coordinates $v=(x,y)$, let

$$
r(v)=\max\{|x|,|y|,|x+y|\}.
$$

A single edge increases this radius by at most one. At each nonzero site at least one edge leads back to radius $r-1$. Together these give an explicit shortest-path characterization (`first_arrival`). A zero field scatters to zero, so every port vanishes at every hop $n<r(v)$ (`outside`). The support may have gaps in its interior.

Let $S_m(v)$ denote the signed sum of the six incoming amplitudes. On $r(v)=m$ for $m\ge1$, Lean proves

$$
3^{1-m}\ \le\ S_m(v)\ \le\ (2/3)^{m-1}.
$$

The first ring receives one unit at each site. From the second ring on, the two-step scalar recurrence has zero memory term at a new site. At least one predecessor belongs to the preceding ring. At most two can contribute because each side has just two outward edge directions. This gives `full_front` and `front_upper` by induction. At each corner just one port can contribute and its value exactly attains the lower bound (`corner_other`, `tip`).

### A sharper check along a side

Write $v=a e_d + b e_{d+1}$, where $a,b$ are nonnegative integers and $a+b=m>0$. The scalar recurrence on that face becomes Pascal's rule times a factor of one third. Thus

$$
S_m(v)=\binom{m}{b}\,3^{1-m},
\qquad
T_m(v)=3^m S_m(v)=3\binom{m}{b}.
$$

These are `pascal` and `integer_pascal`. For a concrete adversarial check, at $m=72$ the scaled trace is $3$ at $(72,0)$ and $1\,327\,537\,620\,830\,510\,337\,612$ at $(36,36)$. Both must be positive. Their unscaled values are about $1.33\times10^{-34}$ and $5.89\times10^{-14}$. The two sites sit on the same front despite this enormous difference in amplitude.

No reverse contribution can come from a still-unreached site. The individual ports arriving on the last ring therefore all lie in $[0,10^{-12})$ while the signed sum is strictly positive and below $10^{-12}$ (`all_ports_faint`, `faint_edge`). A sign test restricted to magnitudes above that threshold misses the entire last ring. This is one reason to keep exact arithmetic and the reach guide.

## An integer test for every port

Let $P_m(v,d)=3^m A_m(v,d)$, where $A$ is the real signed port field. The initial scaled values are $1$ at the origin for every port, then $3$ at $e_d$ in port $d$, zero elsewhere. Looking back along the opposite edge eliminates its incoming amplitude, giving

$$
P_{n+2}(v,d)=T_{n+1}(v-e_d)-3T_n(v)+9P_n(v,d).
$$

The integer recurrence `exactPort` satisfies this scaling identity for every step (`port_scaled`) and sums exactly to `exactTrace` (`port_sum`). This checks the mathematical rule used in [Exact.lean](../Exact.lean) independently of the forward scatter calculation. It provides a signed reference even where the trace cancels.

## Where a finite simulation is safe

* `cropped_exact` allows discarding donors with $|x|\ge R$ or $|y|\ge R$ up to and including hop $R$. `sparse_exact` also allows discarding all donors with $r\ge R$. On each step into the stored region, any discarded donor is still silent. With $R=72$, both cutoffs therefore give the full state through hop 72.
* The limit is sharp. At hop $R+1$ the square cutoff misses all six nonzero corner readings (`cropped_short`). The radius must be increased before extending the run.
* `live_recorded`, `address` and `unique_address` prove coverage of live sites and distinct in-range word offsets on $73\times145\times145\times6$ slots ordered by hop, shifted $y$, shifted $x$, direction. A word occupies eight bytes, giving 73,671,600 bytes.

## From hops to displayed time

The editor assigns sample $k=0,\ldots,1152$ the marker radius $k/16$ and the model time

$$
t_k=\frac15\left(\frac{k}{1152}\right)^2\ \text{s}.
$$

There are 1,152 intervals between these samples, spanning 48 seconds of playback at 24 fps. Opening and closing holds are separate. The first interval represents $1/6{,}635{,}520$ model seconds. The increment then grows as $(2k+1)/6{,}635{,}520$ and the last sample reads exactly $0.2$ seconds. Every sixteenth sample coincides with an integer hop. Fractional markers, interpolation, lens and colour are presentation choices.

`clock_delta`, `clock_increasing`, `endpoints`, `reaches` and `frame_window` check this assignment in rational arithmetic. `digits_increasing`, `display_endpoints` and `display_accuracy` check the integer rounding rule used by [Plate.lean](../Plate.lean). The seven-place reading advances strictly with $k$ and deviates by at most $5\times10^{-8}$ model seconds.

## Replay and limits

Use Lean 4.19.0 with Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Put the `round4` directory and the compiled Lean libraries for Mathlib and its dependencies on `LEAN_PATH`. From `round4` run

```sh
lean -j2 -o proof/Scatter.olean proof/Scatter.lean
lean -j2 -o proof/Horizon.olean proof/Horizon.lean
```

Each theorem in `Horizon.lean` has an axiom report at the end. This proof specifies arithmetic over mathematical objects. It does not certify the executable loops, buffer contents, floating-point error, pixels, or encoded video. The coordinate lattice and the map to seconds remain assumptions of the fiction.
