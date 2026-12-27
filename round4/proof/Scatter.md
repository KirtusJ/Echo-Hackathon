# What the six-port rule fixes

The [Lean file](Scatter.lean) uses exact real amplitudes on the whole triangular lattice. A vertex is a pair of integers. The six offsets in cyclic order are $(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)$. This coordinate convention, the six internal ports and the initial amplitudes are givens. Spatial direction does not follow from a bare scalar at the origin.

## Choosing the coefficient

At a single vertex let $S=\sum_d a_d$ and $P=\sum_d a_d^2$. A port records the direction of travel of its incoming amplitude. For a common real coefficient $c$ and the opposite port $\bar d=d+3\bmod 6$, send $b_d=c S-a_{\bar d}$.

* The signed sum becomes $(6c-1)S$. Requiring equality for every input forces $c=1/3$ within this family.
* The sum of squares becomes $P+(6c^2-2c)S^2$. Requiring equality alone admits both $1/3$ and zero. The latter would simply send each amplitude back with reversed sign.
* At $c=1/3$ the scatterer is its own inverse. Every odd directional moment $\sum_d w_d a_d$ is preserved, where $w_{\bar d}=-w_d$. This includes the two signed coordinate moments. This is no claim of physical momentum conservation.

## What reverses

Scatter, then transport each output to the adjacent vertex along its port. Reverse by gathering each incoming edge back at its source, then scattering again. Both composition orders give the identity on the full field. Reversibility allows the complete state to return when the inverse is applied. Simply continuing forward need not return it.

Energy uses a sum in the extended nonnegative reals. Transport permutes the sites separately in each port. The total is invariant, even without a cut-off, and equals six on the chosen orbit, which starts with six unit amplitudes at one site. Negating the initial field produces a distinct state at every step with exactly the same squared value at every port. Power alone cannot check the sign.

## A second route to the signed trace

The signed sum $S_n(v)$ obeys

$$
 S_{n+2}(v)=\tfrac13\sum_d S_{n+1}(v-e_d)-S_n(v).
$$

The subtracted opposite incoming ports at the six neighbours are precisely the six outgoing amplitudes from $v$ one step earlier. Their sum equals $S_n(v)$. Put $T_n(v)=3^n S_n(v)$. An exact integer program can begin at $T_0(0)=6$, $T_1(e_d)=3$, zero elsewhere, and use

$$
 T_{n+2}(v)=\sum_d T_{n+1}(v-e_d)-9T_n(v).
$$

Lean proves the integer recursion equals the scaled real trace for every index. The recurrence recovers the signed scalar observable. Distinct port fields need not be identifiable from this observable. The proof specifies no raster, fractional-frame convention, machine arithmetic, or physical origin process. A finite array must separately justify its treatment of edges and rounding.

Compile with Lean 4.19.0 and the pinned Mathlib on the Lean import path, from round4, using `lean proof/Scatter.lean`. Selected axiom-closure reports follow the proofs in that file.
