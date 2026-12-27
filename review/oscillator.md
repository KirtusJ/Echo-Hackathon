# ECHO · Why a quarter-turn?

E-01 · Oscillator review, 27 December 2026. Exposed AI contribution following the [commission](commission.md). The [source record](sources.md) identifies the real-representation and reconstruction questions motivating this test. [Echo.Oscillator](../Echo/Oscillator.lean) checks the exact claims.

## The strongest result

Assume a real, homogeneous, time-independent second-order recurrence

$$
s_{t+2}=p s_t+q s_{t+1},\qquad t\in\mathbb Z.
$$

A **single** record bounded over all integer time with $s_2\ne s_0$ exists exactly when $p=-1$ and $|q|<2$. This result assumes a scalar order, two-sided time and an exact real-linear law. It requires neither a quadratic budget on pairs nor an assigned rotation angle. The full interval remains possible. In particular, nothing here selects $q=0$.

The proof of `one_trace` proceeds through four reductions.

1. Write $D=s_0s_2-s_1^2$. If $D=0$, the observation $s_2\ne s_0$ implies $s_0\ne0$. The ratio $r=s_1/s_0$ is a characteristic root. The residual $e_t=s_{t+1}-r s_t$ satisfies $e_{t+1}=(q-r)e_t$ and $e_0=0$. This gives $e=0$ in both time directions. Even if $q=r$, every residual has a predecessor and hence is zero. A bounded geometric record through a nonzero sample must have $|r|=1$, forcing $s_2=s_0$. Thus $D\ne0$.
2. The record and its own one-tick shift have independent sample pairs. Their linear combinations give a bounded bilateral record for every initial pair. No common amplitude bound over all initial pairs is assumed.
3. Take records $x,y$ through $(1,0)$ and $(0,1)$. The determinant $u_t=x_ty_{t+1}-x_{t+1}y_t$ is bounded, $u_0=1$ and $u_{t+1}=-p u_t$. Thus $|p|=1$. The remaining real cases admit a swap, elliptic motion or explicit growing modes. Only the first two permit every pair to extend to a bounded signal. The swap has $s_2=s_0$ and is excluded.
4. Conversely, for the elliptic branch, use the forward update and its inverse to construct all integer times. The invariant form below bounds the first coordinate. The pair $(1,0)$ gives $s_2=-1$ and meets the observation test.

The key lemmas are `hankel_ne_zero`, `departure_two`, `two_signals_iff`, `coefficient_rigidity`, `bilateral_iff`, `elliptic_iff` and `one_trace`. The equivalence in `bilateral_iff` says that availability of a bounded two-sided trace through every pair and existence of a strictly positive stationary quadratic form are interchangeable assumptions **within this recurrence class**.

### Four samples identify parameters conditionally

With the same global assumptions, Cramer's rule gives

$$
p=\frac{s_2^2-s_1s_3}{D},\qquad q=\frac{s_0s_3-s_1s_2}{D}.
$$

The theorem `identify` presumes the recurrence and its bounded extension. Four readings cannot certify either hypothesis. No numerical stability is asserted as $D$ approaches zero.

The fourth reading can matter. For every elliptic $q$ there is a bounded record beginning $1,0,-1,-q$. A single observed reversal across two ticks is therefore ambiguous. For a record satisfying the global premises, *two adjacent* reversals $s_2=-s_0$ and $s_3=-s_1$ hold exactly when $q=0$. See `shared_prefix` and `sign_test`.

### A direct scalar invariant

At each integer time the three-sample expression

$$
s_{t+1}^2-s_ts_{t+2}=Q_q(s_t,s_{t+1})
$$

is positive and independent of $t$ under the same record assumptions. It is the negative of the Hankel determinant. Its value can be evaluated without first estimating $q$. These are statements about the given trace. Treating this quantity as a detector response or a probability requires further assumptions. The checks are `lag_formula` and `record_budget`.

## Testing the quadratic route independently

The forward update is $T(a,b)=(b,pa+qb)$. Write the most general homogeneous quadratic budget as $Aa^2+2Bab+Cb^2$. Its positivity condition is $C>0$ and $AC-B^2>0$. Comparing coefficients under the tick gives

$$
Cp^2=A,\qquad Bp+Cpq=B,\qquad A+2Bq+Cq^2=C.
$$

These identities imply $p^2(AC-B^2)=AC-B^2$, with a strictly positive factor to cancel. The following alternatives are exhaustive by `classification` and `admits_iff`.

| Branch | Positive stationary forms | Clock consequence |
|---|---|---|
| $p=1,\ q=0$ | $A=C>0,\ \lvert B\rvert<C$ | Swap. The fixed real line prevents a commuting square root of $-I$. |
| $p=-1,\ \lvert q\rvert<2$ | $C Q_q$ for $C>0$, where $Q_q(a,b)=a^2+b^2-qab$ | Exactly two real-linear commuting square roots, differing by sign. |

The swap survives the positive-budget premise. It was the first objection in the Lattice record and is checked in `swap_no_clock`. The coefficient calculation leaves the scale of the budget free.

## What fails at the boundary

* At $p=-1$ and $|q|=2$, $Q_q=(a-qb/2)^2$ has a null line. Starting from $(0,q/2)$, the first coordinate has magnitude $n$ after $n$ ticks.
* At $p=-1$ and $|q|>2$, $Q_q(1,q/2)<0$. A real root $r$ with $|r|>1$ produces $T^n(1,r)=r^n(1,r)$. The polynomial remains invariant and loses positivity.
* For $p=1$ and $q\ne0$, a real root of magnitude above one supplies an unbounded forward orbit. The determinant argument already excludes $|p|\ne1$ for the bilateral test.
* If boundedness is checked only forwards, $p=q=1/2$ keeps the absolute value of every future sample at most the larger initial absolute value. Even a nonzero constant bilateral record survives. No positive stationary budget exists. The signed time domain and the departure test both matter.

See `invariant`, `boundary`, `exterior` and `averaging_counterexample`.

## Recovering complex coordinates and auditing the sign

Let $c=q/2$, $h=\sqrt{1-c^2}>0$ and define $E(a,b)=(ha,ca-b)$. This real-linear change of coordinates has inverse $(x,y)\mapsto(x/h,cx/h-y)$. It satisfies

$$
\lvert E z\rvert^2=Q_q(z),\qquad E T z=(c+ih)E z
$$

when the two coordinates are read as a complex number. Thus $K=(T-cI)/h$ has $K^2=-I$. A real-linear processor commutes with $T$ exactly when, in these coordinates, it multiplies by one complex scalar. The square condition leaves only $i$ and $-i$. Both work. These conclusions use `coordinates`, `chart_power`, `chart_step`, `chart_K`, `centralizer` and `clocks_iff`.

Reversing the tick changes the sign of the normalized operator. At $q=0$ the forward update in the **original** samples is $(a,b)\mapsto(b,-a)$, the negative of the E0 clock. The backward update is $(-b,a)$, exactly E0. The coordinate map at $q=0$ reflects the second sample, explaining the sign in the complex convention. See `orientation` and `original_clock`.

**Even a periodic clock can lack a quarter-turn delay.** For $p=q=-1$, every signed integer delay has cube equal to the identity. None squares to $-I$ by `period_three` and `no_delay_quarter`. The construction of $K$ requires addition and real gain unless another implementation is supplied. Clock covariance still restricts the allowed processors. It does not imply that every commuting processor is physically available.

### An exact operator on complete records

For the elliptic branch an explicit formula is

$$
(Ks)_t=\frac{s_{t+1}-c s_t}{h}=\frac{s_{t+1}-s_{t-1}}{2h}=\frac{c s_t-s_{t-1}}{h}.
$$

The last expression uses the current and previous samples once $q$ is known. The result is another solution, and applying the same formula twice gives $-s$. The transformed pair has the same budget. In particular,

$$
s_{t+1}^2-s_ts_{t+2}=h^2\left[s_t^2+(Ks)_t^2\right].
$$

The literal coefficients of $T$ and $I$ in the first expression have squared sum $(1+c^2)/(1-c^2)>1$ when $q\ne0$. These gains would fail a balanced-row test on two independent inputs. Here the two terms are linked by the signal law. This observation does not bound the cost of other implementations.

The end-to-end result is `trace_clock`. Its supporting checks include `quadrature_recurs`, `quadrature_pair`, `quadrature_difference`, `quadrature_past`, `quadrature_sq`, `lag_quadrature`, `quadrature_lossless` and `coefficient_cost`.

## Review boundary

Lean 4.19.0 with the repository's Mathlib revision checks `Echo/Carrier.lean` before `Echo/Oscillator.lean`. The headline declarations report only `propext`, `Classical.choice` and `Quot.sound`. No physical observation, independent laboratory, readout rule or spatial metric follows from this argument. It classifies a stipulated family of ideal real signals.
