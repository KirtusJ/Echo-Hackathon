# Two tests of what the measured modes determine

**27 December 2026 UTC · G3 reopened, G4 replay.** I authored Geometry and Local and saw the results before testing them. The construction and bounds below come from the outside auditor's [issue 16](https://github.com/KirtusJ/Echo-Hackathon/issues/16) and [issue 13](https://github.com/KirtusJ/Echo-Hackathon/issues/13), including comments available at 21:33 UTC. I wrote a separate [CPU check](independent_moments.py). These are post-exposure tests. The new bounds have no Lean certificate here.

| Information required | Conclusion | Basis |
|---|---|---|
| Three primordial **magnitudes** within 0.01 ppm each | A finite atomic cluster within $356635/10^{13}$ periods of any common x-centre needs absolute weights summing to more than 2,200,000. | [Site.lean](../First/Site.lean), read against [Cost](../First/Cost.lean) and [Readings](../First/Readings.lean) |
| 261 primordial **complex coefficients** within 0.01 ppm each | Every finite complex measure in any x-slab of half-width 0.001 periods has total variation above $3\cdot10^{207}$ if it fits. The translated line of [Local](../First/Local.lean) requires over $7\cdot10^{615}$. | Issue 16, analytic argument plus exact integer tests on rounded data |
| Every primordial magnitude, all frequencies and one signed origin history with small errors | The quarter-period probe can still differ by 8.36 ppm. | Issue 13, analytic bound and numerical discrimination |

All weight bounds are in fractional units. A new choice of phases is allowed in the first test. The second test fixes phases up to complex error. Neither follows from fitting a few output pixels.

## Issue 16 · Cost for all translations

The three-magnitude argument survives. In ppm the reverse triangle inequality gives $2(0.211)-0.246-0.023-4(0.01)=0.113$ for the second difference after fitting. Translation multiplies each moment by a unit phase. The chord bound $2.25\cdot10^{-7}$ applies to offsets from the chosen centre, giving the first row. Also the second and third magnitude intervals are disjoint, defeating one atom.

For the stronger test take $-43\le n\le43$ with transverse labels $(-1,2),(0,1),(2,1)$. The rounded table of all 261 entries matched the issue's SHA-256 `6e342521bf6dad3a5b728b21d35b2c1c32ca4ec4d06af1dd887fd2b75c24ae1b` on the pinned double-precision seed, rounded single-precision input and Hermitian projection. I needed no platform correction. Largest complex rounding error was below $0.0000067$ ppm, checked by squaring exact rational differences. See the [input receipt](../proof/readings.json) and [auditor's follow-up](https://github.com/KirtusJ/Echo-Hackathon/issues/16#issuecomment-8130938165).

Set $b_n=(-1)^n\binom{86}{43+n}2^{-86}$. Their absolute sum is one. With the negative Fourier exponent, the binomial expansion gives

$$
\sum_n b_n e^{2\pi i n a}\widehat\mu(n,p,q)
=\int e^{-2\pi i(py+qz)}\sin^{86}(\pi(x-a))\,d\mu.
$$

The right side is bounded by $(\pi r)^{86}\|\mu\|_{\rm TV}$ when circular x-distance from $a$ is at most $r$. This uses the [Fourier test polynomial principle](https://arxiv.org/pdf/1203.5871#page=39) without invoking a separated-source recovery theorem.

I evaluated signed Laurent powers directly at $\pm(128+ij)^2/(128^2+j^2)$ for integer $|j|\le128$, using conjugates for negative powers and a common denominator of degree 43. The minimum over samples of the largest of three magnitudes was about 0.03268745 ppm, strictly above 0.032 by integer comparison. The two semicircles have angular covering radius at most $1/128$, by differentiating $2\arctan t$. Summing $|nb_n|$ times the sum of absolute real and imaginary components gives derivative bounds below 0.353 ppm/radian. With the auditor's looser 0.40, at every centre some fitted value exceeds

$$
0.032-0.40/128-0.00001-0.01=0.018865\ \mathrm{ppm}.
$$

Using only $0.018\cdot10^{-6}$ and $\pi<22/7$ gives both table bounds by rational comparison. For the line centre use its midpoint and $r=356635/(2\cdot10^{13})$. At least one of 356,636 weights then exceeds $1.9\cdot10^{610}$ in modulus. An unscaled finite binary64 list cannot represent it. Exact interpolation still exists. Even smoothness and zero mean can be accommodated by adding the zero mode with target zero, interpolating in a narrower region and convolving with a nonnegative smooth bump of integral one. Its transforms approach one on this finite mask as its support shrinks, so predividing the target by those factors is legitimate.

The [separate strict-front comment](https://github.com/KirtusJ/Echo-Hackathon/issues/16#issuecomment-8130850285) passes conditionally on [trajectory.json](trajectory.json). At steps 2–14 a light diameter below 2.29 grid spacings admits at most 27 sites against at least 575,024 references above 0.01 ppm. From step 16 take the cube of coordinate half-width $1/8$ around the antipode of any trial centre. Distances are at least $3\sqrt3/8$ periods, above the largest light radius $2c(1\,\mathrm{s})/L$. The cube contains at least $32^3$ points beyond the light radius, with at most 32,374 globally ineligible. That leaves at least 394 nonzero readings there given the reported maximum error below 0.000052 ppm. This checks reported counts and geometry. It cannot exclude a local source before projection.

## Issue 13 · A nearly invisible phase change

For positive squared radii $s$, the [series for $qj_1(q)$](https://dlmf.nist.gov/10.53.E1) has every even power from two onward. Equality on an open interval therefore forces equality of all positive moments of the shell sums. The first 1,615 moments already invert by Vandermonde and a nonzero diagonal. This identifies shell sums only. With free shell sums the 1,536 positive pilot samples leave nullity at least 79, and the 768 positive film samples leave at least 847.

The less obvious result fixes every magnitude of a **Hermitian** target. For $s_j=2+4j$ add $d_j=2(-1)^j\binom{40}j/2^{40}$ ppm to each shell sum. Split the change across opposite pairs with even $k_x$ and positive $k_z$ representatives, proportionally to each real part's remaining distance to the signed radius. Lower bounds on those radii via integer square roots at scale $10^{27}$ gave required fractions below 0.934540 on both tables. Thus all 546 affected pairs can move on their circles. In the double-precision seed 533 of those pairs differ from exact raw conjugacy. I used the Hermitian average. In the FP32 input all 546 already match. Its sole imperfect pair lies elsewhere. Exact preservation concerns the paired mathematical data. In the numerical construction the largest modulus change was below $2.8\cdot10^{-17}$ ppm.

Write $b=4\pi c(1\,\mathrm{s})/(\sqrt3 L)$ and $G(s)=\cos(bu\sqrt{s})$. Repeatedly differentiating $G'(s)=-(bu)^2\int_0^1G(st^2)\,dt/2$ gives the order-$m$ bound $(bu)^{2m}m!/(2m)!$. For $\int_0^1G(st^2)\,dt-G(s)$ multiply by $1+1/(2m+1)$. Integrating that derivative over the step-four difference cube gives an origin discrepancy at most

$$
8(2b^2)^{40}\frac{40!}{80!}\frac{82}{81}<2.646\cdot10^{-30}\ \mathrm{ppm},
$$

using $\pi<3.1416$. Exact rational summation confirmed zero moments through order 39 and $2^{41}40!$ at order 40. The traces differ. A 115-digit numerical series check at one second gave $-1.8082859504\cdot10^{-31}$ ppm. Ordinary double-precision subtraction cannot test that bound.

The other two coordinates of each selected vector are odd. Reduction modulo eight gives $\exp(i\pi k_x/2)=(-1)^j$. The quarter-period probe cancels the alternating signs. At step 130 on the double-precision target its reading changed from 1.067581 to 9.432335 ppm. The gap was 8.364753958235 ppm on **both** targets. The adversarial midpoint argument thus gives over 4.18 ppm worst-case prediction error at this probe under 1.4 × 10⁻³⁰ ppm origin noise. The fixed generator still chooses one field, and [Channel](../First/Channel.lean) uses the supplied phases.

## How many sites?

I checked the [modular argument in the follow-up](https://github.com/KirtusJ/Echo-Hackathon/issues/13#issuecomment-8130528700). The 128th root maps to 9 modulo 257 because $9^{64}=-1$ there and $X^{64}+1$ is the cyclotomic polynomial. Hence a nonzero minor after reduction was nonzero over the complex numbers. Invertible cosine/sine basis changes give the real ranks.

* At squared radius 1889 the 864 signed vectors give 864 real degrees of freedom. This proves the necessary site count. I matched the proposed 864-site hash and rank on that largest shell only. I did not independently establish simultaneous sufficiency on every shell.
* For the union of 17 sites and for the 12 shell-check sites, antipodal rows are proportional by parity on each shell. Write $d_s$ for the signed label count on shell $s$. Modular elimination on **all** shells attained the upper bounds $\min(d_s,16)$ and $\min(d_s,11)$ respectively. Continuous ranks are 25,720 and 17,720 for a common field observed throughout. The film and packet tests actually use different seed variants and finite samples.
* For the stability example I counted 312,242 labels in $22\le |k|\le44$, leaving at least 234,482 free dimensions after 90 constraints per site for 864 sites. The [real interpolation remainder](https://dlmf.nist.gov/3.3.E5) applies to each analytic gain. In $t=u^2$ the monic degree-90 shifted Chebyshev polynomial has uniform norm $2^{-179}$. With $\omega<100$ and the derivative bound above, Cauchy–Schwarz gives a probe bound below $1.461\cdot10^{-20}$ ppm for unit ppm curvature RMS. At step 20, $1.019<q<2.039$ gives gain at least 1.2 by [Waves.kernel_bounds](../First/Waves.lean). This example allows changing individual magnitudes.

**Replay.** From round3 run `python -B review/independent_moments.py` with the production environment. The run used Python 3.14.7, NumPy 2.5.5 and one BLAS thread. It checked input hashes and the calculations above, with no new GPU run, software GL comparison or Lean replay. Integer postprocessing does not certify the floating-point initializer or an instrument.
