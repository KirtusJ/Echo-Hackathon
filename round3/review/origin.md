# What would one point mean?

**G3 reopened after exposure.** The question follows the initial challenge about spatial origin. We used an extra ten minutes authorized during the event to distinguish two claims, and recorded them in the same review. We had already seen the two grid readings before constructing the countermodel. The selected sites, numerical bands and inequalities below are diagnostic tests on these data. They are not out-of-sample predictions.

## A strict front in the decoded space

Suppose all departures from a uniform background come from one limiting **comoving** position. Require the measured field itself to vanish exactly outside the reach of that position. The speed limit, a flat periodic background and a retarded response are assumptions of this rival. The phrase "one spatial site" in the signal model carries no such constraint.

Use box periods for coordinates. Let $A=0$ and $B=(1/2,1/2,1/2)$. For a centre $x$ and observation $p$, require an integer winding $w$ with $\sum_i(x_i-p_i+w_i)^2\le r^2$. Each winding can be chosen independently. Subtract two candidate displacement vectors, one to each site. Each component differs by a half-integer, so the squared separation is at least $3/4$. The parallelogram bound then gives $3/4\le4r^2$. Equality is attained at $(1/4,1/4,1/4)$.

In the stipulated metric, divide the comoving distance $2v\sqrt{t}$ in kilometres by $L=960000$ km. Both selected radii fall short of $\sqrt{3}/4$. The physical time in seconds is $t$. The right-hand entries compare raw GPU output to a double-precision transform of the same model. Values in ppm are rounded.

| Time | Trial support | Comoving radius | A, GPU / reference | B, GPU / reference |
|---|---|---:|---:|---:|
| 0.25 | light | 299792.458 km | −9.521591 / −9.521600 | +0.907563 / +0.907558 |
| 1.00 | acoustic | 346170.513 km | +8.744671 / +8.744673 | −1.387260 / −1.387259 |

[Front.lean](../First/Front.lean) quantifies over every centre and winding, proves the threshold is sharp, and verifies exclusion for every field in intervals of radius 0.011 ppm around the three-decimal values on page 8. Each interval includes a 0.01 ppm tolerance around its measured value. We did not formally verify numerical membership of a particular physical solution. The coordinates and values can be checked in [trajectory.json](trajectory.json) at steps 512 and 1536, and were independently recomputed in [quality.md](quality.md).

This argument is conditional. The comoving position at zero is a limiting convention. There is no regular spatial metric at the singular boundary. A prescribed correlated initial state can have signals everywhere. A global Fourier projection, an imposed mean or an observation convention may produce nonzero distant readings even when an underlying disturbance is local. Strict support of the **unfiltered** disturbance cannot simply be transferred to our retained field.

## Admit signed sources and a global projection

[Local.lean](../First/Local.lean) and its [review](local.md) give the strongest rival we found. For every fixed retained spectrum with the prescribed real symmetry, a line of signed atoms in a tiny region can reproduce the coefficients exactly. All subsequent linear probes built from this band agree. Because the observations use the real part, symmetrizing an arbitrary raw complex table also preserves every conjugate-paired synthesis. The prescribed spacing matters. Exactly coincident atoms lose this freedom. The construction spends as many real weights as there are signed labels.

Existence is compatible with severe conditioning. For context, [Batenkov, Demanet, Goldman and Yomdin](https://arxiv.org/abs/1809.00658) examine clustered nonuniform Fourier matrices. [Diab and Batenkov, October 2026 preprint](https://arxiv.org/abs/2610.24670) analyze multivariate clustered configurations. Their singular-value estimates have their own geometry, dimensions and hypotheses. We use an elementary second difference for this particular witness instead of transferring those estimates.

### Price for the specified line

Write the three target coefficients on the positive x-axis as $a,b,c$ in fractional units. A rerun of the original seed yields the following entries expressed in **ppm**.

| Mode | Real | Imaginary |
|---|---:|---:|
| (1,0,0) | 0.23289867 | 0.07613527 |
| (2,0,0) | −0.11149586 | 0.18012624 |
| (3,0,0) | 0.00426241 | −0.02246768 |

The numerical magnitude $|a-2b+c|$ is about 0.552933 ppm. Require at least 0.55 ppm. If the reconstructed coefficients miss by at most 0.01 ppm each in complex magnitude, the new second difference has magnitude at least 0.51 ppm. With $u_j=e^{-2\pi i j/10^{13}}$ the new difference is

$$
\sum_j w_j u_j(1-u_j)^2.
$$

Here $0\le j<356636$, so $|1-u_j|\le 2.25\times10^{-7}$. The estimate in [Cost.lean](../First/Cost.lean) uses a certified bound on $\pi$ and the exponential remainder. Consequently

$$
\sum |w_j|\ \ge\ \frac{0.51\times10^{-6}}{(2.25\times10^{-7})^2}>10^7.
$$

[Price.lean](../First/Price.lean) identifies these sums with the three actual axial coefficient functions on the chosen line. Its theorem possible_but_large combines existence and necessity on that line. The bound measures total absolute weight in the normalized Fourier convention. It is neither mass in kilograms nor an assertion that all locally supported distributions face the same bound. Translation changes these phases, and the argument concerns the specified line at the origin.

### Price for ordinary bounded functions

Consider any normalized unit cell and a seed $f$ supported in a coordinate box with half-width at most 0.001 periods per axis. Its fractional volume is at most $8\times10^{-9}$. Multiplication by a Fourier phase leaves the pointwise magnitude unchanged. The integral is therefore bounded by the volume fraction times any uniform upper bound on $|f|$. Matching just 0.35 ppm forces such an upper bound to be at least 43.75 **in fractional units**. The observed coefficient magnitude at $(−1,0,1)$ is about 0.356435 ppm. The theorem support_cost takes the volume and magnitude as hypotheses, and assumes the Fourier integral is over that support. There is no sign or line restriction on this bounded-function argument.

The numerical hypotheses are supported by separate sampled and analytic seed calculations in [trajectory.json](trajectory.json). The code compares two floating-point descriptions. It supplies no interval certificate for the measured coefficients. In particular the proof of an interpolation vector is not a computation of its entries, and neither rival is a regular small-amplitude origin mechanism.
