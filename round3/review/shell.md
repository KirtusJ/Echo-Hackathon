# Independent shell check · G4 evidence for the signed density field

**SUPPORTED_IN_SCOPE for the packet-only sample, 27 Dec 2026 UTC.** A separate
numerical reviewer saw the proposed formula and the shader before testing.
The two calculations share the 96 packet parameters and the model assumptions.
An independent real-space calculation tests the sign, clock and spatial indexing
without calling a Fourier transform, a transfer function or the pilot.

## Why this comparison works

Assume the linear growing mode in ideal radiation, in the curvature convention
of [Musco and Riotto, Eq. 17](https://arxiv.org/pdf/2612.11403#page=3).
For periodic smooth initial curvature, average a plane wave over all unit
directions. The multiplier is
$\frac12\int_{-1}^1 e^{iq\mu}\,d\mu=\sin(q)/q$, where $q=|k|\ell$.
Differentiating with respect to radius gives

$$
-4\ell\langle n\cdot\nabla\zeta_p(x+\ell n)\rangle
\quad\longleftrightarrow\quad
4\left(\frac{\sin q}{q}-\cos q\right)\zeta_{p,k}.
$$

A constant drops out. The contrast extends by zero at launch.
The extra volume window in [Eq. 43](https://arxiv.org/pdf/2612.11403#page=6)
would test a different field. [De Luca et al., Eqs. 7–8](https://arxiv.org/pdf/2009.08268#page=2)
also distinguish smoothing from transfer. The first source is a [December
preprint](https://arxiv.org/abs/2612.11403), the second [published](https://doi.org/10.1103/PhysRevLett.126.041303).
A targeted title search found no correction notice. This check supplies no
evidence about collapse, the actual primordial field or origin density.

## Execution and adverse controls

Run `python -B src/shellcheck.py` from round3. [The script](../src/shellcheck.py)
emits [this record](../proof/shell.json) with signed samples, versions, source hashes
and OpenGL identification. Intel UHD Graphics advanced 1,536 successive steps.
It emitted at launch and steps 1, 16, 64, 192, 384, 768, 1152 and 1536, skipping
field synthesis between samples. Twelve fixed XYZ voxels include packet centers
rounded to the grid, seams and the origin. The reference used float64 Gaussian
gradients and $\ell=(2\times299792.458/(960000\sqrt3))\sin(j\pi/3072)$ in box units.

Lattice tests revision 2 set the first five criteria before execution.
Relative errors divide the pooled Euclidean difference norm by the finest
shell norm across all 108 entries.

| Check | Criterion | Measured |
|---|---:|---:|
| GPU versus shell, relative | < 0.001 | 3.158 × 10⁻⁷ |
| Peak absolute error | < 0.02 ppm | 2.6205 × 10⁻⁵ ppm |
| Last refinement, peak change | < 0.0001 ppm | 1.078 × 10⁻¹⁰ ppm |
| Reverse shell sign, relative | > 0.1 | 2.0000 |
| Replace square-root clock by time, relative | > 0.1 | 1.3027 |
| Launch contrast | 0 | 0 |

Both clocks coincide at the endpoints. Interior samples expose the mistake.
All 82 samples above 0.02 ppm in absolute reference magnitude had the expected
sign. At the worst discrepancy, step 192 and XYZ (90,79,78), the GPU read
116.714188 ppm against 116.714214 ppm.

## What remains

Gauss–Legendre in $\cos\theta$ and uniform azimuth used 32×64, 64×128
and 96×192 nodes. The first refinement changed values by up to 0.00707 ppm.
As a separate normalization check, a centered isotropic 17 ppm packet with
$\sigma=\ell=0.03$ gave $68e^{-1/2}$ ppm within $2\times10^{-13}$ ppm
at each resolution, tested at XYZ (59,68,53) and at the origin with the
center shifted by one period on all three axes. The code considers 27 image
shifts (−1, 0 or 1 on each axis) and skips distances beyond ten times each
packet's widest axis. Each skipped Gaussian factor is at most
$e^{-50}$, including more distant shifts for these radii and widths.

The GPU uses FP32 and a sampled 128³ field cut at mode radius 44. The secondary
float64 CPU calculation sharing that projection differed from the shell by up
to 0.00002012 ppm and from the GPU by 0.00002622 ppm. These maxima can occur
at different sites. These are sampled discrepancies with empirical convergence,
without a certified error bound. This test excludes the extra random spectrum
by fixing `rough=0`, and gives no coverage of the film or the unsampled trajectory.
