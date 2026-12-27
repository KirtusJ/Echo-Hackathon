# G4 · Does the potential actually give this density mode?

**Conditional pass.** [First/Potential.lean](../First/Potential.lean), namespace `First.Perturbations`, formalizes the algebra described in the [earlier mode review](waves.md). The input is the linear potential equation after spatial mode separation, the comoving constraint and the primordial normalization.

## Inputs and units

Use a flat radiation background, adiabatic scalar perturbations, a perfect fluid with constant sound speed $c/\sqrt{3}$ and vanishing anisotropic stress. The comoving sound radius is $\ell=R_H/\sqrt{3}$ with $R_H=c/(aH)$. Take a nonzero spatial mode with eigenvalue $-k^2$, $k>0$, and write $q=k\ell$. For the potential $p(\ell)$, assume

$$
p_{\ell\ell}+\frac4\ell p_\ell+k^2p=0,\qquad
\lim_{\ell\to0^+}p(\ell)=-2z/3,\qquad
\Delta=-\frac23(kR_H)^2p(\ell).
$$

Here $z$ is a real primordial curvature component. The signs follow [Musco and Riotto, equations 3–4](https://arxiv.org/pdf/2612.11403#page=2) and [equation 15](https://arxiv.org/pdf/2612.11403#page=3). The mode equation is [their A2](https://arxiv.org/pdf/2612.11403#page=20) after replacing the spatial Laplacian by $-k^2$. Cosmological assumptions, the gauge constraint and the spatial eigenmode are supplied. The proof does not derive them from general relativity.

## What follows

`rescale` changes variables to $\Psi(q)=p(q/k)$. Primes below mean derivatives in $q$. With $\Delta=-2q^2\Psi$, the product rule gives

$$
\Delta''+(1-2/q^2)\Delta
=-2q^2(\Psi''+4\Psi'/q+\Psi).
$$

`constrained_solves` and `recover_solves` establish both directions on $q>0$. `from_potential` uses the primordial limit to fix $\Delta/q^2\to4z/3$ and then applies the [Wronskian uniqueness theorem](../First/Waves.lean). `physical_bridge` yields the unsmoothed contrast $4z(\sin q/q-\cos q)$ for each $\ell>0$. In the theorem $y=kR_H$, so $y^2=3q^2$.

The hypotheses have an explicit solution. `growing_solves`, `growing_limit`, `growing_density` and `growing_unique` identify the sole positive-axis potential with the specified limit. It is $(-2z/3)\,3(\sin q-q\cos q)/q^3$ for $q>0$. `radius_witness` and `radius_unique` establish existence and uniqueness in the original sound-radius variable as well.

## Attacks and limits

* `singular_witness` verifies a second potential with $q^3\Psi\to-1/2$. It satisfies the positive-axis equation and has no finite right limit.
* `endpoint_ambiguity` lets an adversary prescribe **any** potential value at zero while keeping the equation on $q>0$, its right limit and the entire constrained density unchanged. Continuity would fix this point value. The factor $q^2$ in the constraint erases this value.
* The positive-axis mode is an ideal mathematical extension. The model uses only its first-second segment. The change of variables excludes $k=0$. There is no claim of a classical homogeneous state at the origin, a nonlinear evolution, a thermal history or a verified numerical implementation.

All 16 printed axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. With `First.Waves` built, replay `lake env lean First/Potential.lean` in `round3`.
