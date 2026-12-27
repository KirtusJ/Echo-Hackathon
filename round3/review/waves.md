# G3–G4 · Which mode survives the singular endpoint?

**Conditional verdict.** A real linear mode in the stated ideal fluid has exactly one classical solution on $q>0$ with the stated growing-mode normalization. Regularity alone leaves its amplitude free. The model supplies both the equation and the primordial curvature amplitude.

## What enters

Take the stipulated flat radiation background, a constant acoustic speed $c/\sqrt3$, linear adiabatic scalar perturbations and comoving density contrast. In units with $T=1\,\mathrm s$, let $R_H=c/(aH)=2cTu$, $\ell=R_H/\sqrt3$ and $q=k\ell$. Write $z$ for a real component of the **primordial** curvature coefficient $\zeta_{p,k}$. Fix the sign convention by $\Delta_k\simeq(4/9)z(kR_H)^2$ at small $q$. The evolving $\zeta$ in Musco and Riotto is a different quantity.

The radiation transfer $T_{\rm rad}(q)=3(\sin q-q\cos q)/q^3$ has limit one (`transfer_normalization`). Multiplying by $(4/9)z(kR_H)^2$ gives the local $\Delta_k=4zK(q)$ with $K(q)=\sin q/q-\cos q$ (`density_transfer`). The top-hat density smoothing in the cited variance calculations is an additional operation. See [Young, Musco and Byrnes, equations 20–22](https://arxiv.org/pdf/1904.00984#page=17) and [De Luca, Franciolini and Riotto, equations 7–8](https://arxiv.org/pdf/2009.08268#page=2).

This module takes the density equation as given. The later [potential module](potential.md) verifies the following algebra and differentiation. Assume vanishing anisotropic stress. For a spatial eigenmode with $k>0$, the potential obeys $\Psi''+(4/q)\Psi'+\Psi=0$ with primes now in $q$. The comoving constraint gives $\Delta=-(2/3)(kR_H)^2\Psi=-2q^2\Psi$. Substitution gives $\Delta''+(1-2/q^2)\Delta=-2q^2(\Psi''+4\Psi'/q+\Psi)$. The regular potential tends to $-2z/3$. These physical inputs follow the conventions in [Musco and Riotto, equations 3–4](https://arxiv.org/pdf/2612.11403#page=2), [15](https://arxiv.org/pdf/2612.11403#page=3) and [A1–A2](https://arxiv.org/pdf/2612.11403#page=20).

## What Lean checks

In [First.Waves](../First/Waves.lean), primes differentiate in dimensionless $q$. The supplied equation applies only off zero.

$$
\Delta''+(1-2/q^2)\Delta=0,\qquad
\lim_{q\to0}\Delta/q^2=4z/3.
$$

* `delta_solves` proves that the mode is twice differentiable there. `delta_ode` gives the residual. `kernel_bounds` sandwiches $K$ between $q^2/3-q^4/30$ and $q^2/3$ by bounding the derivative of $\sin q-q\cos q$. Thus $|\Delta-4zq^2/3|\le4|z|q^4/30$ for every real $q$. To avoid total division at zero the definition branches there. The explicit extension has $\Delta(0)=\Delta'(0)=0$ and $\Delta''(0)=8z/3$.
* **Strongest attempted counterexample.** Add any nonzero multiple of $P(q)=\cos q/q+\sin q$ and assign zero at $q=0$. This passes the punctured equation and the assigned point value. It has no finite right limit because $qP(q)\to1$. The Wronskian $K'P-KP'=1$ and its conservation for pairs of solutions imply every solution on $q>0$ is $aK+bP$. A finite right limit forces $b=0$. The quadratic normalization fixes $a=4z$. See `pole_residue`, `fundamental`, `general_solution`, `finite_solution` and `unique_normalized`.

## Independent formula and scope

Take the direction cosine $\mu$ relative to a supplied wavevector as uniform on $[-1,1]$. This is the three-dimensional Euclidean angular measure after integration over azimuth. For a cosine mode with arbitrary fixed phase $\phi$, define

$$
S(r)=\frac z2\int_{-1}^1\cos(\phi+kr\mu)\,d\mu.
$$

`shell_nonzero` evaluates $S=z\cos\phi\,\sin(kr)/(kr)$ off zero. `shell_identity` proves $-4r\,dS/dr=\Delta(z,kr)\cos\phi$. This matches the local density relation in [Musco and Riotto, preprint, equations 12 and 17](https://arxiv.org/pdf/2612.11403#page=3). Their [equation 43 and the text immediately below](https://arxiv.org/pdf/2612.11403#page=6) separate $4qj_1(q)$ from the extra volume window $T(kL)$ for an averaged contrast. The phase can include spatial position. `shell_jet` proves differentiability even at $kr=0$ and `shell_sum` proves the identity for finite sums of these integrals.

For direct subtraction near zero the two terms in $K$ are close to one. [The mode shader](../src/modes.comp) uses $P_8=q^2/3-q^4/30+q^6/840-q^8/45360$ when $|q|<1/4$. The exact-real bound in `launch_bounds` and `launch_error` is

$$
0\le K(q)-P_8(q)\le q^{10}/3991680,\qquad
|K(q)-P_8(q)|<2.4\times10^{-13}\quad (|q|\le1/4).
$$

This is the weight before multiplication by $4z$. The proof does not bound floating-point errors, evaluate GPU code or certify numerical quadrature, the Fourier dictionary, metric perturbations or the full Einstein–fluid system. The contrast's removable value gives no finite background density. The geometry and the time map remain assumptions.

Replay from `round3` using `lake env lean First/Waves.lean`. The principal declarations print their axiom dependencies.
