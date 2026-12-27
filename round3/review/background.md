# G3–G4 · Does the clock force an expanding radiation universe?

**Conditional verdict.** The normalized radiation boundary problem fixes the expanding branch. The pilot supplies a parameterization once the proper-time map and fluid are chosen. The model has no finite density limit at the origin.

## Premises and units

Take flat FLRW, zero cosmological constant, $G>0$ and one isolated perfect radiation fluid with $w=p/(\rho c^2)=1/3$. Here $\rho$ is proper mass-equivalent density in kg/m³. The corresponding energy density is $\rho c^2$. Put $T=1\,\mathrm{s}$, let $\tau$ denote proper time and use $t=\tau/T$. All Lean reals are numerical SI values. Dots below denote proper-time derivatives.

The defining equations are $\dot a=Ha$, $H^2=8\pi G\rho/3$ and $\dot\rho=-4H\rho$. Assume $a$ is continuous on $[0,T]$, $a(0)=0$ as a boundary value, $a(T)=1$, and $a>0$ on $(0,T]$. Require $\rho$ continuous on $(0,T]$. Differential laws apply on the interior. The field equations and equation of state are inputs. See [PDG 2025, equations 22.8–10, 22.16–18 and 22.32](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-bbang-cosmology.pdf).

## Proof and attack

In [First.Background](../First/Background.lean), `Radiation.scaling` follows by differentiating $\rho a^4$ and applying the mean value theorem. Multiplying by $c^2$ and the comoving volume gives the energy in that volume times $a$. The mass equivalent in a fixed comoving volume scales as $a^{-1}$. For $y=a^2$, the squared derivative is $(\dot y)^2=(32\pi G/3)\rho(T)$. Applying the mean value theorem on $[0,\tau]$ fixes the square of every secant slope from the origin. These slopes are nonnegative, and the endpoint fixes their value to $1/T$. This rules out a contracting or sign-switching branch without assuming $H>0$.

Consequently $a=\sqrt t$ and $\rho=3/(32\pi G\tau^2)$ on $(0,T]$. The interior equations determine $H=1/(2\tau)$ on $(0,T)$. The explicit solution has this rate also at $T$, while the general hypotheses leave the value of the auxiliary function $H(T)$ free. For the explicit solution, `acceleration` verifies $\ddot a=-(8\pi G/3)\rho a$. See `solution`, `Radiation.slope_sq`, `Radiation.unique`, `Radiation.unique_hubble` and `expansion`.

With $u=\sin s\ge 0$, the assigned $t=u^2$ gives $a=u$. For the comoving light horizon $D=c\eta$, the continuous primitive of $\dot D=c/a$ anchored at $D(0)=0$ is uniquely $2cT\sqrt t$. Its physical radius is $aD=2c\tau$. The ideal sound radius uses $c/\sqrt 3$ in place of $c$. See `pilot_readout`, `distance_deriv`, `unique_distance` and `physical_radius`. The Lean proof uses a primitive, with no integral evaluated at a singular endpoint.

**Strongest failed repair.** Assigning any finite density at zero makes $\rho a^4=0$ there, contradicting its positive constant value if conservation is extended. Even dropping the endpoint equation cannot give a finite continuous extension. `Radiation.diverges` and `Radiation.no_finite_limit` prove this for every allowed branch, with $\rho\to+\infty$ as $\tau\downarrow0$. Lean's total division convention at zero carries no physical content. A zero contrast limit would not change this conclusion.

**Counterexample to an unanchored clock.** For any dimensionless $b>0$, $A(\tau)=\sqrt{t+b}/\sqrt{1+b}$ with $H(\tau+bT)$ and $\rho(\tau+bT)$ satisfies the same local equations and $A(T)=1$. Here $A(0)>0$ and $\rho(bT)$ is finite. The offset moves the singularity to an earlier time. See `time_shift`.

## Scope

A different pressure ratio cannot satisfy the same source-free continuity equation for these $H$ and $\rho$ at any positive time (`pressure_ratio`). A pilot alone allows other readouts, for example the dust law $a=t^{2/3}$ with the same $t=u^2$ [PDG 22.19](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-bbang-cosmology.pdf). A cyclic parameter supplies no physical bounce.

Standard Model interactions and mass thresholds alter $w$ and the effective relativistic content. QCD and electroweak crossovers and neutrino decoupling are omitted [Saikawa and Shirai, §§2–3](https://arxiv.org/pdf/1803.01038). The PDG time–temperature estimate in equations 22.43–44 neglects variation of the effective degrees of freedom. This is a classical ideal extrapolation with no established earliest physical instant, thermal reconstruction, singularity resolution or derivation of spacetime from the oscillator.
