# Can a finite spectrum rule out a local seed?

**G3 reopened.** I tested the origin inference under the relayed commission. For nonzero Hermitian data in the ECHO band, the location of a cluster with unrestricted signed weights is **NOT_IDENTIFIED_IN_SCOPE**. My [Local.lean](../First/Local.lean) treats sites on the continuous torus. Depositing particles into grid cells would change the problem.

## An exact rival

Write the measured coefficients of $M$ possible point sources at $x_j=jd$ as

$$A_i=\sum_{j=0}^{M-1}w_j e^{-2\pi i\,k_i\cdot x_j}=P(\beta_i),\qquad \beta_i=e^{-2\pi i\,k_i\cdot d}.$$

Distinct nodes admit a unique polynomial of degree below $M$. Its coefficients are the weights for those **fixed** sites. This follows in Lean from the pinned [Lagrange interpolation](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/LinearAlgebra/Lagrange.lean) and [Vandermonde](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/LinearAlgebra/Vandermonde.lean) results. Conjugating each opposite row gives a second solution when $A(-k)=\overline{A(k)}$. Uniqueness forces every weight real. The converse holds too (`local_iff_hermitian`).

In box periods take $d=\delta(1,89,7921)$. For distinct integer vectors in $[-44,44]^3$, the balanced radix-89 integers $k_0+89k_1+7921k_2$ are distinct and have magnitude at most $352484$. For $0<\delta<1/704969$ every phase lies strictly inside one turn centred at zero. No two nodes coincide.

The theorem `arbitrarily_local` chooses spacing for any positive radius before seeing amplitudes. For $M=356636$ and $\delta=10^{-13}$, `echo_local` proves $\sum_a |(x_j)_a|<0.001$ for every possible site. The same offsets work around any centre $x$ by first multiplying the targets by $e^{2\pi i k\cdot x}$ (`centred_source`). For nonzero data, choose two centres with disjoint small neighbourhoods to obtain distinct sources. Setting spacing to zero instead collapses every coefficient to the same sum (`collapsed`).

## Which conclusion breaks?

[The mask](../src/physics.py) retains $0<|k|^2\le44^2$. I counted $356636$ vectors by summing $2\lfloor\sqrt{1936-a^2-b^2}\rfloor+1$ over integer pairs in the radius-44 disk, then subtracting one. That count is a numerical application input. Exact conjugacy holds for an ideal real field. I did not establish it for a raw floating-point array. The zero mode and discarded modes need not match.

For an arbitrary complex table $A$, average $A(k)$ with $\overline{A(-k)}$. The resulting Hermitian table is exactly reproducible by one real weight vector. For every multiplier satisfying $R(-k)=\overline{R(k)}$, its synthesized sum equals the real part of the original sum (`local_real_readout`). This includes a real radial transfer and the Fourier probe phase at any time. The imaginary residual and floating-point output can differ.

The projected field cannot rule out clustered signed inputs. [Front.lean](../First/Front.lean) tests support of the field itself. A global Fourier projection can spread a local input over the whole box, so the two conclusions are compatible.

**Adverse check.** In one dimension with cutoff $f_c\ge128$ and minimum spacing at least $2/f_c$, total variation minimization can uniquely recover separated spikes. [Candès and Fernandez-Granda, equations 1.2–1.4 and Theorem 1.2](https://arxiv.org/pdf/1203.5871). Our clustered construction does not assume separation or minimize total variation. [Moitra, Theorem 3.1](https://arxiv.org/pdf/1408.1681) exhibits severe conditioning in a related Vandermonde family. That quantitative bound need not hold for this matrix. Interpolation alone neither controls the weights nor establishes physical admissibility. No weights were computed. The companion line estimate in [Cost](../First/Cost.lean) and [Price](../First/Price.lean) applies here to the specified line at the origin under its axial moment hypotheses. Its numerical lower bound does not automatically transfer to every translated centre or local geometry.

**Replay.** Run `lake build First.Local` under [the pinned dependencies](../lakefile.toml). Lean 4.19.0 with cached mathlib accepted the file without warnings. All 21 printed axiom closures contain only propext, Classical.choice and Quot.sound. Earlier drafts failed on conjugation, an absolute-value bound, zero-spacing simplification and sum rewrites. Repairs preserved the hypotheses.
