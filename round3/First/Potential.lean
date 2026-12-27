import First.Waves

/-! Radiation potential and comoving contrast.
The equations in this file are scalar Fourier equations. The choice
of geometry, gauge, physical equations and units is external. -/

noncomputable section
open Set Filter Topology
open First.Waves
namespace First.Perturbations

/-- Fourier-mode inputs from radiation perturbation theory.
The spatial eigenvalue, background, gauge and constraint are supplied.
In q the potential equation is ψ'' + (4/q)ψ' + ψ = 0. -/
def Potential (ψ : ℝ → ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → DifferentiableAt ℝ ψ q ∧
    HasDerivAt (deriv ψ) (-(4 / q) * deriv ψ q - ψ q) q

/-- Comoving-density constraint Δ = -(2/3) (k R_H)^2 ψ = -2 q^2 ψ. -/
def constrained (ψ : ℝ → ℝ) (q : ℝ) : ℝ := -2 * q ^ 2 * ψ q

private theorem constrained_jet {ψ : ℝ → ℝ} (hp : Potential ψ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (constrained ψ) (-4 * q * ψ q + -2 * q ^ 2 * deriv ψ q) q := by
  refine ((((hasDerivAt_pow 2 q).const_mul (-2)).mul
    (hp q hq).1.hasDerivAt)).congr_deriv ?_
  norm_num
  ring_nf
  simp

theorem constrained_solves {ψ : ℝ → ℝ} (hp : Potential ψ) {q : ℝ} (hq : 0 < q) :
    SolvesAt (constrained ψ) q := by
  refine ⟨(constrained_jet hp hq).differentiableAt, ?_⟩
  obtain ⟨hd, hdd⟩ := hp q hq
  have he : deriv (constrained ψ) =ᶠ[𝓝 q]
      (fun x => -4 * x * ψ x + -2 * x ^ 2 * deriv ψ x) := by
    filter_upwards [Ioi_mem_nhds hq] with x hx using (constrained_jet hp hx).deriv
  have h₁ := ((hasDerivAt_id' q).const_mul (-4)).mul hd.hasDerivAt
  have h₂ := ((hasDerivAt_pow 2 q).const_mul (-2)).mul hdd
  refine ((h₁.add h₂).congr_of_eventuallyEq he).congr_deriv ?_
  unfold constrained
  norm_num
  field_simp
  ring

/-- Given the positive-axis potential equation, its primordial normalization and
the density constraint, the growing density transfer follows uniquely. -/
theorem from_potential {ψ : ℝ → ℝ} (hp : Potential ψ) (z : ℝ)
    (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 (-2 / 3 * z))) :
    ∀ q, 0 < q → -2 * q ^ 2 * ψ q = delta z q := by
  apply unique_normalized (f := constrained ψ) (fun _ => constrained_solves hp) z
  have ht := h0.const_mul (-2)
  rw [show (-2 : ℝ) * (-2 / 3 * z) = 4 * z / 3 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hn : q ≠ 0 := ne_of_gt (mem_Ioi.mp hq)
  unfold constrained
  rw [eq_div_iff (pow_ne_zero 2 hn)]
  ring

/-- Inverting the constraint is meaningful only at nonzero q.
The default value of this quotient at q=0 has no physical role. -/
def recover (f : ℝ → ℝ) (q : ℝ) : ℝ := f q / (-2 * q ^ 2)

theorem recover_constrained (ψ : ℝ → ℝ) {q : ℝ} (hq : q ≠ 0) :
    recover (constrained ψ) q = ψ q := by
  unfold recover constrained
  exact mul_div_cancel_left₀ _ (by positivity)

theorem constrained_recover (f : ℝ → ℝ) {q : ℝ} (hq : q ≠ 0) :
    constrained (recover f) q = f q := by
  unfold constrained recover
  exact mul_div_cancel₀ _ (by positivity)

private theorem recover_jet {f : ℝ → ℝ} {q : ℝ} (hq : 0 < q) (hf : SolvesAt f q) :
    HasDerivAt (recover f) ((deriv f q - 2 / q * f q) / (-2 * q ^ 2)) q := by
  refine (hf.1.hasDerivAt.div ((hasDerivAt_pow 2 q).const_mul (-2))
    (by positivity)).congr_deriv ?_
  norm_num
  field_simp
  ring

/-- Conversely, any classical density branch yields a potential away from zero. -/
theorem recover_solves {f : ℝ → ℝ} (hf : ∀ q, 0 < q → SolvesAt f q) :
    Potential (recover f) := by
  intro q hq
  have he : deriv (recover f) =ᶠ[𝓝 q]
      (fun x => (deriv f x - 2 / x * f x) / (-2 * x ^ 2)) := by
    filter_upwards [Ioi_mem_nhds hq] with x hx using (recover_jet hx (hf x hx)).deriv
  have hr := recover_jet hq (hf q hq)
  refine ⟨hr.differentiableAt, ?_⟩
  obtain ⟨hd, hdd⟩ := hf q hq
  have h₁ := hdd.sub (((hasDerivAt_const q (2 : ℝ)).div (hasDerivAt_id' q) hq.ne').mul hd.hasDerivAt)
  have h₂ := (hasDerivAt_pow 2 q).const_mul (-2)
  refine ((h₁.div h₂ (by positivity)).congr_of_eventuallyEq he).congr_deriv ?_
  rw [hr.deriv, recover]
  norm_num
  field_simp
  ring

theorem Potential.congr {ψ φ : ℝ → ℝ} (hp : Potential ψ)
    (he : ∀ q, 0 < q → φ q = ψ q) : Potential φ := by
  intro q hq
  have h : φ =ᶠ[𝓝 q] ψ := by
    filter_upwards [Ioi_mem_nhds hq] with x hx using he x hx
  obtain ⟨hd, hdd⟩ := hp q hq
  rw [he q hq, h.deriv_eq]
  exact ⟨(hd.hasDerivAt.congr_of_eventuallyEq h).differentiableAt,
    hdd.congr_of_eventuallyEq h.deriv⟩

theorem potential_iff (ψ : ℝ → ℝ) :
    Potential ψ ↔ (∀ q, 0 < q → SolvesAt (constrained ψ) q) := by
  constructor
  · exact fun hp _ hq => constrained_solves hp hq
  · exact fun hf => (recover_solves hf).congr (fun _ hq => (recover_constrained ψ hq.ne').symm)

/-- Growing potential with the primordial value supplied at the origin. -/
def growing (z q : ℝ) : ℝ := (-2 / 3 * z) * transfer q

@[simp] theorem growing_zero (z : ℝ) : growing z 0 = -2 / 3 * z := by
  simp [growing, transfer]

theorem growing_limit (z : ℝ) :
    Tendsto (growing z) (𝓝[>] 0) (𝓝 (-2 / 3 * z)) := by
  simpa only [mul_one] using
    (transfer_normalization.mono_left (nhdsGT_le_nhdsNE _)).const_mul (-2 / 3 * z)

theorem growing_density (z : ℝ) : constrained (growing z) = delta z := by
  funext q
  rcases eq_or_ne q 0 with h | h
  · simp [constrained, h]
  rw [constrained, growing, transfer, if_neg h, delta_of_ne_zero z h]
  field_simp
  ring

theorem growing_solves (z : ℝ) : Potential (growing z) := by
  apply (potential_iff _).mpr
  rw [growing_density]
  exact fun _ h => delta_solves z h.ne'

/-- The initial right limit and equation determine the positive branch only. -/
theorem growing_unique {ψ : ℝ → ℝ} (hp : Potential ψ) (z : ℝ)
    (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 (-2 / 3 * z))) :
    ∀ q, 0 < q → ψ q = growing z q := by
  intro q hq
  apply mul_left_cancel₀ (show -2 * q ^ 2 ≠ 0 by positivity)
  exact (from_potential hp z h0 q hq).trans (congrFun (growing_density z) q).symm

/-- A radiation potential after separation of a spatial Laplacian eigenmode
with eigenvalue -k². The independent variable r is the sound radius ℓ. -/
def RadiusEquation (k : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → DifferentiableAt ℝ p r ∧
    HasDerivAt (deriv p) (-(4 / r) * deriv p r - k ^ 2 * p r) r

def inQ (k : ℝ) (p : ℝ → ℝ) (q : ℝ) : ℝ := p (q / k)

private theorem inQ_jet {k : ℝ} {p : ℝ → ℝ} (hk : 0 < k)
    (hp : RadiusEquation k p) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (inQ k p) (deriv p (q / k) * (1 / k)) q :=
  (hp (q / k) (div_pos hq hk)).1.hasDerivAt.comp q ((hasDerivAt_id' q).div_const k)

theorem rescale {k : ℝ} {p : ℝ → ℝ} (hk : 0 < k) (hp : RadiusEquation k p) :
    Potential (inQ k p) := by
  intro q hq
  have he : deriv (inQ k p) =ᶠ[𝓝 q] (fun x => deriv p (x / k) * (1 / k)) := by
    filter_upwards [Ioi_mem_nhds hq] with x hx using (inQ_jet hk hp hx).deriv
  refine ⟨(inQ_jet hk hp hq).differentiableAt, ?_⟩
  have hd := ((hp (q / k) (div_pos hq hk)).2.comp q ((hasDerivAt_id' q).div_const k))
  refine ((hd.mul_const (1 / k)).congr_of_eventuallyEq he).congr_deriv ?_
  rw [(inQ_jet hk hp hq).deriv, inQ]
  field_simp
  ring

theorem rescale_limit {k : ℝ} {p : ℝ → ℝ} (hk : 0 < k)
    {l : ℝ} (hl : Tendsto p (𝓝[>] 0) (𝓝 l)) :
    Tendsto (inQ k p) (𝓝[>] 0) (𝓝 l) := by
  have h : Tendsto (fun q => q / k) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_div] using hi.div_const k
    · filter_upwards [self_mem_nhdsWithin] with q hq using div_pos (mem_Ioi.mp hq) hk
  exact hl.comp h

/-- At every positive sound radius, with y = k R_H, the stipulated
comoving constraint and the radiation potential give the exact mode. -/
theorem physical_bridge {k : ℝ} {p : ℝ → ℝ} (hk : 0 < k) (hp : RadiusEquation k p)
    (z : ℝ) (h0 : Tendsto p (𝓝[>] 0) (𝓝 (-2 / 3 * z)))
    {r y : ℝ} (hr : 0 < r) (hy : y ^ 2 = 3 * (k * r) ^ 2) :
    -(2 / 3) * y ^ 2 * p r = delta z (k * r) := by
  have h := from_potential (rescale hk hp) z (rescale_limit hk h0) (k * r) (mul_pos hk hr)
  rw [inQ, mul_div_cancel_left₀ _ hk.ne'] at h
  rw [hy, ← h]
  ring

/-- A positive-axis potential yields an actual sound-radius solution.
This is also an existence proof for the hypotheses of physical_bridge. -/
theorem in_radius {k : ℝ} (hk : 0 < k) {ψ : ℝ → ℝ} (hp : Potential ψ) :
    RadiusEquation k (fun r => ψ (k * r)) := by
  have hjet : ∀ r, 0 < r → HasDerivAt (fun x => ψ (k * x)) (deriv ψ (k * r) * k) r := by
    intro r hr
    simpa only [Function.comp_def, mul_one] using
      (hp (k * r) (mul_pos hk hr)).1.hasDerivAt.comp r ((hasDerivAt_id' r).const_mul k)
  intro r hr
  refine ⟨(hjet r hr).differentiableAt, ?_⟩
  have he : deriv (fun x => ψ (k * x)) =ᶠ[𝓝 r] (fun x => deriv ψ (k * x) * k) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (hjet x hx).deriv
  have hd := (hp (k * r) (mul_pos hk hr)).2.comp r ((hasDerivAt_id' r).const_mul k)
  refine ((hd.mul_const k).congr_of_eventuallyEq he).congr_deriv ?_
  rw [(hjet r hr).deriv]
  field_simp
  ring

theorem radius_witness {k : ℝ} (hk : 0 < k) (z : ℝ) :
    RadiusEquation k (fun r => growing z (k * r)) ∧
    Tendsto (fun r => growing z (k * r)) (𝓝[>] 0) (𝓝 (-2 / 3 * z)) := by
  refine ⟨in_radius hk (growing_solves z), ?_⟩
  have h : Tendsto (fun r => k * r) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [mul_zero] using hi.const_mul k
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hk (mem_Ioi.mp hr)
  exact (growing_limit z).comp h

theorem radius_unique {k : ℝ} {p : ℝ → ℝ} (hk : 0 < k) (hp : RadiusEquation k p)
    (z : ℝ) (h0 : Tendsto p (𝓝[>] 0) (𝓝 (-2 / 3 * z))) :
    ∀ r, 0 < r → p r = growing z (k * r) := by
  intro r hr
  have h := growing_unique (rescale hk hp) z (rescale_limit hk h0) (k * r) (mul_pos hk hr)
  rwa [inQ, mul_div_cancel_left₀ _ hk.ne'] at h

/-- A second solution of the potential equation, rejected by its cubic pole. -/
theorem singular_witness :
    Potential (recover pole) ∧
    Tendsto (fun q => q ^ 3 * recover pole q) (𝓝[>] 0) (𝓝 (-1 / 2)) ∧
    ∀ c : ℝ, ¬ Tendsto (recover pole) (𝓝[>] 0) (𝓝 c) := by
  have h : Tendsto (fun q => q ^ 3 * recover pole q) (𝓝[>] 0) (𝓝 (-1 / 2)) := by
    have hl := (pole_residue.mono_left (nhdsGT_le_nhdsNE _)).const_mul (-1 / 2)
    rw [mul_one] at hl
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hn : q ≠ 0 := ne_of_gt (mem_Ioi.mp hq)
    unfold recover
    field_simp
    ring
  refine ⟨recover_solves (fun _ hq => pole_solves hq.ne'), h, ?_⟩
  intro c hc
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := tendsto_nhds_unique ((hi.pow 3).mul hc) h
  norm_num at he

/-- Endpoint ambiguity without a continuity requirement at zero. Every point
value is compatible with the very same density, ODE and right limit. -/
theorem endpoint_ambiguity (z c : ℝ) :
    ∃ ψ : ℝ → ℝ, Potential ψ ∧ ψ 0 = c ∧
      Tendsto ψ (𝓝[>] 0) (𝓝 (-2 / 3 * z)) ∧ constrained ψ = delta z := by
  let ψ (q : ℝ) := if q = 0 then c else growing z q
  have he : ∀ q, 0 < q → ψ q = growing z q := fun _ hq => if_neg hq.ne'
  refine ⟨ψ, (growing_solves z).congr he, by simp [ψ], ?_, ?_⟩
  · refine (growing_limit z).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using (he q hq).symm
  · rw [← growing_density]
    funext q
    rcases eq_or_ne q 0 with h | h
    · simp [constrained, h]
    · simp [constrained, ψ, h]

#print axioms in_radius
#print axioms radius_witness
#print axioms radius_unique
#print axioms rescale
#print axioms rescale_limit
#print axioms physical_bridge
#print axioms singular_witness
#print axioms endpoint_ambiguity
#print axioms recover_solves
#print axioms potential_iff
#print axioms growing_limit
#print axioms growing_density
#print axioms growing_solves
#print axioms growing_unique
#print axioms constrained_solves
#print axioms from_potential

end First.Perturbations
