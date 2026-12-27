import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Numerical SI values with reference time 1 s. We assume the flat Friedmann equation
without Λ and source-free radiation continuity in proper time. No field equation
is imposed at zero. The density's Lean value at zero has no physical meaning.
-/

noncomputable section
namespace First.Background
open Real Set Filter
open scoped Topology

def scale (t : ℝ) : ℝ := √t
def hubble (t : ℝ) : ℝ := 1 / (2 * t)
def density (G t : ℝ) : ℝ := 3 / (32 * π * G * t ^ 2)
def distance (c t : ℝ) : ℝ := 2 * c * scale t

variable {G t : ℝ}

theorem scale_pos (ht : 0 < t) : 0 < scale t := sqrt_pos.mpr ht

theorem scale_deriv (ht : 0 < t) :
    HasDerivAt scale (hubble t * scale t) t := by
  unfold hubble scale
  convert hasDerivAt_sqrt ht.ne' using 1
  have hs := sqrt_pos.mpr ht
  field_simp
  nlinarith [sq_sqrt ht.le]

theorem expansion (ht : 0 < t) :
    deriv scale t / scale t = hubble t ∧ 0 < deriv scale t := by
  rw [(scale_deriv ht).deriv]
  exact ⟨mul_div_cancel_right₀ _ (scale_pos ht).ne', mul_pos (by unfold hubble; positivity)
    (scale_pos ht)⟩

theorem friedmann (hG : 0 < G) (ht : 0 < t) :
    hubble t ^ 2 = (8 * π * G / 3) * density G t := by
  unfold hubble density
  have hp := pi_pos
  field_simp
  ring

theorem radiation_deriv (hG : 0 < G) (ht : 0 < t) :
    HasDerivAt (density G) (-4 * hubble t * density G t) t := by
  have hp := pi_pos
  have h := ((hasDerivAt_const t (3 : ℝ)).div
    ((hasDerivAt_pow 2 t).const_mul (32 * π * G)) (by dsimp; positivity))
  unfold density hubble
  convert h using 1
  norm_num
  field_simp
  ring

theorem conserved (ht : 0 < t) :
    density G t * scale t ^ 4 = 3 / (32 * π * G) := by
  unfold density scale
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_sqrt ht.le, div_mul_eq_div_div]
  exact div_mul_cancel₀ _ (pow_pos ht 2).ne'

theorem no_finite_origin (ρ K : ℝ) (hK : 0 < K) : ρ * scale 0 ^ 4 ≠ K := by
  simpa [scale] using hK.ne

theorem density_diverges (hG : 0 < G) : Tendsto (density G) (𝓝[>] 0) atTop := by
  have hp := pi_pos
  have hk : 0 < 3 / (32 * π * G) := by positivity
  have hinv : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  apply ((hinv.atTop_mul_atTop₀ hinv).const_mul_atTop hk).congr
  intro x
  simp [density, div_eq_mul_inv, sq, mul_comm, mul_left_comm, mul_assoc]

theorem distance_deriv (c : ℝ) (ht : 0 < t) :
    HasDerivAt (distance c) (c / scale t) t := by
  unfold distance scale
  convert (hasDerivAt_sqrt ht.ne').const_mul (2 * c) using 1
  have hs := sqrt_pos.mpr ht
  field_simp
  ring

theorem pilot_readout (c u : ℝ) (hu : 0 ≤ u) :
    scale (u ^ 2) = u ∧ distance c (u ^ 2) = 2 * c * u := by
  simp [scale, distance, sqrt_sq hu]

/-- Closed temporal endpoints for the scale, a punctured interval for the density,
    and differential laws on the open interval. No sign assumption on H. -/
structure Radiation (G : ℝ) (a ρ H : ℝ → ℝ) : Prop where
  initial : a 0 = 0
  final : a 1 = 1
  pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < a x
  regular : ContinuousOn a (Icc 0 1)
  matter : ContinuousOn ρ (Ioc 0 1)
  motion : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt a (H x * a x) x
  fluid : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt ρ (-4 * H x * ρ x) x
  flat : ∀ x ∈ Ioo (0 : ℝ) 1, H x ^ 2 = (8 * π * G / 3) * ρ x

theorem solution (hG : 0 < G) : Radiation G scale (density G) hubble where
  initial := sqrt_zero
  final := sqrt_one
  pos _ hx := scale_pos hx.1
  regular := continuous_sqrt.continuousOn
  matter _ hx := (radiation_deriv hG hx.1).continuousAt.continuousWithinAt
  motion _ hx := scale_deriv hx.1
  fluid _ hx := radiation_deriv hG hx.1
  flat _ hx := friedmann hG hx.1

variable {a ρ H : ℝ → ℝ}

theorem Radiation.scaling (h : Radiation G a ρ H) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ρ t * a t ^ 4 = ρ 1 := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · simp [h.final]
  have sub : Icc t 1 ⊆ Ioc (0 : ℝ) 1 := fun _ hx => ⟨ht.1.trans_le hx.1, hx.2⟩
  have hd : ∀ x ∈ Ioo t 1, HasDerivAt (fun y => ρ y * a y ^ 4) 0 x := by
    intro x hx
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans hx.1, hx.2⟩
    convert (h.fluid x hx').mul ((h.motion x hx').pow 4) using 1
    norm_num
    ring
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hlt
    ((h.matter.mono sub).mul ((h.regular.mono (sub.trans Ioc_subset_Icc_self)).pow 4)) hd
  have hp := (eq_div_iff (sub_pos.mpr hlt).ne').mp he
  simp only [zero_mul, h.final, one_pow, mul_one] at hp
  exact (sub_eq_zero.mp hp.symm).symm

/-- The squared secant slope of a² from zero is independent of the endpoint.
    MVT applies to a², and uses no differentiability at the singular origin. -/
theorem Radiation.slope_sq (h : Radiation G a ρ H) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (a t ^ 2 / t) ^ 2 = 4 * (8 * π * G / 3) * ρ 1 := by
  have sub : Icc (0 : ℝ) t ⊆ Icc 0 1 := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
  have hd : ∀ x ∈ Ioo 0 t, HasDerivAt (fun y => a y ^ 2) (2 * H x * a x ^ 2) x := by
    intro x hx
    convert (h.motion x ⟨hx.1, hx.2.trans_le ht.2⟩).pow 2 using 1
    norm_num
    ring
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope _ (fun y => 2 * H y * a y ^ 2) ht.1
    ((h.regular.mono sub).pow 2) hd
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le ht.2⟩
  simp only [h.initial, zero_pow (by decide : 2 ≠ 0), sub_zero] at he
  rw [← he, ← h.scaling (Ioo_subset_Ioc_self hx')]
  linear_combination 4 * a x ^ 4 * h.flat x hx'

theorem Radiation.unique (h : Radiation G a ρ H) (hG : 0 < G)
    (ht : t ∈ Ioc (0 : ℝ) 1) : a t = scale t ∧ ρ t = density G t := by
  have hu := h.slope_sq (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from ⟨zero_lt_one, le_rfl⟩)
  simp only [h.final, one_pow, div_one] at hu
  have he := (sq_eq_sq₀ (div_nonneg (sq_nonneg (a t)) ht.1.le) zero_le_one).mp
    ((h.slope_sq ht).trans (by rw [one_pow, ← hu]))
  have hs : a t = scale t := by
    apply (sq_eq_sq₀ (h.pos t ht).le (scale_pos ht.1).le).mp
    rw [scale, sq_sqrt ht.1.le]
    simpa using (div_eq_iff ht.1.ne').mp he
  refine ⟨hs, mul_right_cancel₀ (pow_pos (scale_pos ht.1) 4).ne' ?_⟩
  rw [conserved ht.1, ← hs, h.scaling ht]
  have hp := pi_pos
  apply (eq_div_iff (by positivity : 32 * π * G ≠ 0)).mpr
  linear_combination -3 * hu

theorem Radiation.unique_hubble (h : Radiation G a ρ H) (hG : 0 < G)
    (ht : t ∈ Ioo (0 : ℝ) 1) : H t = hubble t := by
  have eq : scale =ᶠ[𝓝 t] a :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) fun _ hx => (h.unique hG (Ioo_subset_Ioc_self hx)).1.symm
  have d := (h.motion t ht).congr_of_eventuallyEq eq
  have he := d.unique (scale_deriv ht.1)
  rw [(h.unique hG (Ioo_subset_Ioc_self ht)).1] at he
  exact mul_right_cancel₀ (scale_pos ht.1).ne' he

/-- Fixed H and mass density in a source-free perfect fluid force w = p/(ρ c²)
    pointwise. The pilot by itself imposes no such restriction. -/
theorem pressure_ratio (w : ℝ) (hG : 0 < G) (ht : 0 < t)
    (hw : HasDerivAt (density G) (-3 * (1 + w) * hubble t * density G t) t) :
    w = 1 / 3 := by
  have hp := pi_pos
  have hd : 0 < density G t := by unfold density; positivity
  have hh : 0 < hubble t := by unfold hubble; positivity
  have e := mul_right_cancel₀ hh.ne'
    (mul_right_cancel₀ hd.ne' (hw.unique (radiation_deriv hG ht)))
  linarith

/-- The comoving horizon is the sole continuous, zero-anchored primitive
    of c/a on a positive-time interval. The derivative at zero is unnecessary. -/
theorem unique_distance (c : ℝ) {d : ℝ → ℝ} (ht : 0 < t) (hz : d 0 = 0)
    (hc : ContinuousOn d (Icc 0 t))
    (hd : ∀ x ∈ Ioo 0 t, HasDerivAt d (c / scale x) x) :
    d t = distance c t := by
  have hdif : ∀ x ∈ Ioo 0 t, HasDerivAt (fun y => d y - distance c y) 0 x := by
    intro x hx
    simpa only [sub_self] using (hd x hx).sub (distance_deriv c hx.1)
  have hc' : Continuous (distance c) := continuous_const.mul continuous_sqrt
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) ht
    (hc.sub hc'.continuousOn) hdif
  have hh := (eq_div_iff (sub_pos.mpr ht).ne').mp he
  have zero : distance c 0 = 0 := by simp [distance, scale]
  simpa only [zero_mul, hz, zero, sub_self, sub_zero, sub_eq_zero] using hh.symm

theorem physical_radius (c : ℝ) (ht : 0 ≤ t) : scale t * distance c t = 2 * c * t := by
  unfold distance scale
  linear_combination 2 * c * sq_sqrt ht

/-- The acceleration equation for p = ρ c² / 3, checked independently of
    the uniqueness argument. -/
theorem acceleration (hG : 0 < G) (ht : 0 < t) :
    HasDerivAt (deriv scale) (-(8 * π * G / 3) * density G t * scale t) t := by
  have hd : HasDerivAt hubble (-2 * hubble t ^ 2) t := by
    unfold hubble
    convert (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id' t).const_mul 2)
      (by dsimp; positivity) using 1
    norm_num
    field_simp
    ring
  have he : deriv scale =ᶠ[𝓝 t] (fun x => hubble x * scale x) :=
    mem_of_superset (lt_mem_nhds ht) fun _ hx => (scale_deriv hx).deriv
  convert (hd.mul (scale_deriv ht)).congr_of_eventuallyEq he using 1
  linear_combination scale t * friedmann hG ht

theorem Radiation.diverges (h : Radiation G a ρ H) (hG : 0 < G) :
    Tendsto ρ (𝓝[>] 0) atTop := by
  apply (density_diverges hG).congr'
  exact mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun _ hx => (h.unique hG hx).2.symm

theorem Radiation.no_finite_limit (h : Radiation G a ρ H) (hG : 0 < G) (L : ℝ) :
    ¬ Tendsto ρ (𝓝[>] 0) (𝓝 L) :=
  not_tendsto_nhds_of_tendsto_atTop (h.diverges hG) L

/-- Dropping the zero-scale boundary admits an expanding family with a regular
    starting density. Its nominal time zero is already later than the singularity. -/
theorem time_shift (hG : 0 < G) {b : ℝ} (hb : 0 < b) :
    let A := fun x => scale (x + b) / scale (1 + b)
    let R := fun x => density G (x + b)
    let K := fun x => hubble (x + b)
    0 < A 0 ∧ A 1 = 1 ∧ 0 < R 0 ∧
      ∀ x : ℝ, 0 ≤ x → 0 < A x ∧ 0 < K x ∧
        HasDerivAt A (K x * A x) x ∧ HasDerivAt R (-4 * K x * R x) x ∧
        K x ^ 2 = (8 * π * G / 3) * R x := by
  have hp := pi_pos
  have h1 := scale_pos (by positivity : 0 < 1 + b)
  dsimp only
  refine ⟨div_pos (scale_pos (by positivity)) h1, div_self h1.ne',
    by unfold density; positivity, ?_⟩
  intro x hx
  have hxb : 0 < x + b := by positivity
  have hd : HasDerivAt (fun y => y + b) 1 x := (hasDerivAt_id' x).add_const b
  refine ⟨div_pos (scale_pos hxb) h1, by unfold hubble; positivity, ?_, ?_, friedmann hG hxb⟩
  · simpa only [Function.comp_def, mul_one, mul_div_assoc] using
      (((scale_deriv hxb).comp x hd).div_const (scale (1 + b)))
  · simpa only [Function.comp_def, mul_one] using ((radiation_deriv hG hxb).comp x hd)

#print axioms acceleration
#print axioms Radiation.diverges
#print axioms Radiation.no_finite_limit
#print axioms time_shift
#print axioms Radiation.unique_hubble
#print axioms pressure_ratio
#print axioms unique_distance
#print axioms physical_radius
#print axioms expansion
#print axioms friedmann
#print axioms conserved
#print axioms no_finite_origin
#print axioms density_diverges
#print axioms distance_deriv
#print axioms pilot_readout
#print axioms solution
#print axioms Radiation.scaling
#print axioms Radiation.unique

end First.Background
