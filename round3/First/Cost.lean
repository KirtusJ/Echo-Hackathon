import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two conditioning obstructions to a local Fourier reconstruction. Units
    are fractions, not ppm. The coefficient lower bounds are hypotheses.
    No sign restriction on weights, no conclusion on all possible geometries. -/
noncomputable section
namespace First.Cost
open MeasureTheory Real

/-- A bounded seed cannot put substantial power into a single coefficient
    while occupying negligible volume. μ is in normalized volume units. -/
theorem support_cost {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hf : μ s < ⊤) (hvol : μ.real s ≤ 8 / 1000000000)
    {f b : X → ℂ} (hb : ∀ x ∈ s, ‖b x‖ = 1)
    (hcoef : 35 / 100000000 ≤ ‖∫ x in s, f x * b x ∂μ‖)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ x ∈ s, ‖f x‖ ≤ C) :
    175 / 4 ≤ C := by
  have h := norm_setIntegral_le_of_norm_le_const (f := fun x => f x * b x) (C := C) hf
    (fun x hx => by rw [norm_mul, hb x hx, mul_one]; exact hc x hx)
  linarith [mul_le_mul_of_nonneg_left hvol hC]

def wave (x : ℝ) : ℂ := Complex.exp (((-2 * π * x : ℝ) : ℂ) * Complex.I)

theorem chord {x : ℝ} (hx : |x| ≤ 356635 / 10000000000000) :
    ‖wave x - 1‖ ≤ 225 / 1000000000 := by
  let z : ℂ := ((-2 * π * x : ℝ) : ℂ) * Complex.I
  have h : ‖z‖ ≤ 2249 / 10000000000 := by
    dsimp [z]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_neg, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have aux := mul_le_mul Real.pi_lt_d2.le hx (abs_nonneg _) (by norm_num)
    linarith
  have he := Complex.norm_exp_sub_one_sub_id_le (x := z) (by linarith)
  have h2 := pow_le_pow_left₀ (norm_nonneg z) h 2
  have ht := norm_add_le (Complex.exp z - 1 - z) z
  rw [sub_add_cancel] at ht
  change ‖Complex.exp z - 1‖ ≤ _
  linarith

variable {ι : Type*} (s : Finset ι) (w : ι → ℂ) (x : ι → ℝ)

def moment (m : ℕ) : ℂ := ∑ j ∈ s, w j * wave (x j) ^ m

theorem second_difference :
    moment s w x 1 - 2 * moment s w x 2 + moment s w x 3 =
    ∑ j ∈ s, w j * wave (x j) * (wave (x j) - 1) ^ 2 := by
  rw [moment, moment, moment, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem conditioning (hx : ∀ j ∈ s, |x j| ≤ 356635 / 10000000000000) :
    ‖moment s w x 1 - 2 * moment s w x 2 + moment s w x 3‖ ≤
      (∑ j ∈ s, ‖w j‖) * (225 / 1000000000 : ℝ) ^ 2 := by
  rw [second_difference, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  have hu : ‖wave (x j)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, norm_mul, norm_pow, hu, mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (chord (hx j hj)) 2)
    (norm_nonneg _)

/-- Even matching the second difference to a conservative threshold
    forces a very large total variation for the chosen tiny x-spacing. -/
theorem line_cost (hx : ∀ j ∈ s, |x j| ≤ 356635 / 10000000000000)
    (hz : 51 / 100000000 ≤ ‖moment s w x 1 - 2 * moment s w x 2 + moment s w x 3‖) :
    10000000 < ∑ j ∈ s, ‖w j‖ := by
  linarith [conditioning s w x hx]

/-- Stable to a signed-complex error of 0.01 ppm in each axial moment. -/
theorem stable_line_cost (hx : ∀ j ∈ s, |x j| ≤ 356635 / 10000000000000)
    {a b c : ℂ} (hz : 55 / 100000000 ≤ ‖a - 2*b + c‖)
    (ha : ‖a - moment s w x 1‖ ≤ 1 / 100000000)
    (hb : ‖b - moment s w x 2‖ ≤ 1 / 100000000)
    (hc : ‖c - moment s w x 3‖ ≤ 1 / 100000000) :
    10000000 < ∑ j ∈ s, ‖w j‖ := by
  let d := a - moment s w x 1
  let e := b - moment s w x 2
  let f := c - moment s w x 3
  let A := moment s w x 1 - 2 * moment s w x 2 + moment s w x 3
  have h : a - 2*b + c = A + ((d - (e + e)) + f) := by
    dsimp [A, d, e, f]
    ring
  rw [h] at hz
  have hd : ‖d‖ ≤ 1 / 100000000 := ha
  have he : ‖e‖ ≤ 1 / 100000000 := hb
  have hf : ‖f‖ ≤ 1 / 100000000 := hc
  apply line_cost s w x hx
  change 51 / 100000000 ≤ ‖A‖
  linarith [norm_add_le A ((d - (e + e)) + f), norm_add_le (d - (e + e)) f,
    norm_sub_le d (e + e), norm_add_le e e]

#print axioms stable_line_cost
#print axioms support_cost
#print axioms chord
#print axioms second_difference
#print axioms conditioning
#print axioms line_cost
end First.Cost
