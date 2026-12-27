import First.Readings

/-! A challenge about location. Work with just the three magnitude readings.
A translation, or even three unrelated unit phase shifts, cannot help.
The hypotheses only concern the x-coordinates of the offsets. -/
noncomputable section
namespace First.Site
open First.Readings First.Cost

theorem measured : ‖a‖ ≤ 246 / 1000000000 ∧
    211 / 1000000000 ≤ ‖b‖ ∧ ‖c‖ ≤ 23 / 1000000000 := by
  constructor
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [a]
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [b]
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [c]

def fits (obs z : ℂ) := |‖obs‖ - ‖z‖| ≤ 1 / 100000000

/-- A single atom has the same modulus at every frequency. -/
theorem one_site {w u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hb : fits b (w * u)) (hc : fits c (w * v)) : False := by
  unfold fits at hb hc
  rw [norm_mul, hu, mul_one, abs_le] at hb
  rw [norm_mul, hv, mul_one, abs_le] at hc
  linarith [measured.2.1, measured.2.2]

theorem gap {A B C : ℂ}
    (ha : fits a A) (hb : fits b B) (hc : fits c C) :
    113 / 1000000000 ≤ ‖A - 2 * B + C‖ := by
  unfold fits at ha hb hc
  rw [abs_le] at ha hb hc
  have e := norm_sub_le (A + C) (A - 2 * B + C)
  rw [show A + C - (A - 2 * B + C) = 2 * B by ring, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at e
  linarith [norm_add_le A C, measured.1, measured.2.1, measured.2.2]

/-- Bound on the sum of absolute weights, in fractional units. Each
offset can lie on either side of the arbitrary common centre. -/
theorem anywhere {ι : Type*} (s : Finset ι) (w : ι → ℂ) (x : ι → ℝ)
    (hx : ∀ j ∈ s, |x j| ≤ 356635 / 10000000000000)
    (ha : fits a (moment s w x 1)) (hb : fits b (moment s w x 2))
    (hc : fits c (moment s w x 3)) :
    2200000 < ∑ j ∈ s, ‖w j‖ := by
  linarith [gap ha hb hc, conditioning s w x hx]

theorem ignore_phase {obs z p : ℂ} (hp : ‖p‖ = 1) :
    fits obs (p * z) ↔ fits obs z := by
  unfold fits
  rw [norm_mul, hp, one_mul]

#print axioms measured
#print axioms one_site
#print axioms gap
#print axioms anywhere
#print axioms ignore_phase
end First.Site
