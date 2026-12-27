import First.Background
import First.Pilot
import First.Waves

/-! Connect the autonomous state, the radiation clock and a finite sensor.
    Each complex spatial coefficient can be split into two real cosine phases.
    A spatial point only enters through the supplied phase dictionary.
    z denotes a dimensionless coefficient (multiply ppm by 10⁻⁶). -/
noncomputable section
namespace First.Channel
open Real Set Filter Topology
open Pilot Waves Background

variable {ι : Type*} (m : Finset ι) (ω z θ : ι → ℝ)

def bank : State ι := Pilot.launch (fun _ => (0, 1))

def readout (x : State ι) : ℝ :=
  ∑ i ∈ m, 4 * z i *
    (if ω i * x.1.1 = 0 then 0 else (x.2 i).1 / (ω i * x.1.1) - (x.2 i).2) * cos (θ i)

def contrast (t : ℝ) : ℝ :=
  ∑ i ∈ m, delta (z i) (ω i * scale t) * cos (θ i)

theorem at_origin : contrast m ω z θ 0 = 0 := by simp [contrast, scale]

theorem read_leg {s : ℝ} (hs : s ∈ Icc 0 (π / 2)) :
    readout m ω z θ (step ω s bank) = contrast m ω z θ (reading (step ω s bank)) := by
  have h := sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans (half_le_self pi_pos.le))
  simp [readout, contrast, bank, reading, orbit, turn, delta, kernel, scale, sqrt_sq h]

theorem fixed_step (h : ℝ) (n : ℕ) (hs : n * h ∈ Icc 0 (π / 2)) :
    readout m ω z θ ((step ω h)^[n] bank) =
      contrast m ω z θ (reading ((step ω h)^[n] bank)) := by
  rw [iterate_step]
  exact read_leg m ω z θ hs

theorem registered {G t : ℝ} {a ρ H : ℝ → ℝ}
    (laws : Radiation G a ρ H) (hG : 0 < G) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∃! s, s ∈ Icc (0 : ℝ) (π / 2) ∧ reading (step ω s bank) = t ∧
      (step ω s bank).1.1 = a t ∧ ρ t = density G t ∧
      readout m ω z θ (step ω s bank) = contrast m ω z θ t := by
  obtain ⟨s, ⟨hs, eq⟩, hu⟩ := unique_phase ω (fun _ => (0, 1)) (t := t) ⟨ht.1.le, ht.2⟩
  change reading (step ω s bank) = t at eq
  obtain ⟨ha, hr⟩ := laws.unique hG ht
  refine ⟨s, ⟨hs, eq, ?_, hr, (read_leg m ω z θ hs).trans (congrArg _ eq)⟩, ?_⟩
  · have h := sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans (half_le_self pi_pos.le))
    rw [ha, ← eq]
    simp [bank, reading, orbit, scale, sqrt_sq h]
  · exact fun y hy => hu y ⟨hy.1, hy.2.1⟩

theorem sound_probe (c : ℝ) (k : ι → ℝ) (t : ℝ) :
    -4 * distance c t * deriv
        (fun r => ∑ i ∈ m, shell (z i) (θ i) (k i) r) (distance c t) =
      contrast m (fun i => k i * (2 * c)) z θ t := by
  rw [shell_sum]
  simp only [contrast, distance, mul_assoc]

/-- A crude all-time bound, independent of the supplied phases. -/
theorem bounded (t : ℝ) :
    |contrast m ω z θ t| ≤ 8 * ∑ i ∈ m, |z i| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hk (q : ℝ) : |kernel q| ≤ 2 := by
    by_cases h : q = 0
    · simp [h]
    rw [kernel, if_neg h]
    have hsin : |sin q / q| ≤ 1 := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr h), one_mul]
      exact abs_sin_le_abs
    exact (abs_sub _ _).trans (by linarith [abs_cos_le_one q])
  rw [abs_mul, delta, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  calc
    _ ≤ 4 * |z i| * 2 * 1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hk _) (by positivity))
        (abs_cos_le_one _) (by positivity) (by positivity)
    _ = 8 * |z i| := by ring

def coefficient : ℝ := ∑ i ∈ m, 4 * z i * ω i ^ 2 / 3 * cos (θ i)
def remainder : ℝ := ∑ i ∈ m, 4 * |z i| * ω i ^ 4 / 30

theorem early {t : ℝ} (ht : 0 ≤ t) :
    |contrast m ω z θ t - coefficient m ω z θ * t| ≤ remainder m ω z * t ^ 2 := by
  rw [contrast, coefficient, remainder, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have he : scale t ^ 2 = t := sq_sqrt ht
  have he4 : scale t ^ 4 = t ^ 2 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, he]
  have e := delta_error (z i) (ω i * scale t)
  rw [mul_pow, he, mul_pow, he4] at e
  convert mul_le_mul e (abs_cos_le_one (θ i)) (abs_nonneg _) (by positivity) using 1
  · rw [← abs_mul]; congr 1; ring
  · ring

theorem limiting_slope :
    Tendsto (fun t => contrast m ω z θ t / t) (𝓝[>] (0 : ℝ)) (𝓝 (coefficient m ω z θ)) := by
  have h0 : Tendsto (fun t : ℝ => remainder m ω z * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id) (s := Ioi 0)).const_mul (remainder m ω z)
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ h0)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [Real.dist_eq, div_sub' ht.ne', mul_comm t (coefficient m ω z θ), abs_div, abs_of_pos ht, div_le_iff₀ ht]
  simpa only [sq, mul_assoc] using early m ω z θ ht.le

/-- Vanishing contrast need not even make the absolute density *perturbation*
    finite. Its leading coefficient is an actual cancellation test. -/
theorem finite_excess_requires_cancellation {G : ℝ} (hG : 0 < G) (L : ℝ)
    (h : Tendsto (fun t => density G t * contrast m ω z θ t) (𝓝[>] 0) (𝓝 L)) :
    coefficient m ω z θ = 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h0 := (ht.mul h).const_mul (32 * π * G / 3)
  have hl : Tendsto (fun t => contrast m ω z θ t / t) (𝓝[>] 0) (𝓝 0) := by
    simp only [zero_mul, mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    change 0 < t at ht'
    dsimp [density]
    field_simp
    ring
  exact tendsto_nhds_unique (limiting_slope m ω z θ) hl

theorem bounded_excess_of_cancellation {G t : ℝ} (hG : 0 < G) (ht : 0 < t)
    (hc : coefficient m ω z θ = 0) :
    |density G t * contrast m ω z θ t| ≤ density G 1 * remainder m ω z := by
  have he := early m ω z θ ht.le
  rw [hc, zero_mul, sub_zero] at he
  have hp : 0 < density G t := by unfold density; positivity
  rw [abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left he hp.le).trans_eq ?_
  unfold density
  field_simp
  ring

#print axioms bounded_excess_of_cancellation
#print axioms read_leg
#print axioms fixed_step
#print axioms registered
#print axioms sound_probe
#print axioms bounded
#print axioms early
#print axioms limiting_slope
#print axioms finite_excess_requires_cancellation
end First.Channel
