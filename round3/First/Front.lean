import First.Background

/-! An alternative interpretation, not a premise of the signal model.
Assume all nonzero contrast is confined to a retarded front from one comoving
position. Coordinates are fractions of a box. Allow a different winding vector
to each destination. This is a conditional support test, not a derivation of
a domain of dependence from Einstein's equations. -/
noncomputable section
namespace First.Front
open Real Background

abbrev Point := Fin 3 → ℝ
def antipode : Point := fun _ => 1 / 2
def leg (x p : Point) (w : Fin 3 → ℤ) (i : Fin 3) : ℝ :=
  x i - p i + (w i : ℝ)
def reaches (x p : Point) (r : ℝ) : Prop :=
  ∃ w, ∑ i, (leg x p w i) ^ 2 ≤ r ^ 2

theorem half_period (x : ℝ) (m n : ℤ) :
    1 / 4 ≤ 2 * (x + (m : ℝ)) ^ 2 + 2 * (x - 1 / 2 + (n : ℝ)) ^ 2 := by
  have h : (1 : ℝ) / 4 ≤ ((m : ℝ) - (n : ℝ) + 1 / 2) ^ 2 := by
    rcases le_or_gt n m with h | h
    · have hc : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
      nlinarith [sq_nonneg ((m : ℝ) - (n : ℝ))]
    · have hc : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Int.add_one_le_of_lt h)
      nlinarith [sq_nonneg ((m : ℝ) + 1 - (n : ℝ))]
  nlinarith [sq_nonneg ((x + (m : ℝ)) + (x - 1 / 2 + (n : ℝ)))]

theorem two_fronts {x : Point} {r : ℝ} (ha : reaches x 0 r)
    (hb : reaches x antipode r) : 3 / 16 ≤ r ^ 2 := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  have h : (∑ _i : Fin 3, (1:ℝ) / 4) ≤
      ∑ i, (2 * leg x 0 m i ^ 2 + 2 * leg x antipode n i ^ 2) := by
    refine Finset.sum_le_sum ?_
    intro i _
    simpa [leg, antipode] using half_period (x i) (m i) (n i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  linarith

/-- No spatial origin is privileged. Test them all. -/
def single_source (f : Point → ℝ) (r : ℝ) : Prop :=
  ∃ x, ∀ p, f p ≠ 0 → reaches x p r

theorem exclusion {f : Point → ℝ} {r : ℝ} (ha : f 0 ≠ 0) (hb : f antipode ≠ 0)
    (hr : r ^ 2 < 3 / 16) : ¬single_source f r := by
  rintro ⟨x,h⟩
  exact (not_lt_of_ge (two_fronts (h 0 ha) (h antipode hb))) hr

def c : ℝ := 299792458 / 1000
def box : ℝ := 960000

theorem light_quarter {f : Point → ℝ} (ha : f 0 ≠ 0) (hb : f antipode ≠ 0) :
    ¬single_source f (distance c (1 / 4) / box) := by
  apply exclusion ha hb
  rw [distance, scale, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num [c, box]

theorem sound_one {f : Point → ℝ} (ha : f 0 ≠ 0) (hb : f antipode ≠ 0) :
    ¬single_source f (distance (c / √3) 1 / box) := by
  apply exclusion ha hb
  rw [distance, scale, Real.sqrt_one, mul_one, div_pow, mul_pow, div_pow,
      Real.sq_sqrt (by norm_num)]
  norm_num [c, box]

/-- The geometric threshold is sharp. -/
theorem midpoint {r : ℝ} (h : 3 / 16 ≤ r ^ 2) :
    ∃ x, reaches x 0 r ∧ reaches x antipode r := by
  refine ⟨fun _ => 1 / 4, ⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;>
    norm_num [leg, antipode] <;> linarith

/-- A numerical comparison need only separate the data from zero.
    Intervals are in ppm and include at least 0.01 ppm around the four reads. -/
theorem quarter_fit {f : Point → ℝ}
    (ha : |f 0 + 9.522| ≤ 0.011) (hb : |f antipode - 0.908| ≤ 0.011) :
    ¬single_source f (distance c (1 / 4) / box) := by
  rw [abs_le] at ha hb
  exact light_quarter (by linarith) (by linarith)

theorem final_fit {f : Point → ℝ}
    (ha : |f 0 - 8.745| ≤ 0.011) (hb : |f antipode + 1.387| ≤ 0.011) :
    ¬single_source f (distance (c / √3) 1 / box) := by
  rw [abs_le] at ha hb
  exact sound_one (by linarith) (by linarith)

#print axioms quarter_fit
#print axioms final_fit
#print axioms half_period
#print axioms two_fronts
#print axioms exclusion
#print axioms light_quarter
#print axioms sound_one
#print axioms midpoint
end First.Front
