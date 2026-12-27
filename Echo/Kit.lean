import Echo.FiniteMenu
import Echo.Device

/-!
The actual fixed menu. Only two split ratios are used, and just the
quarter-tick symmetry is required. The physical cost lies in testing
balance on *all* amplitudes, including two coherently occupied ports.
There is no continuity, differentiability, sampling or stochastic premise.
-/
noncomputable section
namespace Echo.Kit
open Echo.Carrier Echo.FiniteMenu Echo.Device

def Tests (F : Mode → ℝ) :=
  (∀ z, 0 ≤ F z) ∧ F (1,0) = 1 ∧ AxisOrder F ∧ (∀ z, F (J z) = F z) ∧
  Divides F (1/3) ∧ Balanced F

/-- Extend only the positive-axis trace to circles. The extension is an
auxiliary function, not a postulate that F itself is already radial. -/
def radial (F : Mode → ℝ) (z : Mode) := F (Real.sqrt (power z),0)

theorem positive_axis (F : Mode → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    radial F (a,0) = F (a,0) := by
  simp [radial,power,Real.sqrt_sq ha]

theorem axis {F : Mode → ℝ} (unit : F (1,0) = 1) (order : AxisOrder F)
    (third : Divides F (1/3)) (tick : ∀ z, F (J z) = F z) (a : ℝ) :
    F (a,0) = a^2 := by
  have m : AxisOrder (radial F) := by
    intro u v hu hv
    rw [positive_axis _ _ hu,positive_axis _ _ (hu.trans hv)]
    exact order u v hu hv
  have e : Divides (radial F) (1/3) := by
    intro u hu
    rw [positive_axis _ _ hu,positive_axis _ _ (by positivity),
        positive_axis _ _ (by positivity)]
    exact third u hu
  have p : PhaseInvariant (radial F) := by
    intro u z h
    unfold radial
    rw [power_act,h,one_mul]
  have r := one_setting ((positive_axis F 1 zero_le_one).trans unit) p m e
  have pp (x : ℝ) (hx : 0 ≤ x) : F (x,0) = x^2 := by
    rw [← positive_axis F _ hx,r]
    simp [power]
  rcases le_total 0 a with h|h
  · exact pp a h
  · have s : F (-a,0) = F (a,0) := by
      simpa [J] using (tick (J (a,0))).trans (tick (a,0))
    simpa [s] using pp (-a) (neg_nonneg.mpr h)

/-- A conjunction of independent requirements using only the two installed
couplers. Calibration on an axis is extended by coherent port balance. -/
theorem fixed_detector (F : Mode → ℝ) : Tests F ↔ F = power := by
  constructor
  · rintro ⟨nn,unit,order,tick,third,mix⟩
    have ax := axis unit order third tick
    have zero : F (0,0) = 0 := by simpa using ax 0
    have half (z : Mode) : 2*F (r • z) = F z := by
      have m := mix z 0
      rw [zero,show ((0,0) : Mode) = 0 from rfl, add_zero,sub_zero,add_zero] at m
      linarith
    funext z
    obtain ⟨a,b⟩ := z
    apply Echo.Coherence.square (fun x y => F (x,y)) (fun x y => nn _)
      ax (fun x y => tick (x,y)) _ a b
    intro x y c
    have m := mix (x,y) c
    have l := half ((x,y)+(0,c))
    have h := half ((x,y)-(0,c))
    simp only [Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero] at m l h
    linarith
  · rintro rfl
    obtain ⟨unit,_,order,third⟩ := (one_iff power).mpr rfl
    refine ⟨power_nonneg, unit, order, ?_, third, ?_⟩
    · intro z
      simp [J,power,add_comm]
    · intro z c
      rw [power_scalar,power_scalar,r_sq]
      simp [power]
      ring

#print axioms axis
#print axioms fixed_detector
end Echo.Kit
