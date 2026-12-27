import Echo.Dials
import Echo.Boundary

/-!
Fixed couplers suffice for a strict obstruction. We do not need to assume
that every exact optimum is realized by some finite word. The two settings
of the second analyser use opposite rotations, directly available as words.
-/
noncomputable section
namespace Echo.FiniteTest
open Real Filter Topology Echo.DenseKit Echo.Dials Echo.Bell Echo.Records Echo.Retune

def actual {ι : Type} [Fintype ι] (p q : ι → ℝ) (k : ℤ) :=
  observedAt p q (cos (k*angle)) (sin (k*angle))

/-- Matrix entries for the second analyser, read on two scalar inputs.
The signed word acts in parallel on the two real samples. -/
theorem implemented (k : ℤ) (y b : Bool) (a d : ℝ) :
    let r := play (signed (if y then k else -k)) ((a,0),(d,0))
    (if b then r.2.1 else r.1.1) =
      rot (cos (k*angle)) (sin (k*angle)) y b false * a +
      rot (cos (k*angle)) (sin (k*angle)) y b true * d := by
  cases y <;> cases b <;>
    simp [signed_correct,Dials.rotate,Dials.reflect,Control.fork,dial,
      Dials.sign,Device.mixer,rot]

variable {ι : Type} [Fintype ι] (p q : ι → ℝ)
variable (hp : energy p = 1) (hq : energy q = 1)
include hp hq

/-- A concrete word. Four 1/3 reflections interleaved with sign gates.
The input record is identical on both branches. -/
theorem four (hv : visibility p q = 1) :
    statistic (actual p q 2) = (34+112*√2)/81 ∧ ¬ HasJoint (actual p q 2) := by
  have sinA : sin angle = 2*√2/3 := by
    have ss : 0 ≤ sin angle := by
      rw [angle,sin_two_mul,splitter_sin,splitter_cos]
      positivity
    have u := sin_sq_add_cos_sq angle
    rw [cosine] at u
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have e : (sin angle)^2 = (2*√2/3)^2 := by linarith
    exact (sq_eq_sq₀ ss (by positivity)).mp e
  have h : statistic (actual p q 2) = (34+112*√2)/81 := by
    unfold actual
    rw [signature p q hp hq, hv]
    norm_num only [Int.cast_ofNat]
    rw [cos_two_mul,sin_two_mul,cosine,sinA]
    have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    linarith
  refine ⟨h,fun joint => ?_⟩
  have j := (abs_le.mp (joint_bound joint)).2
  rw [h] at j
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]

/-- The coefficient limit is used only to find one strict finite witness. -/
theorem finite_witness (hv : 0 < visibility p q) :
    ∃ k : ℤ, 2 < statistic (actual p q k) ∧ ¬ HasJoint (actual p q k) := by
  obtain ⟨c,s,u,h⟩ := rational_tilt _ hv (interval p q hp hq).2
  obtain ⟨k,hc,hs⟩ := limits ⟨c,s,u⟩
  have e : Tendsto (fun n => statistic (actual p q (k n))) atTop
      (𝓝 (2*(c^2-s^2)+4*visibility p q*c*s)) := by
    simp only [actual, signature p q hp hq]
    exact (tendsto_const_nhds.mul ((hc.pow 2).sub (hs.pow 2))).add
      ((tendsto_const_nhds.mul hc).mul hs)
  obtain ⟨n, hn⟩ := (e.eventually (lt_mem_nhds h)).exists
  exact ⟨k n, hn, fun j => (not_le.mpr hn) (abs_le.mp (joint_bound j)).2⟩

/-- There is a common sign table for each fixed finite four-setting device
iff the two unit records are orthogonal (nonnegative overlap convention). -/
theorem finite_boundary (hv : 0 ≤ visibility p q) :
    (∀ k : ℤ, HasJoint (actual p q k)) ↔ visibility p q = 0 := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨k, _, e⟩ := finite_witness p q hp hq (lt_of_le_of_ne hv (Ne.symm ne))
    exact e (h k)
  · intro h k
    exact Boundary.joint_zero p q hp hq h _ _ (cos_sq_add_sin_sq _)

#print axioms implemented
#print axioms four
#print axioms finite_witness
#print axioms finite_boundary
end Echo.FiniteTest
