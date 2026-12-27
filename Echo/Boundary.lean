import Echo.Retune

/-!
Sharpness for the analyser family, plus the zero-overlap converse.
The phase of a prepared record pair is held fixed. Negative overlaps are
outside the stated nonnegative-overlap dichotomy.
-/

noncomputable section
namespace Echo.Boundary
open Echo.Bell Echo.Records Echo.Retune

/-- Compare with claims/limit/half.spo1. The integral feasibility witness
required by that certificate language cannot exist. -/
theorem half (x : ℝ) (h : 2*x=1) : 4*x*x=1 := by
  linear_combination (2*x+1)*h

theorem sharp_tilt (v : ℝ) :
    ∃ c s : ℝ, c^2+s^2 = 1 ∧ 2*(c^2-s^2)+4*v*c*s = 2*Real.sqrt (1+v^2) := by
  let r := Real.sqrt (1+v^2)
  have hr : r^2 = 1+v^2 := Real.sq_sqrt (by positivity)
  have hp : 0 < r := by unfold r; positivity
  let m := Real.sqrt ((1+r)^2+v^2)
  have hm : m^2 = (1+r)^2+v^2 := Real.sq_sqrt (by positivity)
  have h : 0 < m := by unfold m; positivity
  refine ⟨(1+r)/m,v/m,?_,?_⟩
  · rw [div_pow, div_pow, ← add_div, ← hm, div_self (pow_ne_zero 2 h.ne')]
  · change 2*(((1+r)/m)^2-(v/m)^2)+4*v*((1+r)/m)*(v/m) = 2*r
    have hform : 2*(((1+r)/m)^2-(v/m)^2)+4*v*((1+r)/m)*(v/m) =
        (2*((1+r)^2-v^2)+4*v*(1+r)*v)/m^2 := by
      simp only [div_eq_mul_inv, ← inv_pow]
      ring
    rw [hform, div_eq_iff (pow_ne_zero 2 h.ne'), hm]
    linear_combination -2*(r+1)*hr

def simple (c s : ℝ) (p : Plan) : ℝ :=
  if p.2.1 = p.2.2 then (if p.1.1 = p.2.1 then c^2/4 else s^2/4) else 0

theorem simple_sum (c s : ℝ) (u : c^2+s^2=1) : (∑ p, simple c s p) = 1 := by
  simp [Plan, Fintype.sum_prod_type, Fintype.sum_bool, simple]
  linarith

variable {ι : Type} [Fintype ι] (p q : ι → ℝ)
variable (hp : energy p = 1) (hq : energy q = 1)
include hp hq

theorem sharp :
    ∃ c s : ℝ, c^2+s^2 = 1 ∧
    statistic (observedAt p q c s) = 2*Real.sqrt (1+(visibility p q)^2) := by
  obtain ⟨c,s,hcs,ht⟩ := sharp_tilt (visibility p q)
  exact ⟨c,s,hcs,(signature p q hp hq c s).trans ht⟩

set_option maxHeartbeats 800000 in
theorem joint_zero (hv : visibility p q = 0) (c s : ℝ) (u : c^2+s^2=1) :
    HasJoint (observedAt p q c s) := by
  refine ⟨simple c s, ?_, simple_sum c s u, ?_⟩
  · intro z
    unfold simple
    split_ifs <;> positivity
  · funext x y a b
    simp only [observedAt, expansion, hp, hq, hv, mul_zero, add_zero]
    simp [mixed, Plan, Fintype.sum_prod_type, Fintype.sum_bool, simple, response]
    cases x <;> cases y <;> cases a <;> cases b <;>
      simp [rot, A, H, mul_pow, h_sq] <;> ring

/-- For every setting pair family there exists a table. The quantifiers
do not require a single table independent of the analyser angle. -/
theorem dichotomy (hv : 0 ≤ visibility p q) :
    (∀ c s : ℝ, c^2+s^2=1 → HasJoint (observedAt p q c s)) ↔ visibility p q = 0 := by
  constructor
  · intro ht
    by_contra hz
    obtain ⟨c,s,u,k⟩ := retuned p q hp hq (lt_of_le_of_ne hv (Ne.symm hz))
    exact k (ht c s u)
  · exact joint_zero p q hp hq

#print axioms half
#print axioms sharp
#print axioms joint_zero
#print axioms dichotomy
end Echo.Boundary
