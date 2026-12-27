import claims.Return

/-!
# A distinct linear involution with the same two signed coordinate moments

Reflect in the hyperplane perpendicular to the alternating vector.
This rival meets every preservation test below. It fails the signed
second-return test, even though the first launch is identical.
-/
noncomputable section
namespace Echo.Rival
open Echo.Scatter Echo.Return Finset

def w (d : Dir) : ℝ := if d.val % 2 = 0 then 1 else -1
def z (a : Fan) := (∑ d, a d * w d) / 3
def rival (a : Fan) (d : Dir) : ℝ := a d - z a * w d

theorem unit_w (i : Dir) : w i * w i = 1 := by
  unfold w
  split <;> norm_num

theorem flip_w (i : Dir) : w (flipDir i) = -w i := by
  have h : ∀ d, (flipDir d).val % 2 = 0 ↔ ¬ d.val % 2 = 0 := by decide
  by_cases hi : i.val % 2 = 0 <;> simp [w, h, hi]

theorem sum_w : (∑ i, w i) = 0 := by
  have h := flip_sum w
  simp only [flip_w, sum_neg_distrib] at h
  linarith

theorem rival_superposes : Superposes rival := by
  intro a d
  simp [rival, basis, z, mul_sub, sum_sub_distrib, ← sum_mul, div_eq_mul_inv, ← mul_assoc]

theorem rival_preserves : Preserves rival := by
  constructor
  · intro a
    simp [charge, rival, sum_sub_distrib, ← mul_sum, sum_w]
  · intro a
    have h (i : Dir) :
        (rival a i)^2 = (a i)^2 - (2*z a)*(a i*w i) + (z a)^2 := by
      rw [rival, sub_sq, mul_pow, pow_two (w i), unit_w]
      ring
    simp [power, h, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    unfold z
    ring

theorem rival_twice (a : Fan) : rival (rival a) = a := by
  have hz : z (rival a) = - z a := by
    simp [z, rival, sum_sub_distrib, sub_mul, mul_assoc, unit_w]
    ring
  funext d
  rw [rival, hz, rival]
  ring

theorem rival_moment (a b : Fan) (h : (∑ d, w d * b d) = 0) :
    ∑ d, rival a d * b d = ∑ d, a d * b d := by
  simp [rival, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, h]

theorem rival_x (a : Fan) :
    ∑ d, rival a d * (edge d).1 = ∑ d, a d * (edge d).1 := by
  apply rival_moment
  norm_num [Fin.sum_univ_succ, w, edge]

theorem rival_y (a : Fan) :
    ∑ d, rival a d * (edge d).2 = ∑ d, a d * (edge d).2 := by
  apply rival_moment
  norm_num [Fin.sum_univ_succ, w, edge]

theorem rival_second : second rival = 2 := by
  have f : ∀ i, flipDir i ≠ i := by decide
  have h (i : Dir) : rival (basis i) (flipDir i) = 1/3 := by
    simp [rival, basis, z, flip_w, f]
    rw [div_mul_eq_mul_div, unit_w, one_div]
  rw [six_returns rival_preserves]
  norm_num [h]

#print axioms unit_w
#print axioms flip_w
#print axioms sum_w
#print axioms rival_superposes
#print axioms rival_preserves
#print axioms rival_twice
#print axioms rival_moment
#print axioms rival_x
#print axioms rival_y
#print axioms rival_second
end Echo.Rival
