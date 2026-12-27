import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Path records in any finite real register. Each readout sums the power over
the register coordinates, with no decision rule for selecting a single event.
The fixed inverse recombines paths but does not erase records.
-/

noncomputable section
open Finset
namespace Echo.Records

variable {ι : Type} [Fintype ι] (p q : ι → ℝ)

def energy := ∑ i, p i ^ 2
def visibility := ∑ i, p i * q i
def wave (a b : ℝ) := energy (fun i => a * p i + b * q i)
def dark := wave p q (1/2) (-1/2)
def bright := wave p q (1/2) (1/2)

theorem expansion (a b : ℝ) :
    wave p q a b = a^2 * energy p + b^2 * energy q + 2*a*b * visibility p q := by
  simp only [wave, energy, visibility, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem law (hp : energy p = 1) (hq : energy q = 1) :
    dark p q = (1 - visibility p q) / 2 ∧ bright p q = (1 + visibility p q) / 2 := by
  simp only [dark, bright, expansion, hp, hq]
  constructor <;> ring

theorem interval (hp : energy p = 1) (hq : energy q = 1) :
    -1 ≤ visibility p q ∧ visibility p q ≤ 1 := by
  have d : 0 ≤ dark p q := sum_nonneg (fun i _ => sq_nonneg _)
  have b : 0 ≤ bright p q := sum_nonneg (fun i _ => sq_nonneg _)
  obtain ⟨x,y⟩ := law p q hp hq
  constructor <;> linarith

/-- Works even for an empty register, with no normalization premise. -/
theorem perfect_iff : dark p q = 0 ↔ p = q := by
  unfold dark wave energy
  constructor
  · intro h
    have h' := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h
    funext i
    have hi := h' i (mem_univ i)
    have hz := sq_eq_zero_iff.mp hi
    linarith
  · rintro rfl
    apply sum_eq_zero
    intro i _
    ring

theorem orthogonal_loss (hp : energy p = 1) (hq : energy q = 1) (h : visibility p q = 0) :
    dark p q = 1/2 ∧ bright p q = 1/2 := by simpa [h] using law p q hp hq

/-- Every permitted visibility has a two-real-coordinate realization. -/
theorem realized (v : ℝ) (lo : -1 ≤ v) (hi : v ≤ 1) :
    ∃ a b : Bool → ℝ, energy a = 1 ∧ energy b = 1 ∧ visibility a b = v := by
  have hv : 0 ≤ 1 - v^2 := by nlinarith
  refine ⟨(fun i => if i then 0 else 1), (fun i => if i then Real.sqrt (1-v^2) else v), ?_⟩
  simp [energy, visibility, Fintype.sum_bool, Real.sq_sqrt hv]

#print axioms expansion
#print axioms perfect_iff
#print axioms interval
#print axioms realized
end Echo.Records
