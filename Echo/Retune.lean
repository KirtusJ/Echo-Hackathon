import Echo.Bell
import Echo.Records
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
The threshold of a particular four-setting witness is not an invariant of the
source. Compare separate experiments with the same preparation. One undoes
routing and recombines the paths while leaving records alone. The other
analyses the two address bits and sums over records. All statements refer
to real finite wave registers and address factors, with no locality assumption.
-/

noncomputable section
namespace Echo.Retune
open Echo.Bell Echo.Records

variable {ι : Type} [Fintype ι] (p q : ι → ℝ)

/-- The two local analyser choices differ by the sign of the angle. -/
def rot (c s : ℝ) (y i j : Bool) : ℝ :=
  let t := if y then -s else s
  if i = j then c else if i then -t else t

theorem unitary (c s : ℝ) (u : c^2 + s^2 = 1) (y : Bool) (a b : ℝ) :
    (rot c s y false false * a + rot c s y false true * b)^2 +
    (rot c s y true false * a + rot c s y true true * b)^2 = a^2+b^2 := by
  cases y <;> simp [rot] <;> linear_combination (a^2 + b^2) * u

def observedAt (c s : ℝ) : Readout :=
  fun x y a b => wave p q (h * (A x a false * rot c s y b false))
    (h * (A x a true * rot c s y b true))

variable (hp : energy p = 1) (hq : energy q = 1)
include hp hq

theorem fixed : observedAt p q (4/5) (3/5) = visible (visibility p q) := by
  funext x y a b
  rw [observedAt, expansion, hp, hq, visible, intensity, path_sum, incoherent]
  have rotB (i : Bool) : rot (4/5) (3/5) y b i = B y b i := rfl
  rw [rotB, rotB]
  ring

/-- A common table for those four settings exists exactly when at least
an eighth of the power goes to the unwanted port in the other experiment. -/
theorem eighth (hv : 0 ≤ visibility p q) :
    HasJoint (observedAt p q (4/5) (3/5)) ↔ 1/8 ≤ dark p q := by
  rw [fixed p q hp hq, visibility_threshold _ hv, (law p q hp hq).1]
  constructor <;> intro h' <;> linarith

theorem signature (c s : ℝ) :
    statistic (observedAt p q c s) = 2*(c^2-s^2)+4*visibility p q*c*s := by
  simp only [statistic,chsh,corr,observedAt,expansion,hp,hq]
  simp [A,H,rot]
  ring_nf
  rw [show h^4 = 1/4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, h_sq]; norm_num, h_sq]
  ring

/-- The bound concerns this family of analysers only. -/
theorem envelope (c s : ℝ) (u : c^2+s^2=1) :
    statistic (observedAt p q c s)^2 ≤ 4*(1 + visibility p q ^ 2) := by
  rw [signature p q hp hq]
  have k := sq_nonneg ((c^2-s^2)*visibility p q - 2*c*s)
  have e : (c^2+s^2)^2 = 1 := by rw [u]; norm_num
  linear_combination 4 * k + 4 * (1 + visibility p q ^ 2) * e

omit hp hq in
theorem rational_tilt (v : ℝ) (lo : 0 < v) (hi : v ≤ 1) :
    ∃ c s : ℝ, c^2+s^2=1 ∧ 2 < 2*(c^2-s^2)+4*v*c*s := by
  let t := v/4
  have ht : 0 < t := by unfold t; positivity
  have hb : t ≤ 1/4 := by unfold t; linarith
  have hd : 0 < 1+t^2 := by positivity
  let c := (1-t^2)/(1+t^2)
  let s := 2*t/(1+t^2)
  have u : c^2+s^2=1 := by
    unfold c s
    field_simp
    ring
  have a : 0 < s := by unfold s; positivity
  have b : 0 < v*c - s := by
    unfold c s
    rw [← mul_div_assoc, ← sub_div]
    apply div_pos _ hd
    have e : v = 4*t := by unfold t; ring
    rw [e]
    have h₁ : 0 < 2 - 4*t^2 := by nlinarith
    convert mul_pos ht h₁ using 1
    ring
  refine ⟨c,s,u,?_⟩
  linarith [mul_pos a b]

/-- Even when fixed settings admit a table, a smaller tilt may exclude one. -/
theorem retuned (hv : 0 < visibility p q) :
    ∃ c s : ℝ, c^2+s^2=1 ∧ ¬ HasJoint (observedAt p q c s) := by
  obtain ⟨c,s,u,hc⟩ := rational_tilt _ hv (interval p q hp hq).2
  refine ⟨c,s,u,fun htab => ?_⟩
  have b := (abs_le.mp (joint_bound htab)).2
  rw [signature p q hp hq] at b
  exact (not_le.mpr hc) b

theorem overlap_zero (hv : visibility p q = 0) (c s : ℝ) (u : c^2+s^2=1) :
    |statistic (observedAt p q c s)| ≤ 2 := by
  rw [signature p q hp hq, hv, abs_le]
  constructor <;> nlinarith [sq_nonneg c, sq_nonneg s]

#print axioms fixed
#print axioms eighth
#print axioms signature
#print axioms envelope
#print axioms retuned
#print axioms overlap_zero
end Echo.Retune
