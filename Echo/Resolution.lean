import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A sharp nearest-even threshold for scaled correlations

Round the two nonnegative correlation magnitudes after multiplying by the
positive even integer L. Rounding a number exactly halfway between integers
selects the even integer. The analytic variables x and y lie on the first
quadrant of a circle of radius L. The two readings are x and v*y.
-/

noncomputable section
namespace Echo.Resolution

/-- Characterize a nearest integer with ties to even. -/
def Nearest (x : ℝ) (j : ℤ) : Prop :=
  (j : ℝ) - 1/2 ≤ x ∧ x ≤ (j : ℝ) + 1/2 ∧
    (x = (j : ℝ) - 1/2 ∨ x = (j : ℝ) + 1/2 → Even j)

theorem exists_nearest (x : ℝ) : ∃ j, Nearest x j := by
  let j := ⌊x⌋
  have lo : (j : ℝ) ≤ x := Int.floor_le _
  have hi : x < (j : ℝ) + 1 := Int.lt_floor_add_one _
  rcases lt_trichotomy x ((j : ℝ) + 1/2) with h | h | h
  · refine ⟨j, by linarith, h.le, ?_⟩
    rintro (e | e) <;> exfalso <;> linarith
  · by_cases he : Even j
    · exact ⟨j, by linarith, h.le, fun _ => he⟩
    · have hn : Even (j+1) := by
        rw [Int.even_iff] at he ⊢
        omega
      exact ⟨j+1, by push_cast; linarith, by push_cast; linarith, fun _ => hn⟩
  · refine ⟨j+1, by push_cast; linarith, by push_cast; linarith, ?_⟩
    rintro (e | e) <;> push_cast at e <;> exfalso <;> linarith

/-- At or below the cutoff, crossing both complementary half-integer
thresholds weakly forces equality at both. -/
theorem rigid {d j x y v : ℝ} (hd : 1 ≤ d) (hj : 0 ≤ j) (top : j ≤ d - 1/2)
    (circle : x^2 + y^2 = d^2) (cap : (4*d-1)*v^2 ≤ 1)
    (ha : j ≤ x) (hb : d-j ≤ v*y) : x = j ∧ v*y = d-j := by
  have hk : 0 < 4*d-1 := by linarith
  have hz : 0 ≤ d-j := by linarith
  have hgap : 0 ≤ 2*d*(d-j)*(2*(d-j)-1) :=
    mul_nonneg (mul_nonneg (by linarith) hz) (by linarith)
  have h₁ : d^2 - j^2 ≤ (4*d-1)*(d-j)^2 := by nlinarith only [hgap]
  have h₂ := pow_le_pow_left₀ hz hb 2
  have h₃ := mul_le_mul_of_nonneg_left h₂ hk.le
  have h₄ : (4*d-1)*(v*y)^2 ≤ y^2 := by
    rw [mul_pow, ← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right cap (sq_nonneg y)
  have h₅ := pow_le_pow_left₀ hj ha 2
  have hx : x^2 = j^2 := by linarith
  have hy : (v*y)^2 = (d-j)^2 := by
    apply le_antisymm _ h₂
    apply le_of_mul_le_mul_left _ hk
    linarith
  exact ⟨(sq_eq_sq₀ (hj.trans ha) hj).mp hx, (sq_eq_sq₀ (hz.trans hb) hz).mp hy⟩

def Safe (L : ℤ) (v : ℝ) : Prop :=
  ∀ (x y : ℝ) (A B : ℤ), 0 ≤ x → 0 ≤ y → x^2+y^2 = (L : ℝ)^2 →
    Nearest x A → Nearest (v*y) B → A+B ≤ L

theorem round_upper {x : ℝ} {j L : ℤ} (rx : Nearest x j) (hx : x ≤ L) : j ≤ L := by
  have e : (j : ℝ) < (L : ℝ) + 1 := by linarith [rx.1]
  have ei : j < L + 1 := by exact_mod_cast e
  omega

theorem below {L : ℤ} (hL : 1 ≤ L) (he : Even L) {v : ℝ} (hv : v ≤ 1)
    (cap : (4*(L : ℝ)-1)*v^2 ≤ 1) : Safe L v := by
  intro x y A B hx hy hc ra rb
  have hd : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have xa : x ≤ L := by nlinarith [sq_nonneg y]
  have yb : y ≤ L := by nlinarith [sq_nonneg x]
  have vy : v*y ≤ L := (mul_le_of_le_one_left hy hv).trans yb
  have ua := round_upper ra xa
  have ub := round_upper rb vy
  by_contra fail
  have a1 : 1 ≤ A := by omega
  have a₁ : (1 : ℝ) ≤ A := by exact_mod_cast a1
  have a₂ : (A : ℝ) ≤ L := by exact_mod_cast ua
  have ab : L+1 ≤ A+B := by omega
  have cast : (L : ℝ)+1 ≤ (A : ℝ)+B := by exact_mod_cast ab
  have first : 0 ≤ (A : ℝ)-1/2 := by linarith
  obtain ⟨ea, eb⟩ := rigid hd first (by linarith) hc cap ra.1 (by linarith [rb.1])
  have tie : v*y = (B : ℝ)-1/2 := by linarith [rb.1]
  have sum : (A : ℝ)+B = (L : ℝ)+1 := by linarith
  have si : A+B = L+1 := by exact_mod_cast sum
  have pa := ra.2.2 (Or.inl ea)
  have pb := rb.2.2 (Or.inl tie)
  rw [Int.even_iff] at pa pb he
  omega

/-- The endpoint of the highest cell is sufficient. Its left tie rounds
to L itself, while the second coordinate strictly exceeds a half. -/
theorem above {L : ℤ} (hL : 1 ≤ L) (he : Even L) {v : ℝ} (hv : 0 ≤ v)
    (gap : 1 < (4*(L : ℝ)-1)*v^2) : ¬ Safe L v := by
  intro safe
  have hd : (1 : ℝ) ≤ L := by exact_mod_cast hL
  let x := (L : ℝ) - 1/2
  let y := Real.sqrt ((L : ℝ) - 1/4)
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have ey : y^2 = (L : ℝ) - 1/4 := Real.sq_sqrt (by linarith)
  have circle : x^2+y^2 = (L : ℝ)^2 := by unfold x; rw [ey]; ring
  have vy : 1/2 < v*y := by
    have hsq : (1/2 : ℝ)^2 < (v*y)^2 := by rw [mul_pow, ey]; nlinarith only [gap]
    nlinarith [mul_nonneg hv hy]
  have rx : Nearest x L := ⟨le_rfl, by unfold x; linarith, fun _ => he⟩
  obtain ⟨B, rb⟩ := exists_nearest (v*y)
  have bad := safe x y L B hx hy circle rx rb
  have bp : 0 < (B : ℝ) := by linarith [rb.2.1]
  have pos : 0 < B := by exact_mod_cast bp
  omega

theorem sharp {L : ℤ} (hL : 1 ≤ L) (he : Even L) {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 1) :
    Safe L v ↔ (4*(L : ℝ)-1)*v^2 ≤ 1 := by
  constructor
  · intro safe
    exact le_of_not_gt fun gap => above hL he lo gap safe
  · exact below hL he hi

#print axioms exists_nearest
#print axioms rigid
#print axioms below
#print axioms above
#print axioms sharp
end Echo.Resolution
