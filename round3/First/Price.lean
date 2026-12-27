import First.Local
import First.Cost

/-! Compose finite interpolation with its cost. No instantiation of the
    floating-point seed is treated as exact. The three supplied readings
    here are Fourier moments of the primordial seed in fractional units. -/
noncomputable section
namespace First.Price
open First.Local First.Cost
open scoped ComplexConjugate

def axial (m : ℕ) : Mode := ![(m:ℤ),0,0]

def spacing : ℝ := 1 / 10^13

abbrev Label := Fin 356636

theorem axial_identity (w : Label → ℝ) (m : ℕ) :
    coefficient spacing w (axial m) =
      moment Finset.univ (fun j => (w j : ℂ)) (fun j => (j : ℝ) * spacing) m := by
  unfold coefficient moment
  refine Finset.sum_congr rfl ?_
  intro j _
  have h : dot (axial m) (site spacing j) = (m:ℝ) * ((j : ℝ) * spacing) := by
    simp [dot, axial, site, direction, Fin.sum_univ_succ]
  rw [h, phase_multiple]
  rfl

theorem price (w : Label → ℝ) {a b c : ℂ} (hd : 55 / 100000000 ≤ ‖a - 2*b + c‖)
    (ha : ‖a - coefficient spacing w (axial 1)‖ ≤ 1 / 100000000)
    (hb : ‖b - coefficient spacing w (axial 2)‖ ≤ 1 / 100000000)
    (hc : ‖c - coefficient spacing w (axial 3)‖ ≤ 1 / 100000000) :
    10000000 < ∑ j, |w j| := by
  rw [axial_identity] at ha hb hc
  have hx (j : Label) (_ : j ∈ Finset.univ) :
      |(j:ℝ) * spacing| ≤ 356635 / 10000000000000 := by
    have hn : (j:ℕ) ≤ 356635 := Nat.le_of_lt_succ j.isLt
    have hh : (j:ℝ) ≤ 356635 := by exact_mod_cast hn
    unfold spacing
    rw [abs_of_nonneg (by positivity)]
    linarith
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    stable_line_cost Finset.univ (fun j => (w j : ℂ)) (fun j => (j:ℝ) * spacing) hx hd ha hb hc

theorem possible_but_large (k : Label → Mode) (A : Label → ℂ)
    (hk : Function.Injective k) (hc : ∀ i, InCube (k i))
    (partner : Label → Label) (hp : ∀ i, k (partner i) = -k i)
    (ha : ∀ i, A (partner i) = conj (A i))
    (i j l : Label) (hi : k i = axial 1) (hj : k j = axial 2) (hl : k l = axial 3)
    (hz : 55 / 100000000 ≤ ‖A i - 2 * A j + A l‖) :
    (∀ n : Label, extent (site spacing n) < 1 / 1000) ∧
    (∃ w : Label → ℝ, ∀ m, coefficient spacing w (k m) = A m) ∧
    ∀ w : Label → ℝ, (∀ m, coefficient spacing w (k m) = A m) →
        10000000 < ∑ n, |w n| := by
  have h := echo_local k A hk hc partner hp ha
  refine ⟨h.1, h.2, ?_⟩
  intro w hw
  apply price w hz
  · rw [← hi, hw, sub_self, norm_zero]; norm_num
  · rw [← hj, hw, sub_self, norm_zero]; norm_num
  · rw [← hl, hw, sub_self, norm_zero]; norm_num

#print axioms axial_identity
#print axioms price
#print axioms possible_but_large
end First.Price
