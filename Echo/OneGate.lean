import Echo.Device
import Echo.FiniteMenu
import Mathlib.Tactic.FieldSimp

/-!
# One balanced mixer suffices with a silent blank

The first input ranges over every real pair and the second over the entire
imaginary axis, including zero. Thus the same fixed device can test both
scaling and a parallelogram identity on an axis. The order premise applies
to the nonnegative real axis. No arbitrary phase or third-divider test
is assumed.
-/

noncomputable section
namespace Echo.OneGate
open Echo.Carrier Echo.Device Echo.FiniteMenu

def Tests (F : Mode → ℝ) : Prop :=
  (∀ z, 0 ≤ F z) ∧ F (1,0) = 1 ∧ AxisOrder F ∧ (∀ z, F (J z) = F z) ∧
    F (0,0) = 0 ∧ Balanced F

/-- Unscaled identity obtained by also testing the blank second input. -/
theorem ports {F : Mode → ℝ} (blank : F (0,0) = 0) (mix : Balanced F)
    (a b c : ℝ) :
    F (a,b+c) + F (a,b-c) = 2 * F (a,b) + 2 * F (0,c) := by
  have half (z : Mode) : 2 * F (r • z) = F z := by
    have m := mix z 0
    rw [blank, show ((0,0) : Mode) = 0 from rfl, add_zero, sub_zero, add_zero] at m
    linarith
  have m := mix (a,b) c
  have l := half ((a,b)+(0,c))
  have h := half ((a,b)-(0,c))
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero] at m l h
  linarith

def Parallelogram (f : ℝ → ℝ) : Prop :=
  ∀ b c, f (b+c) + f (b-c) = 2 * f b + 2 * f c

variable {f : ℝ → ℝ}

/-- Keep two consecutive multiples in the induction invariant. -/
theorem nat_scale (zero : f 0 = 0) (law : Parallelogram f) (x : ℝ) (n : ℕ) :
    f (n*x) = (n : ℝ)^2 * f x := by
  suffices f (n*x) = (n : ℝ)^2 * f x ∧
      f (((n : ℝ)+1)*x) = ((n : ℝ)+1)^2 * f x from this.1
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    refine ⟨ih.2, ?_⟩
    have step := law (((n : ℝ)+1)*x) x
    rw [show ((n : ℝ)+1)*x+x = ((n : ℝ)+1+1)*x by ring,
      show ((n : ℝ)+1)*x-x = n*x by ring, ih.1, ih.2] at step
    linear_combination step

theorem even_axis (zero : f 0 = 0) (law : Parallelogram f) (x : ℝ) : f (-x) = f x := by
  have e := law 0 x
  rw [zero, zero_add, zero_sub] at e
  linarith

theorem rational (zero : f 0 = 0) (unit : f 1 = 1) (law : Parallelogram f)
    (q : ℚ) : f (q : ℝ) = (q : ℝ)^2 := by
  have nat (k : ℕ) : f (k : ℝ) = (k : ℝ)^2 := by
    simpa [unit] using nat_scale zero law 1 k
  have integer (k : ℤ) : f (k : ℝ) = (k : ℝ)^2 := by
    cases k with
    | ofNat m => simpa using nat m
    | negSucc m =>
      rw [Int.negSucc_eq, ← Nat.cast_succ, Int.cast_neg, Int.cast_natCast, even_axis zero law, neg_sq]
      exact nat _
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have clear : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def]
    field_simp
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw [← nat_scale zero law, ← mul_pow, clear, integer]

/-- The square root of the reading fixes nonnegative rationals. Monotonicity
then fixes every nonnegative real. The axis is even. -/
theorem ordered_square (zero : f 0 = 0) (unit : f 1 = 1) (law : Parallelogram f)
    (order : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f b) (x : ℝ) : f x = x^2 := by
  have pos (a : ℝ) (ha : 0 ≤ a) : f a = a^2 := by
    have rat (q : ℚ) (hq : 0 ≤ (q : ℝ)) : Real.sqrt (f q) = q := by
      rw [rational zero unit law, Real.sqrt_sq hq]
    have fixed : Real.sqrt (f a) = a := by
      rcases lt_trichotomy (Real.sqrt (f a)) a with lt | eq | gt
      · obtain ⟨q, hq, qa⟩ := exists_rat_btwn lt
        have h0 := (Real.sqrt_nonneg _).trans hq.le
        have h := Real.sqrt_le_sqrt (order q a h0 qa.le)
        rw [rat q h0] at h
        exact (not_le.mpr hq h).elim
      · exact eq
      · obtain ⟨q, aq, hq⟩ := exists_rat_btwn gt
        have h := Real.sqrt_le_sqrt (order a q ha aq.le)
        rw [rat q (ha.trans aq.le)] at h
        exact (not_le.mpr hq h).elim
    have nn := order 0 a le_rfl ha
    rw [zero] at nn
    exact (Real.sq_sqrt nn).symm.trans (congrArg (fun t : ℝ => t^2) fixed)
  rcases le_total 0 x with hx | hx
  · exact pos x hx
  · simpa [even_axis zero law] using pos (-x) (neg_nonneg.mpr hx)

theorem axis {F : Mode → ℝ} (unit : F (1,0) = 1) (order : AxisOrder F)
    (tick : ∀ z, F (J z) = F z) (blank : F (0,0) = 0) (mix : Balanced F)
    (x : ℝ) : F (x,0) = x^2 := by
  have sw (a : ℝ) : F (0,a) = F (a,0) := by simpa [J] using tick (a,0)
  have law : Parallelogram (fun a => F (a,0)) := by
    intro b c
    simpa only [sw] using ports blank mix 0 b c
  exact ordered_square blank unit law order x

/-- The two-input balanced test and the other declared assumptions suffice.
The reverse implication checks that the power rule passes every test. -/
theorem one_gate (F : Mode → ℝ) : Tests F ↔ F = power := by
  constructor
  · rintro ⟨nn, unit, order, tick, blank, mix⟩
    funext ⟨a,b⟩
    exact Coherence.square (fun x y => F (x,y)) (fun _ _ => nn _)
      (axis unit order tick blank mix) (fun x y => tick (x,y)) (ports blank mix) a b
  · rintro rfl
    refine ⟨power_nonneg, power_unit, ?_, ?_, by simp [power], ?_⟩
    · intro a b ha hab
      simp [power]
      nlinarith
    · intro z
      simp [J, power, add_comm]
    · intro z c
      rw [power_scalar, power_scalar, r_sq]
      simp [power]
      ring

/-- Even the single-input test at zero of the half divider supplies silence.
All amplitudes are still needed for the two-input law. -/
theorem half_and_mix {F : Mode → ℝ} (nn : ∀ z, 0 ≤ F z) (unit : F (1,0) = 1)
    (order : AxisOrder F) (tick : ∀ z, F (J z) = F z)
    (half : Divides F (1/2)) (mix : Balanced F) : F = power := by
  have e := half 0 le_rfl
  simp only [mul_zero] at e
  exact (one_gate F).mp ⟨nn, unit, order, tick, by linarith, mix⟩

/-- The monotone dyadic counterexample for a single occupied input fails the
two-input balance law of the very same gate. -/
theorem dyadic_control :
    Divides equalResponse (1/2) ∧ ¬ Balanced equalResponse := by
  obtain ⟨unit, _, order, half, _, diff⟩ := wrong_setting
  have tick (z : Mode) : equalResponse (J z) = equalResponse z := by
    simp [equalResponse, power, J, add_comm]
  exact ⟨half, fun mix =>
    diff (half_and_mix equal_insufficient.1 unit order tick half mix)⟩

/-- Every test except the silent blank accepts the constant unit reader. -/
theorem constant_control :
    ∃ F : Mode → ℝ, (∀ z, 0 ≤ F z) ∧ F (1,0) = 1 ∧ AxisOrder F ∧
      (∀ z, F (J z) = F z) ∧ Balanced F ∧ F (0,0) ≠ 0 ∧ F ≠ power := by
  refine ⟨fun _ => 1, fun _ => zero_le_one, rfl, fun _ _ _ _ => le_rfl,
    fun _ => rfl, fun _ _ => rfl, one_ne_zero, ?_⟩
  intro e
  have h := congrFun e (0,0)
  norm_num [power] at h

#print axioms ports
#print axioms nat_scale
#print axioms rational
#print axioms ordered_square
#print axioms axis
#print axioms one_gate
#print axioms half_and_mix
#print axioms dyadic_control
#print axioms constant_control
end Echo.OneGate
