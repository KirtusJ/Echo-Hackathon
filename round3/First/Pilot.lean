import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
An exact real action on a pilot and a bank of planar rotors at one address.
The variable h advances the auxiliary angle. Seconds require a separate
calibration on a chosen leg. There is no external step counter in the state.
-/

noncomputable section
namespace First.Pilot
open Real

/-- Sine coordinate first, cosine coordinate second. Radii are unrestricted. -/
abbrev Rotor := ℝ × ℝ

def turn (h : ℝ) (z : Rotor) : Rotor :=
  (z.1 * cos h + z.2 * sin h, z.2 * cos h - z.1 * sin h)

@[simp] theorem turn_zero (z : Rotor) : turn 0 z = z := by
  simp [turn]

theorem turn_add (a b : ℝ) (z : Rotor) :
    turn b (turn a z) = turn (a + b) z := by
  apply Prod.ext <;> simp only [turn, sin_add, cos_add] <;> ring

def radiusSq (z : Rotor) : ℝ := z.1 ^ 2 + z.2 ^ 2

@[simp] theorem turn_preserves (h : ℝ) (z : Rotor) :
    radiusSq (turn h z) = radiusSq z := by
  unfold radiusSq turn
  dsimp only
  linear_combination (z.1 ^ 2 + z.2 ^ 2) * sin_sq_add_cos_sq h

variable {ι : Type*}

/-- One pilot (u,v) and one rotor per mode. The index type can be empty. -/
abbrev State (ι : Type*) := Rotor × (ι → Rotor)

/-- The frequencies and step are fixed parameters of a single transition. -/
def step (ω : ι → ℝ) (h : ℝ) (x : State ι) : State ι :=
  let p := turn h x.1
  (p, fun i => turn (ω i * (p.1 - x.1.1)) (x.2 i))

variable (ω : ι → ℝ)

@[simp] theorem step_zero (x : State ι) : step ω 0 x = x := by
  simp [step]

theorem step_preserves (h : ℝ) (x : State ι) :
    radiusSq (step ω h x).1 = radiusSq x.1 ∧
    ∀ i, radiusSq ((step ω h x).2 i) = radiusSq (x.2 i) := by
  simp [step]

/-- The two modal angles telescope even when the pilot reverses direction. -/
theorem step_add (a b : ℝ) (x : State ι) :
    step ω b (step ω a x) = step ω (a + b) x := by
  apply Prod.ext
  · exact turn_add a b x.1
  · funext i
    simp only [step, turn_add]
    congr 1
    ring

def reversible (h : ℝ) : State ι ≃ State ι where
  toFun := step ω h
  invFun := step ω (-h)
  left_inv x := by rw [step_add, add_neg_cancel, step_zero]
  right_inv x := by rw [step_add, neg_add_cancel, step_zero]

theorem iterate_step (h : ℝ) (n : ℕ) (x : State ι) :
    (step ω h)^[n] x = step ω (n * h) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, step_add, Nat.cast_succ, add_mul, one_mul]

/-- Componentwise derivative in the auxiliary parameter, valid even for
    a zero-amplitude rotor and without a topology on the index set. -/
def Turning (r : ℝ → Rotor) (s speed : ℝ) : Prop :=
  HasDerivAt (fun a => (r a).1) (speed * (r s).2) s ∧
  HasDerivAt (fun a => (r a).2) (-(speed * (r s).1)) s

theorem turn_derivative {f : ℝ → ℝ} {s speed : ℝ}
    (hf : HasDerivAt f speed s) (z : Rotor) :
    Turning (fun a => turn (f a) z) s speed := by
  constructor
  · convert (hf.cos.const_mul z.1).add (hf.sin.const_mul z.2) using 1
    simp only [turn]
    ring
  · convert (hf.cos.const_mul z.2).sub (hf.sin.const_mul z.1) using 1
    simp only [turn]
    ring

/-- On every orbit the pilot has unit angular speed, and mode i turns
    at ωᵢ v. Neither right-hand side needs an external time schedule. -/
theorem autonomous_ode (x : State ι) (s : ℝ) :
    Turning (fun a => (step ω a x).1) s 1 ∧
    ∀ i, Turning (fun a => (step ω a x).2 i) s (ω i * (step ω s x).1.2) := by
  have hp : Turning (fun a => (step ω a x).1) s 1 :=
    turn_derivative (hasDerivAt_id' s) x.1
  refine ⟨hp, fun i => ?_⟩
  have hu : HasDerivAt (fun a => (step ω a x).1.1) (step ω s x).1.2 s := by
    simpa only [one_mul] using hp.1
  exact turn_derivative ((hu.sub_const x.1.1).const_mul (ω i)) (x.2 i)

/-- The apparent mode dynamics can be removed by a change of coordinates.
    The initial modal data survive unchanged in these coordinates. -/
def untwist (x : State ι) : ι → Rotor :=
  fun i => turn (-(ω i * x.1.1)) (x.2 i)

theorem untwist_step (h : ℝ) (x : State ι) :
    untwist ω (step ω h x) = untwist ω x := by
  funext i
  simp only [untwist, step, turn_add]
  congr 1
  ring

/-- A bijective coordinate change separates the pilot from constant data. -/
def coordinates : State ι ≃ State ι where
  toFun x := (x.1, untwist ω x)
  invFun y := (y.1, fun i => turn (ω i * y.1.1) (y.2 i))
  left_inv x := by simp [untwist, turn_add]
  right_inv y := by
    apply Prod.ext
    · rfl
    · funext i
      simp [untwist, turn_add]

theorem conjugate (h : ℝ) (x : State ι) :
    coordinates ω (step ω h x) =
      (turn h (coordinates ω x).1, (coordinates ω x).2) :=
  Prod.ext rfl (untwist_step ω h x)

theorem full_turn (x : State ι) : step ω (2 * π) x = x := by
  have hp : turn (2 * π) x.1 = x.1 := by simp [turn]
  simp [step, hp]

/-- Exact classification of returns, excluding the stationary zero pilot. -/
theorem return_iff (h : ℝ) (x : State ι) (hx : radiusSq x.1 ≠ 0) :
    step ω h x = x ↔ ∃ k : ℤ, (k : ℝ) * (2 * π) = h := by
  rw [← cos_eq_one_iff]
  constructor
  · intro e
    have eu : x.1.1 * cos h + x.1.2 * sin h = x.1.1 :=
      congrArg (fun y : State ι => y.1.1) e
    have ev : x.1.2 * cos h - x.1.1 * sin h = x.1.2 :=
      congrArg (fun y : State ι => y.1.2) e
    apply mul_left_cancel₀ hx
    unfold radiusSq
    linear_combination x.1.1 * eu + x.1.2 * ev
  · intro hc
    have hs : sin h = 0 := sin_eq_zero_iff_cos_eq.mpr (Or.inl hc)
    have hp : turn h x.1 = x.1 := by simp [turn, hs, hc]
    simp [step, hp]

/-- A periodic real flow need not return after a specified number of ticks. -/
theorem discrete_return_iff (h : ℝ) (n : ℕ) (x : State ι) (hx : radiusSq x.1 ≠ 0) :
    (step ω h)^[n] x = x ↔ ∃ k : ℤ, (k : ℝ) * (2 * π) = n * h := by
  rw [iterate_step, return_iff ω _ _ hx]

/-- A starting direction fixes the phase of the pilot. -/
def launch (z : ι → Rotor) : State ι := ((0, 1), z)

theorem orbit (z : ι → Rotor) (s : ℝ) :
    step ω s (launch z) = ((sin s, cos s), fun i => turn (ω i * sin s) (z i)) := by
  simp [step, launch, turn]

theorem unit_bank (s : ℝ) (i : ι) :
    (step ω s (launch (fun _ => (0, 1)))).2 i =
      (sin (ω i * sin s), cos (ω i * sin s)) := by
  simp [orbit, turn]

/-- Dropping the pilot's cosine coordinate retains every mode and u. -/
def visible (x : State ι) : ℝ × (ι → Rotor) := (x.1.1, x.2)

theorem reflected (z : ι → Rotor) (s : ℝ) :
    visible (step ω (π - s) (launch z)) = visible (step ω s (launch z)) := by
  simp [visible, orbit, sin_pi_sub]

theorem half_reset_fails (z : ι → Rotor) :
    visible (step ω π (launch z)) = visible (launch z) ∧
    step ω π (launch z) ≠ launch z := by
  constructor
  · simp [visible, orbit, launch, step, turn]
  · intro e
    have ev := congrArg (fun y : State ι => y.1.2) e
    norm_num [step, turn, launch] at ev

/-- Exactly the half-turn multiples permit an update on the projected
    coordinates for a whole launch orbit. A different encoding or history
    could retain the missing direction. -/
theorem projected_step_iff (z : ι → Rotor) (h : ℝ) :
    (∃ F : (ℝ × (ι → Rotor)) → (ℝ × (ι → Rotor)), ∀ s : ℝ,
      F (visible (step ω s (launch z))) =
        visible (step ω h (step ω s (launch z)))) ↔
      ∃ k : ℤ, (k : ℝ) * π = h := by
  rw [← sin_eq_zero_iff]
  constructor
  · rintro ⟨F, hf⟩
    have e := hf π
    rw [(half_reset_fails ω z).1, ← step_zero ω (launch z), hf 0,
      step_zero, step_add] at e
    have eu := congrArg Prod.fst e
    simp [visible, orbit, sin_add] at eu
    linarith
  · intro hs
    refine ⟨fun y => (y.1 * cos h,
      fun i => turn (ω i * (y.1 * cos h - y.1)) (y.2 i)), ?_⟩
    intro s
    simp [visible, step, turn, hs]

/-- A dimensionless squared reading. Its interpretation as t/(1 second)
    on [0, π/2] is an input to the model. -/
def reading (x : State ι) : ℝ := x.1.1 ^ 2

theorem reading_rate (z : ι → Rotor) (s : ℝ) :
    HasDerivAt (fun a => reading (step ω a (launch z))) (2 * sin s * cos s) s := by
  simpa [reading, orbit] using (Real.hasDerivAt_sin s).pow 2

theorem calibrated_leg (z : ι → Rotor) :
    StrictMonoOn (fun s => reading (step ω s (launch z))) (Set.Icc 0 (π / 2)) ∧
    reading (launch z) = 0 ∧ reading (step ω (π / 2) (launch z)) = 1 := by
  refine ⟨?_, by simp [reading, launch], by simp [reading, orbit]⟩
  intro a ha b hb hab
  have h := strictMonoOn_sin
    (show a ∈ Set.Icc (-(π / 2)) (π / 2) from ⟨by linarith [ha.1, pi_pos], ha.2⟩)
    (show b ∈ Set.Icc (-(π / 2)) (π / 2) from ⟨by linarith [hb.1, pi_pos], hb.2⟩) hab
  have hz := sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2, pi_pos])
  simp only [reading, orbit]
  nlinarith

/-- The calibrated leg attains each target in [0,1] exactly once. -/
theorem unique_phase (z : ι → Rotor) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃! s, s ∈ Set.Icc 0 (π / 2) ∧ reading (step ω s (launch z)) = t := by
  obtain ⟨hmono, h0, h1⟩ := calibrated_leg ω z
  have hc : ContinuousOn (fun s => reading (step ω s (launch z))) (Set.Icc 0 (π / 2)) := by
    simp only [reading, orbit]
    exact (Real.continuous_sin.pow 2).continuousOn
  have hr := intermediate_value_Icc (show 0 ≤ π / 2 by linarith [pi_pos]) hc
  simp only [step_zero, h0, h1] at hr
  obtain ⟨s, hs, he⟩ := hr ht
  refine ⟨s, ⟨hs, he⟩, fun a ha => ?_⟩
  exact hmono.injOn ha.1 hs (ha.2.trans he.symm)

/-- Even on one launch orbit, no state-only readout of u and all modes
    predicts the next squared clock at every phase. Both test phases lie
    on the nonnegative-u half of the orbit, including the reflected leg. -/
theorem no_visible_predictor (z : ι → Rotor) :
    ¬ ∃ f : (ℝ × (ι → Rotor)) → ℝ, ∀ s ∈ Set.Icc 0 (π - π / 4),
      f (visible (step ω s (launch z))) =
      reading (step ω (π / 4) (step ω s (launch z))) := by
  rintro ⟨f, hf⟩
  have a := hf (π / 4) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have b := hf (π - π / 4) ⟨by linarith [pi_pos], le_rfl⟩
  rw [reflected, a, step_add, step_add, show π / 4 + π / 4 = π / 2 by ring,
      sub_add_cancel] at b
  simp [reading, orbit] at b

#print axioms step_preserves
#print axioms step_add
#print axioms reversible
#print axioms iterate_step
#print axioms autonomous_ode
#print axioms untwist_step
#print axioms conjugate
#print axioms full_turn
#print axioms return_iff
#print axioms discrete_return_iff
#print axioms unit_bank
#print axioms half_reset_fails
#print axioms projected_step_iff
#print axioms reading_rate
#print axioms calibrated_leg
#print axioms unique_phase
#print axioms no_visible_predictor

end First.Pilot
