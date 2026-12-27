import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.ENNReal.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

noncomputable section
namespace Echo.Scatter
open scoped ENNReal
open Finset

/-!
# ECHO IV · A lossless scattering law on an assigned triangular lattice

The coordinates and port order are hypotheses of the fiction. Values are
real amplitudes. In particular this statement concerns no machine format.
A port records the direction of travel of its incoming amplitude.
-/

abbrev Vertex := ℤ × ℤ
abbrev Dir := Fin 6
abbrev Fan := Dir → ℝ
abbrev Field := Vertex → Fan

def edge (d : Dir) : Vertex :=
  match d.val with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | _ => (1, -1)

def flipDir (d : Dir) : Dir := d + 3

theorem flip_twice : ∀ d, flipDir (flipDir d) = d := by decide
theorem edge_flip : ∀ d, edge (flipDir d) = -edge d := by decide

def opposite : Dir ≃ Dir :=
  ⟨flipDir, flipDir, flip_twice, flip_twice⟩

def charge (a : Fan) := ∑ d, a d
def power (a : Fan) := ∑ d, (a d)^2
def mixer (c : ℝ) (a : Fan) (d : Dir) := c * charge a - a (flipDir d)
def coin : Fan → Fan := mixer (1/3)

/-- The actual normalization employed in the signal rule. -/
theorem coin_rule (a : Fan) (d : Dir) :
    coin a d = (∑ i, a i) / 3 - a (flipDir d) := by
  unfold coin mixer charge
  ring

theorem flip_sum (f : Fan) : (∑ d, f (flipDir d)) = ∑ d, f d :=
  opposite.sum_comp f

theorem charge_mixer (c : ℝ) (a : Fan) :
    charge (mixer c a) = (6 * c - 1) * charge a := by
  change (∑ d, (c * charge a - a (flipDir d))) = _
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, flip_sum, card_univ, Fintype.card_fin]
  unfold charge
  norm_num
  ring

theorem power_mixer (c : ℝ) (a : Fan) :
    power (mixer c a) = power a + (6*c^2 - 2*c) * charge a ^ 2 := by
  unfold power
  simp only [mixer, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin]
  rw [← mul_sum, flip_sum a, flip_sum (fun d => a d ^ 2)]
  unfold charge
  norm_num
  ring

@[simp] theorem charge_coin (a : Fan) : charge (coin a) = charge a := by
  rw [coin, charge_mixer]
  ring

@[simp] theorem power_coin (a : Fan) : power (coin a) = power a := by
  rw [coin, power_mixer]
  ring

@[simp] theorem coin_twice (a : Fan) : coin (coin a) = a := by
  funext d
  rw [coin_rule, coin_rule, flip_twice]
  change charge (coin a) / 3 - (charge a / 3 - a d) = a d
  rw [charge_coin]
  ring

/-- The signed sum fixes the coefficient in this family. -/
theorem charge_iff (c : ℝ) :
    (∀ a, charge (mixer c a) = charge a) ↔ c = 1/3 := by
  constructor
  · intro h
    have hu := h (fun _ => 1)
    rw [charge_mixer] at hu
    norm_num [charge] at hu
    linarith
  · rintro rfl
    exact charge_coin

/-- Power alone also permits a negatively reflected wave with zero transmission. -/
theorem power_iff (c : ℝ) :
    (∀ a, power (mixer c a) = power a) ↔ c = 0 ∨ c = 1/3 := by
  constructor
  · intro h
    have hu := h (fun _ => 1)
    rw [power_mixer, add_eq_left] at hu
    norm_num [charge] at hu
    have h0 : c * (c - 1/3) = 0 := by linarith
    exact (mul_eq_zero.mp h0).imp_right sub_eq_zero.mp
  · rintro (rfl | rfl) a
    · simp [power_mixer]
    · exact power_coin a

/-- Every odd directional moment of amplitude survives scattering. -/
theorem odd_moment (a w : Fan) (h : ∀ d, w (flipDir d) = -w d) :
    ∑ d, w d * coin a d = ∑ d, w d * a d := by
  have hw : ∑ d, w d = 0 := by
    have t := flip_sum w
    simp only [h, sum_neg_distrib] at t
    linarith
  have hp := flip_sum fun d => w d * a (flipDir d)
  simp only [h, flip_twice, neg_mul, sum_neg_distrib] at hp
  simp only [coin_rule, mul_sub, sum_sub_distrib, ← sum_mul, hw]
  rw [← hp]
  ring

theorem signed_x (a : Fan) :
    ∑ d, ((edge d).1 : ℝ) * coin a d = ∑ d, ((edge d).1 : ℝ) * a d := by
  apply odd_moment
  intro d
  simp [edge_flip]

theorem signed_y (a : Fan) :
    ∑ d, ((edge d).2 : ℝ) * coin a d = ∑ d, ((edge d).2 : ℝ) * a d := by
  apply odd_moment
  intro d
  simp [edge_flip]

/-! Scattering followed by transport. Fields here have no artificial boundary. -/

def move (F : Field) (v : Vertex) (d : Dir) : ℝ := F (v - edge d) d

def step (F : Field) : Field := move (fun v => coin (F v))

theorem pushed (F : Field) (v : Vertex) (d : Dir) :
    step F (v + edge d) d = coin (F v) d := by
  simp [step, move]

def undo (F : Field) (v : Vertex) := coin fun d => F (v + edge d) d

@[simp] theorem undo_step (F : Field) : undo (step F) = F := by
  funext v
  unfold undo
  simp only [pushed, coin_twice]

@[simp] theorem step_undo (F : Field) : step (undo F) = F := by
  funext v d
  simp [step, move, undo]

def clockwork : Field ≃ Field := ⟨step, undo, undo_step, step_undo⟩

/-- Total over every point, without interpreting divergent sums as zero. -/
def energy (F : Field) : ℝ≥0∞ := ∑' v, ENNReal.ofReal (power (F v))

theorem split_power (a : Fan) :
    ENNReal.ofReal (power a) = ∑' d, ENNReal.ofReal ((a d)^2) := by
  rw [tsum_fintype]
  exact ENNReal.ofReal_sum_of_nonneg fun d _ => sq_nonneg (a d)

theorem energy_move (F : Field) : energy (move F) = energy F := by
  unfold energy
  simp_rw [split_power]
  trans ∑' d, ∑' v, ENNReal.ofReal ((F v d)^2)
  · rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro d
    exact (Equiv.subRight (edge d)).tsum_eq fun v => ENNReal.ofReal ((F v d)^2)
  · exact ENNReal.tsum_comm

@[simp] theorem energy_step (F : Field) : energy (step F) = energy F := by
  rw [step, energy_move]
  simp only [energy, power_coin]

@[simp] theorem energy_undo (F : Field) : energy (undo F) = energy F := by
  simpa only [step_undo] using (energy_step (undo F)).symm

def run (F : Field) : ℕ → Field
  | 0 => F
  | n+1 => step (run F n)

def rewind (F : Field) : ℕ → Field
  | 0 => F
  | n+1 => rewind (undo F) n

theorem rewind_run (F : Field) (n : ℕ) : rewind (run F n) n = F := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [run, rewind, undo_step] using ih

theorem run_rewind (F : Field) (n : ℕ) : run (rewind F n) n = F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => simp only [run, rewind, ih, step_undo]

theorem energy_run (F : Field) (n : ℕ) : energy (run F n) = energy F := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run, ih]

def start (v : Vertex) (_ : Dir) : ℝ := if v = (0,0) then 1 else 0
def state := run start

theorem start_energy : energy start = 6 := by
  rw [energy, tsum_eq_single ((0,0) : Vertex)]
  · norm_num [power, start]
  · intro v h
    change v ≠ 0 at h
    simp [power, start, h]

theorem state_energy (n : ℕ) : energy (state n) = 6 := by
  rw [state, energy_run, start_energy]

/-- Equal incoming ports of amplitude one give equal first outgoing ports. -/
theorem launch (d : Dir) : state 1 (edge d) d = 1 := by
  have h := pushed start 0 d
  rw [zero_add] at h
  change step start (edge d) d = _
  rw [h]
  norm_num [coin_rule, start]

/-- A power-only movie of any duration cannot distinguish these inputs. -/
theorem coin_neg (a : Fan) : coin (-a) = -coin a := by
  funext d
  rw [Pi.neg_apply, coin_rule, coin_rule]
  simp only [Pi.neg_apply, sum_neg_distrib]
  ring

theorem step_neg (F : Field) : step (-F) = -step F := by
  funext v d
  simp only [step, move, Pi.neg_apply, coin_neg]

theorem run_neg (F : Field) (n : ℕ) : run (-F) n = -run F n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, ih, step_neg]

theorem sign_blind (n : ℕ) :
    run (-start) n ≠ state n ∧
    ∀ v d, (run (-start) n v d)^2 = (state n v d)^2 := by
  constructor
  · intro h
    unfold state at h
    have t := congrArg (fun F => rewind F n) h
    simp only [rewind_run] at t
    have hh := congrFun (congrFun t (0,0)) 0
    norm_num [start] at hh
  · intro v d
    simp [state, run_neg]

/-! A separate scalar evolution tests the signed reading. -/

def trace (n : ℕ) (v : Vertex) : ℝ := charge (state n v)

theorem trace_zero (v : Vertex) : trace 0 v = if v = 0 then 6 else 0 := by
  simp [trace, state, run, charge, start]

theorem trace_one (v : Vertex) :
    trace 1 v = ∑ d, if v = edge d then (1:ℝ) else 0 := by
  change (∑ d, state 1 v d) = _
  refine Finset.sum_congr rfl ?_
  intro d _
  change coin (start (v - edge d)) d = _
  by_cases hv : v = edge d
  · subst v
    norm_num [coin_rule, start]
  · have h : v - edge d ≠ 0 := sub_ne_zero.mpr hv
    simp [coin_rule, start, h, hv]

/-- Pull an incoming opposite port back to the launch point of that edge. -/
theorem backwards_port (F : Field) (v : Vertex) (d : Dir) :
    step F (v - edge d) (flipDir d) = coin (F v) (flipDir d) := by
  simp [step, move, edge_flip]

/-- Exactly the second-order scalar recurrence. It determines the signed
trace from the first two observed fields without reconstructing the ports. -/
theorem trace_wave (n : ℕ) (v : Vertex) :
    trace (n+2) v = (∑ d, trace (n+1) (v - edge d)) / 3 - trace n v := by
  have h : ∀ d : Dir, state (n+2) v d =
      trace (n+1) (v - edge d) / 3 - coin (state n v) (flipDir d) := by
    intro d
    change coin (state (n+1) (v - edge d)) d = _
    rw [coin_rule]
    change _ - step (state n) (v - edge d) (flipDir d) = _
    rw [backwards_port]
    rfl
  change (∑ d, state (n+2) v d) = _
  simp only [h, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, flip_sum]
  change _ - charge (coin (state n v)) = _
  rw [charge_coin]
  rfl

def scaled (n : ℕ) (v : Vertex) := (3 : ℝ)^n * trace n v

theorem scaled_wave (n : ℕ) (v : Vertex) :
    scaled (n+2) v = (∑ d, scaled (n+1) (v - edge d)) - 9 * scaled n v := by
  unfold scaled
  rw [trace_wave, ← mul_sum]
  simp only [pow_succ]
  ring

/-- Integer oracle independent of the six-port floating-point implementation. -/
def exactTrace : ℕ → Vertex → ℤ
  | 0, v => if v = 0 then 6 else 0
  | 1, v => 3 * ∑ d, if v = edge d then 1 else 0
  | n+2, v => (∑ d, exactTrace (n+1) (v - edge d)) - 9 * exactTrace n v

theorem exact_scaled : ∀ n v, (exactTrace n v : ℝ) = scaled n v
  | 0, v => by simp [exactTrace, scaled, trace_zero]
  | 1, v => by simp [exactTrace, scaled, trace_one]
  | n+2, v => by
    rw [exactTrace, scaled_wave]
    push_cast
    simp only [exact_scaled (n+1), exact_scaled n]

theorem exact_reading (n : ℕ) (v : Vertex) :
    trace n v = (exactTrace n v : ℝ) / 3^n := by
  rw [exact_scaled, scaled, mul_comm, mul_div_cancel_right₀]
  exact pow_ne_zero _ (by norm_num)

#print axioms flip_twice
#print axioms edge_flip
#print axioms coin_rule
#print axioms charge_mixer
#print axioms power_mixer
#print axioms charge_coin
#print axioms power_coin
#print axioms coin_twice
#print axioms charge_iff
#print axioms power_iff
#print axioms odd_moment
#print axioms signed_x
#print axioms signed_y
#print axioms pushed
#print axioms undo_step
#print axioms step_undo
#print axioms energy_move
#print axioms energy_step
#print axioms energy_undo
#print axioms rewind_run
#print axioms run_rewind
#print axioms energy_run
#print axioms start_energy
#print axioms state_energy
#print axioms launch
#print axioms coin_neg
#print axioms step_neg
#print axioms run_neg
#print axioms sign_blind
#print axioms trace_zero
#print axioms trace_one
#print axioms backwards_port
#print axioms trace_wave
#print axioms scaled_wave
#print axioms exact_scaled
#print axioms exact_reading
end Echo.Scatter
