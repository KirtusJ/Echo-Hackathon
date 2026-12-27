import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

noncomputable section
namespace Echo.Cubic
open scoped ENNReal
open Finset

/-!
# ECHO IV · A lossless scattering law on an assigned cubic lattice

The coordinates and port order are hypotheses of the fiction. Values are
real amplitudes. In particular this statement concerns no machine format.
A port records the direction of travel of its incoming amplitude.
-/

abbrev Vertex := ℤ × ℤ × ℤ
abbrev Dir := Fin 6
abbrev Fan := Dir → ℝ
abbrev Field := Vertex → Fan

def edge (d : Dir) : Vertex :=
  match d.val with
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)
  | 3 => (-1, 0, 0)
  | 4 => (0, -1, 0)
  | _ => (0, 0, -1)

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
    ∑ d, ((edge d).2.1 : ℝ) * coin a d = ∑ d, ((edge d).2.1 : ℝ) * a d := by
  apply odd_moment
  intro d
  simp [edge_flip]

theorem signed_z (a : Fan) :
    ∑ d, ((edge d).2.2 : ℝ) * coin a d = ∑ d, ((edge d).2.2 : ℝ) * a d := by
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

def start (v : Vertex) (_ : Dir) : ℝ := if v = (0,0,0) then 1 else 0
def state := run start

theorem start_energy : energy start = 6 := by
  rw [energy, tsum_eq_single ((0,0,0) : Vertex)]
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
    have hh := congrFun (congrFun t (0,0,0)) 0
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

theorem silent_coin (d : Dir) : coin 0 d = 0 := by
  simp [coin_rule]

/-! Integer port oracle. The two-step recurrence includes
the signed trace as input. It can check a port even when its trace cancels. -/
theorem port_wave (n : ℕ) (v : Vertex) (d : Dir) :
    state (n+2) v d = trace (n+1) (v - edge d) / 3 -
                      trace n v / 3 + state n v d := by
  change coin (state (n+1) (v - edge d)) d = _
  rw [coin_rule]
  change _ - step (state n) (v - edge d) (flipDir d) = _
  rw [backwards_port, coin_rule, flip_twice]
  unfold trace charge
  ring

def exactPort : ℕ → Vertex → Dir → ℤ
  | 0, v, _ => if v = 0 then 1 else 0
  | 1, v, d => if v - edge d = 0 then 3 else 0
  | n+2, v, d => exactTrace (n+1) (v - edge d) - 3 * exactTrace n v + 9 * exactPort n v d

theorem port_scaled : ∀ n v d, (exactPort n v d : ℝ) = (3:ℝ)^n * state n v d
  | 0, v, d => by simp [exactPort, state, run, start]
  | 1, v, d => by
    rw [exactPort]
    split
    · rename_i h
      rw [sub_eq_zero.mp h, launch]
      norm_num
    · rename_i h
      change (↑(0 : ℤ) : ℝ) = 3^1 * coin (start (v - edge d)) d
      have hu : start (v - edge d) = 0 := by
        funext i
        exact if_neg h
      rw [hu, silent_coin]
      norm_num
  | n+2, v, d => by
    rw [exactPort]
    push_cast
    rw [exact_scaled, exact_scaled, port_scaled n, port_wave]
    simp only [scaled, pow_succ]
    ring

theorem port_sum (n : ℕ) (v : Vertex) :
    (∑ d, exactPort n v d) = exactTrace n v := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum, exact_scaled]
  simp only [port_scaled, ← Finset.mul_sum]
  rfl

/-! Each step changes exactly one coordinate by one. The bipartite
support law is stronger than cancellation of a scalar trace. -/
def colour (v : Vertex) : ℤ := v.1 + v.2.1 + v.2.2

theorem edge_colour : ∀ d, colour (edge d) = 1 ∨ colour (edge d) = -1 := by decide

theorem colour_sub (u v : Vertex) : colour (u-v) = colour u - colour v := by
  simp only [colour, Prod.fst_sub, Prod.snd_sub]
  ring

theorem parity (n : ℕ) (v : Vertex) (h : colour v % 2 ≠ (n : ℤ) % 2) :
    state n v = 0 := by
  induction n generalizing v with
  | zero =>
    have ne : v ≠ (0,0,0) := by rintro rfl; exact h rfl
    funext d
    exact if_neg ne
  | succ n ih =>
    funext d
    change coin (state n (v - edge d)) d = 0
    have hc := edge_colour d
    rw [ih _ (by rw [colour_sub]; omega), silent_coin]

theorem origin_odd (n : ℕ) : state (2*n + 1) 0 = 0 := by
  apply parity
  change (0:ℤ) % 2 ≠ ((↑(2*n+1 : ℕ)) : ℤ) % 2
  omega

theorem edge_distinct : ∀ e d, edge e = edge d → e = d := by decide

theorem first_reading (d : Dir) : trace 1 (edge d) = 1 := by
  rw [trace_one, Finset.sum_eq_single_of_mem d (Finset.mem_univ d)]
  · simp
  · intro e _ h
    exact if_neg (fun he => h (edge_distinct e d he.symm))

theorem return_port (d : Dir) : state 2 0 d = -2/3 := by
  rw [port_wave 0, zero_sub, ← edge_flip, first_reading, trace_zero]
  norm_num [state, run, start]

theorem first_return : trace 2 0 = -4 ∧ power (state 2 0) = 8/3 := by
  norm_num [trace, power, charge, return_port]

/-! The graph metric and the exact domain of dependence. -/
def radius (v : Vertex) : ℕ :=
  v.1.natAbs + v.2.1.natAbs + v.2.2.natAbs

theorem edge_radius : ∀ d, radius (edge d) = 1 := by decide

theorem zero_radius (v : Vertex) (h : radius v = 0) : v = 0 := by
  unfold radius at h
  exact Prod.ext (by change v.1 = 0; omega)
    (Prod.ext (by change v.2.1 = 0; omega) (by change v.2.2 = 0; omega))

theorem one_step {v : Vertex} {n : ℕ} (hv : radius v ≤ n) (d : Dir) :
    radius (v + edge d) ≤ n+1 := by
  have he := edge_radius d
  unfold radius at *
  simp only [Prod.fst_add, Prod.snd_add]
  have hx := Int.natAbs_add_le v.1 (edge d).1
  have hy := Int.natAbs_add_le v.2.1 (edge d).2.1
  have hz := Int.natAbs_add_le v.2.2 (edge d).2.2
  omega

theorem outside (n : ℕ) (v : Vertex) (hv : n < radius v) :
    state n v = 0 := by
  induction n generalizing v with
  | zero =>
    have ne : v ≠ (0,0,0) := by
      rintro rfl
      exact (Nat.lt_irrefl 0) hv
    funext d
    change start v d = 0
    exact if_neg ne
  | succ n ih =>
    funext d
    have hprev : n < radius (v - edge d) := by
      by_contra! hc
      have hu := one_step hc d
      rw [sub_add_cancel] at hu
      omega
    change coin (state n (v - edge d)) d = 0
    rw [ih _ hprev, silent_coin]

/-- Distance n along one of the six rays. -/
def corner (n : ℕ) (d : Dir) : Vertex :=
  ((n : ℤ)*(edge d).1, (n : ℤ)*(edge d).2.1, (n : ℤ)*(edge d).2.2)

theorem corner_succ (n : ℕ) (d : Dir) :
    corner (n+1) d = corner n d + edge d := by
  ext <;> simp [corner, add_mul]

theorem corner_radius (n : ℕ) (d : Dir) : radius (corner n d) = n := by
  fin_cases d <;> simp [radius, corner, edge]

/-- The signed Cartesian coordinate along d. -/
def projection (d : Dir) (v : Vertex) : ℤ :=
  match d.val with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2
  | 3 => -v.1
  | 4 => -v.2.1
  | _ => -v.2.2

theorem projection_bound (d : Dir) (v : Vertex) (n : ℕ) (h : radius v ≤ n) :
    projection d v ≤ (n : ℤ) := by
  unfold radius at h
  unfold projection
  split <;> omega

theorem projection_sub (d : Dir) (u v : Vertex) :
    projection d (u-v) = projection d u - projection d v := by
  unfold projection
  simp only [Prod.fst_sub, Prod.snd_sub]
  split <;> ring

theorem projection_corner (n : ℕ) (d : Dir) :
    projection d (corner n d) = (n : ℤ) := by
  fin_cases d <;> simp [projection, corner, edge]

theorem projection_other : ∀ d e, d ≠ e → projection d (edge e) ≤ 0 := by decide

/-- All other candidate predecessors would have to outrun the previous front. -/
theorem corner_other (n : ℕ) (d e : Dir) (h : e ≠ d) :
    state (n+1) (corner (n+1) d) e = 0 := by
  have hp : n < radius (corner (n+1) d - edge e) := by
    by_contra! hc
    have hu := projection_bound d _ n hc
    rw [projection_sub, projection_corner] at hu
    have ho := projection_other _ _ (Ne.symm h)
    omega
  change coin (state n (corner (n+1) d - edge e)) e = 0
  rw [outside n _ hp, silent_coin]

theorem corner_trace (n : ℕ) (d : Dir) :
    trace (n+1) (corner (n+1) d) = state (n+1) (corner (n+1) d) d := by
  unfold trace charge
  exact Finset.sum_eq_single_of_mem d (Finset.mem_univ d) fun e _ h => corner_other n d e h

theorem flip_ne : ∀ d, flipDir d ≠ d := by decide

theorem tip (n : ℕ) (d : Dir) :
    state (n+1) (corner (n+1) d) d = (1/3 : ℝ)^n := by
  induction n with
  | zero =>
    rw [pow_zero, show corner (0+1) d = edge d by simp [corner]]
    exact launch d
  | succ n ih =>
    rw [corner_succ (n+1) d]
    change step (state (n+1)) (corner (n+1) d + edge d) d = _
    rw [pushed, coin_rule, corner_other n d _ (flip_ne d)]
    change trace (n+1) (corner (n+1) d) / 3 - 0 = _
    rw [corner_trace, ih, pow_succ]
    ring

theorem sharp (n : ℕ) (d : Dir) :
    radius (corner n d) = n ∧ state n (corner n d) d ≠ 0 := by
  refine ⟨corner_radius n d, ?_⟩
  cases n with
  | zero => simp [corner, state, run, start]
  | succ n => rw [tip]; exact pow_ne_zero _ (by norm_num)

theorem inward (n : ℕ) (v : Vertex) (h : radius v = n+1) :
    ∃ d, radius (v - edge d) = n := by
  unfold radius at h
  by_cases hx : 0 < v.1
  · exact ⟨0, by change (v.1-1).natAbs + (v.2.1-0).natAbs + (v.2.2-0).natAbs = n; omega⟩
  by_cases lx : v.1 < 0
  · exact ⟨3, by change (v.1- -1).natAbs + (v.2.1-0).natAbs + (v.2.2-0).natAbs = n; omega⟩
  by_cases hy : 0 < v.2.1
  · exact ⟨1, by change (v.1-0).natAbs + (v.2.1-1).natAbs + (v.2.2-0).natAbs = n; omega⟩
  by_cases ly : v.2.1 < 0
  · exact ⟨4, by change (v.1-0).natAbs + (v.2.1- -1).natAbs + (v.2.2-0).natAbs = n; omega⟩
  by_cases hz : 0 < v.2.2
  · exact ⟨2, by change (v.1-0).natAbs + (v.2.1-0).natAbs + (v.2.2-1).natAbs = n; omega⟩
  · exact ⟨5, by change (v.1-0).natAbs + (v.2.1-0).natAbs + (v.2.2- -1).natAbs = n; omega⟩

/-- A labelled path starting at the origin, with no idle steps. -/
def path : ℕ → Vertex → Prop
  | 0, v => v = 0
  | n+1, v => ∃ d, path n (v - edge d)

theorem path_bound {n : ℕ} {v : Vertex} (h : path n v) : radius v ≤ n := by
  induction n generalizing v with
  | zero =>
    change v = 0 at h
    subst v
    exact le_rfl
  | succ n ih =>
    rw [path] at h
    obtain ⟨d, hd⟩ := h
    simpa only [sub_add_cancel] using one_step (ih hd) d

theorem geodesic (n : ℕ) (v : Vertex) (h : radius v = n) : path n v := by
  induction n generalizing v with
  | zero =>
    exact zero_radius _ h
  | succ n ih =>
    obtain ⟨d, hd⟩ := inward n v h
    rw [path]
    exact ⟨d, ih _ hd⟩

theorem first_arrival (v : Vertex) :
    path (radius v) v ∧ ∀ n, path n v → radius v ≤ n :=
  ⟨geodesic _ _ rfl, fun _ h => path_bound h⟩

theorem outside_trace (n : ℕ) (v : Vertex) (h : n < radius v) :
    trace n v = 0 := by
  simp [trace, outside n v h, charge]

/-- The whole new shell is reached at once. The least signed trace
on that shell is the trace at a corner. No threshold is applied. -/
theorem full_front (n : ℕ) (v : Vertex) (h : radius v = n+1) :
    (1/3 : ℝ)^n ≤ trace (n+1) v := by
  induction n generalizing v with
  | zero =>
    obtain ⟨d, hd⟩ := inward _ _ h
    have he : v = edge d := by
      apply sub_eq_zero.mp
      exact zero_radius _ hd
    rw [pow_zero, trace_one]
    have h1 := Finset.single_le_sum (f := fun e => if v = edge e then (1:ℝ) else 0)
      (fun i _ => by dsimp only; split <;> norm_num) (Finset.mem_univ d)
    simpa only [if_pos he] using h1
  | succ n ih =>
    have nn : ∀ e, 0 ≤ trace (n+1) (v - edge e) := by
      intro e
      have z := one_step (le_refl (radius (v - edge e))) e
      rw [sub_add_cancel] at z
      by_cases hp : radius (v - edge e) = n+1
      · exact le_trans (pow_nonneg (by norm_num) _) (ih _ hp)
      · rw [outside_trace _ _ (by omega)]
    obtain ⟨d, hd⟩ := inward _ _ h
    have hu := Finset.single_le_sum (f := fun e => trace (n+1) (v - edge e))
      (fun e _ => nn e) (Finset.mem_univ d)
    rw [trace_wave, outside_trace n v (by omega), sub_zero, pow_succ]
    linarith only [le_trans (ih _ hd) hu]

/-- Before a new outer site is hit, no amplitude there could return on
a reversed edge. Its new incoming ports therefore have the same sign. -/
theorem frontier_port (n : ℕ) (v : Vertex) (d : Dir) (h : radius v = n+2) :
    0 ≤ state (n+2) v d := by
  change 0 ≤ coin (state (n+1) (v - edge d)) d
  rw [coin_rule]
  change 0 ≤ trace (n+1) (v - edge d) / 3 -
    step (state n) (v - edge d) (flipDir d)
  rw [backwards_port, outside n v (by omega), silent_coin, sub_zero]
  apply div_nonneg _ (by norm_num)
  have z := one_step (le_refl (radius (v - edge d))) d
  rw [sub_add_cancel] at z
  by_cases hp : radius (v - edge d) = n+1
  · exact le_trans (pow_nonneg (by norm_num) _) (full_front n _ hp)
  · rw [outside_trace _ _ (by omega)]

/-- No affine plane in the assigned Euclidean coordinates contains the
support of the signed trace at any strictly positive integer hop. -/
theorem not_planar (n : ℕ) (a b c q : ℝ)
    (h : ∀ v, trace (n+1) v ≠ 0 →
      a * (v.1 : ℝ) + b * (v.2.1 : ℝ) + c * (v.2.2 : ℝ) = q) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ q = 0 := by
  have rays (d : Dir) := h (corner (n+1) d)
    (by rw [corner_trace]; exact (sharp _ _).2)
  have h0 := rays 0
  have h1 := rays 1
  have h2 := rays 2
  have h3 := rays 3
  simp [corner, edge] at h0 h1 h2 h3
  have hq : q = 0 := by linarith
  have hn : (n : ℝ) + 1 ≠ 0 := by
    have hz : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  rw [hq] at h0 h1 h2
  exact ⟨(mul_eq_zero.mp h0).resolve_right hn, (mul_eq_zero.mp h1).resolve_right hn,
    (mul_eq_zero.mp h2).resolve_right hn, hq⟩

/-! Exact first arrival in all eight octants, axes included. -/
def multiplicityDenominator (v : Vertex) : ℕ :=
  v.1.natAbs.factorial * v.2.1.natAbs.factorial * v.2.2.natAbs.factorial

def weight (v : Vertex) (d : Dir) : ℕ := (projection d v).toNat

theorem weight_sum (v : Vertex) : ∑ d, weight v d = radius v := by
  simp only [Fin.sum_univ_succ]
  change v.1.toNat + (v.2.1.toNat + (v.2.2.toNat +
    ((-v.1).toNat + ((-v.2.1).toNat + ((-v.2.2).toNat + 0))))) = radius v
  unfold radius
  omega

/-- Isolate the one varying factor. The other two coordinates are fixed. -/
theorem axis_parts (d : Dir) (v : Vertex) :
    ∃ r f : ℕ,
      radius v = (projection d v).natAbs + r ∧
      radius (v - edge d) = (projection d v - 1).natAbs + r ∧
      multiplicityDenominator v = (projection d v).natAbs.factorial * f ∧
      multiplicityDenominator (v - edge d) = (projection d v - 1).natAbs.factorial * f := by
  have za (x : ℤ) : -x - 1 = -(x+1) := by ring
  fin_cases d
  · refine ⟨v.2.1.natAbs + v.2.2.natAbs, v.2.1.natAbs.factorial * v.2.2.natAbs.factorial, ?_⟩
    simp [radius, multiplicityDenominator, projection, edge, add_assoc, mul_assoc]
  · refine ⟨v.1.natAbs + v.2.2.natAbs, v.1.natAbs.factorial * v.2.2.natAbs.factorial, ?_⟩
    simp [radius, multiplicityDenominator, projection, edge, add_assoc, mul_assoc,
      add_comm, add_left_comm, mul_comm, mul_left_comm]
  · refine ⟨v.1.natAbs + v.2.1.natAbs, v.1.natAbs.factorial * v.2.1.natAbs.factorial, ?_⟩
    simp [radius, multiplicityDenominator, projection, edge, add_assoc, mul_assoc,
      add_comm, add_left_comm, mul_comm, mul_left_comm]
  · refine ⟨v.2.1.natAbs + v.2.2.natAbs, v.2.1.natAbs.factorial * v.2.2.natAbs.factorial, ?_⟩
    simp [radius, multiplicityDenominator, projection, edge, za, add_assoc, mul_assoc]
    rw [show (-1 + -v.1).natAbs = (v.1+1).natAbs by omega]
    simp
  · refine ⟨v.1.natAbs + v.2.2.natAbs, v.1.natAbs.factorial * v.2.2.natAbs.factorial, ?_⟩
    simp [radius, multiplicityDenominator, projection, edge, za, add_assoc, mul_assoc,
      add_comm, add_left_comm, mul_comm, mul_left_comm]
    rw [show (-v.2.1 + -1).natAbs = (v.2.1+1).natAbs by omega]
    simp
  · refine ⟨v.1.natAbs + v.2.1.natAbs, v.1.natAbs.factorial * v.2.1.natAbs.factorial, ?_⟩
    simp [radius, multiplicityDenominator, projection, edge, za, add_assoc, mul_assoc,
      add_comm, add_left_comm, mul_comm, mul_left_comm]
    rw [show (-v.2.2 + -1).natAbs = (v.2.2+1).natAbs by omega]
    simp

theorem weighted_predecessor (v : Vertex) (d : Dir) :
    (radius (v - edge d) = radius v + 1 ∧ weight v d = 0) ∨
    (radius (v - edge d) + 1 = radius v ∧
      multiplicityDenominator v = weight v d * multiplicityDenominator (v - edge d)) := by
  obtain ⟨r,f,hr,hr',hf,hf'⟩ := axis_parts d v
  unfold weight
  by_cases h : 0 < projection d v
  · right
    refine ⟨by omega, ?_⟩
    have hu : (projection d v).natAbs = (projection d v - 1).natAbs + 1 := by omega
    have ht : (projection d v).toNat = (projection d v - 1).natAbs + 1 := by omega
    rw [hf, hf', hu, ht, Nat.factorial_succ, mul_assoc]
  · left
    omega

theorem outside_integer (n : ℕ) (v : Vertex) (h : n < radius v) : exactTrace n v = 0 := by
  apply Int.cast_injective (α := ℝ)
  rw [exact_scaled, scaled, outside_trace n v h, mul_zero, Int.cast_zero]

/-- Multiplying through by the factorials avoids all division. -/
theorem multinomial (n : ℕ) (v : Vertex) (h : radius v = n+1) :
    (multiplicityDenominator v : ℤ) * exactTrace (n+1) v = 3 * ((n+1).factorial : ℤ) := by
  induction n generalizing v with
  | zero =>
    obtain ⟨d, hd⟩ := inward _ _ h
    have he : v = edge d := sub_eq_zero.mp (zero_radius _ hd)
    have hm : multiplicityDenominator (edge d) = 1 := by
      fin_cases d <;> norm_num [multiplicityDenominator, edge]
    rw [he, hm]
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [exact_scaled, scaled, first_reading]
    norm_num
  | succ n ih =>
    have per (d : Dir) : (multiplicityDenominator v : ℤ) * exactTrace (n+1) (v - edge d) =
        (weight v d : ℤ) * (3 * ((n+1).factorial : ℤ)) := by
      rcases weighted_predecessor v d with ⟨hr, hw⟩ | ⟨hr, hm⟩
      · rw [hw, outside_integer _ _ (by omega)]
        simp
      · rw [hm, Nat.cast_mul, mul_assoc, ih _ (by omega)]
    rw [exactTrace, outside_integer n v (by omega), mul_zero, sub_zero,
      Finset.mul_sum, Finset.sum_congr rfl (fun d _ => per d), ← Finset.sum_mul,
      ← Nat.cast_sum, weight_sum, h, Nat.factorial_succ (n+1), Nat.cast_mul]
    ring

theorem diagonal_probe : exactTrace 36 (12,12,12) = 10154195287563600 := by
  have h := multinomial 35 (12,12,12) (by decide)
  apply mul_left_cancel₀ (show (multiplicityDenominator (12,12,12) : ℤ) ≠ 0 by decide)
  rw [h]
  decide

theorem axis_probe : exactTrace 36 (0,0,36) = 3 := by
  have h := multinomial 35 (0,0,36) (by decide)
  apply mul_left_cancel₀ (show (multiplicityDenominator (0,0,36) : ℤ) ≠ 0 by decide)
  rw [h]
  decide

/-! The finite crop is applied to donors. Each port has exactly one donor. -/
def trim (R : ℕ) (F : Field) (v : Vertex) : Fan :=
  if v.1.natAbs < R ∧ v.2.1.natAbs < R ∧ v.2.2.natAbs < R then F v else 0

def boxed (R : ℕ) : ℕ → Field
  | 0 => start
  | n+1 => step (trim R (boxed R n))

theorem no_loss {R n : ℕ} (h : n < R) : trim R (state n) = state n := by
  funext v
  unfold trim
  split
  · rfl
  · rename_i hn
    symm
    apply outside
    by_contra! hc
    unfold radius at hc
    omega

/-- The equality includes the final shell, even though one more step is unsafe. -/
theorem cropped_exact (R n : ℕ) (h : n ≤ R) : boxed R n = state n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [boxed, ih (by omega), no_loss (show n < R by omega)]
    rfl

theorem cropped_short (R : ℕ) (d : Dir) :
    boxed R (R+1) (corner (R+1) d) d = 0 ∧
    state (R+1) (corner (R+1) d) d ≠ 0 := by
  refine ⟨?_, (sharp _ _).2⟩
  rw [boxed, corner_succ, pushed]
  have bad : ¬ (corner R d).1.natAbs < R ∨ ¬ (corner R d).2.1.natAbs < R ∨ ¬ (corner R d).2.2.natAbs < R := by
    fin_cases d <;> simp [corner, edge]
  rw [trim, if_neg (by omega)]
  exact silent_coin d

theorem radius36 (n : ℕ) (h : n ≤ 36) : boxed 36 n = state n :=
  cropped_exact _ _ h

/-- A second implementation can skip all donor sites whose radius is
at least R. This changes neither the final shell nor earlier observations. -/
def sparse (R : ℕ) : ℕ → Field
  | 0 => start
  | n+1 => step (fun v => if radius v < R then sparse R n v else 0)

theorem sparse_exact (R n : ℕ) (h : n ≤ R) : sparse R n = state n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sparse, ih (by omega)]
    have he : (fun v => if radius v < R then state n v else 0) = state n := by
      funext v
      split
      · rfl
      · exact (outside _ _ (by omega)).symm
    rw [he]
    rfl

theorem both_donor_sets (n : ℕ) (h : n ≤ 36) : sparse 36 n = boxed 36 n :=
  (sparse_exact _ _ h).trans (cropped_exact _ _ h).symm

/-- The offset is in words of 8 bytes. -/
def offset (n : ℕ) (v : Vertex) (d : Dir) : ℤ :=
  ((((n : ℤ)*73 + (v.2.2 + 36))*73 + (v.2.1 + 36))*73 + (v.1 + 36))*6 + (d.val : ℤ)

def recorded (n : ℕ) (v : Vertex) : Prop :=
  n ≤ 36 ∧ v.1.natAbs ≤ 36 ∧ v.2.1.natAbs ≤ 36 ∧ v.2.2.natAbs ≤ 36

theorem live_recorded (n : ℕ) (v : Vertex) (ht : n ≤ 36) (h : state n v ≠ 0) :
    recorded n v := by
  have hv : radius v ≤ n := le_of_not_gt fun hc => h (outside n v hc)
  unfold radius at hv
  unfold recorded
  omega

theorem address (n : ℕ) (v : Vertex) (d : Dir) (h : recorded n v) :
    0 ≤ 8 * offset n v d ∧ 8 * offset n v d + 7 < 690894192 := by
  unfold offset
  unfold recorded at h
  omega

theorem unique_address (n m : ℕ) (v w : Vertex) (d e : Dir)
    (hv : recorded n v) (hw : recorded m w) (h : offset n v d = offset m w e) :
    n = m ∧ v = w ∧ d = e := by
  unfold offset at h
  unfold recorded at hv hw
  have hd : d.val = e.val := by omega
  have hx : v.1 = w.1 := by omega
  have hy : v.2.1 = w.2.1 := by omega
  have hz : v.2.2 = w.2.2 := by omega
  exact ⟨by omega, Prod.ext hx (Prod.ext hy hz), Fin.ext hd⟩

/-! The traversal in Space.extract uses three nested ranges. -/
def inRow (h : ℕ) (x : ℤ) : Prop :=
  ((36-h : ℕ) : ℤ) ≤ x+36 ∧ x+36 < ((37+h : ℕ) : ℤ)

def selected (n : ℕ) (v : Vertex) : Prop :=
  let yz := n-v.2.2.natAbs
  let h := yz-v.2.1.natAbs
  inRow n v.2.2 ∧ inRow yz v.2.1 ∧ inRow h v.1 ∧
    (v.1 + 36 - ((36-h : ℕ) : ℤ)) % 2 = 0

theorem inRow_iff (h : ℕ) (x : ℤ) (hh : h ≤ 36) :
    inRow h x ↔ x.natAbs ≤ h := by
  unfold inRow
  omega

theorem scan_iff (n : ℕ) (v : Vertex) (h : n ≤ 36) :
    selected n v ↔ radius v ≤ n ∧ colour v % 2 = (n : ℤ) % 2 := by
  have hy : ((v.2.1.natAbs : ℤ) - v.2.1) % 2 = 0 := by omega
  have hz : ((v.2.2.natAbs : ℤ) - v.2.2) % 2 = 0 := by omega
  unfold selected radius colour
  simp only [inRow_iff n _ h, inRow_iff (n - v.2.2.natAbs) _ (by omega),
    inRow_iff (n - v.2.2.natAbs - v.2.1.natAbs) _ (by omega)]
  omega

theorem scan_covers (n : ℕ) (v : Vertex) (h : n ≤ 36) (hn : state n v ≠ 0) :
    selected n v := by
  rw [scan_iff n v h]
  exact ⟨le_of_not_gt fun h' => hn (outside _ _ h'),
    Classical.byContradiction fun h' => hn (parity _ _ h')⟩

/-! Forward storage increments in cube.rows, measured in eight-byte words. -/
def stride (d : Dir) : ℤ :=
  match d.val with
  | 0 => 2334108
  | 1 => 2334541
  | 2 => 2366078
  | 3 => 2334099
  | 4 => 2333668
  | _ => 2302133

theorem origin_address : offset 0 0 0 = 1167048 := by decide

theorem push_address (n : ℕ) (v : Vertex) (d : Dir) :
    offset (n+1) (v + edge d) d = offset n v 0 + stride d := by
  fin_cases d <;> simp [stride, edge, offset] <;> ring

theorem donor_addresses (n : ℕ) (v : Vertex) (d : Dir)
    (hn : n < 36) (hx : v.1.natAbs < 36)
    (hy : v.2.1.natAbs < 36) (hz : v.2.2.natAbs < 36) :
    32418 ≤ offset n v 0 ∧ offset n v 0 ≤ 83995248 ∧
    0 ≤ offset n v 0 + stride d ∧ offset n v 0 + stride d < 86361774 := by
  have hs : ∀ e, 2302133 ≤ stride e ∧ stride e ≤ 2366078 := by decide
  have he := hs d
  simp only [offset, Fin.val_zero]
  omega

theorem path_colour {n : ℕ} {v : Vertex} (h : path n v) :
    colour v % 2 = (n : ℤ) % 2 := by
  induction n generalizing v with
  | zero =>
    rw [path] at h
    subst v
    rfl
  | succ n ih =>
    rw [path] at h
    obtain ⟨d,hp⟩ := h
    have hu := ih hp
    rw [colour_sub] at hu
    have he := edge_colour d
    omega

theorem path_longer (v : Vertex) (k : ℕ) : path (radius v + 2*k) v := by
  induction k with
  | zero =>
    rw [mul_zero, add_zero]
    exact (first_arrival v).1
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc, path]
    refine ⟨0, ?_⟩
    rw [path]
    refine ⟨flipDir 0, ?_⟩
    rw [edge_flip, sub_neg_eq_add, sub_add_cancel]
    exact ih

/-- The renderer scans exactly the sites with some length-n walk. A
geometrically reachable site can still have zero signed trace. -/
theorem scan_paths (n : ℕ) (v : Vertex) (h : n ≤ 36) : selected n v ↔ path n v := by
  rw [scan_iff _ _ h]
  constructor
  · rintro ⟨hr,hp⟩
    have ep := path_colour (first_arrival v).1
    have hn : n = radius v + 2*((n - radius v)/2) := by omega
    rw [hn]
    exact path_longer _ _
  · intro hw
    exact ⟨path_bound hw, path_colour hw⟩

/-! Two independent global diagnostics on the infinite graph. -/
def frameBox (n : ℕ) : Finset Vertex :=
  let side := Finset.Icc (-(n : ℤ)) (n : ℤ)
  side ×ˢ (side ×ˢ side)

theorem finite_frame (F : Field) (n : ℕ) (h : ∀ v, n < radius v → F v = 0)
    (d : Dir) : Summable (fun v => F v d) := by
  apply summable_of_ne_finset_zero (s := frameBox n)
  intro v hv
  rw [h]
  · rfl
  simp only [frameBox, Finset.mem_product, Finset.mem_Icc] at hv
  unfold radius
  omega

theorem signed_total (n : ℕ) : ∑' v, trace n v = 6 := by
  induction n with
  | zero =>
    simp only [trace_zero]
    simp
  | succ n ih =>
    let B : Field := fun v => coin (state n v)
    have hb : ∀ v, n < radius v → B v = 0 := by
      intro v hv
      funext d
      unfold B
      rw [outside n v hv, silent_coin]
      rfl
    have h1 := Summable.tsum_finsetSum (s := Finset.univ)
      (f := fun d v => state (n+1) v d)
      (fun d _ => finite_frame _ (n+1) (outside (n+1)) d)
    have h2 := Summable.tsum_finsetSum (s := Finset.univ)
      (f := fun d v => B v d) (fun d _ => finite_frame _ n hb d)
    calc
      _ = ∑ d, ∑' v, state (n+1) v d := h1
      _ = ∑ d, ∑' v, B v d := by
        refine Finset.sum_congr rfl fun d _ => ?_
        exact (Equiv.subRight (edge d)).tsum_eq fun v => B v d
      _ = ∑' v, charge (B v) := h2.symm
      _ = 6 := by simpa only [B, charge_coin] using ih

theorem port_bound (n : ℕ) (v : Vertex) (d : Dir) : |state n v d| < 3 := by
  have hp : (state n v d)^2 ≤ power (state n v) :=
    Finset.single_le_sum (f := fun i => (state n v i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ d)
  have hq : power (state n v) ≤ 6 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 6)).mp
    calc
      _ ≤ energy (state n) := ENNReal.le_tsum v
      _ = ENNReal.ofReal (6:ℝ) := by rw [state_energy]; norm_num
  have h := le_trans hp hq
  rw [abs_lt]
  constructor
  · by_contra! hc
    have ht := mul_nonneg_of_nonpos_of_nonpos (show state n v d + 3 ≤ 0 by linarith)
      (show state n v d - 3 ≤ 0 by linarith)
    linarith only [h, ht]
  · by_contra! hc
    have ht := mul_nonneg (show state n v d - 3 ≥ 0 by linarith) (show state n v d + 3 ≥ 0 by linarith)
    linarith only [h, ht]

/-- Each nonzero arrival must have a reachable donor in the correct parity
class. This is the mathematical condition checked by cube/inspect.rows. -/
theorem predecessor_valid (n : ℕ) (v : Vertex) (d : Dir) (h : state (n+1) v d ≠ 0) :
    radius (v - edge d) < n+1 ∧ (n+1 - radius (v - edge d)) % 2 = 1 := by
  have hd : state n (v - edge d) ≠ 0 := by
    intro hu
    apply h
    change coin (state n (v - edge d)) d = 0
    rw [hu, silent_coin]
  have hr : radius (v - edge d) ≤ n := le_of_not_gt fun hc => hd (outside _ _ hc)
  have hp : colour (v - edge d) % 2 = (n : ℤ) % 2 := by
    by_contra hc
    exact hd (parity n _ hc)
  have eq (w : Vertex) : (radius w : ℤ) % 2 = colour w % 2 := by
    unfold radius colour
    omega
  rw [← eq] at hp
  omega

/-- Applying the inverse to a whole cropped trajectory needs its incoming
boundary samples at the previous step, before the next trim. -/
def backward (R : ℕ) (F : Field) : ℕ → Field
  | 0 => F
  | n+1 => backward R (trim R (undo F)) n

theorem boxed_reverse (R n : ℕ) (h : n ≤ R) : backward R (boxed R n) n = start := by
  rw [cropped_exact R n h]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [backward]
    change backward R (trim R (undo (step (state n)))) n = start
    rw [undo_step, no_loss (show n < R by omega)]
    exact ih (by omega)

/-! Exact inversion symmetry gives a support-count diagnostic that
global sums alone cannot supply. -/
theorem inversion (n : ℕ) (v : Vertex) (d : Dir) :
    state n (-v) (flipDir d) = state n v d := by
  induction n generalizing v d with
  | zero => simp [state, run, start]
  | succ n ih =>
    change coin (state n (-v - edge (flipDir d))) (flipDir d) =
      coin (state n (v - edge d)) d
    rw [edge_flip, neg_sub_neg, ← neg_sub, coin_rule, coin_rule,
      ← flip_sum (state n (-(v - edge d)))]
    simp only [ih]

def active (n : ℕ) : Finset (Vertex × Dir) :=
  (frameBox n ×ˢ (Finset.univ : Finset Dir)).filter (fun p => state n p.1 p.2 ≠ 0)

def mirror (p : Vertex × Dir) : Vertex × Dir := (-p.1, flipDir p.2)

theorem mirror_twice (p : Vertex × Dir) : mirror (mirror p) = p := by
  simp [mirror, flip_twice]

theorem mirror_active (n : ℕ) (p : Vertex × Dir) :
    mirror p ∈ active n ↔ p ∈ active n := by
  have hf : -p.1 ∈ frameBox n ↔ p.1 ∈ frameBox n := by
    simp only [frameBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg, Prod.snd_neg]
    omega
  simp only [mirror, active, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, hf, inversion]

theorem active_even (n : ℕ) : ∃ k : ℕ, (active n).card = k+k := by
  let pos := fun p : Vertex × Dir => p.2.val < 3
  have flip : ∀ d, (flipDir d).val < 3 ↔ ¬ d.val < 3 := by decide
  have eq : ((active n).filter pos).card = ((active n).filter (fun p => ¬pos p)).card := by
    refine Finset.card_bij' (fun p _ => mirror p) (fun p _ => mirror p) ?_ ?_
      (fun p _ => mirror_twice p) (fun p _ => mirror_twice p)
    · intro p h
      rw [Finset.mem_filter, mirror_active]
      rw [Finset.mem_filter] at h
      exact ⟨h.1, fun ht => ((flip p.2).mp ht) h.2⟩
    · intro p h
      rw [Finset.mem_filter, mirror_active]
      rw [Finset.mem_filter] at h
      exact ⟨h.1, (flip p.2).mpr h.2⟩
  refine ⟨((active n).filter pos).card, ?_⟩
  have hs := Finset.filter_card_add_filter_neg_card_eq_card (s := active n) pos
  rw [← eq] at hs
  exact hs.symm

/-- Any observed odd count is a counterexample to exact agreement of
the nonzero mask. This alone says nothing about the error magnitude. -/
theorem odd_count_mismatch (n observed : ℕ) (h : observed % 2 = 1) :
    (active n).card ≠ observed := by
  obtain ⟨k,hk⟩ := active_even n
  omega

/-! Clock of the changing frames. Video lead-in and final hold are separate. -/
def seconds (k : ℕ) : ℚ := ((k : ℚ) / 720)^2 / 5

def marker (k : ℕ) : ℚ := (k : ℚ) / 20

theorem clock_calibration (k : ℕ) :
    seconds k = (marker k / 36)^2 / 5 := by
  unfold seconds marker
  ring

theorem clock_delta (k : ℕ) :
    seconds (k+1) - seconds k = (2*(k:ℚ)+1)/2592000 := by
  unfold seconds
  push_cast
  ring

theorem clock_increasing : StrictMono seconds := by
  apply strictMono_nat_of_lt_succ
  intro k
  apply sub_pos.mp
  rw [clock_delta]
  exact div_pos (by have h : 0 ≤ (k:ℚ) := Nat.cast_nonneg _; linarith) (by norm_num)

theorem endpoints : seconds 0 = 0 ∧ seconds 720 = 1/5 ∧
    marker 0 = 0 ∧ marker 720 = 36 ∧ (720:ℚ)/24 = 30 := by
  norm_num [seconds, marker]

theorem reaches (n : ℕ) : marker (n * 20) = n := by
  simp [marker]

theorem front_increment (k : ℕ) : marker (k+1) - marker k = 1/20 := by
  simp [marker]
  ring

/-- Seven decimal digits of the assigned model clock. -/
def digits (k : ℕ) : ℕ := (k*k*2000000+259200)/518400

theorem digits_increasing : StrictMono digits := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold digits
  simp only [add_mul, mul_add, one_mul, mul_one]
  omega

theorem display_endpoints : digits 0 = 0 ∧ digits 720 = 2000000 := by decide

theorem display_accuracy (k : ℕ) :
    |(digits k : ℚ)/10000000 - seconds k| ≤ 1/20000000 := by
  have first : digits k * 518400 ≤ k*k*2000000+259200 := by unfold digits; omega
  have second : k*k*2000000 ≤ digits k * 518400 + 259200 := by unfold digits; omega
  have lo : (digits k : ℚ) * 518400 ≤ (k : ℚ)*k*2000000+259200 := by
    exact_mod_cast first
  have hi : (k : ℚ)*k*2000000 ≤ (digits k : ℚ) * 518400 + 259200 := by
    exact_mod_cast second
  rw [abs_le, seconds]
  constructor <;> linarith only [lo, hi]

theorem frame_window (k : ℕ) (h : k ≤ 720) :
    k / 20 ≤ 36 ∧ (k / 20 = 36 ↔ k = 720) ∧
      marker k = ((k / 20 : ℕ) : ℚ) + ((k % 20 : ℕ) : ℚ) / 20 := by
  refine ⟨by omega, by omega, ?_⟩
  have hn : k = k/20*20 + k%20 := by omega
  have hq : (k : ℚ) = ((k/20 : ℕ) : ℚ)*20 + ((k%20 : ℕ) : ℚ) := by exact_mod_cast hn
  unfold marker
  linarith only [hq]

#print axioms flip_twice
#print axioms edge_flip
#print axioms coin_rule
#print axioms flip_sum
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
#print axioms signed_z
#print axioms pushed
#print axioms undo_step
#print axioms step_undo
#print axioms split_power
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
#print axioms silent_coin
#print axioms port_wave
#print axioms port_scaled
#print axioms port_sum
#print axioms edge_colour
#print axioms colour_sub
#print axioms parity
#print axioms origin_odd
#print axioms edge_distinct
#print axioms first_reading
#print axioms return_port
#print axioms first_return
#print axioms edge_radius
#print axioms zero_radius
#print axioms one_step
#print axioms outside
#print axioms corner_succ
#print axioms corner_radius
#print axioms projection_bound
#print axioms projection_sub
#print axioms projection_corner
#print axioms projection_other
#print axioms corner_other
#print axioms corner_trace
#print axioms flip_ne
#print axioms tip
#print axioms sharp
#print axioms inward
#print axioms path_bound
#print axioms geodesic
#print axioms first_arrival
#print axioms outside_trace
#print axioms full_front
#print axioms frontier_port
#print axioms not_planar
#print axioms weight_sum
#print axioms axis_parts
#print axioms weighted_predecessor
#print axioms outside_integer
#print axioms multinomial
#print axioms diagonal_probe
#print axioms axis_probe
#print axioms no_loss
#print axioms cropped_exact
#print axioms cropped_short
#print axioms radius36
#print axioms sparse_exact
#print axioms both_donor_sets
#print axioms live_recorded
#print axioms address
#print axioms unique_address
#print axioms inRow_iff
#print axioms scan_iff
#print axioms scan_covers
#print axioms origin_address
#print axioms push_address
#print axioms donor_addresses
#print axioms path_colour
#print axioms path_longer
#print axioms scan_paths
#print axioms finite_frame
#print axioms signed_total
#print axioms port_bound
#print axioms predecessor_valid
#print axioms boxed_reverse
#print axioms inversion
#print axioms mirror_twice
#print axioms mirror_active
#print axioms active_even
#print axioms odd_count_mismatch
#print axioms clock_calibration
#print axioms clock_delta
#print axioms clock_increasing
#print axioms endpoints
#print axioms reaches
#print axioms front_increment
#print axioms digits_increasing
#print axioms display_endpoints
#print axioms display_accuracy
#print axioms frame_window
end Echo.Cubic
