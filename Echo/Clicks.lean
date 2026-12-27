import Echo.Dials
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A third is not a finite fair-bit click

Only the first result below is about the instrument alone. The rest
assume an external source of independent bits, each equally likely.
-/

namespace Echo.Clicks
open Echo.Carrier Echo.Dials Filter
noncomputable section

def outputs := play .third ((1,0),0)

theorem powers : power outputs.1 = 1/3 ∧ power outputs.2 = 2/3 := by
  change power (Real.sqrt (1/3) • ((1,0) : Mode) + Real.sqrt (1-1/3) • (0 : Mode)) = _ ∧
    power (Real.sqrt (1-1/3) • ((1,0) : Mode) - Real.sqrt (1/3) • (0 : Mode)) = _
  rw [smul_zero, add_zero, smul_zero, sub_zero, power_scalar, power_scalar, power_unit,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

theorem not_dyadic (good k : ℕ) : (good:ℝ) / 2^k ≠ 1/3 := by
  intro h
  have e : (3:ℝ)*good = 2^k := by
    rw [div_eq_div_iff (by positivity) (by norm_num)] at h
    linarith
  have n : 3*good = 2^k := by exact_mod_cast e
  have d : (3:ℕ) ∣ 2^k := ⟨good,n.symm⟩
  have bad : (3:ℕ) ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow d
  exact (by decide : ¬ (3:ℕ) ∣ 2) bad

abbrev Bits (k : ℕ) := Fin k → Bool

/-- Relative frequency of true on all equally weighted k-bit strings. -/
def frequency {k : ℕ} (f : Bits k → Bool) : ℝ :=
  ((Finset.univ.filter fun x => f x = true).card : ℝ) / Fintype.card (Bits k)

theorem no_fixed {k : ℕ} (f : Bits k → Bool) : frequency f ≠ power outputs.1 := by
  rw [powers.1, frequency]
  simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  exact not_dyadic _ _

/-- A decision tree can stop at any node, including the root. -/
inductive Tree : ℕ → Type
  | stop {k : ℕ} (answer : Bool) : Tree k
  | ask {k : ℕ} (zero one : Tree k) : Tree (k+1)

/-- Unused suffix bits are ignored at each early leaf. -/
def padded : {k : ℕ} → Tree k → Bits k → Bool
  | _, .stop b, _ => b
  | _, .ask l r, v => if v 0 then padded r (fun i => v i.succ)
                       else padded l (fun i => v i.succ)

theorem no_bounded {k : ℕ} (t : Tree k) : frequency (padded t) ≠ power outputs.1 :=
  no_fixed _

abbrev Stream := ℕ → Bool × Bool

def push (b : Bool × Bool) (s : Stream) : Stream
  | 0 => b
  | n+1 => s n

/-- true names the first port, false the other. none means unresolved. -/
def draw : ℕ → Stream → Option Bool
  | 0, _ => none
  | n+1, s => match s 0 with
    | (false,false) => some true
    | (true,true) => draw n (fun i => s (i+1))
    | _ => some false

theorem agrees_on_prefix (m : ℕ) (s t : Stream) (same : ∀ i < m, s i = t i) :
    draw m s = draw m t := by
  induction m generalizing s t with
  | zero => rfl
  | succ m ih =>
    have tail := ih (fun i => s (i+1)) (fun i => t (i+1))
      (fun i hi => same (i+1) (by omega))
    rw [draw, draw, same 0 (by omega), tail]

/-- Average over all prefixes of m independent fair pairs. The suffix is
fixed arbitrarily and is never inspected by draw m. -/
def mean : ℕ → (Stream → ℝ) → ℝ
  | 0, f => f (fun _ => (true,true))
  | n+1, f => (mean n (fun s => f (push (false,false) s)) +
      mean n (fun s => f (push (false,true) s)) +
      mean n (fun s => f (push (true,false) s)) +
      mean n (fun s => f (push (true,true) s))) / 4

theorem mean_const (m : ℕ) (x : ℝ) : mean m (fun _ => x) = x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [mean, ih]; ring

/-- Full finite-prefix distribution, tested against an arbitrary payoff. -/
theorem accounting (m : ℕ) (v : Option Bool → ℝ) :
    mean m (fun s => v (draw m s)) =
      (1-(1/4)^m)*(v (some true)+2*v (some false))/3 + (1/4)^m*v none := by
  induction m with
  | zero => simp [mean, draw]
  | succ m ih =>
    change (mean m (fun _ => v (some true)) + mean m (fun _ => v (some false)) +
            mean m (fun _ => v (some false)) + mean m (fun s => v (draw m s))) / 4 = _
    rw [mean_const, mean_const, ih, pow_succ]
    ring

def mass (m : ℕ) (b : Option Bool) := mean m (fun s => if draw m s = b then (1:ℝ) else 0)

theorem masses (m : ℕ) :
    mass m (some true) = (1-(1/4)^m)*power outputs.1 ∧
    mass m (some false) = (1-(1/4)^m)*power outputs.2 ∧
    mass m none = (1/4)^m := by
  have test (b : Option Bool) := accounting m (fun v => if v = b then (1:ℝ) else 0)
  simp only [mass, test, powers.1, powers.2]
  simp
  constructor <;> ring

theorem pending_positive (m : ℕ) : 0 < mass m none := by
  rw [(masses m).2.2]
  positivity

theorem residual_limit : Tendsto (fun m => mass m none) atTop (nhds 0) := by
  simp_rw [(masses _).2.2]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem limiting_payoff (v : Option Bool → ℝ) :
    Tendsto (fun m => mean m (fun s => v (draw m s))) atTop
      (nhds ((v (some true) + 2*v (some false))/3)) := by
  simp_rw [accounting]
  have hz : Tendsto (fun m : ℕ => (1/4:ℝ)^m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have h := (((h1.sub hz).mul_const (v (some true) + 2*v (some false))).div_const (3:ℝ)).add
    (hz.mul_const (v none))
  simpa using h

theorem unresolved (m : ℕ) (s : Stream) :
    draw m s = none ↔ ∀ i < m, s i = (true,true) := by
  induction m generalizing s with
  | zero => simp [draw]
  | succ m ih =>
    have step : draw (m+1) s = none ↔
        s 0 = (true,true) ∧ draw m (fun i => s (i+1)) = none := by
      obtain ⟨a,b,h⟩ : ∃ a b, s 0 = (a,b) := ⟨_,_,rfl⟩
      cases a <;> cases b <;> simp [draw,h]
    rw [step, ih]
    constructor
    · rintro ⟨first, tail⟩ i hi
      cases i with
      | zero => exact first
      | succ i => exact tail i (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩

theorem unique_exception (s : Stream) :
    (∀ m, draw m s = none) ↔ ∀ i, s i = (true,true) := by
  constructor
  · intro h i
    exact (unresolved _ _).mp (h (i+1)) i (by omega)
  · intro h m
    exact (unresolved _ _).mpr (fun i _ => h i)

theorem exceptional (m : ℕ) : draw m (fun _ => (true,true)) = none := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

/-- 01 and 10 are already indistinguishable at the chosen port.
The inputs have the same suffix, so discarded future bits play no role. -/
theorem click_alone_loses_input (m : ℕ) (tail : Stream) :
    draw (m+1) (push (false,true) tail) = draw (m+1) (push (true,false) tail) ∧
    push (false,true) tail ≠ push (true,false) tail := by
  refine ⟨rfl, ?_⟩
  intro eq
  exact (by decide : false ≠ true) (congrArg (fun s : Stream => (s 0).1) eq)

theorem no_click_inverse (m : ℕ) (undo : Option Bool → Stream) :
    ¬ Function.LeftInverse undo (draw (m+1)) := by
  intro h
  obtain ⟨same, different⟩ := click_alone_loses_input m (fun _ => (true,true))
  exact different (h.injective same)

/-- A reversible map on unknown inputs must preserve the distinction
somewhere in its full output, even when one subsystem is reset. -/
theorem no_merge {A B : Type} {f : Bool × A → B} {undo : B → Bool × A}
    (inv : Function.LeftInverse undo f) (x : A) : f (true,x) ≠ f (false,x) := by
  intro e
  have impossible := congrArg Prod.fst (inv.injective e)
  exact (by decide : true ≠ false) impossible

#print axioms powers
#print axioms no_fixed
#print axioms no_bounded
#print axioms accounting
#print axioms masses
#print axioms residual_limit
#print axioms limiting_payoff
#print axioms unresolved
#print axioms unique_exception
#print axioms exceptional
#print axioms agrees_on_prefix
#print axioms pending_positive
#print axioms click_alone_loses_input
#print axioms no_click_inverse
#print axioms no_merge
end
end Echo.Clicks
