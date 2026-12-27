import Echo.History
import Echo.Device
import Mathlib.Tactic.FieldSimp

/-!
A binary network with an independently tunable real reflection at each fork
and independently programmable phase loops at the leaves. Each phase loop
is a circuit of two balanced gates, ticks and a real reflection (Device).
A node can be controlled by its temporal prefix. The existence proof below
does not make such a controller free.
-/

noncomputable section
namespace Echo.Control
open Echo.History

structure Dial where
  c : ℝ
  s : ℝ
  unit : c^2+s^2=1

def phaseOn (t : Dial) (z : Mode) : Mode := Carrier.act (t.c,t.s) z
def phaseOff (t : Dial) (z : Mode) : Mode := Carrier.act (t.c,-t.s) z
def fork (t : Dial) := Device.mixer t.c t.s

theorem implemented (t : Dial) (z : Mode) :
    Device.loop t.c t.s z = (phaseOn t z,0) ∧
    Device.loop t.c (-t.s) z = (phaseOff t z,0) ∧ t.c^2+(-t.s)^2=1 := by
  simp [Device.phase_loop,phaseOn,phaseOff,t.unit]

theorem phase_power (t : Dial) (z : Mode) : power (phaseOn t z) = power z := by
  simp [power,phaseOn,Carrier.act]
  linear_combination (z.1^2+z.2^2)*t.unit

theorem phase_back (t : Dial) (z : Mode) : phaseOff t (phaseOn t z) = z := by
  ext <;> simp [phaseOn,phaseOff,Carrier.act]
  · linear_combination z.1 * t.unit
  · linear_combination z.2 * t.unit

theorem phase_forth (t : Dial) (z : Mode) : phaseOn t (phaseOff t z) = z := by
  ext <;> simp [phaseOn,phaseOff,Carrier.act]
  · linear_combination z.1 * t.unit
  · linear_combination z.2 * t.unit

theorem fork_twice (t : Dial) (v : Mode × Mode) : fork t (fork t v) = v := by
  ext <;> simp [fork,Device.mixer]
  · linear_combination v.1.1 * t.unit
  · linear_combination v.1.2 * t.unit
  · linear_combination v.2.1 * t.unit
  · linear_combination v.2.2 * t.unit

inductive Plan : ℕ → Type
  | tip (t : Dial) : Plan 0
  | join {n : ℕ} (t : Dial) (l r : Plan n) : Plan (n+1)

def send : {n : ℕ} → Plan n → Mode → Details n → Leaves n
  | _, .tip t, z, .empty => .tip (phaseOn t z)
  | _, .join t l r, z, .node d dl dr =>
    .fork (send l (fork t (z,d)).1 dl) (send r (fork t (z,d)).2 dr)

def pull : {n : ℕ} → Plan n → Leaves n → Mode × Details n
  | _, .tip t, .tip z => (phaseOff t z,.empty)
  | _, .join t l r, .fork x y =>
    let a := pull l x
    let b := pull r y
    let m := fork t (a.1,b.1)
    (m.1,.node m.2 a.2 b.2)

variable {n : ℕ}

theorem left_inverse (p : Plan n) (z : Mode) (d : Details n) :
    pull p (send p z d) = (z,d) := by
  induction p generalizing z with
  | tip t => cases d; simp [pull,send,phase_back]
  | join t l r il ir =>
    cases d
    simp only [pull,send,il,ir,Prod.mk.eta,fork_twice]

theorem right_inverse (p : Plan n) (x : Leaves n) :
    send p (pull p x).1 (pull p x).2 = x := by
  induction p with
  | tip t => cases x; simp [pull,send,phase_forth]
  | join t l r il ir =>
    cases x
    simp only [pull,send,Prod.mk.eta,fork_twice,il,ir]

theorem energy (p : Plan n) (z : Mode) (d : Details n) :
    leafPower (send p z d) = power z + detailPower d := by
  induction p generalizing z with
  | tip t => cases d; simp [leafPower,send,phase_power,detailPower]
  | join t l r il ir =>
    cases d with
    | node d dl dr =>
      have a : power (fork t (z,d)).1 + power (fork t (z,d)).2 = power z + power d :=
        Device.mixer_total t.c t.s t.unit (z,d)
      simp only [send,leafPower,il,ir,detailPower]
      linarith

theorem received (p : Plan n) (x : Leaves n) :
    leafPower x = power (pull p x).1 + detailPower (pull p x).2 := by
  simpa only [right_inverse] using energy p (pull p x).1 (pull p x).2

theorem leaf_nn (x : Leaves n) : 0 ≤ leafPower x := by
  induction x with
  | tip z => exact power_nonneg z
  | fork _ _ a b => exact add_nonneg a b

theorem turn (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ t : Dial, fork t ((Real.sqrt (x+y),0),0) =
      ((Real.sqrt x,0),(Real.sqrt y,0)) := by
  let m := Real.sqrt (x+y)
  have hm : m^2=x+y := Real.sq_sqrt (add_nonneg hx hy)
  by_cases h : m=0
  · have ex : x=0 := by nlinarith
    have ey : y=0 := by nlinarith
    exact ⟨⟨1,0,by norm_num⟩,by simp [ex,ey,fork,Device.mixer]⟩
  have u : (Real.sqrt x / m)^2+(Real.sqrt y / m)^2=1 := by
    rw [div_pow,div_pow,← add_div,Real.sq_sqrt hx,Real.sq_sqrt hy,
        ← hm,div_self (pow_ne_zero 2 h)]
  refine ⟨⟨_,_,u⟩, ?_⟩
  change fork _ ((m,0),0) = _
  simp [fork,Device.mixer,div_mul_cancel₀ _ h]

theorem synth (x : Leaves n) :
    ∃ p : Plan n, send p (Real.sqrt (leafPower x),0) (blanks n) = x := by
  induction x with
  | tip z =>
    obtain ⟨c,s,h,t⟩ := Device.polar z
    rw [Device.phase_loop] at t
    refine ⟨.tip ⟨c,s,h⟩,?_⟩
    exact congrArg Leaves.tip (congrArg Prod.fst t)
  | fork x y il ir =>
    obtain ⟨l,hl⟩ := il
    obtain ⟨r,hr⟩ := ir
    obtain ⟨t,ht⟩ := turn _ _ (leaf_nn x) (leaf_nn y)
    exact ⟨.join t l r,by simp only [blanks,leafPower,send,ht,hl,hr]⟩

def template (p : Plan n) := send p (1,0) (blanks n)
theorem universal (x : Leaves n) (h : leafPower x = 1) :
    ∃ p : Plan n, template p = x := by
  obtain ⟨p,hp⟩ := synth x
  exact ⟨p, by simpa [template,h] using hp⟩

#print axioms implemented
#print axioms left_inverse
#print axioms right_inverse
#print axioms energy
#print axioms universal
end Echo.Control
