import Echo.Closure
import Mathlib.Topology.Order.OrderClosed

/-!
Two operational notions of geometry on the same device.
Take the supremum over finite root filters, not over the ideal closure.
The resulting pseudometric separates precisely common-phase classes.
It assigns distance one to *every* pair of distinct basis addresses.
-/
noncomputable section
namespace Echo.Distance
open Filter Topology Echo.Control Echo.History Echo.Projection Echo.Closure

variable {n : ℕ}

abbrev State (n : ℕ) := {x : Leaves n // leafPower x = 1}
def weight (p : Plan n) (x : State n) := power (pull p x.val).1

theorem range_weight (p : Plan n) (x : State n) :
    0 ≤ weight p x ∧ weight p x ≤ 1 := by
  unfold weight
  exact ⟨power_nonneg _,by linarith [x.property,received p x.val,detail_nn (pull p x.val).2]⟩

def values (x y : State n) : Set ℝ :=
  {r | ∃ p : Plan n, allowed p ∧ r = |weight p x - weight p y|}

def separation (x y : State n) := sSup (values x y)

theorem populated (x y : State n) : (values x y).Nonempty := by
  obtain ⟨q,ok,_,_⟩ := dense_filter x.val x.property
  exact ⟨_,q 0,ok 0,rfl⟩

theorem cap (x y : State n) : ∀ r ∈ values x y, r ≤ 1 := by
  rintro _ ⟨p,_,rfl⟩
  obtain ⟨a,b⟩ := range_weight p x
  obtain ⟨c,d⟩ := range_weight p y
  rw [abs_le]
  constructor <;> linarith

theorem witness_le (x y : State n) (p : Plan n) (hp : allowed p) :
    |weight p x - weight p y| ≤ separation x y :=
  le_csSup ⟨1,fun _ => cap x y _⟩ ⟨p,hp,rfl⟩

theorem separation_le (x y : State n) (u : ℝ)
    (h : ∀ p : Plan n, allowed p → |weight p x - weight p y| ≤ u) :
    separation x y ≤ u := by
  apply csSup_le (populated x y)
  rintro _ ⟨p,hp,rfl⟩
  exact h p hp

theorem bounds (x y : State n) : 0 ≤ separation x y ∧ separation x y ≤ 1 := by
  obtain ⟨_,p,hp,rfl⟩ := populated x y
  exact ⟨le_trans (abs_nonneg _) (witness_le x y p hp),csSup_le (populated x y) (cap x y)⟩

theorem commute (x y : State n) : separation x y = separation y x := by
  suffices ∀ a b : State n, separation a b ≤ separation b a from le_antisymm (this x y) (this y x)
  intro a b
  apply separation_le
  intro p hp
  rw [abs_sub_comm]
  exact witness_le b a p hp

theorem triangle (x y z : State n) : separation x z ≤ separation x y + separation y z := by
  apply separation_le
  intro p hp
  exact (abs_sub_le _ (weight p y) _).trans (add_le_add (witness_le x y p hp) (witness_le y z p hp))

theorem self_inner (x : State n) : power (inner x.val x.val) = 1 := by
  apply (same_ray _ _ x.property x.property).mpr
  refine ⟨(1,0),by norm_num [power],?_⟩
  have h (y : Leaves n) : y = twist (1,0) y := by
    clear x
    induction y with
    | tip z => simp [twist,Carrier.act]
    | fork _ _ a b => rw [twist, ← a, ← b]
  exact h x.val

/-- Limit along a single sequence of finite controls selected by x. -/
theorem lower (x y : State n) : 1 - power (inner x.val y.val) ≤ separation x y := by
  obtain ⟨q,hq,_,h⟩ := dense_filter x.val x.property
  have hx := h x.val
  rw [self_inner] at hx
  apply le_of_tendsto (hx.sub (h y.val))
  exact Eventually.of_forall (fun i => le_trans (le_abs_self _) (witness_le x y _ (hq i)))

theorem phase_inner (a : Mode) (x y : Leaves n) :
    inner x (twist a y) = Carrier.act a (inner x y) := by
  induction x with
  | tip u =>
    cases y
    ext <;> simp [inner,twist,product,Carrier.act] <;> ring
  | fork _ _ l r =>
    cases y
    simp only [twist,inner,l,r]
    ext <;> simp [Carrier.act] <;> ring

theorem quotient (x y : State n) :
    separation x y = 0 ↔ ∃ a : Mode, power a = 1 ∧ y.val = twist a x.val := by
  constructor
  · intro h
    apply (same_ray _ _ x.property y.property).mp
    linarith [lower x y,cauchy_unit _ y.val x.property, y.property]
  · rintro ⟨a,u,v⟩
    refine le_antisymm (separation_le _ _ _ ?_) (bounds x y).1
    intro p _
    unfold weight
    rw [root,root,v,phase_inner]
    have h (b : Mode) : power (Carrier.act a b) = power b :=
      Carrier.power_phase a b u
    simp [h]

def zeroTree : (k : ℕ) → Leaves k
  | 0 => .tip 0
  | k+1 => .fork (zeroTree k) (zeroTree k)

def basis : {k : ℕ} → Word k → Leaves k
  | 0,_ => .tip (1,0)
  | k+1,w =>
    let b := basis (k:=k) (fun i => w i.succ)
    if w 0 then .fork (zeroTree k) b else .fork b (zeroTree k)

theorem zeros (x : Leaves n) : inner x (zeroTree n) = 0 ∧ inner (zeroTree n) x = 0 := by
  induction x with
  | tip u => simp [inner,zeroTree,product]
  | fork _ _ l r => simp [inner,zeroTree,l,r]

theorem norm_basis (w : Word n) : leafPower (basis w) = 1 := by
  have hz (k : ℕ) : leafPower (zeroTree k) = 0 := by
    induction k with
    | zero => simp [leafPower,zeroTree]
    | succ j h => simp [zeroTree,leafPower,h]
  induction n with
  | zero => norm_num [basis,leafPower,power]
  | succ k ih =>
    rw [basis]
    cases h : w 0 <;> simp [leafPower,hz,ih]

theorem different (u v : Word n) (h : u ≠ v) : inner (basis u) (basis v) = 0 := by
  induction n with
  | zero => exact (h (Subsingleton.elim _ _)).elim
  | succ k ih =>
    let a : Word k := fun i => u i.succ
    let b : Word k := fun i => v i.succ
    have tail (e : u 0 = v 0) : inner (basis a) (basis b) = 0 := by
      apply ih
      intro g
      apply h
      funext i
      cases i using Fin.cases with
      | zero => exact e
      | succ j => exact congrFun g j
    rw [basis,basis]
    by_cases e : u 0 = v 0
    · have r := tail e
      unfold a b at r
      rw [e]
      cases v 0 <;> simp [inner,r,(zeros (zeroTree k)).1]
    · cases f : u 0 <;> cases g : v 0 <;>
        simp [f,g] at e <;> simp [inner,(zeros _).1,(zeros _).2]

def address (u : Word n) : State n := ⟨basis u,norm_basis u⟩
theorem discrete (u v : Word n) (h : u ≠ v) :
    separation (address u) (address v) = 1 := by
  apply le_antisymm (bounds _ _).2
  have l := lower (address u) (address v)
  simpa [address,different _ _ h] using l

#print axioms bounds
#print axioms triangle
#print axioms lower
#print axioms quotient
#print axioms discrete
end Echo.Distance
