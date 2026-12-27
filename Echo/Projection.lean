import Echo.Control

/-!
A rank-one filter implemented by reversing a state preparation.
Everything is written in pairs of real samples. No random observation is
needed. A tree can prepare any one normalized state. Its action on the
remaining input ports is constrained by the wiring.
-/

noncomputable section
namespace Echo.Projection
open Echo.History Echo.Control
variable {n : ℕ}

/-- Conjugate first argument. -/
def product (x y : Mode) : Mode :=
  (x.1*y.1 + x.2*y.2, x.1*y.2 - x.2*y.1)

def inner : {n : ℕ} → Leaves n → Leaves n → Mode
  | _, .tip a, .tip b => product a b
  | _, .fork x y, .fork u v => inner x u + inner y v

def twist (r : Mode) : {n : ℕ} → Leaves n → Leaves n
  | _, .tip a => .tip (Carrier.act r a)
  | _, .fork x y => .fork (twist r x) (twist r y)

theorem phase_pull (t : Dial) (u v : Mode) :
    product (phaseOn t u) v = product u (phaseOff t v) := by
  ext <;> simp [product,phaseOn,phaseOff,Carrier.act] <;> ring

theorem fork_pull (t : Dial) (z u v : Mode) :
    product (Control.fork t (z,0)).1 u + product (Control.fork t (z,0)).2 v =
    product z (Control.fork t (u,v)).1 := by
  ext <;> simp [product,Control.fork,Device.mixer] <;> ring

theorem adjoint (p : Plan n) (z : Mode) (y : Leaves n) :
    inner (send p z (blanks n)) y = product z (pull p y).1 := by
  induction p generalizing z with
  | tip t =>
    cases y
    exact phase_pull t _ _
  | join t l r il ir =>
    cases y
    simp only [send,blanks,pull,inner,il,ir,fork_pull]

theorem root (p : Plan n) (y : Leaves n) :
    (pull p y).1 = inner (template p) y := by
  simp [template,adjoint,product]

theorem equivariant (p : Plan n) (a z : Mode) :
    send p (Carrier.act a z) (blanks n) = twist a (send p z (blanks n)) := by
  induction p generalizing z with
  | tip t =>
    have h : phaseOn t (Carrier.act a z) = Carrier.act a (phaseOn t z) := by
      ext <;> simp [phaseOn,Carrier.act] <;> ring
    simp [blanks,send,twist,h]
  | join t l r il ir =>
    have h : Control.fork t (Carrier.act a z,0) =
        (Carrier.act a (Control.fork t (z,0)).1,Carrier.act a (Control.fork t (z,0)).2) := by
      ext <;> simp [Control.fork,Device.mixer,Carrier.act] <;> ring
    simp only [send,blanks,h,il,ir,twist]

theorem phase_seed (p : Plan n) (a : Mode) :
    send p a (blanks n) = twist a (template p) := by
  simpa [Carrier.act,template] using equivariant p a (1,0)

theorem detail_nn (d : Details n) : 0 ≤ detailPower d := by
  induction d with
  | empty => exact le_rfl
  | node v _ _ i j => exact add_nonneg (add_nonneg (power_nonneg v) i) j

theorem detail_zero (d : Details n) : detailPower d = 0 ↔ d = blanks n := by
  induction d with
  | empty => simp [detailPower,blanks]
  | node v x y i j =>
    rw [detailPower, add_eq_zero_iff_of_nonneg (add_nonneg (power_nonneg _) (detail_nn x))
      (detail_nn y),add_eq_zero_iff_of_nonneg (power_nonneg _) (detail_nn x),power_eq_zero,i,j]
    simp [blanks,and_assoc]

/-- A normalized template can be selected by a circuit. The inverse
routes exactly its complex overlap to the source port for EVERY input. -/
theorem filter (x : Leaves n) (hx : leafPower x = 1) :
    ∃ p : Plan n, template p = x ∧ ∀ y : Leaves n,
       (pull p y).1 = inner x y ∧
       power (inner x y) + detailPower (pull p y).2 = leafPower y := by
  obtain ⟨p, rfl⟩ := universal x hx
  refine ⟨p,rfl,fun y => ⟨root p y,?_⟩⟩
  rw [← root, ← received]

theorem cauchy_unit (x y : Leaves n) (hx : leafPower x = 1) :
    power (inner x y) ≤ leafPower y := by
  obtain ⟨p,_,h⟩ := filter x hx
  linarith [(h y).2,detail_nn (pull p y).2]

/-- Exact identifiability of pure states using just the filter family.
The condition is on weights in repeatable preparations, not actual clicks. -/
theorem same_ray (x y : Leaves n) (hx : leafPower x = 1) (hy : leafPower y = 1) :
    power (inner x y) = 1 ↔ ∃ a : Mode, power a = 1 ∧ y = twist a x := by
  obtain ⟨p,rfl⟩ := universal x hx
  rw [← root]
  constructor
  · intro h
    have hzero := (detail_zero (pull p y).2).mp (by linarith [received p y])
    refine ⟨(pull p y).1,h,?_⟩
    have h' := right_inverse p y
    rw [hzero, phase_seed] at h'
    exact h'.symm
  · rintro ⟨a,ha,rfl⟩
    rw [← phase_seed, left_inverse]
    exact ha

def right : Leaves (n+1) → Leaves n
  | .fork _ y => y

/-- A hard wiring zero. A left detail input cannot light a right output
in a single outward tree, despite access to all the continuous dials. -/
theorem left_block (p : Plan (n+1)) (d : Details n) :
    leafPower (right (send p 0 (.node 0 d (blanks n)))) = 0 := by
  cases p
  simp [send,right,energy,Control.fork,Device.mixer,(detail_zero (blanks n)).mpr rfl]

theorem right_block (p : Plan (n+1)) (d : Details n) :
    leafPower (right (send p 0 (.node 0 (blanks n) d))) = detailPower d := by
  cases p
  simp [send,right,energy,Control.fork,Device.mixer]

/-- Even a permutation of two whole equal-size input detail subtrees in
front of a legal tree can demand a transformation no single tree realizes. -/
theorem no_swap (p q : Plan (n+2)) :
    ¬ ∀ (z u : Mode) (d e : Details (n+1)),
        send p z (.node u d e) = send q z (.node u e d) := by
  intro h
  let d : Details (n+1) := .node (1,0) (blanks n) (blanks n)
  have e := congrArg (fun a => leafPower (right a)) (h 0 0 d (blanks (n+1)))
  simp only [left_block,right_block] at e
  have hn := (detail_zero d).mp e.symm
  simp [d,blanks] at hn

#print axioms filter
#print axioms cauchy_unit
#print axioms same_ray
#print axioms no_swap
end Echo.Projection
