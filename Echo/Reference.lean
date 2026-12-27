import Echo.Device

/-!
# Which return can an observer verify?

A deterministic adaptive protocol sees a transcript and a final decision.
The residual state may change after every query. If global clock shifts
leave the answer fixed and shift the residual state in the same way, every
adaptive transcript is blind to the shift. A separate phase reference can
break that symmetry on the unknown input alone.
-/

noncomputable section
namespace Echo.Reference
open Echo.Carrier Echo.Device

variable {X A B : Type}

/-- The first component is observed. The second is whatever state survives. -/
def Symmetric (T : X → X) (query : X → A × X) : Prop :=
  ∀ x, query (T x) = ((query x).1, T (query x).2)

/-- A commuting processor followed by an invariant reading satisfies the rule.
An update chosen by the answer may discard the signal if it also commutes. -/
theorem compose {T U : X → X} {R : X → A} {update : A → X → X}
    (comm : ∀ x, U (T x) = T (U x)) (inv : ∀ x, R (T x) = R x)
    (post : ∀ a x, update a (T x) = T (update a x)) :
    Symmetric T (fun x => (R (U x), update (R (U x)) (U x))) := by
  intro x
  simp only [comm, inv, post]

/-- The next experiment depends on the observed answer. Every branch terminates. -/
inductive Program (T : X → X) (Answer Result : Type)
  | stop (result : Result)
  | ask (query : X → Answer × X) (rule : Symmetric T query)
      (next : Answer → Program T Answer Result)

variable {T : X → X}

def run : Program T A B → X → List A × B
  | .stop result, _ => ([], result)
  | .ask query _ next, x =>
    let q := query x
    let rest := run (next q.1) q.2
    (q.1 :: rest.1, rest.2)

/-- Equality includes the number and order of observations and the verdict. -/
theorem blind (p : Program T A B) (x : X) : run p (T x) = run p x := by
  induction p generalizing x with
  | stop _ => rfl
  | ask query rule next ih => simp only [run, rule x, ih]

def global {ι : Type} (f : ι → Mode) (i : ι) : Mode := J (f i)

theorem register_blind {ι : Type} (p : Program (global (ι := ι)) A B) (f : ι → Mode) :
    run p (fun i => J (f i)) = run p f := blind p f

/-- Start sampling a valid periodic frame one sample late. This is the
inverse of the backward shift J. No boundary between frames enters here. -/
def late (x : Mode) : Mode := (x.2, -x.1)

theorem register_late_blind {ι : Type} (p : Program (global (ι := ι)) A B) (f : ι → Mode) :
    run p (fun i => late (f i)) = run p f := by
  have h : global (fun i => late (f i)) = f := by
    funext i
    simp [global, late, J]
  exact (blind p (fun i => late (f i))).symm.trans (congrArg (run p) h)

theorem invariant_power (x : Mode) : power (J x) = power x := by
  simp [power, J, add_comm]

theorem commuting_mixer (c s : ℝ) (x y : Mode) :
    mixer c s (J x, J y) = (J (mixer c s (x,y)).1, J (mixer c s (x,y)).2) := by
  ext <;> simp [mixer, J] <;> ring

theorem tick_changes (x : Mode) (hx : x ≠ 0) : J x ≠ x := by
  intro e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [J] at a b
  apply hx
  exact Prod.ext (by change x.1 = 0; linarith) (by change x.2 = 0; linarith)

/-- Even recognizing a single known nonzero target fails within this test class. -/
theorem cannot_verify (p : Program J A Bool) (z : Mode) (hz : z ≠ 0) :
    ¬ ∀ x, (run p x).2 = true ↔ x = z := by
  intro ok
  apply tick_changes z hz
  exact (ok (J z)).mp (by rw [blind]; exact (ok z).mpr rfl)

/-! ## One unknown signal and one supplied reference -/

def contrast (x y : Mode) : ℝ := power (H (x,y)).1 - power (H (x,y)).2

theorem contrast_eq (x y : Mode) :
    contrast x y = 2 * (x.1 * y.1 + x.2 * y.2) := by
  simp [contrast, power, H, mixer]
  ring_nf
  rw [r_sq]
  ring

/-- A direct comparison uses one balanced gate with the expected vector in
the other port. -/
theorem dark_iff (x z : Mode) : power (H (x,z)).2 = 0 ↔ x = z := by
  have e : 2 * power (H (x,z)).2 = (x.1-z.1)^2 + (x.2-z.2)^2 := by
    simp [power, H, mixer]
    ring_nf
    rw [r_sq]
    ring
  constructor
  · intro h
    rw [h, mul_zero] at e
    have a : (x.1-z.1)^2 = 0 := by nlinarith [sq_nonneg (x.2-z.2)]
    have b : (x.2-z.2)^2 = 0 := by nlinarith [sq_nonneg (x.1-z.1)]
    exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp a)) (sub_eq_zero.mp (sq_eq_zero_iff.mp b))
  · rintro rfl
    simp [power, H, mixer]

/-- With the expected signed source supplied on the reference port, the
off-by-one error puts a full source power in the difference output. -/
theorem late_power (x : Mode) : power (H (late x,x)).2 = power x := by
  simp [power, H, mixer, late]
  ring_nf
  rw [r_sq]
  ring

/-- Split each of the two inputs once against a blank. Compare the first
pair directly and the second pair after one tick of the reference arm.
No second preparation of the unknown input is used. -/
def readings (x p : Mode) : Mode :=
  let u := H (x,0)
  let v := H (p,0)
  (contrast u.1 v.1, contrast u.2 (J v.2))

theorem readings_eq (x p : Mode) :
    readings x p = (x.1*p.1+x.2*p.2, x.2*p.1-x.1*p.2) := by
  apply Prod.ext <;> simp [readings, contrast_eq, J, H, mixer] <;>
    ring_nf <;> rw [r_sq] <;> ring

theorem unit_reference (x : Mode) : readings x (1,0) = x := by
  rw [readings_eq]
  simp

def decode (p y : Mode) : Mode := (power p)⁻¹ • act p y

theorem recover (x p : Mode) (hp : 0 < power p) : decode p (readings x p) = x := by
  have e : act p (readings x p) = power p • x := by
    rw [readings_eq]
    apply Prod.ext <;> simp [act, power] <;> ring
  rw [decode, e, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

/-- Co-rotating the reference erases the distinction. -/
theorem shared_tick (x p : Mode) : readings (J x) (J p) = readings x p := by
  rw [readings_eq, readings_eq]
  apply Prod.ext <;> simp [J] <;> ring

theorem fixed_tick (x p : Mode) (hx : x ≠ 0) (hp : 0 < power p) :
    readings (J x) p ≠ readings x p := by
  intro e
  apply tick_changes x hx
  exact (recover (J x) p hp).symm.trans ((congrArg (decode p) e).trans (recover x p hp))

#print axioms compose
#print axioms blind
#print axioms register_blind
#print axioms register_late_blind
#print axioms invariant_power
#print axioms commuting_mixer
#print axioms cannot_verify
#print axioms dark_iff
#print axioms late_power
#print axioms readings_eq
#print axioms unit_reference
#print axioms recover
#print axioms shared_tick
#print axioms fixed_tick
end Echo.Reference
