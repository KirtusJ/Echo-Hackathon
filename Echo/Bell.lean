import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Four addressed real modes

Two bits address modes at a single site. The same array type stores signed real
amplitudes before readout and nonnegative weights after readout. All transforms
below can act directly on real waves. The two slots of a gate are output and
input in that order. A false bit represents index 0 and sign +1.

The observation rule here is the square. No random outcome, separation of
laboratories or independence of physical setting generators is assumed.
-/

noncomputable section
namespace Echo.Bell

abbrev Array₂ := Bool → Bool → ℝ

/-- One output amplitude of a balanced division of a unit signal. -/
def h : ℝ := 1 / Real.sqrt 2

theorem h_sq : h ^ 2 = 1 / 2 := by
  rw [h, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]

/-- Mix the first address bit, for each value of the second. -/
def first (M f : Array₂) (a j : Bool) : ℝ :=
  M a false * f false j + M a true * f true j

/-- Mix the second address bit, for each value of the first. -/
def second (M f : Array₂) (i b : Bool) : ℝ :=
  M b false * f i false + M b true * f i true

theorem separate_actions_commute (M N f : Array₂) :
    first M (second N f) = second N (first M f) := by
  funext a b
  unfold first second
  ring

/-- The equal sum and difference device. -/
def H (i j : Bool) : ℝ := if i && j then -h else h

/-- The first analyser is either the identity or the balanced device. -/
def A (x i j : Bool) : ℝ := if x then H i j else if i = j then 1 else 0

/-- Rows are (4, ±3)/5 and (∓3, 4)/5. -/
def B (y i j : Bool) : ℝ :=
  let s : ℝ := if y then -(3 / 5) else 3 / 5
  if i = j then 4 / 5 else if i then -s else s

def Lossless (M : Array₂) : Prop :=
  ∀ u v : ℝ, (M false false * u + M false true * v)^2 +
    (M true false * u + M true true * v)^2 = u^2 + v^2

theorem A_lossless (x : Bool) : Lossless (A x) := by
  intro u v
  cases x
  · simp [A]
  · calc
      _ = 2 * h^2 * (u^2 + v^2) := by simp [A, H]; ring
      _ = _ := by rw [h_sq]; ring

theorem B_lossless (y : Bool) : Lossless (B y) := by
  intro u v
  cases y <;> simp [B] <;> ring

theorem A_twice (x : Bool) (f : Array₂) : first (A x) (first (A x) f) = f := by
  funext a b
  cases x
  · cases a <;> simp [first, A]
  · calc
      _ = 2 * h^2 * f a b := by cases a <;> simp [first, A, H] <;> ring
      _ = _ := by rw [h_sq]; ring

theorem B_inverse (y : Bool) (f : Array₂) : second (B (!y)) (second (B y) f) = f := by
  funext a b
  cases y <;> cases b <;> simp [second, B] <;> ring

/-- Feed two amplitudes into modes 00 and 10. Modes 01 and 11 are blank. -/
def blank (u v : ℝ) (i j : Bool) : ℝ := if j then 0 else if i then v else u

/-- The reversible permutation 10 ↔ 11, fixing 00 and 01. -/
def route (f : Array₂) (i j : Bool) : ℝ := f i (if i then !j else j)

theorem route_twice (f : Array₂) : route (route f) = f := by
  funext i j
  cases i <;> simp [route]

/-- On a blank second bit the address label is repeated. -/
theorem route_label (u v : ℝ) (i j : Bool) :
    route (blank u v) i j = if i = j then (if i then v else u) else 0 := by
  cases i <;> cases j <;> rfl

def prepared : Array₂ := route (first H (blank 1 0))

theorem split : first H (blank 1 0) = blank h h := by
  funext i j
  cases i <;> cases j <;> simp [first, blank, H]

theorem prepared_entries (i j : Bool) :
    prepared i j = if i = j then h else 0 := by
  rw [prepared, split, route_label]
  simp

/-- Even this single prepared input cannot be a product of two real vectors. -/
theorem no_product :
    ¬ ∃ u v : Bool → ℝ, ∀ i j, prepared i j = u i * v j := by
  rintro ⟨u, v, e⟩
  have det : prepared false false * prepared true true =
      prepared false true * prepared true false := by
    simp only [e]
    ring
  simp [prepared_entries, ← pow_two, h_sq] at det

def amplitude (x y : Bool) : Array₂ := second (B y) (first (A x) prepared)

/-- Undo both analysers, the routing, and the preparation, before readout. -/
theorem reverse_circuit (x y : Bool) :
    first H (route (first (A x) (second (B (!y)) (amplitude x y)))) = blank 1 0 := by
  rw [amplitude, B_inverse, A_twice, prepared, route_twice]
  exact A_twice true (blank 1 0)

/-- Two alternatives reach each output. Their signed amplitudes add. -/
theorem path_sum (x y a b : Bool) :
    amplitude x y a b =
      h * (A x a false * B y b false + A x a true * B y b true) := by
  simp [amplitude, first, second, prepared_entries]
  ring

def intensity (x y a b : Bool) : ℝ := (amplitude x y a b)^2

/-- The target correlations, stated separately for comparison with the circuit. -/
def target (x y : Bool) : ℝ :=
  if x then (if y then -(24 / 25) else 24 / 25) else 7 / 25

theorem intensity_law (x y a b : Bool) :
    intensity x y a b = (1 + if a = b then target x y else -target x y) / 4 := by
  rw [intensity, path_sum, mul_pow, h_sq]
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [A, B, H, target] <;> ring_nf <;> norm_num [h_sq]

theorem nonnegative (x y a b : Bool) : 0 ≤ intensity x y a b :=
  sq_nonneg _

theorem marginal_first (x y a : Bool) :
    intensity x y a false + intensity x y a true = 1 / 2 := by
  cases a <;> simp [intensity_law] <;> ring

theorem marginal_second (x y b : Bool) :
    intensity x y false b + intensity x y true b = 1 / 2 := by
  cases b <;> simp [intensity_law] <;> ring

def total (f : Array₂) : ℝ := (f false false + f false true) + (f true false + f true true)

theorem normalized (x y : Bool) : total (intensity x y) = 1 := by
  rw [total, marginal_first, marginal_first]
  norm_num

def corr (f : Array₂) : ℝ := f false false - f false true - f true false + f true true

def chsh (E : Array₂) : ℝ := E false false + E false true + E true false - E true true

def observed (x y : Bool) : ℝ := corr (intensity x y)

theorem observed_eq (x y : Bool) : observed x y = target x y := by
  simp [observed, corr, intensity_law]
  ring

theorem chsh_value : chsh observed = 62 / 25 := by
  norm_num [chsh, observed_eq, target]

/-! ## Dephasing control -/

/-- Squaring the paths separately removes precisely their cross term. -/
def incoherent (x y a b : Bool) : ℝ :=
  h^2 * ((A x a false * B y b false)^2 + (A x a true * B y b true)^2)

/-- Same two input weights with a sign change on the second occupied mode. -/
def opposite (x y a b : Bool) : ℝ :=
  (second (B y) (first (A x) (route (blank h (-h)))) a b)^2

theorem sign_average (x y a b : Bool) :
    incoherent x y a b = (intensity x y a b + opposite x y a b) / 2 := by
  rw [intensity, path_sum]
  simp [incoherent, opposite, first, second, route_label]
  ring

theorem incoherent_law (x y a b : Bool) :
    incoherent x y a b = if x then 1 / 4 else intensity x y a b := by
  rw [incoherent, h_sq, intensity_law]
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [A, B, H, mul_pow, h_sq, target]

/-- For visibility between zero and one this interpolates between the separate
path intensities and the coherent circuit. -/
def visible (v : ℝ) (x y a b : Bool) : ℝ :=
  v * intensity x y a b + (1 - v) * incoherent x y a b

theorem visible_law (v : ℝ) (x y a b : Bool) :
    visible v x y a b =
      (1 + (if x then v else 1) * (if a = b then target x y else -target x y)) / 4 := by
  rw [visible, incoherent_law, intensity_law]
  cases x <;> by_cases he : a = b <;> simp [he] <;> ring

theorem visible_nonneg (v : ℝ) (hv : 0 ≤ v) (hu : v ≤ 1) (x y a b : Bool) :
    0 ≤ visible v x y a b := by
  have hi : 0 ≤ incoherent x y a b := by
    rw [incoherent]
    exact mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact add_nonneg (mul_nonneg hv (nonnegative x y a b)) (mul_nonneg (sub_nonneg.mpr hu) hi)

theorem visible_marginal_first (v : ℝ) (x y a : Bool) :
    visible v x y a false + visible v x y a true = 1 / 2 := by
  cases a <;> simp [visible_law] <;> ring

theorem visible_marginal_second (v : ℝ) (x y b : Bool) :
    visible v x y false b + visible v x y true b = 1 / 2 := by
  cases b <;> simp [visible_law] <;> ring

theorem visible_normalized (v : ℝ) (x y : Bool) : total (visible v x y) = 1 := by
  rw [total, visible_marginal_first, visible_marginal_first]
  norm_num

theorem visible_corr (v : ℝ) (x y : Bool) :
    corr (visible v x y) = (if x then v else 1) * target x y := by
  simp [corr, visible_law]
  ring

abbrev Readout := Bool → Bool → Array₂

def statistic (P : Readout) : ℝ := chsh fun x y => corr (P x y)

theorem visible_chsh (v : ℝ) : statistic (visible v) = (14 + 48 * v) / 25 := by
  simp [statistic, chsh, visible_corr, target]
  ring

/-! ## What the four settings rule out -/

/-- A complete assignment of the left bit at settings 0 and 1, followed by
the right bit at settings 0 and 1. There are sixteen possible assignments. -/
abbrev Plan := (Bool × Bool) × (Bool × Bool)

def response (p : Plan) (x y a b : Bool) : ℝ :=
  if (if x then p.1.2 else p.1.1) = a ∧ (if y then p.2.2 else p.2.1) = b
    then 1 else 0

/-- One set of weights is used at *all* setting pairs. -/
def mixed (w : Plan → ℝ) (x y a b : Bool) : ℝ :=
  ∑ p : Plan, w p * response p x y a b

def HasJoint (P : Readout) : Prop :=
  ∃ w : Plan → ℝ, (∀ p, 0 ≤ w p) ∧ (∑ p, w p) = 1 ∧ P = mixed w

theorem deterministic (p : Plan) :
    statistic (response p) = 2 ∨ statistic (response p) = -2 := by
  rcases p with ⟨⟨l, m⟩, ⟨r, s⟩⟩
  cases l <;> cases m <;> cases r <;> cases s <;>
    norm_num [statistic, chsh, corr, response]

theorem linear_statistic (w : Plan → ℝ) :
    statistic (mixed w) = ∑ p, w p * statistic (response p) := by
  simp only [statistic, chsh, corr, mixed, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem convex_bound (w : Plan → ℝ) (hw : ∀ p, 0 ≤ w p) (hs : (∑ p, w p) = 1) :
    |statistic (mixed w)| ≤ 2 := by
  rw [linear_statistic]
  calc
    _ ≤ ∑ p, |w p * statistic (response p)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p, w p * 2 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [abs_mul, abs_of_nonneg (hw p)]
      rcases deterministic p with e | e <;> rw [e] <;> norm_num
    _ = 2 := by rw [← Finset.sum_mul, hs, one_mul]

theorem joint_bound {P : Readout} (hp : HasJoint P) : |statistic P| ≤ 2 := by
  obtain ⟨w, hw, hs, rfl⟩ := hp
  exact convex_bound w hw hs

theorem no_common_table : ¬ HasJoint intensity := by
  intro hp
  have bound : |chsh observed| ≤ 2 := joint_bound hp
  rw [chsh_value] at bound
  have upper := (abs_le.mp bound).2
  norm_num at upper

/-! ## Exact converse on this one-parameter family -/

/-- Four classes of four assignments. For equal right bits the first left
response decides which weight to use. Otherwise the second left response does. -/
def witness (v : ℝ) (p : Plan) : ℝ :=
  if p.2.1 = p.2.2 then
    if p.1.1 = p.2.1 then (32 - 24 * v) / 200 else (18 - 24 * v) / 200
  else if p.1.2 = p.2.1 then 6 * v / 25 else 0

theorem witness_nonneg (v : ℝ) (hv : 0 ≤ v) (ht : v ≤ 3 / 4) (p : Plan) :
    0 ≤ witness v p := by
  unfold witness
  split_ifs <;> linarith

theorem witness_sum (v : ℝ) : (∑ p, witness v p) = 1 := by
  simp [Plan, Fintype.sum_prod_type, Fintype.sum_bool, witness]
  ring

theorem witness_correct (v : ℝ) : visible v = mixed (witness v) := by
  funext x y a b
  rw [visible_law, mixed]
  simp [Plan, Fintype.sum_prod_type, Fintype.sum_bool, witness, response]
  cases x <;> cases y <;> cases a <;> cases b <;> simp [target] <;> ring

/-- Necessity uses the four correlations. Sufficiency matches every individual
output weight. The upper bound v ≤ 1 is only needed for interpretation as a
convex mixture of coherent and incoherent readouts. -/
theorem visibility_threshold (v : ℝ) (hv : 0 ≤ v) :
    HasJoint (visible v) ↔ v ≤ 3 / 4 := by
  constructor
  · intro hp
    have upper := (abs_le.mp (joint_bound hp)).2
    rw [visible_chsh] at upper
    linarith
  · intro ht
    exact ⟨witness v, witness_nonneg v hv ht, witness_sum v, witness_correct v⟩

#print axioms no_product
#print axioms reverse_circuit
#print axioms intensity_law
#print axioms normalized
#print axioms chsh_value
#print axioms sign_average
#print axioms visible_normalized
#print axioms joint_bound
#print axioms no_common_table
#print axioms visibility_threshold

end Echo.Bell
