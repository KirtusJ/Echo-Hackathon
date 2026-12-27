import Echo.Records
import Mathlib.Data.Fintype.BigOperators

/-!
# Can an exact return keep a record of an unknown signal?

The final map acts on a finite real array of signal and register coordinates.
It preserves inner products, starts the register in one fixed unit state and
is required to return a product of the original signal with a record.
The hypotheses explicitly concern signed vectors and a real product rule.
-/

noncomputable section
open Finset Echo.Records

namespace Echo.Recorder

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def joint (x : ι → ℝ) (p : κ → ℝ) (ij : ι × κ) : ℝ := x ij.1 * p ij.2

def Preserves (U : (ι × κ → ℝ) → (ι × κ → ℝ)) : Prop :=
  ∀ a b, visibility (U a) (U b) = visibility a b

def run (U : (ι × κ → ℝ) → (ι × κ → ℝ)) (ready : κ → ℝ) (x : ι → ℝ) :=
  U (joint x ready)

theorem self_dot (x : ι → ℝ) : visibility x x = energy x := by
  simp only [visibility, energy, pow_two]

theorem dot_swap (x y : ι → ℝ) : visibility x y = visibility y x := by
  simp only [visibility, mul_comm]

theorem joint_dot (x y : ι → ℝ) (p q : κ → ℝ) :
    visibility (joint x p) (joint y q) = visibility x y * visibility p q := by
  simp only [visibility, joint, Fintype.sum_prod_type]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem joint_energy (x : ι → ℝ) (p : κ → ℝ) :
    energy (joint x p) = energy x * energy p := by
  rw [← self_dot, joint_dot, self_dot, self_dot]

/-- Euclidean distance in the full array of amplitudes. -/
def error (a b : ι → ℝ) := Real.sqrt (energy (a - b))

theorem energy_nonneg (x : ι → ℝ) : 0 ≤ energy x :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem unit_error_sq (a b : ι → ℝ) (ha : energy a = 1) (hb : energy b = 1) :
    error a b ^ 2 = 2 - 2 * visibility a b := by
  have h : energy (a - b) = wave a b 1 (-1) := by
    congr 1
    funext i
    simp [sub_eq_add_neg]
  rw [error, Real.sq_sqrt (energy_nonneg _), h, expansion, ha, hb]
  ring

theorem unit_dot_bound (a b : ι → ℝ) (hb : energy b = 1) :
    |visibility a b| ≤ Real.sqrt (energy a) := by
  have h : 0 ≤ wave a b 1 (-visibility a b) := energy_nonneg _
  rw [expansion, hb] at h
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  nlinarith

theorem dot_change (a b c d : ι → ℝ) (hb : energy b = 1) (hc : energy c = 1) :
    |visibility a b - visibility c d| ≤ error a c + error b d := by
  have sub (x y z : ι → ℝ) :
      visibility (x - y) z = visibility x z - visibility y z := by
    simp only [visibility, Pi.sub_apply, sub_mul, sum_sub_distrib]
  have h : visibility a b - visibility c d =
      visibility (a - c) b + visibility (b - d) c := by
    rw [sub, sub, dot_swap b c, dot_swap d c]
    ring
  rw [h]
  exact (abs_add_le _ _).trans
    (add_le_add (unit_dot_bound _ b hb) (unit_dot_bound _ c hc))

/-- The scalar used in the balanced superposition. -/
def h : ℝ := Real.sqrt (1 / 2)

theorem h_sq : h^2 = 1 / 2 := Real.sq_sqrt (by norm_num)

def plus (x y : ι → ℝ) (i : ι) : ℝ := h * x i + h * y i

theorem plus_dot (x y z : ι → ℝ) :
    visibility (plus x y) z = h * (visibility x z + visibility y z) := by
  simp only [visibility, plus, mul_add, mul_sum, ← sum_add_distrib, add_mul, mul_assoc]

theorem plus_unit (x y : ι → ℝ) (hx : energy x = 1) (hy : energy y = 1)
    (hxy : visibility x y = 0) : energy (plus x y) = 1 := by
  change wave x y h h = 1
  rw [expansion, hx, hy, hxy, h_sq]
  norm_num

theorem plus_projections (x y : ι → ℝ) (hx : energy x = 1) (hy : energy y = 1)
    (hxy : visibility x y = 0) :
    visibility x (plus x y) = h ∧ visibility y (plus x y) = h := by
  rw [dot_swap x, dot_swap y, plus_dot, plus_dot, self_dot, self_dot, dot_swap y x,
    hx, hy, hxy]
  simp

theorem unit_dot_one (a b : ι → ℝ) (ha : energy a = 1) (hb : energy b = 1)
    (hab : visibility a b = 1) : a = b := by
  apply (perfect_iff a b).mp
  rw [(law a b ha hb).1, hab]
  norm_num

variable {U : (ι × κ → ℝ) → (ι × κ → ℝ)} {ready p q : κ → ℝ} {x y : ι → ℝ}

theorem run_dot (hu : Preserves U) (hr : energy ready = 1) (a b : ι → ℝ) :
    visibility (run U ready a) (run U ready b) = visibility a b := by
  rw [run, run, hu, joint_dot, self_dot, hr, mul_one]

theorem run_unit (hu : Preserves U) (hr : energy ready = 1) (hx : energy x = 1) :
    energy (run U ready x) = 1 := by
  rw [← self_dot, run_dot hu hr, self_dot, hx]

theorem record_unit (hu : Preserves U) (hr : energy ready = 1) (hx : energy x = 1)
    (rx : run U ready x = joint x p) : energy p = 1 := by
  have e := run_unit hu hr hx
  rwa [rx, joint_energy, hx, one_mul] at e

/-- Nonorthogonal inputs restored exactly cannot leave different records. -/
theorem overlapping (hu : Preserves U) (hr : energy ready = 1)
    (hx : energy x = 1) (hy : energy y = 1) (hxy : visibility x y ≠ 0)
    (rx : run U ready x = joint x p) (ry : run U ready y = joint y q) : p = q := by
  have e := run_dot hu hr x y
  rw [rx, ry, joint_dot] at e
  have vp : visibility p q = 1 := mul_left_cancel₀ hxy (e.trans (mul_one _).symm)
  exact unit_dot_one p q (record_unit hu hr hx rx) (record_unit hu hr hy ry) vp

/-- If the device also commutes with a lifted clock shift, the shifted
overlap is available. For packed complex coordinates this can detect a purely
imaginary overlap. The record factor is real in this product model. -/
theorem shifted_overlap (hu : Preserves U) (hr : energy ready = 1)
    (J : (ι → ℝ) → (ι → ℝ)) (W : (ι × κ → ℝ) → (ι × κ → ℝ))
    (lift : ∀ a b, W (joint a b) = joint (J a) b)
    (comm : ∀ f, U (W f) = W (U f))
    (hj : energy (J x) = 1) (hy : energy y = 1) (hxy : visibility (J x) y ≠ 0)
    (rx : run U ready x = joint x p) (ry : run U ready y = joint y q) : p = q := by
  apply overlapping hu hr hj hy hxy _ ry
  unfold run at rx ⊢
  rw [← lift, comm, rx, lift]

/-- Covering the entire unit sphere forces one common record. For an
orthogonal pair the proof uses only one additional preparation. -/
theorem universal (hu : Preserves U) (hr : energy ready = 1)
    (tag : (ι → ℝ) → (κ → ℝ))
    (restore : ∀ a, energy a = 1 → run U ready a = joint a (tag a))
    (hx : energy x = 1) (hy : energy y = 1) : tag x = tag y := by
  by_cases hxy : visibility x y = 0
  · have hz := plus_unit x y hx hy hxy
    have hn : h ≠ 0 := by
      intro he
      have hs := h_sq
      norm_num [he] at hs
    obtain ⟨left, right⟩ := plus_projections x y hx hy hxy
    have a := overlapping hu hr hx hz (left ▸ hn : visibility x (plus x y) ≠ 0)
      (restore _ hx) (restore _ hz)
    have b := overlapping hu hr hy hz (right ▸ hn : visibility y (plus x y) ≠ 0)
      (restore _ hy) (restore _ hz)
    exact a.trans b.symm
  · exact overlapping hu hr hx hy hxy (restore _ hx) (restore _ hy)

/-- Approximate return with chosen unit tags. Both errors are distances to
the requested products and include any residual correlations. -/
theorem tradeoff (hu : Preserves U) (hr : energy ready = 1)
    (hx : energy x = 1) (hy : energy y = 1) (hp : energy p = 1) (hq : energy q = 1) :
    |visibility x y| * (1 - visibility p q) ≤
      error (run U ready x) (joint x p) + error (run U ready y) (joint y q) := by
  have he := dot_change (run U ready x) (run U ready y) (joint x p) (joint y q)
    (run_unit hu hr hy) (by rw [joint_energy, hx, hp, mul_one])
  have factor : visibility x y - visibility x y * visibility p q =
      visibility x y * (1 - visibility p q) := by ring
  rw [run_dot hu hr, joint_dot, factor, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (interval p q hp hq).2)] at he
  exact he

/-! ## Sharp obstruction on a third input -/

/-- Inner product preservation already enforces superposition here. -/
theorem run_plus (hu : Preserves U) (hr : energy ready = 1)
    (hx : energy x = 1) (hy : energy y = 1) (hxy : visibility x y = 0) :
    run U ready (plus x y) = plus (run U ready x) (run U ready y) := by
  have hz := plus_unit x y hx hy hxy
  apply unit_dot_one _ _ (run_unit hu hr hz)
    (plus_unit _ _ (run_unit hu hr hx) (run_unit hu hr hy) ((run_dot hu hr x y).trans hxy))
  rw [dot_swap, plus_dot, run_dot hu hr, run_dot hu hr, ← plus_dot, self_dot, hz]

theorem superposition_error (hu : Preserves U) (hr : energy ready = 1)
    (hx : energy x = 1) (hy : energy y = 1) (hxy : visibility x y = 0)
    (rx : run U ready x = joint x p) (ry : run U ready y = joint y q)
    (t : κ → ℝ) (ht : energy t = 1) :
    error (run U ready (plus x y)) (joint (plus x y) t)^2 =
      2 - (visibility p t + visibility q t) := by
  have hz := plus_unit x y hx hy hxy
  obtain ⟨left, right⟩ := plus_projections x y hx hy hxy
  rw [unit_error_sq _ _ (run_unit hu hr hz) (by rw [joint_energy, hz, ht, mul_one]),
    run_plus hu hr hx hy hxy, rx, ry, plus_dot, joint_dot, joint_dot, left, right,
    ← mul_add, ← mul_assoc h h, ← pow_two, h_sq]
  ring

theorem tag_sum (hp : energy p = 1) (hq : energy q = 1) :
    energy (p + q) = 2 + 2 * visibility p q := by
  have hsum : energy (p + q) = wave p q 1 1 := by
    unfold wave
    congr 1
    funext i
    simp
  rw [hsum, expansion, hp, hq]
  ring

/-- A lower bound for any unit target record on the balanced sum. -/
theorem superposition_bound (hu : Preserves U) (hr : energy ready = 1)
    (hx : energy x = 1) (hy : energy y = 1) (hxy : visibility x y = 0)
    (rx : run U ready x = joint x p) (ry : run U ready y = joint y q)
    (t : κ → ℝ) (ht : energy t = 1) :
    2 - Real.sqrt (2 + 2 * visibility p q) ≤
      error (run U ready (plus x y)) (joint (plus x y) t)^2 := by
  have ep := tag_sum (record_unit hu hr hx rx) (record_unit hu hr hy ry)
  have bound := (le_abs_self _).trans (unit_dot_bound (p + q) t ht)
  rw [ep] at bound
  simp only [visibility, Pi.add_apply, add_mul, sum_add_distrib] at bound
  rw [superposition_error hu hr hx hy hxy rx ry t ht]
  exact sub_le_sub_left bound _

/-- The bound is attained. Normalize p + q unless it vanishes, in which
case p itself suffices. -/
theorem attained (hu : Preserves U) (hr : energy ready = 1)
    (hx : energy x = 1) (hy : energy y = 1) (hxy : visibility x y = 0)
    (rx : run U ready x = joint x p) (ry : run U ready y = joint y q) :
    ∃ t, energy t = 1 ∧ error (run U ready (plus x y)) (joint (plus x y) t)^2 =
      2 - Real.sqrt (2 + 2 * visibility p q) := by
  have hp := record_unit hu hr hx rx
  have ep := tag_sum hp (record_unit hu hr hy ry)
  by_cases hn : energy (p + q) = 0
  · refine ⟨p, hp, ?_⟩
    rw [superposition_error hu hr hx hy hxy rx ry p hp, self_dot, hp, dot_swap q p,
      ← ep, hn, Real.sqrt_zero]
    linarith
  · let u := p + q
    let t := fun i => u i / Real.sqrt (energy u)
    have sumDiv (a : κ → ℝ) (m : ℝ) : (∑ i, a i / m) = (∑ i, a i) / m := by
      simp only [div_eq_mul_inv, sum_mul]
    have ht : energy t = 1 := by
      unfold energy t
      simp only [div_pow, sumDiv]
      change energy u / Real.sqrt (energy u)^2 = 1
      rw [Real.sq_sqrt (energy_nonneg _), div_self hn]
    have ev : visibility u t = Real.sqrt (energy u) := by
      unfold visibility t
      simp only [← mul_div_assoc, ← pow_two, sumDiv]
      exact Real.div_sqrt
    have es : visibility p t + visibility q t = Real.sqrt (energy u) := by
      simpa only [u, visibility, Pi.add_apply, add_mul, sum_add_distrib] using ev
    refine ⟨t, ht, ?_⟩
    rw [superposition_error hu hr hx hy hxy rx ry t ht, es, ← ep]

/-- Rephrase the fixed-analyser overlap cutoff in terms of the smallest
joint squared error on the coherent third input. -/
theorem cutoff (hu : Preserves U) (hr : energy ready = 1)
    (hx : energy x = 1) (hy : energy y = 1) (hxy : visibility x y = 0)
    (rx : run U ready x = joint x p) (ry : run U ready y = joint y q) :
    visibility p q ≤ 3 / 4 ↔ ∀ t, energy t = 1 → 2 - Real.sqrt (7 / 2) ≤
      error (run U ready (plus x y)) (joint (plus x y) t)^2 := by
  have cmp : visibility p q ≤ 3 / 4 ↔
      2 - Real.sqrt (7 / 2) ≤ 2 - Real.sqrt (2 + 2 * visibility p q) := by
    rw [sub_le_sub_iff_left, Real.sqrt_le_sqrt_iff (by norm_num)]
    constructor <;> intro hle <;> linarith
  rw [cmp]
  constructor
  · intro he t ht
    exact he.trans (superposition_bound hu hr hx hy hxy rx ry t ht)
  · intro he
    obtain ⟨t, ht, e⟩ := attained hu hr hx hy hxy rx ry
    exact (he t ht).trans_eq e

/-- For orthogonal records the squared-error floor is 2 − √2. The balanced
sum of the records attains it. -/
theorem sharp_orthogonal (hu : Preserves U) (hr : energy ready = 1)
    (hx : energy x = 1) (hy : energy y = 1) (hxy : visibility x y = 0)
    (rx : run U ready x = joint x p) (ry : run U ready y = joint y q)
    (hpq : visibility p q = 0) :
    (∀ t, energy t = 1 → 2 - Real.sqrt 2 ≤
      error (run U ready (plus x y)) (joint (plus x y) t)^2) ∧
    (energy (plus p q) = 1 ∧
      error (run U ready (plus x y)) (joint (plus x y) (plus p q))^2 = 2 - Real.sqrt 2) := by
  have hp := record_unit hu hr hx rx
  have hq := record_unit hu hr hy ry
  have ht := plus_unit p q hp hq hpq
  refine ⟨fun t hunit => ?_, ht, ?_⟩
  · simpa [hpq] using superposition_bound hu hr hx hy hxy rx ry t hunit
  · obtain ⟨left, right⟩ := plus_projections p q hp hq hpq
    have e : 2 * h = Real.sqrt 2 := by
      have he : (2 * h)^2 = 2 := by rw [mul_pow, h_sq]; norm_num
      have hn : 0 ≤ 2 * h := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      exact (Real.sqrt_sq hn).symm.trans (congrArg Real.sqrt he)
    rw [superposition_error hu hr hx hy hxy rx ry _ ht, left, right, ← two_mul, e]

/-! ## Exact exceptions and access to the register -/

def label (b i : Bool) : ℝ := if i = b then 1 else 0

/-- A controlled exchange of the two register labels. -/
def mark (f : Bool × Bool → ℝ) (ij : Bool × Bool) : ℝ :=
  f (ij.1, if ij.1 then !ij.2 else ij.2)

theorem label_unit (b : Bool) : energy (label b) = 1 := by
  cases b <;> simp [energy, label, Fintype.sum_bool]

theorem orthogonal_labels : visibility (label false) (label true) = 0 := by
  simp [visibility, label, Fintype.sum_bool]

/-- The two orthogonal inputs are repeatable and can leave different records. -/
theorem code_exception : Preserves mark ∧
    (∀ b, run mark (label false) (label b) = joint (label b) (label b)) ∧
    label false ≠ label true := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    simp [visibility, mark, Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  · intro b
    funext ⟨i, j⟩
    cases b <;> cases i <;> cases j <;> simp [run, mark, joint, label]
  · intro he
    have hbad := orthogonal_labels
    rw [he, self_dot, label_unit] at hbad
    norm_num at hbad

/-- The inverse has access to the register. Every signal returns with the
same initial register. -/
theorem unmark (a : Bool → ℝ) :
    mark (run mark (label false) a) = joint a (label false) := by
  funext ⟨i, j⟩
  cases i <;> cases j <;> rfl

/-- A changed but constant register is also compatible with exact return. -/
def flipTag (f : ι × Bool → ℝ) (ij : ι × Bool) : ℝ := f (ij.1, !ij.2)

theorem constant_tag : Preserves (flipTag (ι := ι)) ∧
    ∀ a : ι → ℝ, run flipTag (label false) a = joint a (label true) := by
  constructor
  · intro a b
    simp [visibility, Fintype.sum_prod_type, Fintype.sum_bool, flipTag, add_comm]
  · intro a
    funext ⟨i, j⟩
    cases j <;> rfl

#print axioms overlapping
#print axioms shifted_overlap
#print axioms universal
#print axioms tradeoff
#print axioms superposition_bound
#print axioms attained
#print axioms cutoff
#print axioms sharp_orthogonal
#print axioms code_exception
#print axioms unmark
#print axioms constant_tag
end Echo.Recorder
