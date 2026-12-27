import Echo.FiniteTest

/-!
# A finite menu cannot detect every positive overlap

At one angle the four correlations have the form a, a, b, −b. We give
an explicit distribution on the sixteen deterministic response plans.
For every finite list of real unit directions a whole interval of positive
overlaps has such a distribution at each direction. The distributions can
differ between directions. An additional finite word defeats the test.
-/

noncomputable section
namespace Echo.FiniteList
open Echo.Records Echo.Bell Echo.Retune

/-- Each bit has unbiased outputs. -/
def model (a b : ℝ) (x y i j : Bool) : ℝ :=
  let e := if x then (if y then -b else b) else a
  (1 + if i = j then e else -e) / 4

/-- The weight for a deterministic choice of all four bits. -/
def weight (a b : ℝ) (z : Plan) : ℝ :=
  if z.2.1 = z.2.2 then
    if z.1.1 = z.2.1 then (1 - |b| + a) / 8 else (1 - |b| - a) / 8
  else
    if z.1.2 = z.2.1 then (|b| + b) / 8 else (|b| - b) / 8

theorem normalized (a b : ℝ) : (∑ z, weight a b z) = 1 := by
  simp [Plan, Fintype.sum_prod_type, Fintype.sum_bool, weight]
  ring

theorem positive (a b : ℝ) (h : |a| + |b| ≤ 1) (z : Plan) : 0 ≤ weight a b z := by
  unfold weight
  split_ifs <;> linarith [le_abs_self a, neg_le_abs a, le_abs_self b, neg_le_abs b]

set_option maxHeartbeats 600000 in
theorem all_entries (a b : ℝ) : model a b = mixed (weight a b) := by
  funext x y i j
  simp [mixed, Plan, Fintype.sum_prod_type, Fintype.sum_bool, weight, response]
  cases x <;> cases y <;> cases i <;> cases j <;> simp [model] <;> ring

/-- Interchanging the second bit's two settings permutes the plans. -/
def reverseRight : Plan ≃ Plan where
  toFun z := (z.1, z.2.2, z.2.1)
  invFun z := (z.1, z.2.2, z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem reversed {a b : ℝ} (hj : HasJoint (model a b)) :
    HasJoint (model a (-b)) := by
  obtain ⟨w, hw, hs, e⟩ := hj
  refine ⟨fun z => w (reverseRight z), fun z => hw _, (reverseRight.sum_comp w).trans hs, ?_⟩
  funext x y i j
  have flip : model a (-b) x y i j = model a b x (!y) i j := by
    cases y <;> simp [model]
  rw [flip, e, mixed, mixed]
  refine (reverseRight.sum_comp (fun z => w z * response z x (!y) i j)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro z _
  cases y <;> rfl

theorem score (a b : ℝ) : statistic (model a b) = 2*(a+b) := by
  simp [statistic, chsh, corr, model]
  ring

/-- The two orientations of CHSH are also sufficient in this family. -/
theorem criterion (a b : ℝ) : HasJoint (model a b) ↔ |a| + |b| ≤ 1 := by
  constructor
  · intro hj
    have f := joint_bound hj
    have r := joint_bound (reversed hj)
    rw [score, abs_le] at f r
    rw [← le_sub_iff_add_le, abs_le]
    constructor
    · have u : |b| ≤ 1 + a := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · have u : |b| ≤ 1 - a := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  · intro h
    exact ⟨weight a b, positive a b h, normalized a b, all_entries a b⟩

variable {ι : Type} [Fintype ι] {p q : ι → ℝ}

set_option maxHeartbeats 800000 in
theorem readout (hp : energy p = 1) (hq : energy q = 1) (c s : ℝ)
    (u : c^2 + s^2 = 1) :
    observedAt p q c s = model (c^2-s^2) (2*visibility p q*c*s) := by
  funext x y i j
  simp only [observedAt, expansion, hp, hq]
  have h4 : h^4 = 1/4 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, h_sq]
    norm_num
  cases x <;> cases y <;> cases i <;> cases j <;>
    simp [model, rot, A, H, mul_pow, h_sq] <;>
    ring_nf <;> (try rw [h4]) <;> linarith

theorem exact_test (hp : energy p = 1) (hq : energy q = 1) (c s : ℝ)
    (u : c^2 + s^2 = 1) :
    HasJoint (observedAt p q c s) ↔ |c^2-s^2| + |2*visibility p q*c*s| ≤ 1 := by
  rw [readout hp hq c s u, criterion]

/-- At zero product the second correlation vanishes at every visibility.
Otherwise the first correlation has strictly positive slack. -/
theorem one_direction (c s : ℝ) (u : c^2+s^2=1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ, |v| ≤ δ → |c^2-s^2| + |2*v*c*s| ≤ 1 := by
  have factor (v : ℝ) : |2*v*c*s| = |v| * |2*c*s| := by
    rw [← abs_mul]
    congr 1
    ring
  by_cases hzero : 2*c*s = 0
  · refine ⟨1, by norm_num, ?_⟩
    intro v _
    rw [factor, hzero, abs_zero, mul_zero, add_zero, abs_le]
    constructor <;> linarith [sq_nonneg c, sq_nonneg s]
  · have hc : c ≠ 0 := fun e => hzero (by rw [e]; ring)
    have hs : s ≠ 0 := fun e => hzero (by rw [e]; ring)
    have ha : |c^2-s^2| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [sq_pos_of_ne_zero hc, sq_pos_of_ne_zero hs]
    have hpos := abs_pos.mpr hzero
    refine ⟨(1 - |c^2-s^2|) / |2*c*s|, div_pos (sub_pos.mpr ha) hpos, ?_⟩
    intro v hv
    rw [factor]
    linarith [(le_div_iff₀ hpos).mp hv]

abbrev Menu := List (ℝ × ℝ)

def Valid (L : Menu) : Prop := ∀ d ∈ L, d.1^2 + d.2^2 = 1

/-- A common positive radius works even when the list contains repetitions,
axis directions, or no entries. -/
theorem common_radius (L : Menu) (valid : Valid L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v : ℝ, |v| ≤ δ →
      ∀ d ∈ L, |d.1^2-d.2^2| + |2*v*d.1*d.2| ≤ 1 := by
  induction L with
  | nil => exact ⟨1, by norm_num, le_rfl, by simp⟩
  | cons d L ih =>
    obtain ⟨ε, he, h⟩ := one_direction d.1 d.2 (valid d (by simp))
    obtain ⟨δ, hd, hu, g⟩ := ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))
    refine ⟨min ε δ, lt_min he hd, (min_le_right _ _).trans hu, ?_⟩
    intro v hv z hz
    rcases List.mem_cons.mp hz with e | hm
    · subst z
      exact h v (hv.trans (min_le_left _ _))
    · exact g v (hv.trans (min_le_right _ _)) z hm

/-- Every listed angle admits its own table for the same pair of nonorthogonal
unit records. A further finite word produces a strict CHSH violation. -/
theorem obstruction (L : Menu) (valid : Valid L) :
    ∃ r t : Bool → ℝ, energy r = 1 ∧ energy t = 1 ∧ 0 < visibility r t ∧
      (∀ d ∈ L, HasJoint (observedAt r t d.1 d.2)) ∧
      ∃ k : ℤ, 2 < statistic (FiniteTest.actual r t k) ∧ ¬ HasJoint (FiniteTest.actual r t k) := by
  obtain ⟨δ, hδ, hu, h⟩ := common_radius L valid
  obtain ⟨r,t,hr,ht,he⟩ := realized δ (by linarith) hu
  have hv : 0 < visibility r t := he.symm ▸ hδ
  refine ⟨r,t,hr,ht,hv,?_,FiniteTest.finite_witness r t hr ht hv⟩
  intro d hd
  apply (exact_test hr ht d.1 d.2 (valid d hd)).mpr
  exact h _ (by rw [he, abs_of_pos hδ]) d hd

/-! ## An obstruction using records individually accessible by finite words -/

open Real Filter Topology Echo.DenseKit Echo.Dials

def seed (i : Bool) : ℝ := if i then 0 else 1

def turned (m : ℤ) (i : Bool) : ℝ :=
  if i then sin (m*angle) else cos (m*angle)

theorem record_word (m : ℤ) :
    play (signed m) ((1,0),(0,0)) = ((turned m false,0),(turned m true,0)) := by
  simp [signed_correct, rotate, reflect, Control.fork, dial, sign, Device.mixer, turned]

theorem record_facts (m : ℤ) :
    energy seed = 1 ∧ energy (turned m) = 1 ∧ visibility seed (turned m) = cos (m*angle) := by
  simp [energy, seed, turned, visibility, Fintype.sum_bool, sin_sq_add_cos_sq]

theorem small_word (δ : ℝ) (hδ : 0 < δ) (hu : δ ≤ 1) :
    ∃ m : ℤ, 0 < cos (m*angle) ∧ cos (m*angle) < δ := by
  have unit : (δ/2)^2 + (√(1-(δ/2)^2))^2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  obtain ⟨k, hcos, _⟩ := Dials.limits ⟨δ/2, √(1-(δ/2)^2), unit⟩
  have h : Tendsto (fun i => cos (k i * angle)) atTop (𝓝 (δ/2)) := hcos
  have lo := h.eventually (lt_mem_nhds (show 0 < δ/2 by linarith))
  have hi := h.eventually (gt_mem_nhds (show δ/2 < δ by linarith))
  obtain ⟨i, h₁, h₂⟩ := (lo.and hi).exists
  exact ⟨k i, h₁, h₂⟩

/-- The same obstruction holds with a pair of word-generated record vectors.
Preparing the pair on different paths requires independent routing. -/
theorem finite_records (L : Menu) (valid : Valid L) :
    ∃ m : ℤ, 0 < visibility seed (turned m) ∧
      (∀ d ∈ L, HasJoint (observedAt seed (turned m) d.1 d.2)) ∧
      ∃ k : ℤ, 2 < statistic (FiniteTest.actual seed (turned m) k) ∧
        ¬ HasJoint (FiniteTest.actual seed (turned m) k) := by
  obtain ⟨δ, hδ, hu, h⟩ := common_radius L valid
  obtain ⟨m, hm, hs⟩ := small_word δ hδ hu
  obtain ⟨hr, ht, he⟩ := record_facts m
  have hv : 0 < visibility seed (turned m) := he.symm ▸ hm
  refine ⟨m,hv,?_,FiniteTest.finite_witness _ _ hr ht hv⟩
  intro d hd
  apply (exact_test hr ht d.1 d.2 (valid d hd)).mpr
  exact h _ (by rw [he, abs_of_pos hm]; exact hs.le) d hd

#print axioms all_entries
#print axioms criterion
#print axioms readout
#print axioms exact_test
#print axioms common_radius
#print axioms obstruction
#print axioms record_word
#print axioms small_word
#print axioms finite_records
end Echo.FiniteList
