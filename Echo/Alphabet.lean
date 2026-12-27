import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# An arithmetic obstruction for finite devices

Flatten every pair of real quadratures into two real coordinates. The primitive
entries include both signs, balanced mixing, the one-third reflection, zeros,
and routing or tick coefficients. We even allow arbitrary matrices with these
entries, without orthogonality or wiring restrictions. Initial coordinates are
zeros and ones. Straight-line scalar expressions are treated separately.
-/

noncomputable section
namespace Echo.Alphabet

/-- Multiplication by 6 to the power n gives an algebraic integer. -/
def Cleared (n : ℕ) (x : ℝ) : Prop := IsIntegral ℤ ((6 : ℝ)^n * x)

/-- Both signs of each real coefficient are allowed. -/
def Primitive (x : ℝ) : Prop :=
  x = 0 ∨ x = 1 ∨ x = -1 ∨ x^2 = 1/2 ∨ x^2 = 1/3 ∨ x^2 = 2/3

theorem integral_integer (z : ℤ) : IsIntegral ℤ (z : ℝ) := by
  simpa using (isIntegral_algebraMap (x := z) (A := ℝ))

theorem mixers :
    Primitive (1 / Real.sqrt 2) ∧ Primitive (Real.sqrt (1 / 3)) ∧
      Primitive (Real.sqrt (1 - 1 / 3)) := by
  unfold Primitive
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ?_))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
  · rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]
  · exact Real.sq_sqrt (by norm_num)
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num

theorem primitive {x : ℝ} (hx : Primitive x) : Cleared 1 x := by
  unfold Cleared
  apply IsIntegral.of_pow (n := 2) (by norm_num)
  rw [pow_one, mul_pow]
  rcases hx with e | e | e | e | e | e
  · norm_num [e]
    exact_mod_cast integral_integer 0
  · norm_num [e]
    exact_mod_cast integral_integer 36
  · norm_num [e]
    exact_mod_cast integral_integer 36
  · norm_num [e]
    exact_mod_cast integral_integer 18
  · norm_num [e]
    exact_mod_cast integral_integer 12
  · norm_num [e]
    exact_mod_cast integral_integer 24

theorem cleared_integer (z : ℤ) : Cleared 0 (z : ℝ) := by
  simpa [Cleared] using integral_integer z

theorem cleared_zero (n : ℕ) : Cleared n 0 := by
  simpa [Cleared] using integral_integer 0

theorem cleared_add {x y : ℝ} {n : ℕ} (hx : Cleared n x) (hy : Cleared n y) :
    Cleared n (x+y) := by
  unfold Cleared at *
  rw [mul_add]
  exact hx.add hy

theorem cleared_mul {x y : ℝ} {m n : ℕ} (hx : Cleared m x) (hy : Cleared n y) :
    Cleared (m+n) (x*y) := by
  unfold Cleared at *
  rw [pow_add, mul_mul_mul_comm]
  exact hx.mul hy

theorem cleared_sum {ι : Type} [Fintype ι] (f : ι → ℝ) {n : ℕ}
    (hf : ∀ i, Cleared n (f i)) : Cleared n (∑ i, f i) := by
  suffices ∀ s : Finset ι, Cleared n (∑ i ∈ s, f i) from this Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using cleared_zero n
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact cleared_add (hf i) ih

/-! ## Rational outputs -/

/-- Every rational output a / b has b dividing 6^n a. Reduction of the
fraction is unnecessary. -/
theorem denominator {a b : ℤ} {n : ℕ} (hb : b ≠ 0)
    (hc : Cleared n ((a : ℝ) / (b : ℝ))) : b ∣ (6 : ℤ)^n * a := by
  let t : ℚ := 6^n * ((a : ℚ) / (b : ℚ))
  have ht : IsIntegral ℤ t := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp
    simpa [t, Cleared] using hc
  obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff (R := ℤ) ℚ).mp inferInstance ht
  have he : (z : ℚ) = 6^n * ((a : ℚ) / (b : ℚ)) := by simpa [t] using hz
  rw [← mul_div_assoc, eq_div_iff (by exact_mod_cast hb : (b : ℚ) ≠ 0)] at he
  have hm : z * b = (6 : ℤ)^n * a := by exact_mod_cast he
  exact ⟨z, hm.symm.trans (mul_comm z b)⟩

/-- An uncancelled factor of five in the denominator is impossible. -/
theorem no_fifth {a b : ℤ} (hb : b ≠ 0) (ha : ¬ (5 : ℤ) ∣ a) (hd : (5 : ℤ) ∣ b)
    (n : ℕ) : ¬ Cleared n ((a : ℝ) / (b : ℝ)) := by
  intro hc
  have h5 := hd.trans (denominator hb hc)
  have hp : Prime (5 : ℤ) := Int.prime_ofNat_iff.mpr (by decide)
  have hm := (hp.dvd_or_dvd h5).resolve_right ha
  have hbad := hp.dvd_of_dvd_pow hm
  norm_num at hbad

theorem four_fifths (n : ℕ) : ¬ Cleared n (4/5) := by
  simpa using no_fifth (a := 4) (b := 5) (by norm_num) (by norm_num) (by norm_num) n

/-! ## Finite arithmetic without division or additional data -/

inductive Built : ℝ → Prop
  | atom {x : ℝ} : Primitive x → Built x
  | add {x y : ℝ} : Built x → Built y → Built (x + y)
  | mul {x y : ℝ} : Built x → Built y → Built (x * y)

theorem pad {x : ℝ} {n : ℕ} (hx : Cleared n x) (m : ℕ) : Cleared (n + m) x := by
  have hm : Cleared m 1 := by
    simpa [Cleared] using (integral_integer 6).pow m
  simpa using cleared_mul hx hm

theorem scalar_bound {x : ℝ} (h : Built x) : ∃ n, Cleared n x := by
  induction h with
  | atom h => exact ⟨1, primitive h⟩
  | add _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m + n, cleared_add (pad hm n) (by rw [Nat.add_comm]; exact pad hn m)⟩
  | mul _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m + n, cleared_mul hm hn⟩

theorem no_scalar : ¬ Built (4 / 5) := by
  intro h
  obtain ⟨n, hn⟩ := scalar_bound h
  exact four_fifths n hn

/-- The unscaled benchmark statistic cannot be built with this arithmetic. -/
theorem no_raw_score : ¬ Built (62 / 25) := by
  intro h
  obtain ⟨n, hn⟩ := scalar_bound h
  have bad := no_fifth (a := 62) (b := 25) (by norm_num) (by norm_num) (by norm_num) n
  exact bad (by simpa using hn)

/-! ## Arbitrary finite matrices chosen from the primitive alphabet -/

variable {ι : Type} [Fintype ι]

abbrev Layer (α : Type) := α → α → ℝ

def step (A : Layer ι) (x : ι → ℝ) (i : ι) : ℝ := ∑ j, A i j * x j

def run (layers : List (Layer ι)) (x : ι → ℝ) : ι → ℝ :=
  layers.foldl (fun y A => step A y) x

theorem depth_bound (layers : List (Layer ι)) (x : ι → ℝ) (n : ℕ)
    (menu : ∀ A ∈ layers, ∀ i j, Primitive (A i j))
    (initial : ∀ i, Cleared n (x i)) (i : ι) :
    Cleared (layers.length + n) (run layers x i) := by
  induction layers generalizing n x with
  | nil => simpa [run] using initial i
  | cons A layers ih =>
    have hm : ∀ B ∈ layers, ∀ i j, Primitive (B i j) :=
      fun B hb => menu B (List.mem_cons_of_mem _ hb)
    have hs (k : ι) : Cleared (1 + n) (step A x k) :=
      cleared_sum _ fun j =>
        cleared_mul (primitive (menu A (by simp) k j)) (initial j)
    simpa [run, Nat.add_assoc] using ih (step A x) (1 + n) hm hs

/-- Any finite network padded with blank coordinates has this obstruction.
The allowed list of layers can have arbitrary finite length and width. -/
theorem output_bound (layers : List (Layer ι)) (x : ι → ℝ)
    (menu : ∀ A ∈ layers, ∀ i j, Primitive (A i j))
    (start : ∀ i, x i = 0 ∨ x i = 1) (i : ι) :
    Cleared layers.length (run layers x i) := by
  have h0 (k : ι) : Cleared 0 (x k) := by
    rcases start k with e | e
    · rw [e]
      exact cleared_zero _
    · rw [e]
      simpa using cleared_integer 1
  simpa using depth_bound layers x 0 menu h0 i

theorem impossible (layers : List (Layer ι)) (x : ι → ℝ)
    (menu : ∀ A ∈ layers, ∀ i j, Primitive (A i j))
    (start : ∀ i, x i = 0 ∨ x i = 1) (i : ι) :
    run layers x i ≠ 4/5 := by
  intro e
  exact four_fifths _ (e ▸ output_bound layers x menu start i)

/-- Changing a common complex phase cannot help. Even the sum of two
output quadrature squares cannot equal (4/5)^2. -/
theorem impossible_power (layers : List (Layer ι)) (x : ι → ℝ)
    (menu : ∀ A ∈ layers, ∀ i j, Primitive (A i j))
    (start : ∀ i, x i = 0 ∨ x i = 1) (i j : ι) :
    run layers x i ^ 2 + run layers x j ^ 2 ≠ (4/5 : ℝ)^2 := by
  have he (k : ι) : Cleared (layers.length + layers.length) (run layers x k ^ 2) := by
    have h := output_bound layers x menu start k
    rw [pow_two]
    exact cleared_mul h h
  have hg := cleared_add (he i) (he j)
  intro e
  rw [e] at hg
  apply no_fifth (a := 16) (b := 25) (by norm_num) (by norm_num) (by norm_num)
    (layers.length + layers.length)
  norm_num at hg ⊢
  exact hg

#print axioms primitive
#print axioms mixers
#print axioms denominator
#print axioms no_fifth
#print axioms scalar_bound
#print axioms no_scalar
#print axioms no_raw_score
#print axioms depth_bound
#print axioms impossible
#print axioms impossible_power
end Echo.Alphabet
