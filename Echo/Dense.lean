import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Sequences
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A fixed one-third divider defines a rotation after a sign reversal.
Two applications have cosine −1/3. We prove infinite order directly by
an integral recurrence. The density step is the standard subgroup theorem.
-/

noncomputable section
namespace Echo.DenseKit
open Real Filter Topology

def φ := arccos (√(1/3))
def angle := 2*φ

theorem splitter_cos : cos φ = √(1/3) :=
  cos_arccos (by have h := sqrt_nonneg (1/3); linarith)
    (by rw [Real.sqrt_le_iff]; norm_num)

theorem splitter_sin : sin φ = √(1-1/3) := by
  rw [φ, sin_arccos, sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]

theorem cosine : cos angle = -1/3 := by
  rw [angle,cos_two_mul,splitter_cos,sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
  norm_num

def scaled (n : ℕ) := (3:ℝ)^n * cos (n*angle)

theorem step (n : ℕ) : scaled (n+2) = -2*scaled (n+1)-9*scaled n := by
  have id : cos (((n+2:ℕ):ℝ)*angle) + cos (n*angle) =
      2*cos (((n+1:ℕ):ℝ)*angle)*cos angle := by
    let a : ℝ := ((n+1:ℕ):ℝ)*angle
    have l : ((n+2:ℕ):ℝ)*angle = a+angle := by unfold a; push_cast; ring
    have r : n*angle = a-angle := by unfold a; push_cast; ring
    rw [l,r,cos_add,cos_sub]
    unfold a
    ring
  rw [cosine] at id
  unfold scaled
  rw [pow_add,pow_succ]
  linear_combination 9*(3:ℝ)^n*id

theorem residue (n : ℕ) :
    ∃ k l : ℤ, scaled n = k ∧ scaled (n+1) = 3*l-1 := by
  induction n with
  | zero => exact ⟨1,0,by simp [scaled],by norm_num [scaled,cosine]⟩
  | succ n ih =>
    obtain ⟨k,l,h,g⟩ := ih
    refine ⟨3*l-1,1-2*l-3*k,?_,?_⟩
    · push_cast
      exact g
    · rw [step,g,h]
      push_cast
      ring

theorem no_period (n : ℕ) (hn : 0 < n) : cos (n*angle) ≠ 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro h
  obtain ⟨_,l,_,a⟩ := residue m
  rw [scaled,h,mul_one,pow_succ] at a
  have bad : (3:ℤ)^m*3 = 3*l-1 := by exact_mod_cast a
  omega

theorem irrational : Irrational (angle/(2*π)) := by
  rintro ⟨q,h⟩
  rw [Rat.cast_def] at h
  have b : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have a : 2*π ≠ 0 := by positivity
  have e : (q.den:ℝ)*angle = (q.num:ℝ)*(2*π) := by
    have e := (div_eq_div_iff b a).mp h
    linarith
  apply no_period q.den q.den_pos
  rw [e,cos_int_mul_two_pi]

def span : AddSubgroup ℝ where
  carrier := {x | ∃ k l : ℤ, x = k*angle + l*(2*π)}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨k,l,rfl⟩ ⟨m,n,rfl⟩
    exact ⟨k+m,l+n,by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨k,l,rfl⟩
    exact ⟨-k,-l,by push_cast; ring⟩

theorem dense : Dense (span : Set ℝ) := by
  apply (dense_addSubgroupClosure_pair_iff.mpr irrational).mono
  change AddSubgroup.closure _ ≤ span
  rw [AddSubgroup.closure_le, Set.pair_subset_iff]
  exact ⟨⟨1,0,by simp⟩,⟨0,1,by simp⟩⟩

/-- Simultaneous approximation of both entries. The integer sequence
may depend on the target. No rate or exact equality is asserted. -/
theorem approach (a : ℝ) : ∃ k : ℕ → ℤ,
    Tendsto (fun n => cos (k n*angle)) atTop (𝓝 (cos a)) ∧
    Tendsto (fun n => sin (k n*angle)) atTop (𝓝 (sin a)) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (dense a)
  change ∀ n, ∃ k l : ℤ, u n = k*angle + l*(2*π) at hu
  choose k l h using hu
  refine ⟨k,?_,?_⟩
  · have c := (Real.continuous_cos.tendsto a).comp ht
    simpa only [Function.comp_def,h,cos_add_int_mul_two_pi] using c
  · have c := (Real.continuous_sin.tendsto a).comp ht
    simpa only [Function.comp_def,h,sin_add_int_mul_two_pi] using c

#print axioms splitter_cos
#print axioms no_period
#print axioms irrational
#print axioms approach
end Echo.DenseKit
