import proof.Scatter

/-!
# Identifying the scatterer from a single signed echo

Fix the six ports, launch and transport. Use the same local law at every
vertex and both steps. No geometric symmetry of that law is assumed.
The squared distance formula already holds for nonlinear maps. The final
identification of the full law needs linear superposition.
-/
noncomputable section
namespace Echo.Return
open Echo.Scatter Finset

abbrev Law := Fan → Fan
def basis (i : Dir) : Fan := fun d => if d = i then 1 else 0
def ones : Fan := fun _ => 1

structure Preserves (L : Law) : Prop where
  sum : ∀ a, charge (L a) = charge a
  sq : ∀ a, power (L a) = power a

/-- The coordinates of every output are obtained by applying a fixed real matrix. -/
def Superposes (L : Law) : Prop :=
  ∀ a d, L a d = ∑ i, a i * L (basis i) d

def advance (L : Law) (F : Field) := move fun v => L (F v)
def second (L : Law) := charge (advance L (advance L start) 0)
def error (L : Law) := ∑ i, ∑ d, (L (basis i) d - coin (basis i) d)^2

theorem echo_preserves : Preserves coin := ⟨charge_coin, power_coin⟩

theorem echo_superposes : Superposes coin := by
  intro a d
  simp [coin_rule, basis, mul_sub, sum_sub_distrib, ← sum_mul, div_eq_mul_inv]

theorem fixes_zero {L : Law} (h : Preserves L) : L 0 = 0 := by
  have z : (∑ d, L 0 d ^ 2) = 0 := (h.sq 0).trans (by simp [power])
  have k := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (L 0 i))).mp z
  funext d
  exact sq_eq_zero_iff.mp (k d (mem_univ _))

theorem rad (a : Fan) :
    (∑ d, (a d-1)^2) = power a - 2 * charge a + 6 := by
  simp [power, charge, sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum]

theorem fixes_ones {L : Law} (h : Preserves L) : L ones = ones := by
  have z : (∑ d, (L ones d-1)^2) = 0 := by
    rw [rad, h.sq, h.sum, ← rad]
    simp [ones]
  have k := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (L ones i-1))).mp z
  funext d
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (k d (mem_univ _)))

theorem edge_distinct : ∀ i j, edge i = edge j → i = j := by decide

theorem first {L : Law} (h : Preserves L) (i : Dir) :
    advance L start (edge i) = basis i := by
  funext d
  change L (start (edge i - edge d)) d = _
  by_cases hd : d = i
  · subst d
    have hs : start 0 = ones := by funext j; simp [start, ones]
    rw [sub_self, hs, fixes_ones h]
    simp [ones, basis]
  · have hv : edge i - edge d ≠ 0 :=
      sub_ne_zero.mpr (fun hx => hd (edge_distinct d i hx.symm))
    have hs : start (edge i - edge d) = 0 := by funext j; simp [start, hv]
    rw [hs, fixes_zero h]
    simp [basis, hd]

theorem six_returns {L : Law} (h : Preserves L) :
    second L = ∑ i, L (basis i) (flipDir i) := by
  unfold second charge
  rw [← flip_sum (advance L (advance L start) 0)]
  refine sum_congr rfl fun i _ => ?_
  change L (advance L start (0 - edge (flipDir i))) (flipDir i) = _
  rw [edge_flip, zero_sub, neg_neg, first h]

theorem flip_iff (d i : Dir) : flipDir d = i ↔ d = flipDir i := by
  constructor
  · intro hv
    rw [← hv, flip_twice]
  · intro hv
    rw [hv, flip_twice]

theorem column {L : Law} (h : Preserves L) (i : Dir) :
    (∑ d, (L (basis i) d - coin (basis i) d)^2) =
      2 * L (basis i) (flipDir i) + 4/3 := by
  let a := L (basis i)
  have hp : power a = 1 := (h.sq (basis i)).trans (by simp [power, basis])
  have hs : charge a = 1 := (h.sum (basis i)).trans (by simp [charge, basis])
  have ht (d : Dir) : (a d - coin (basis i) d)^2 =
      (a d)^2 - (2/3) * a d + 1/9 + (if d = flipDir i then 2*a d + 1/3 else 0) := by
    rw [coin_rule]
    simp [basis, flip_iff]
    split <;> ring
  change (∑ d, (a d - coin (basis i) d)^2) = 2 * a (flipDir i) + 4/3
  unfold charge at hs
  unfold power at hp
  simp only [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp, hs]
  simp
  ring

/-- Squared Frobenius distance is twice the excess above the most negative
    possible signed return. -/
theorem calibration {L : Law} (h : Preserves L) :
    error L = 2*(second L + 4) := by
  unfold error
  rw [six_returns h]
  simp only [column h, sum_add_distrib, ← mul_sum]
  simp
  ring

theorem lower {L : Law} (h : Preserves L) : -4 ≤ second L := by
  have he : 0 ≤ error L := sum_nonneg fun i _ => sum_nonneg fun d _ => sq_nonneg _
  rw [calibration h] at he
  linarith

theorem echo_second : second coin = -4 := by
  have he := calibration echo_preserves
  have z : error coin = 0 := by simp [error]
  linarith

theorem trace_two : Echo.Scatter.trace 2 0 = -4 := by
  exact echo_second

theorem identify {L : Law} (h : Preserves L) (lin : Superposes L) :
    second L = -4 ↔ L = coin := by
  constructor
  · intro hh
    have z : error L = 0 := by rw [calibration h, hh]; norm_num
    have same (i d : Dir) : L (basis i) d = coin (basis i) d := by
      have h0 := (sum_eq_zero_iff_of_nonneg
        (fun i _ => sum_nonneg fun d _ => sq_nonneg (L (basis i) d - coin (basis i) d))).mp z
      have h1 := (sum_eq_zero_iff_of_nonneg
        (fun d _ => sq_nonneg (L (basis i) d - coin (basis i) d))).mp (h0 i (mem_univ _))
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h1 d (mem_univ _)))
    funext a d
    rw [lin a d, echo_superposes a d]
    simp only [same]
  · rintro rfl
    exact echo_second

/-- Sharp stability for the six tested columns. δ is an assumed bound on
    the excess of the exact signed reading over the extremum. -/
theorem stability {L : Law} (h : Preserves L) {δ : ℝ} (t : second L ≤ -4 + δ) :
    error L ≤ 2 * δ := by
  rw [calibration h]
  linarith

/-! Removing the linearity assumption is a real obstruction. Even every
    signed port at every hop of the prescribed launch cannot separate this
    nonlinear, conservative, involutive local law from the linear one. -/

def switched (a : Fan) : Fan := if power a ≤ 6 then coin a else a

theorem switched_preserves : Preserves switched := by
  constructor <;> intro a <;> unfold switched <;> split <;> simp

theorem switched_twice (a : Fan) : switched (switched a) = a := by
  by_cases h : power a ≤ 6 <;> simp [switched, h]

theorem switched_different : switched ≠ coin := by
  let a : Fan := fun d => if d = 0 then 3 else 0
  have hp : power a = 9 := by norm_num [power, a]
  intro h
  have he := congrFun (congrFun h a) 0
  rw [switched, hp, if_neg (by norm_num), coin_rule] at he
  norm_num [a, show flipDir 0 ≠ 0 from by decide] at he

theorem local_bound (n : ℕ) (v : Vertex) : power (state n v) ≤ 6 := by
  have h : ENNReal.ofReal (power (state n v)) ≤ energy (state n) :=
    ENNReal.le_tsum (f := fun w => ENNReal.ofReal (power (state n w))) v
  rw [state_energy] at h
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 6)).mp
  simpa using h

def journey (L : Law) : ℕ → Field
  | 0 => start
  | n+1 => advance L (journey L n)

theorem all_same (n : ℕ) : journey switched n = state n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [journey, ih]
    funext v d
    change switched (state n (v - edge d)) d = coin (state n (v - edge d)) d
    rw [switched, if_pos (local_bound n _)]

theorem switched_nonlinear : ¬ Superposes switched := by
  intro lin
  apply switched_different
  apply (identify switched_preserves lin).mp
  change charge (journey switched 2 0) = -4
  rw [all_same]
  exact trace_two

#print axioms echo_preserves
#print axioms echo_superposes
#print axioms fixes_zero
#print axioms rad
#print axioms fixes_ones
#print axioms edge_distinct
#print axioms first
#print axioms six_returns
#print axioms flip_iff
#print axioms column
#print axioms calibration
#print axioms lower
#print axioms echo_second
#print axioms trace_two
#print axioms identify
#print axioms stability
#print axioms switched_preserves
#print axioms switched_twice
#print axioms switched_different
#print axioms local_bound
#print axioms all_same
#print axioms switched_nonlinear
end Echo.Return
