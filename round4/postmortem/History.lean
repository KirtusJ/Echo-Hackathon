import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- A branching scalar record. Appending a pulse increases k, appending a
   pause increases l and the cumulative count by k. No spatial indices.
   The second counter l can be recovered from the layer n and k. -/
namespace Echo.History
open Finset

inductive Reaches : ℕ → ℕ → ℕ → Prop where
  | start : Reaches 0 0 0
  | pulse : Reaches k l a → Reaches (k+1) l a
  | pause : Reaches k l a → Reaches k (l+1) (a+k)

theorem bounded {k l a : ℕ} (h : Reaches k l a) : a ≤ k*l := by
  induction h with
  | start => simp
  | @pulse k l a h ih => rw [Nat.add_mul]; omega
  | @pause k l a h ih => rw [Nat.mul_add]; omega

theorem fill (k l a : ℕ) (h : a ≤ k*l) : Reaches k l a := by
  induction k generalizing l a with
  | zero =>
    have ha : a = 0 := by simpa using h
    subst a
    clear h
    induction l with
    | zero => exact .start
    | succ l ih => exact Reaches.pause ih
  | succ k ik =>
    induction l generalizing a with
    | zero =>
      have ha : a = 0 := by simpa using h
      subst a
      exact .pulse (ik 0 0 (by simp))
    | succ l il =>
      by_cases small : a < k+1
      · exact .pulse (ik (l+1) a (by rw [Nat.mul_add]; omega))
      · rw [Nat.mul_succ] at h
        have hm : a-(k+1)+(k+1)=a := by omega
        have hp := Reaches.pause (il (a-(k+1)) (by omega))
        rw [hm] at hp
        exact hp

theorem possible (k l a : ℕ) : Reaches k l a ↔ a ≤ k*l :=
  ⟨bounded,fill k l a⟩

/-- Number of possible records with fixed k and l. -/
def row (k l : ℕ) : Finset ℕ := range (k*l+1)

theorem mem_row (k l a : ℕ) : a ∈ row k l ↔ Reaches k l a := by
  rw [possible, row, mem_range]; omega

/-- Sum of disjoint rows, distinguished by k at fixed time. -/
def volume (n : ℕ) := ∑ k ∈ range (n+1), (row k (n-k)).card

theorem triangular (n : ℕ) : 2*(∑ k ∈ range (n+1), k) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, Nat.mul_add, ih]; ring

theorem grow (n : ℕ) :
    volume (n+1) = volume n + (∑ k ∈ range (n+1), k) + 1 := by
  unfold volume
  rw [sum_range_succ, ← sum_add_distrib]
  have h : (row (n+1) (n+1-(n+1))).card = 1 := by simp [row]
  rw [h]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have eq : n+1-k = n-k+1 := by omega
  rw [eq, row, row, card_range, card_range]
  ring

theorem cubic (n : ℕ) : 6*volume n = n^3 + 5*n + 6 := by
  induction n with
  | zero => simp [volume, row]
  | succ n ih =>
    rw [grow]
    have h := triangular n
    nlinarith

theorem measured : volume 36 = 7807 := by
  have h := cubic 36
  norm_num at h
  omega

#print axioms bounded
#print axioms fill
#print axioms possible
#print axioms mem_row
#print axioms triangular
#print axioms grow
#print axioms cubic
#print axioms measured
end Echo.History
