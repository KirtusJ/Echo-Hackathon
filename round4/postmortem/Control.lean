import postmortem.Channel

/- Taylor's intervention: score both orientations of the same history. -/
namespace Echo.Channel

def symmetric (w : Word) : ℕ := score w + score w.reverse

theorem reverse_pairs (w : Word) : symmetric w = ones w * zeros w := by
  unfold symmetric
  have po (t : Word) : ones t.reverse = ones t := by
    induction t with
    | nil => rfl
    | cons b l h => cases b <;> simp [pulses,ones,h]
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [ones,zeros,score,concat,po]
    · rw [Nat.mul_add]
      omega
    · rw [Nat.add_mul]
      omega

def SymContext (u v : Word) : Prop :=
  ∀ l r : Word, symmetric ((l++u)++r) = symmetric ((l++v)++r)

theorem two_counts (u v : Word) :
    SymContext u v ↔ ones u = ones v ∧ zeros u = zeros v := by
  constructor
  · intro f
    have a := f [] []
    have b := f [true] []
    have c := f [] [false]
    simp [reverse_pairs,pulses,pauses,ones,zeros,Nat.add_mul,Nat.mul_add] at a b c
    omega
  · rintro ⟨hp,hq⟩ l r
    simp only [reverse_pairs, pulses, pauses,hp,hq]

theorem distinguish :
    SymContext [true,false] [false,true] ∧ ¬ Context [true,false] [false,true] := by
  rw [two_counts,context_test]
  decide

open Finset
theorem symmetric_total (n : ℕ) :
    2*(∑ i ∈ range (n+1), (i+1)) = (n+1)*(n+2) := by
  rw [sum_add_distrib, Nat.mul_add, Echo.History.triangular]
  simp
  ring

#print axioms reverse_pairs
#print axioms two_counts
#print axioms distinguish
#print axioms symmetric_total
end Echo.Channel
