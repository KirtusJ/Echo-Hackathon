import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring

/-!
The signed trajectory underlying the film, in integer coordinates.
After k traversals of a mixer the physical model coordinate is this
integer divided by (√2)^k. No division or rounding in the transition.
-/

namespace Echo.Exact

abbrev IQ := ℤ × ℤ
def j (p : IQ) : IQ := (-p.2,p.1)
def unj (p : IQ) : IQ := (p.2,-p.1)
def power (p : IQ) := p.1^2 + p.2^2

def merge (x y : IQ) : IQ × IQ := (x + unj y, x - unj y)

theorem conservation (x y : IQ) :
    power (merge x y).1 + power (merge x y).2 = 2*(power x + power y) := by
  simp [merge, unj, power]
  ring

theorem split_power (p : IQ) : power p + power (j p) = 2 * power p := by
  simp [power,j]
  ring

inductive Tree where
  | tip (v : IQ)
  | pair (l r : Tree)

def emit : ℕ → IQ → Tree
  | 0, p => .tip p
  | n+1, p => .pair (emit n p) (emit n (j p))

inductive Details where
  | empty
  | fork (v : IQ) (a b : Details)

def blanks : ℕ → Details
  | 0 => .empty
  | n+1 => .fork (0,0) (blanks n) (blanks n)

/-- Intended for equal-depth subtrees, ensured by emit. -/
def receive : Tree → IQ × Details
  | .tip p => (p,.empty)
  | .pair l r =>
    let u := receive l
    let v := receive r
    let w := merge u.1 v.1
    (w.1, .fork w.2 u.2 v.2)

def amp (n : ℕ) (p : IQ) : IQ := (2^n * p.1, 2^n * p.2)

theorem step (n : ℕ) (p : IQ) :
    merge (amp n p) (amp n (j p)) = (amp (n+1) p,(0,0)) := by
  ext <;> simp [merge,j,unj,amp,pow_succ] <;> ring

theorem clean (n : ℕ) (p : IQ) :
    receive (emit n p) = (amp n p, blanks n) := by
  induction n generalizing p with
  | zero => simp [emit, receive, blanks, amp]
  | succ n ih => simp only [emit, receive, ih, step, blanks]

def flip : Tree → Tree
  | .tip v => .tip (-v)
  | .pair l r => .pair (flip l) (flip r)

theorem flip_eq (n : ℕ) (p : IQ) : flip (emit n p) = emit n (-p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have e : j (-p) = -j p := by ext <;> simp [j]
    simp only [emit, flip, ih, e]

theorem scar (n : ℕ) (p : IQ) :
    receive (.pair (emit n p) (flip (emit n (j p)))) =
      ((0,0), .fork (amp (n+1) p) (blanks n) (blanks n)) := by
  have m : merge (amp n p) (amp n (-(j p))) = ((0,0),amp (n+1) p) := by
    ext <;> simp [merge,j,unj,amp,pow_succ] <;> ring
  simp only [receive, flip_eq, clean, m]

theorem blind (p : IQ) : power (-p) = power p := by simp [power]

/-- A flat ordered view, used by the separate reference executable. -/
def flat : Tree → List IQ
  | .tip p => [p]
  | .pair l r => flat l ++ flat r

theorem count (n : ℕ) (p : IQ) : (flat (emit n p)).length = 2^n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [emit,flat,List.length_append,ih,pow_succ,Nat.mul_two]

#print axioms conservation
#print axioms count
#print axioms clean
#print axioms scar
end Echo.Exact
