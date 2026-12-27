import Echo.Dense
import Echo.Control

/-!
Exact finite circuits and the limits of sequences of such circuits.
The reflection for 1/3, a sign on one arm, and composition suffice to
approximate any real reflection. An integer k may have either sign.
-/
noncomputable section
namespace Echo.Dials
open Real Filter Topology Echo.DenseKit Echo.Control Echo.Device

abbrev Ports := Carrier.Mode × Carrier.Mode

def dial (a : ℝ) : Dial := ⟨cos a,sin a,cos_sq_add_sin_sq a⟩
def reflect (a : ℝ) := Control.fork (dial a)
def sign (p : Ports) : Ports := (p.1,-p.2)
def rotate (a : ℝ) (p : Ports) := reflect a (sign p)

theorem arm_sign (p : Ports) : Device.arm (Device.arm p) = sign p := rfl
theorem sign_twice (p : Ports) : sign (sign p) = p := by simp [sign]

theorem rotate_sum (a b : ℝ) (p : Ports) :
    rotate (a+b) p = rotate a (rotate b p) := by
  ext <;> simp [rotate,reflect,Control.fork,dial,sign,mixer,cos_add,sin_add] <;> ring

theorem rotate_minus (a : ℝ) (p : Ports) : rotate (-a) p = sign (rotate a (sign p)) := by
  ext <;> simp [rotate,reflect,Control.fork,dial,sign,mixer] <;> ring

inductive Word
  | skip
  | minus
  | third
  | thenDo (a b : Word)

def play : Word → Ports → Ports
  | .skip => id
  | .minus => sign
  | .third => mixer (√(1/3)) (√(1-1/3))
  | .thenDo a b => play b ∘ play a

def onceThrough := Word.thenDo .minus .third
def repeatPair : ℕ → Word
  | 0 => .skip
  | n+1 => .thenDo (repeatPair n) (.thenDo onceThrough onceThrough)

theorem once_correct (p : Ports) : play onceThrough p = rotate φ p := by
  simp [onceThrough,play,rotate,reflect,Control.fork,dial,splitter_cos,splitter_sin]

theorem repeated (n : ℕ) (p : Ports) :
    play (repeatPair n) p = rotate (n*angle) p := by
  induction n with
  | zero => simp [repeatPair,play,rotate,reflect,Control.fork,dial,sign,mixer]
  | succ n ih =>
    rw [show ((n+1:ℕ):ℝ)*angle = φ+(φ+n*angle) by push_cast; unfold angle; ring]
    simp only [repeatPair,play,Function.comp_apply,once_correct,ih,rotate_sum]

def signed : ℤ → Word
  | .ofNat n => repeatPair n
  | .negSucc n => .thenDo .minus (.thenDo (repeatPair (n+1)) .minus)

theorem signed_correct (k : ℤ) (p : Ports) :
    play (signed k) p = rotate (k*angle) p := by
  cases k with
  | ofNat n => simpa [signed] using repeated n p
  | negSucc n =>
    simp only [signed,play,Function.comp_apply,repeated,Int.cast_negSucc,Nat.cast_add,
      Nat.cast_one,neg_mul,rotate_minus]

/-- These are exact identities, before taking any limit. -/
theorem made (k : ℤ) : play (.thenDo .minus (signed k)) = Control.fork (dial (k*angle)) := by
  funext p
  simp [play,signed_correct,rotate,reflect,sign_twice]

/-- Parameterization of a real unit dial, including both poles. -/
theorem polar (t : Dial) : ∃ a : ℝ, cos a = t.c ∧ sin a = t.s := by
  have h := t.unit
  have hc : cos (arccos t.c) = t.c :=
    cos_arccos (by nlinarith [sq_nonneg t.s]) (by nlinarith [sq_nonneg t.s])
  have hs : sin (arccos t.c) = |t.s| := by
    rw [sin_arccos,show 1-t.c^2=t.s^2 by linarith, sqrt_sq_eq_abs]
  rcases le_total 0 t.s with w|w
  · exact ⟨arccos t.c,hc,hs.trans (abs_of_nonneg w)⟩
  · exact ⟨-arccos t.c, by rw [cos_neg,hc],by rw [sin_neg,hs,abs_of_nonpos w,neg_neg]⟩

theorem limits (t : Dial) : ∃ k : ℕ → ℤ,
    Tendsto (fun i => cos (k i * angle)) atTop (𝓝 t.c) ∧
    Tendsto (fun i => sin (k i * angle)) atTop (𝓝 t.s) := by
  obtain ⟨a,hc,hs⟩ := polar t
  rw [← hc,← hs]
  exact approach a

#print axioms made
#print axioms limits
end Echo.Dials
