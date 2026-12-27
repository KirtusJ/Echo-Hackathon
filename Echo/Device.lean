import Echo.Carrier
import Echo.Coherence
import Mathlib.Tactic.LinearCombination

/-!
Close the gap between the detector theorem and instruments described in the text.
Then construct, rather than postulate, continuous port phases. A real mixer and
a tick on a separated arm can apply an arbitrary unit phase to an occupied
port, leaving its auxiliary port blank.
-/

noncomputable section
namespace Echo.Device
open Echo.Carrier

def r := 1 / Real.sqrt 2
theorem r_sq : r^2 = 1/2 := by
  have hz := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [r, div_pow, hz]
  norm_num

def Balanced (F : Mode → ℝ) : Prop :=
  ∀ (z : Mode) (c : ℝ), F (r • (z + (0,c))) + F (r • (z - (0,c))) = F z + F (0,c)

theorem detector {F : Mode → ℝ} (nn : ∀ z, 0 ≤ F z) (unit : F (1,0) = 1)
    (split : Split F) (tick : ∀ z, F (J z) = F z) (mix : Balanced F) (z : Mode) :
    F z = power z := by
  obtain ⟨a,b⟩ := z
  apply Echo.Coherence.square (fun x y => F (x,y)) (fun x y => nn _)
    (axis_square nn unit split) (fun x y => tick (x,y)) _ a b
  intro x y c
  have m := mix (x,y) c
  rw [ray_square nn split, ray_square nn split, r_sq] at m
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero] at m
  linarith

/-- A lossless real mixer when c²+s²=1. Reversing the rotation's second
row here makes it a reflection with a signed second output. -/
def mixer (c s : ℝ) (p : Mode × Mode) : Mode × Mode :=
  (c • p.1 + s • p.2, s • p.1 - c • p.2)

def H := mixer r r
def arm (p : Mode × Mode) := (p.1, J p.2)

/-- H, one tick, a real reflection, one tick, H. The second tick
undoes the phase on the reflected arm including its sign reversal. -/
def loop (c s : ℝ) (z : Mode) := H (arm (mixer c s (arm (H (z,0)))))

theorem phase_loop (c s : ℝ) (z : Mode) : loop c s z = (act (c,s) z, 0) := by
  rcases z with ⟨a,b⟩
  ext <;> simp [loop, H, mixer, arm, act, J] <;> ring_nf <;> rw [r_sq] <;> ring

theorem mixer_total (c s : ℝ) (h : c^2+s^2=1) (p : Mode × Mode) :
    power (mixer c s p).1 + power (mixer c s p).2 = power p.1 + power p.2 := by
  rcases p with ⟨⟨a,b⟩,⟨u,v⟩⟩
  simp [power,mixer]
  linear_combination (a^2+b^2+u^2+v^2) * h

theorem polar (z : Mode) : ∃ c s : ℝ, c^2 + s^2 = 1 ∧
    loop c s (Real.sqrt (power z), 0) = (z, 0) := by
  obtain ⟨a,b⟩ := z
  let l := Real.sqrt (a^2+b^2)
  have hl : l^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  by_cases h : l = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    exact ⟨1,0, by norm_num, by simp [ha,hb,phase_loop,act,power]⟩
  refine ⟨a/l,b/l,?_,?_⟩
  · rw [div_pow, div_pow, ← add_div, ← hl, div_self (pow_ne_zero 2 h)]
  · rw [phase_loop]
    change (act (a/l,b/l) (l,0), (0 : Mode)) = _
    simp [act, div_mul_cancel₀ _ h]

/-- Given a normalized target, a single real mixer on (1,0) and a blank
chooses the two radii. Two loops then fill both phases and return both
auxiliaries. The controls include arbitrary real splitter ratios. -/
theorem prepare (z w : Mode) (norm : power z + power w = 1) :
    ∃ c s a b d e : ℝ, c^2+s^2=1 ∧ a^2+b^2=1 ∧ d^2+e^2=1 ∧
      loop a b (mixer c s ((1,0),0)).1 = (z,0) ∧
      loop d e (mixer c s ((1,0),0)).2 = (w,0) := by
  obtain ⟨a,b,hab,hz⟩ := polar z
  obtain ⟨d,e,hde,hw⟩ := polar w
  have hp (q : Mode) : 0 ≤ power q := by unfold power; positivity
  refine ⟨Real.sqrt (power z), Real.sqrt (power w), a, b, d, e, ?_, hab, hde, ?_, ?_⟩
  · exact (congrArg₂ (· + ·) (Real.sq_sqrt (hp z)) (Real.sq_sqrt (hp w))).trans norm
  · simpa [mixer] using hz
  · simpa [mixer] using hw

#print axioms detector
#print axioms phase_loop
#print axioms mixer_total
#print axioms prepare
end Echo.Device
