import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Operational reconstruction of a unit sphere. Every entry uses real samples.
The tick conventions are (a,b) ↦ (-b,a) and Y = 2 Im (conj(u) v).
A common arbitrary phase is invisible to the three readouts.
-/

noncomputable section
namespace Echo.Optics

@[ext] structure Pair where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

variable (p q : Pair)

def S := p.a^2 + p.b^2 + p.c^2 + p.d^2
def X := 2 * (p.a*p.c + p.b*p.d)
def Y := 2 * (p.a*p.d - p.b*p.c)
def Z := p.a^2 + p.b^2 - p.c^2 - p.d^2

def diff (a b c d : ℝ) := ((a+c)^2 + (b+d)^2 - ((a-c)^2 + (b-d)^2)) / 2

/-- The second setting rotates the first port by one tick before mixing. -/
theorem readout : diff p.a p.b p.c p.d = X p ∧ diff (-p.b) p.a p.c p.d = Y p ∧
    (p.a^2+p.b^2) - (p.c^2+p.d^2) = Z p := by
  unfold diff X Y Z
  constructor
  · ring
  constructor <;> ring

theorem sphere : X p ^ 2 + Y p ^ 2 + Z p ^ 2 = S p ^ 2 := by
  unfold X Y Z S
  ring

def dot := X p * X q + Y p * Y q + Z p * Z q
def re := p.a*q.a + p.b*q.b + p.c*q.c + p.d*q.d
def im := p.a*q.b - p.b*q.a + p.c*q.d - p.d*q.c
def wedgeR := p.a*q.c - p.b*q.d - p.c*q.a + p.d*q.b
def wedgeI := p.a*q.d + p.b*q.c - p.c*q.b - p.d*q.a

theorem overlap : 2 * (re p q ^ 2 + im p q ^ 2) = S p * S q + dot p q := by
  unfold re im dot S X Y Z
  ring

theorem defect : 2 * (wedgeR p q ^ 2 + wedgeI p q ^ 2) = S p * S q - dot p q := by
  unfold wedgeR wedgeI dot S X Y Z
  ring

def phase (u v : ℝ) : Pair :=
  ⟨u*p.a - v*p.b, v*p.a + u*p.b, u*p.c - v*p.d, v*p.c + u*p.d⟩

theorem phase_law (u v : ℝ) :
    S (phase p u v) = (u^2 + v^2) * S p ∧
    X (phase p u v) = (u^2 + v^2) * X p ∧
    Y (phase p u v) = (u^2 + v^2) * Y p ∧
    Z (phase p u v) = (u^2 + v^2) * Z p := by
  simp only [phase, S, X, Y, Z]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

private theorem recover (hp : S p = 1) (hr : wedgeR p q = 0) (hi : wedgeI p q = 0) :
    phase p (re p q) (im p q) = q := by
  unfold S at hp
  unfold wedgeR at hr
  unfold wedgeI at hi
  ext <;> simp only [phase, re, im]
  · linear_combination q.a * hp + p.c * hr + p.d * hi
  · linear_combination q.b * hp + p.c * hi - p.d * hr
  · linear_combination q.c * hp - p.a * hr - p.b * hi
  · linear_combination q.d * hp - p.a * hi + p.b * hr

/-- Exactly a common rotation is lost. In particular this does not reconstruct
the signed source from detector outputs. -/
theorem fibres (hp : S p = 1) (hq : S q = 1) :
    (X p = X q ∧ Y p = Y q ∧ Z p = Z q) ↔
    ∃ u v : ℝ, u^2 + v^2 = 1 ∧ phase p u v = q := by
  constructor
  · rintro ⟨h, k, l⟩
    have hd : dot p q = 1 := by
      unfold dot
      rw [← h, ← k, ← l]
      simpa [pow_two, hp] using sphere p
    have hw := defect p q
    rw [hp, hq, hd] at hw
    refine ⟨re p q, im p q, ?_, recover p q hp ?_ ?_⟩
    · linarith [overlap p q, show S p * S q = 1 by rw [hp,hq,one_mul]]
    · nlinarith [sq_nonneg (wedgeI p q)]
    · nlinarith [sq_nonneg (wedgeR p q)]
  · rintro ⟨u, v, h, rfl⟩
    obtain ⟨_, hx, hy, hz⟩ := phase_law p u v
    rw [hx, hy, hz, h]
    simp

/-- The south pole needs its own chart. Existence in the signal state space
does not assert that the allowed laboratory controls can prepare every point. -/
theorem onto (x y z : ℝ) (h : x^2 + y^2 + z^2 = 1) :
    ∃ w : Pair, S w = 1 ∧ X w = x ∧ Y w = y ∧ Z w = z := by
  by_cases hs : z = -1
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    exact ⟨⟨0,0,1,0⟩, by norm_num [S,X,Y,Z,hx,hy,hs]⟩
  let k := 2 * (1 + z)
  have hz : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hk : 0 < k := by unfold k; linarith [lt_of_le_of_ne hz (Ne.symm hs)]
  let w : Pair := ⟨1 + z, 0, x, y⟩
  have raw : S w = k ∧ X w = k * x ∧ Y w = k * y ∧ Z w = k * z := by
    simp only [S, X, Y, Z, k, w]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  let u := Real.sqrt k⁻¹
  have hu : u^2 + 0^2 = k⁻¹ := by
    rw [show u^2 = k⁻¹ from Real.sq_sqrt (inv_nonneg.mpr hk.le)]
    ring
  obtain ⟨a,b,c,d⟩ := phase_law w u 0
  refine ⟨phase w u 0, ?_⟩
  simp only [a,b,c,d,hu,raw.1,raw.2.1,raw.2.2.1,raw.2.2.2,← mul_assoc,
    inv_mul_cancel₀ hk.ne', one_mul, and_self]

#print axioms readout
#print axioms sphere
#print axioms overlap
#print axioms fibres
#print axioms onto
end Echo.Optics
