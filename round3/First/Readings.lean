import First.Price
import First.Front

/-! Exact readings as exported by review/readings.py. Their connection to GPU
    buffers is tested by code, and is outside Lean. a,b,c,g are fractions,
    u,v,p,q are signed point contrasts in ppm. -/
noncomputable section
namespace First.Readings
open MeasureTheory

def a : ℂ := ⟨(15629565 / 67108864000000), (10218703 / 134217728000000)⟩
def b : ℂ := ⟨(-14964721 / 134217728000000), (12088067 / 67108864000000)⟩
def c : ℂ := ⟨(9153457 / 2147483648000000), (-6031121 / 268435456000000)⟩
def g : ℂ := ⟨(15938025 / 67108864000000), (278697 / 1048576000000)⟩
def u : ℝ := (-624007 / 65536)
def v : ℝ := (3806595 / 4194304)
def p : ℝ := (2292363 / 262144)
def q : ℝ := (-181831 / 131072)

theorem second_difference : 55 / 100000000 ≤ ‖a - 2 * b + c‖ := by
  have h : ((55:ℝ) / 100000000)^2 ≤ ‖a - 2 * b + c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [a, b, c, Complex.mul_re, Complex.mul_im]
  exact le_of_sq_le_sq h (norm_nonneg _)

theorem off_axis : 35 / 100000000 ≤ ‖g‖ := by
  have h : ((35:ℝ) / 100000000)^2 ≤ ‖g‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [g]
  exact le_of_sq_le_sq h (norm_nonneg _)

theorem line (w : Price.Label → ℝ)
    (ha : ‖a - Local.coefficient Price.spacing w (Price.axial 1)‖ ≤ 1 / 100000000)
    (hb : ‖b - Local.coefficient Price.spacing w (Price.axial 2)‖ ≤ 1 / 100000000)
    (hc : ‖c - Local.coefficient Price.spacing w (Price.axial 3)‖ ≤ 1 / 100000000) :
    10000000 < ∑ j, |w j| := Price.price w second_difference ha hb hc

theorem bounded_source {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hf : μ s < ⊤) (hvol : μ.real s ≤ 8 / 1000000000)
    {f phase : X → ℂ} (hb : ∀ x ∈ s, ‖phase x‖ = 1)
    (hcoef : (∫ x in s, f x * phase x ∂μ) = g)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ x ∈ s, ‖f x‖ ≤ C) :
    175 / 4 ≤ C := by
  apply Cost.support_cost hf hvol hb _ hC hc
  rw [hcoef]
  exact off_axis

theorem early_front {f : Front.Point → ℝ}
    (hu : |f 0 - u| ≤ 0.01) (hv : |f Front.antipode - v| ≤ 0.01) :
    ¬Front.single_source f (Background.distance Front.c (1 / 4) / Front.box) := by
  unfold u at hu
  unfold v at hv
  rw [abs_le] at hu hv
  apply Front.quarter_fit <;> rw [abs_le] <;> constructor <;> linarith

theorem final_front {f : Front.Point → ℝ}
    (hp : |f 0 - p| ≤ 0.01) (hq : |f Front.antipode - q| ≤ 0.01) :
    ¬Front.single_source f (Background.distance (Front.c / Real.sqrt 3) 1 / Front.box) := by
  unfold p at hp
  unfold q at hq
  rw [abs_le] at hp hq
  apply Front.final_fit <;> rw [abs_le] <;> constructor <;> linarith

#print axioms second_difference
#print axioms off_axis
#print axioms line
#print axioms bounded_source
#print axioms early_front
#print axioms final_front
end First.Readings
