import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Can a test with two occupied ports replace a full phase postulate?
This proof uses the parallelogram balance *only* when the second input is on
the imaginary axis. At the interface to the carrier the balanced splitter
itself supplies the factor of two. No regularity hypothesis on the detector.
-/

namespace Echo.Coherence

/-- A bounded additive function that vanishes at one positive period must vanish.
The bound is needed only on the corresponding fundamental interval. -/
theorem periodic_zero (g : ℝ → ℝ) (t K : ℝ) (ht : 0 < t)
    (add : ∀ x y, g (x+y) = g x + g y) (period : g t = 0)
    (bound : ∀ y, 0 ≤ y → y < t → |g y| ≤ K) (x : ℝ) : g x = 0 := by
  have zero : g 0 = 0 := by simpa using (add 0 0).symm
  let G : ℝ →+ ℝ := ⟨⟨g, zero⟩, add⟩
  have reduce (z : ℝ) : |G z| ≤ K := by
    let m : ℤ := ⌊z / t⌋
    have h₁ : (m : ℝ) * t ≤ z := (le_div_iff₀ ht).mp (Int.floor_le _)
    have h₂ : z < ((m : ℝ) + 1) * t := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one _)
    have h : |G (z - m • t)| ≤ K := by
      apply bound
      · rw [zsmul_eq_mul]
        linarith
      · rw [zsmul_eq_mul]
        linarith
    have p : G t = 0 := period
    rwa [map_sub, map_zsmul, p, smul_zero, sub_zero] at h
  change G x = 0
  by_contra hn
  have hp := abs_pos.mpr hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (K / |G x|)
  have hlt := (div_lt_iff₀ hp).mp hn'
  have h := reduce (n • x)
  rw [map_nsmul, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at h
  exact (not_le.mpr hlt) h

/-- Axis calibration and tick invariance fix the diagonal. Port balance
then kills all mixed terms, even without assuming phase isotropy. -/
theorem square (f : ℝ → ℝ → ℝ)
    (nn : ∀ a b, 0 ≤ f a b)
    (axis : ∀ a, f a 0 = a^2)
    (tick : ∀ a b, f (-b) a = f a b)
    (ports : ∀ a b c, f a (b+c) + f a (b-c) = 2 * f a b + 2 * f 0 c)
    (x y : ℝ) : f x y = x^2 + y^2 := by
  have imag (a : ℝ) : f 0 a = a^2 := by simpa [axis] using tick a 0
  have refl (a b : ℝ) : f (-a) (-b) = f a b := by rw [tick, tick]
  have poscase (a : ℝ) (ha : 0 < a) (b : ℝ) : f a b = a^2 + b^2 := by
    let g (v : ℝ) := f a v - a^2 - v^2
    have midpoint (v w : ℝ) : g (v+w) + g (v-w) = 2 * g v := by
      unfold g
      linarith [ports a v w, imag w]
    have gzero : g 0 = 0 := by simp [g, axis]
    have odd (v : ℝ) : g v + g (-v) = 0 := by simpa [gzero] using midpoint 0 v
    have diag : g a = 0 := by
      have h : f a (-a) = f a a := by rw [← tick a (-a), neg_neg]
      have h' : g (-a) = g a := by simp [g, h]
      linarith [odd a]
    have add (v w : ℝ) : g (v+w) = g v + g w := by
      have h := midpoint w v
      rw [add_comm w, ← neg_sub] at h
      linarith [midpoint v w, odd (v-w)]
    have bounded (v : ℝ) (h₀ : 0 ≤ v) (h₁ : v < a) : |g v| ≤ 2 * a^2 := by
      have h : v^2 ≤ a^2 := by nlinarith
      have h' := odd v
      unfold g at *
      rw [abs_le]
      constructor <;> linarith [nn a v, nn a (-v)]
    have hz := periodic_zero g a (2*a^2) ha add diag bounded b
    unfold g at hz
    linarith
  rcases lt_trichotomy x 0 with h | h | h
  · rw [← refl, poscase (-x) (neg_pos.mpr h)]
    ring
  · simp [h, imag]
  · exact poscase x h y

#print axioms periodic_zero
#print axioms square
end Echo.Coherence
