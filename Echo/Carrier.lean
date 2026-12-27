import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Irrational
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Echo.Carrier

/-!
## A scalar trace with an imposed two-tick sign change

The register carries a bilateral signal at one spatial address. Sampling and
backward shifting below use only the stipulated temporal recurrence.
-/

abbrev Mode := ℝ × ℝ
def Trace := {s : ℤ → ℝ // ∀ t, s (t + 2) = -s t}

def samples (s : Trace) : Mode := (s.val 0, s.val 1)

/-- A four-entry cycle supplies a witness for every prescribed sample pair. -/
def encode (z : Mode) : Trace :=
  ⟨fun t => if t % 4 = 0 then z.1 else if t % 4 = 1 then z.2
            else if t % 4 = 2 then -z.1 else -z.2, by
    intro t
    dsimp only
    split_ifs <;> first | rfl | exact (neg_neg _).symm | omega⟩

theorem samples_encode (z : Mode) : samples (encode z) = z := by
  norm_num [samples, encode]

theorem samples_injective : Function.Injective samples := by
  intro s t h
  apply Subtype.ext
  funext i
  have pair : ∀ n : ℤ, s.val n = t.val n ∧ s.val (n+1) = t.val (n+1) := by
    intro n
    induction n using Int.induction_on with
    | hz => exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    | hp k ih =>
      refine ⟨ih.2, ?_⟩
      rw [add_assoc, show (1:ℤ) + 1 = 2 by decide, s.property, t.property, ih.1]
    | hn k ih =>
      constructor
      · apply neg_injective
        rw [← s.property, ← t.property, show -(k:ℤ) - 1 + 2 = -k + 1 by omega]
        exact ih.2
      · simpa using ih.1
  exact (pair i).1

/-- Both directions of the encoding, including negative times. -/
def sampleEquiv : Trace ≃ Mode where
  toFun := samples
  invFun := encode
  left_inv s := samples_injective (samples_encode (samples s))
  right_inv := samples_encode

def tick (s : Trace) : Trace :=
  ⟨fun t => s.val (t-1), fun t => by
    dsimp only
    rw [show t + 2 - 1 = t - 1 + 2 by omega]
    exact s.property _⟩

def J (z : Mode) : Mode := (-z.2, z.1)

theorem tick_samples (s : Trace) : samples (tick s) = J (samples s) := by
  have h := s.property (-1)
  norm_num at h
  simp [samples, tick, J, h]

theorem J_sq (z : Mode) : J (J z) = -z := rfl

theorem four_ticks (s : Trace) : tick (tick (tick (tick s))) = s := by
  apply samples_injective
  rw [tick_samples, tick_samples, tick_samples, tick_samples, J_sq, J_sq, neg_neg]

theorem one_sample_insufficient :
    ∃ s t : Trace, s.val 0 = t.val 0 ∧ s ≠ t := by
  refine ⟨encode (0,0), encode (0,1), rfl, ?_⟩
  intro h
  have h' := congrArg samples h
  simp only [samples_encode] at h'
  have := congrArg Prod.snd h'
  norm_num at this

/-! ## Processors commuting with a common clock -/

def act (c z : Mode) : Mode :=
  (c.1 * z.1 - c.2 * z.2, c.2 * z.1 + c.1 * z.2)

def readC (z : Mode) : ℂ := ⟨z.1, z.2⟩

theorem readC_J (z : Mode) : readC (J z) = Complex.I * readC z := by
  apply Complex.ext <;> simp [readC, J]

theorem readC_act (c z : Mode) : readC (act c z) = readC c * readC z := by
  apply Complex.ext <;> simp [readC, act]
  ring

theorem act_expand (c z : Mode) : act c z = c.1 • z + c.2 • J z := by
  apply Prod.ext <;> simp [act, J] <;> ring

/-- For a single mode the coefficient is fixed by the image of (1,0). -/
theorem processor_iff (L : Mode →ₗ[ℝ] Mode) :
    (∀ z, L (J z) = J (L z)) ↔ ∀ z, L z = act (L (1,0)) z := by
  constructor
  · intro h z
    calc
      L z = L (z.1 • (1,0) + z.2 • J (1,0)) := by
        congr 1
        apply Prod.ext <;> simp [J]
      _ = act (L (1,0)) z := by
        rw [map_add, map_smul, map_smul, h]
        apply Prod.ext <;> simp [J, act] <;> ring
  · intro h z
    rw [h (J z), h z]
    apply Prod.ext <;> simp [J, act] <;> ring

/-- For any bank of modes, commuting with the simultaneous tick is
equivalent to respecting every common complex scalar. -/
theorem common_tick_iff {ι κ : Type} (L : (ι → Mode) →ₗ[ℝ] (κ → Mode)) :
    (∀ z, L (fun i => J (z i)) = fun j => J (L z j)) ↔
    ∀ c z, L (fun i => act c (z i)) = fun j => act c (L z j) := by
  constructor
  · intro h c z
    have expand {α : Type} (v : α → Mode) :
        (fun i => act c (v i)) = c.1 • v + c.2 • (fun i => J (v i)) :=
      funext fun i => act_expand c (v i)
    rw [expand, expand, map_add, map_smul, map_smul, h]
  · intro h z
    simpa [J, act] using h (0,1) z

/-! ## Calibrated response to all lossless scalar splits -/

def power (z : Mode) : ℝ := z.1^2 + z.2^2

def Split (R : Mode → ℝ) : Prop :=
  ∀ (c s : ℝ) (z : Mode), c^2+s^2 = 1 → R z = R (c • z) + R (s • z)

def PhaseInvariant (R : Mode → ℝ) : Prop :=
  ∀ u z, power u = 1 → R (act u z) = R z

theorem split_zero {R : Mode → ℝ} (split : Split R) : R 0 = 0 := by
  simpa using split 1 0 0 (by norm_num)

theorem split_even {R : Mode → ℝ} (split : Split R) (z : Mode) : R (-z) = R z := by
  simpa [split_zero split] using (split (-1) 0 z (by norm_num)).symm

/-- Holding a direction fixed, absorb the square root into a change of variable. -/
def ray (R : Mode → ℝ) (z : Mode) (x : ℝ) : ℝ := R (Real.sqrt x • z)

theorem ray_add {R : Mode → ℝ} (split : Split R) (z : Mode) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : ray R z (x+y) = ray R z x + ray R z y := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have ex : x = 0 := by linarith
    have ey : y = 0 := by linarith
    simp [ex, ey, ray, split_zero split]
  · have ne := (Real.sqrt_pos.2 h).ne'
    have balance : (Real.sqrt x / Real.sqrt (x+y))^2 +
        (Real.sqrt y / Real.sqrt (x+y))^2 = 1 := by
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hx, Real.sq_sqrt hy,
          Real.sq_sqrt h.le, div_self h.ne']
    unfold ray
    rw [split _ _ _ balance, smul_smul, smul_smul,
        div_mul_cancel₀ _ ne, div_mul_cancel₀ _ ne]

/-- A monotone additive response on the positive half-line is proportional to
its input. Squeeze n*x between adjacent integers. The resulting error for x
is at most w(1)/n, and the Archimedean property removes the error. -/
theorem positive_additive (w : ℝ → ℝ) (nn : ∀ x, 0 ≤ x → 0 ≤ w x)
    (add : ∀ x y, 0 ≤ x → 0 ≤ y → w (x + y) = w x + w y)
    (x : ℝ) (hx : 0 ≤ x) : w x = x * w 1 := by
  have mono : ∀ a b, 0 ≤ a → a ≤ b → w a ≤ w b := by
    intro a b ha hab
    have e := add a (b-a) ha (sub_nonneg.mpr hab)
    rw [add_sub_cancel] at e
    linarith only [e, nn (b-a) (sub_nonneg.mpr hab)]
  have scale : ∀ n : ℕ, ∀ y, 0 ≤ y → w (n*y) = n*w y := by
    intro n y hy
    induction n with
    | zero =>
      have e := add 0 0 le_rfl le_rfl
      simpa using (show w 0 = 0 by simpa using e)
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add _ _ (by positivity) hy, ih]
      ring
  have wn (n : ℕ) : w n = n*w 1 := by simpa using scale n 1 zero_le_one
  have h1 := nn 1 zero_le_one
  have bound (n : ℕ) : (n:ℝ) * |w x - x*w 1| ≤ w 1 := by
    let m := ⌊(n:ℝ)*x⌋₊
    have hnx : 0 ≤ (n:ℝ)*x := by positivity
    have bot : (m:ℝ) ≤ n*x := Nat.floor_le hnx
    have top : (n:ℝ)*x ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one _).le
    have a := mono _ _ (Nat.cast_nonneg m) bot
    have b := mono _ _ hnx top
    rw [wn, scale n x hx] at a
    rw [scale n x hx, add _ _ (Nat.cast_nonneg m) zero_le_one, wn] at b
    have l := mul_le_mul_of_nonneg_right bot h1
    have u := mul_le_mul_of_nonneg_right top h1
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith only [a, b, l, u]
  by_contra h
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n, hn⟩ := exists_nat_gt (w 1 / |w x - x*w 1|)
  exact (not_lt_of_ge (bound n)) ((div_lt_iff₀ hp).mp hn)

theorem ray_square {R : Mode → ℝ} (nn : ∀ z, 0 ≤ R z) (split : Split R)
    (a : ℝ) (z : Mode) : R (a • z) = a^2 * R z := by
  have e := positive_additive (ray R z) (fun _ _ => nn _) (ray_add split z) (a^2) (sq_nonneg a)
  simp only [ray, Real.sqrt_sq_eq_abs, Real.sqrt_one, one_smul] at e
  rcases le_total 0 a with h | h
  · rwa [abs_of_nonneg h] at e
  · rwa [abs_of_nonpos h, neg_smul, split_even split] at e

theorem axis_square {R : Mode → ℝ} (nn : ∀ z, 0 ≤ R z) (unit : R (1,0) = 1)
    (split : Split R) (a : ℝ) : R (a,0) = a^2 := by
  simpa [unit] using ray_square nn split a (1,0)

/-- Multiplication by a phase preserves the quadratic form because of this identity. -/
theorem power_act (u z : Mode) : power (act u z) = power u * power z := by
  simp [power, act]
  ring

theorem power_phase : PhaseInvariant power := by
  intro u z h
  rw [power_act, h, one_mul]

theorem power_scalar (c : ℝ) (z : Mode) : power (c • z) = c^2 * power z := by
  simp [power]
  ring

theorem power_split : Split power := by
  intro c s z h
  rw [power_scalar, power_scalar, ← add_mul, h, one_mul]

theorem power_nonneg (z : Mode) : 0 ≤ power z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem power_unit : power (1,0) = 1 := by norm_num [power]

/-- Phase invariance extends the axis theorem to the entire sample plane.
The assertion concerns a deterministic response. It includes no click law. -/
theorem square_unique {R : Mode → ℝ} (nn : ∀ z, 0 ≤ R z)
    (unit : R (1,0) = 1) (split : Split R) (phase : PhaseInvariant R)
    (z : Mode) : R z = power z := by
  rcases (power_nonneg z).eq_or_lt with h | h
  · have h1 : z.1 = 0 := by unfold power at h; nlinarith [sq_nonneg z.2]
    have h2 : z.2 = 0 := by unfold power at h; nlinarith [sq_nonneg z.1]
    have hz : z = (0 : Mode) := Prod.ext h1 h2
    rw [← h, hz, split_zero split]
  · let r := Real.sqrt (power z)
    have ne : r ≠ 0 := (Real.sqrt_pos.2 h).ne'
    have sq : r^2 = power z := Real.sq_sqrt h.le
    let u : Mode := (z.1 / r, z.2 / r)
    have hu : power u = 1 := by
      change (z.1 / r)^2 + (z.2 / r)^2 = 1
      rw [div_pow, div_pow, ← add_div, sq]
      exact div_self h.ne'
    have hz : act u (r,0) = z := by
      apply Prod.ext <;> simp [act, u, div_mul_cancel₀ _ ne]
    calc
      R z = R (act u (r,0)) := congrArg R hz.symm
      _ = R (r,0) := phase u (r,0) hu
      _ = r^2 := axis_square nn unit split r
      _ = power z := sq

theorem square_iff (R : Mode → ℝ) :
    ((∀ z, 0 ≤ R z) ∧ R (1,0) = 1 ∧ Split R ∧ PhaseInvariant R) ↔ R = power := by
  constructor
  · rintro ⟨nn, unit, split, phase⟩
    exact funext (square_unique nn unit split phase)
  · rintro rfl
    exact ⟨power_nonneg, power_unit, power_split, power_phase⟩

/-! ## Separating tests -/

/-- The square of the larger absolute sample. -/
def peak (z : Mode) : ℝ := max (z.1^2) (z.2^2)

theorem peak_split : Split peak := by
  have scale (c : ℝ) (z : Mode) : peak (c • z) = c^2 * peak z := by
    simp [peak, mul_pow, mul_max_of_nonneg _ _ (sq_nonneg c)]
  intro c s z h
  rw [scale, scale, ← add_mul, h, one_mul]

/-- Covariance under every integer tick alone leaves anisotropic detectors. -/
theorem tick_insufficient :
    (∀ z, 0 ≤ peak z) ∧ peak (1,0) = 1 ∧ Split peak ∧
    (∀ z, peak (J z) = peak z) ∧ peak (1,1) ≠ power (1,1) ∧ ¬ PhaseInvariant peak := by
  have nn (z : Mode) : 0 ≤ peak z := le_trans (sq_nonneg _) (le_max_left _ _)
  have unit : peak (1,0) = 1 := by norm_num [peak]
  have diff : peak (1,1) ≠ power (1,1) := by norm_num [peak, power]
  refine ⟨nn, unit, peak_split, ?_, diff, ?_⟩
  · intro z
    simp [peak, J, max_comm]
  · intro phase
    exact diff (square_unique nn unit peak_split phase (1,1))

/-- Two real coordinates are equivalent to a single complex coordinate. -/
def coordinateEquiv : Mode ≃ ℂ where
  toFun := readC
  invFun z := (z.re, z.im)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reversing the second sample is real-linear. -/
def mirror : Mode →ₗ[ℝ] Mode where
  toFun z := (z.1, -z.2)
  map_add' x y := by apply Prod.ext <;> simp [neg_add, add_comm]
  map_smul' r z := by apply Prod.ext <;> simp

theorem mirror_breaks_tick :
    (∀ z, power (mirror z) = power z) ∧ ¬ (∀ z, mirror (J z) = J (mirror z)) := by
  constructor
  · intro z
    change z.1^2 + (-z.2)^2 = _
    simp [power]
  · intro h
    have bad := congrArg Prod.snd (h (1,0))
    change -(1:ℝ) = 1 at bad
    norm_num at bad

/-- Calibration and tick invariance determine a *quadratic* one-mode law.
Quadraticity is the additional hypothesis in this separate calculation. -/
theorem calibrated_quadratic {f : Mode → ℝ} (a b d : ℝ)
    (shape : ∀ z : Mode, f z = a*z.1^2 + b*z.1*z.2 + d*z.2^2)
    (unit : f (1,0) = 1) (tickInv : ∀ z, f (J z) = f z) : f = power := by
  have h1 := tickInv (1,0)
  have h2 := tickInv (1,1)
  norm_num [shape, J] at unit h1 h2
  have ha : a = 1 := by linarith
  have hd : d = 1 := by linarith
  have hb : b = 0 := by linarith
  funext z
  simp [shape, ha, hb, hd, power]

/-- If both output powers are counted additively, a scalar divider preserves
power for every input exactly when its two real coefficients are balanced. -/
theorem divider_iff (c s : ℝ) :
    (∀ z, power z = power (c • z) + power (s • z)) ↔ c^2 + s^2 = 1 := by
  constructor
  · intro h
    simpa only [power_scalar, power_unit, mul_one] using (h (1,0)).symm
  · exact fun h z => power_split c s z h

/-- Quadratic clock invariance on two ports still allows a cross term. -/
def cross (z w : Mode) : ℝ := (power z + power w + power (z+w)) / 2

theorem cross_example :
    (∀ z w, 0 ≤ cross z w) ∧
    (∀ z, cross z 0 = power z ∧ cross 0 z = power z) ∧
    (∀ z w, cross (J z) (J w) = cross z w) ∧
    cross (1,0) (1,0) ≠ power (1,0) + power (1,0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z w
    exact div_nonneg (add_nonneg (add_nonneg (power_nonneg z)
      (power_nonneg w)) (power_nonneg (z+w))) (by norm_num)
  · intro z
    simp [cross, power]
  · intro z w
    simp [cross, power, J]
    ring
  · norm_num [cross, power]

/-! ## A dense family of split tests still leaves freedom -/

/-- All scalar dividers with rational *squared* fractions. -/
def RationalSplit (R : Mode → ℝ) : Prop :=
  ∀ (c s : ℝ) (z : Mode) (q : ℚ), c^2 + s^2 = 1 → c^2 = (q:ℝ) →
    R z = R (c • z) + R (s • z)

open scoped Classical in
/-- Halve irrational intensities and keep rational ones. This mathematical
alternative presupposes no continuity or finite-precision implementation. -/
def skew (x : ℝ) : ℝ := if Irrational x then x/2 else x

def skewResponse (z : Mode) : ℝ := skew (power z)

theorem skew_scale (q : ℚ) (x : ℝ) : skew (q*x) = q * skew x := by
  by_cases h : q = 0
  · simp [h, skew]
  by_cases hx : Irrational x
  · have hqx : Irrational (q*x) := hx.ratCast_mul h
    simp only [skew, if_pos hx, if_pos hqx]
    ring
  · have hqx : ¬ Irrational (q*x) := fun e => hx (e.of_ratCast_mul q)
    simp only [skew, if_neg hx, if_neg hqx]

theorem skew_rat_split : RationalSplit skewResponse := by
  intro c s z q sum hq
  have hs : s^2 = ((1-q : ℚ) : ℝ) := by
    rw [Rat.cast_sub, Rat.cast_one]
    linarith
  unfold skewResponse
  rw [power_scalar, power_scalar, hq, hs, skew_scale, skew_scale, Rat.cast_sub, Rat.cast_one]
  ring

theorem skew_equal_split (c s : ℝ) (z : Mode) (balance : c^2 + s^2 = 1)
    (eq : c^2 = s^2) :
    skewResponse z = skewResponse (c • z) + skewResponse (s • z) := by
  apply skew_rat_split c s z (1/2) balance
  norm_num
  linarith

/-- Failure of the rational-intensity menu, even for a bounded-on-unit-ball
detector with full phase invariance. -/
theorem rational_insufficient :
    (∀ z, 0 ≤ skewResponse z ∧ skewResponse z ≤ power z) ∧
    skewResponse (1,0) = 1 ∧ PhaseInvariant skewResponse ∧ RationalSplit skewResponse ∧
    skewResponse ≠ power ∧ ¬ Split skewResponse := by
  have bounds (z : Mode) : 0 ≤ skewResponse z ∧ skewResponse z ≤ power z := by
    unfold skewResponse skew
    split <;> constructor <;> linarith [power_nonneg z]
  have unit : skewResponse (1,0) = 1 := by simp [skewResponse, skew, power_unit]
  have phase : PhaseInvariant skewResponse := by
    intro u z hu
    unfold skewResponse
    rw [power_phase u z hu]
  have diff : skewResponse ≠ power := by
    intro h
    have e := congrFun h (Real.sqrt (Real.sqrt 2), 0)
    have pow : power (Real.sqrt (Real.sqrt 2), 0) = Real.sqrt 2 := by
      simp [power, Real.sq_sqrt (Real.sqrt_nonneg _)]
    unfold skewResponse at e
    rw [pow, skew, if_pos irrational_sqrt_two] at e
    exact irrational_sqrt_two.ne_zero (by linarith)
  refine ⟨bounds, unit, phase, skew_rat_split, diff, ?_⟩
  intro split
  exact diff (funext (square_unique (fun z => (bounds z).1) unit split phase))

#print axioms coordinateEquiv
#print axioms mirror_breaks_tick
#print axioms calibrated_quadratic
#print axioms divider_iff
#print axioms cross_example
#print axioms skew_equal_split
#print axioms rational_insufficient
#print axioms sampleEquiv
#print axioms tick_samples
#print axioms processor_iff
#print axioms common_tick_iff
#print axioms ray_square
#print axioms axis_square
#print axioms square_iff
#print axioms tick_insufficient
end Echo.Carrier
