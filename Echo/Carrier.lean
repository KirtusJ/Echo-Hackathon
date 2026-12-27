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

private theorem nat_scale (w : ℝ → ℝ)
    (add : ∀ x y, 0 ≤ x → 0 ≤ y → w (x + y) = w x + w y) :
    ∀ n : ℕ, ∀ y, 0 ≤ y → w (n*y) = n*w y := by
  intro n y hy
  induction n with
  | zero =>
    have e := add 0 0 le_rfl le_rfl
    simpa using (show w 0 = 0 by simpa using e)
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add _ _ (by positivity) hy, ih]
    ring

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
  have scale := nat_scale w add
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

/-- Phase independence identifies a reading with that of the nonnegative
real representative. No assumption on the response at zero is needed. -/
theorem radial {R : Mode → ℝ} (phase : PhaseInvariant R) (z : Mode) :
    R z = ray R (1,0) (power z) := by
  simp [ray]
  rcases (power_nonneg z).eq_or_lt with h | h
  · have h1 : z.1 = 0 := by unfold power at h; nlinarith [sq_nonneg z.2]
    have h2 : z.2 = 0 := by unfold power at h; nlinarith [sq_nonneg z.1]
    have hz : z = (0 : Mode) := Prod.ext h1 h2
    rw [← h, hz]
    simp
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

/-- Phase invariance extends the axis theorem to the entire sample plane.
The assertion concerns a deterministic response. It includes no click law. -/
theorem square_unique {R : Mode → ℝ} (nn : ∀ z, 0 ≤ R z)
    (unit : R (1,0) = 1) (split : Split R) (phase : PhaseInvariant R)
    (z : Mode) : R z = power z := by
  rw [radial phase]
  unfold ray
  rw [ray_square nn split, unit, mul_one, Real.sq_sqrt (power_nonneg z)]

theorem square_iff (R : Mode → ℝ) :
    ((∀ z, 0 ≤ R z) ∧ R (1,0) = 1 ∧ Split R ∧ PhaseInvariant R) ↔ R = power := by
  constructor
  · rintro ⟨nn, unit, split, phase⟩
    exact funext (square_unique nn unit split phase)
  · rintro rfl
    exact ⟨power_nonneg, power_unit, power_split, power_phase⟩

/-! ## One coupler with two occupied inputs

Ask only for balance on a real input and a quadrature input of arbitrary
amplitudes. There is a cost even here. Counting *both* inputs at zero allows
a background signal, so silence of the blank has to be tested separately.
-/

/-- The coupler is fed (a,0) and (0,b) and reports the sum and difference,
each scaled by the same real gain k. -/
def Quadrature (k : ℝ) (R : Mode → ℝ) : Prop :=
  ∀ a b : ℝ, R (k • (a,b)) + R (k • (a,-b)) = R (a,0) + R (0,b)

/-- Complete classification. A constant response cannot identify the gain.
Every nonconstant solution fixes its squared value to one half. -/
theorem quadrature_iff (k : ℝ) (R : Mode → ℝ) :
    ((∀ z, 0 ≤ R z) ∧ R (1,0) = 1 ∧ PhaseInvariant R ∧ Quadrature k R) ↔
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ (d = 1 ∨ k^2 = 1/2) ∧
      ∀ z, R z = d + (1-d)*power z := by
  constructor
  · rintro ⟨nn, unit, phase, mix⟩
    let w := ray R (1,0)
    let g (x : ℝ) := w x - w 0
    have rel (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
        w (k^2*(x+y)) + w (k^2*(x+y)) = w x + w y := by
      have h := mix (Real.sqrt x) (Real.sqrt y)
      simp only [radial phase, power_scalar] at h
      simp only [power, neg_sq, Real.sq_sqrt hx, Real.sq_sqrt hy,
          zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, add_zero] at h
      exact h
    have add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : g (x+y) = g x + g y := by
      have pair := rel (x+y) 0 (add_nonneg hx hy) le_rfl
      rw [add_zero] at pair
      unfold g
      linarith only [rel x y hx hy, pair]
    -- A negative increment would force a negative reading on a large multiple.
    have pos (x : ℝ) (hx : 0 ≤ x) : 0 ≤ g x := by
      apply le_of_not_gt
      intro h
      obtain ⟨n, hn⟩ := exists_nat_gt (w 0 / -g x)
      have high := (div_lt_iff₀ (neg_pos.mpr h)).mp hn
      have low : 0 ≤ w (n*x) := nn _
      have many := nat_scale g add n x hx
      unfold g at high many
      linarith only [low, high, many]
    have h1 : w 1 = 1 := by simp [w, ray, unit]
    have bound : w 0 ≤ 1 := by
      have h := pos 1 zero_le_one
      unfold g at h
      linarith
    have law (z : Mode) : R z = w 0 + (1-w 0)*power z := by
      have e := positive_additive g pos add (power z) (power_nonneg z)
      unfold g at e
      rw [h1] at e
      change w (power z) - w 0 = _ at e
      rw [show R z = w (power z) from radial phase z]
      linarith only [e]
    refine ⟨w 0, nn _, bound, ?_, law⟩
    have e := mix 1 0
    simp only [law, power_scalar] at e
    norm_num [power] at e
    have h : (1-w 0)*(k^2-1/2) = 0 := by linarith only [e]
    rcases mul_eq_zero.mp h with d | d
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro ⟨d, nd, bd, gain, law⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z
      rw [law]
      exact add_nonneg nd (mul_nonneg (sub_nonneg.mpr bd) (power_nonneg z))
    · rw [law, power_unit]
      ring
    · intro u z hu
      rw [law, law z, power_phase u z hu]
    · intro a b
      simp only [law, power_scalar]
      simp only [power, neg_sq]
      rcases gain with h | h <;> rw [h] <;> ring

/-- One quadrature mixing test family and a silent blank force the squared
gain and the square law. This version still assumes full phase invariance. -/
theorem quadrature_square {k : ℝ} {R : Mode → ℝ} (nn : ∀ z, 0 ≤ R z)
    (unit : R (1,0) = 1) (phase : PhaseInvariant R) (mix : Quadrature k R)
    (dark : R 0 = 0) : k^2 = 1/2 ∧ R = power := by
  obtain ⟨d, _, _, gain, law⟩ := (quadrature_iff k R).mp ⟨nn, unit, phase, mix⟩
  have dz : d = 0 := by simpa [power, dark] using (law 0).symm
  rw [dz] at law gain
  refine ⟨gain.resolve_left zero_ne_one, ?_⟩
  funext z
  simpa using law z

/-- A lossless processor commuting with the tick acts by a unit scalar.
Conversely, every unit scalar defines such a processor. -/
theorem lossless_iff (L : Mode →ₗ[ℝ] Mode) :
    ((∀ z, L (J z) = J (L z)) ∧ ∀ z, power (L z) = power z) ↔
    ∃ u, power u = 1 ∧ ∀ z, L z = act u z := by
  constructor
  · rintro ⟨clock, norm⟩
    exact ⟨L (1,0), (norm _).trans power_unit, (processor_iff L).mp clock⟩
  · rintro ⟨u, hu, huL⟩
    constructor
    · intro z
      rw [huL, huL]
      apply Prod.ext <;> simp [J, act] <;> ring
    · intro z
      rw [huL, power_act, hu, one_mul]

/-- This quantifies over every lossless real-linear processor that respects J.
Clock symmetry alone does not postulate access to all those processors. -/
theorem phase_iff (R : Mode → ℝ) : PhaseInvariant R ↔
    ∀ (L : Mode →ₗ[ℝ] Mode), (∀ z, L (J z) = J (L z)) →
      (∀ z, power (L z) = power z) → ∀ z, R (L z) = R z := by
  constructor
  · intro phase L clock norm z
    obtain ⟨u, hu, hL⟩ := (lossless_iff L).mp ⟨clock, norm⟩
    rw [hL]
    exact phase u z hu
  · intro all u z hu
    let L : Mode →ₗ[ℝ] Mode := {
      toFun := act u
      map_add' := by intros; apply Prod.ext <;> simp [act] <;> ring
      map_smul' := by intros; apply Prod.ext <;> simp [act] <;> ring }
    have pair := (lossless_iff L).mpr ⟨u, hu, fun _ => rfl⟩
    exact all L pair.1 pair.2 z

/-- Even the axis response cannot be the probability of a click on
arbitrary unnormalised inputs. A trial model needs a separate rule. -/
theorem no_raw_probability {R : Mode → ℝ} (nn : ∀ z, 0 ≤ R z) (unit : R (1,0) = 1)
    (split : Split R) : ¬ ∀ z, R z ≤ 1 := by
  intro bound
  have e := bound (2,0)
  rw [axis_square nn unit split] at e
  norm_num at e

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

/-! ## An equal-only detector with controlled variation

A real power x drives the envelope of a family of two-piece linear functions.
Doubling x just relabels the family and doubles its height. This gives a
counterexample with slope bounds, independent of rationality tests.
-/

private def tooth (x : ℝ) (n : ℤ) : ℝ := min (2^n) (2*x - 2^n)

private def envelope (x : ℝ) := sSup (Set.range (tooth x))

private theorem tooth_below (x : ℝ) (n : ℤ) : tooth x n ≤ x := by
  unfold tooth
  rcases le_total ((2:ℝ)^n) x with h | h
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

private theorem tooth_le (x : ℝ) (n : ℤ) : tooth x n ≤ envelope x := by
  apply le_csSup _ (Set.mem_range_self n)
  refine ⟨x, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact tooth_below x k

private theorem envelope_le {x b : ℝ} (h : ∀ n, tooth x n ≤ b) : envelope x ≤ b := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨n, rfl⟩
  exact h n

private theorem envelope_double (x : ℝ) : envelope (2*x) = 2 * envelope x := by
  have shift (n : ℤ) : tooth (2*x) (n+1) = 2 * tooth x n := by
    unfold tooth
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one,
        mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    congr 1 <;> ring
  apply le_antisymm
  · apply envelope_le
    intro n
    have hs := shift (n-1)
    rw [sub_add_cancel] at hs
    rw [hs]
    exact mul_le_mul_of_nonneg_left (tooth_le x _) (by norm_num)
  · have ub : envelope x ≤ envelope (2*x) / 2 := by
      apply envelope_le
      intro n
      have h := tooth_le (2*x) (n+1)
      rw [shift] at h
      linarith
    linarith

/-- A strictly increasing response as a function of intensity. -/
def dyadic (x : ℝ) : ℝ := (x + envelope x) / 2

theorem dyadic_double (x : ℝ) : dyadic (2*x) = 2 * dyadic x := by
  unfold dyadic
  rw [envelope_double]
  ring

theorem dyadic_bounds {x y : ℝ} (h : x ≤ y) :
    (y-x)/2 ≤ dyadic y - dyadic x ∧ dyadic y - dyadic x ≤ 3*(y-x)/2 := by
  have lo : envelope x ≤ envelope y := by
    apply envelope_le
    intro n
    apply le_trans _ (tooth_le y n)
    exact min_le_min le_rfl (by linarith)
  have hi : envelope y ≤ envelope x + 2*(y-x) := by
    apply envelope_le
    intro n
    have hx := tooth_le x n
    have h₁ : tooth y n ≤ (2:ℝ)^n := min_le_left _ _
    have h₂ : tooth y n ≤ 2*y-(2:ℝ)^n := min_le_right _ _
    unfold tooth at hx
    rcases min_le_iff.mp hx with a | a <;> linarith
  unfold dyadic
  constructor <;> linarith

theorem dyadic_zero : dyadic 0 = 0 := by
  have h := dyadic_double 0
  rw [mul_zero] at h
  linarith

theorem dyadic_one : dyadic 1 = 1 := by
  have a := tooth_le 1 0
  norm_num [tooth] at a
  unfold dyadic
  linarith [envelope_le (tooth_below 1)]

theorem dyadic_gap : dyadic (3/2) = 5/4 := by
  have a := tooth_le (3/2) 0
  norm_num [tooth] at a
  have b : envelope (3/2) ≤ 1 := by
    apply envelope_le
    intro n
    rcases le_or_gt n 0 with h | h
    · apply le_trans (min_le_left _ _)
      simpa using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    · have big : (2:ℝ) ≤ 2^n := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n by omega)
      exact le_trans (min_le_right _ _) (by linarith)
  unfold dyadic
  linarith

def equalResponse (z : Mode) := dyadic (power z)

/-- An equal split does not determine the detector even with strictly
increasing, Lipschitz response in the intensity. See `dyadic_bounds`. -/
theorem equal_insufficient :
    (∀ z, 0 ≤ equalResponse z) ∧ equalResponse (1,0) = 1 ∧ PhaseInvariant equalResponse ∧
    (∀ (c s : ℝ) (z : Mode), c^2+s^2 = 1 → c^2 = s^2 →
      equalResponse z = equalResponse (c • z) + equalResponse (s • z)) ∧
    equalResponse ≠ power ∧ ¬ Split equalResponse := by
  have nn (z : Mode) : 0 ≤ equalResponse z := by
    unfold equalResponse
    linarith [(dyadic_bounds (power_nonneg z)).1, dyadic_zero, power_nonneg z]
  have unit : equalResponse (1,0) = 1 := by rw [equalResponse, power_unit, dyadic_one]
  have phase : PhaseInvariant equalResponse := by
    intro u z hu
    unfold equalResponse
    rw [power_phase u z hu]
  have diff : equalResponse ≠ power := by
    intro h
    have e := congrFun h (Real.sqrt (3/2), 0)
    have pow : power (Real.sqrt (3/2), 0) = 3/2 := by
      change (Real.sqrt (3/2))^2 + 0^2 = (3:ℝ)/2
      rw [Real.sq_sqrt (by norm_num), zero_pow (by decide), add_zero]
    unfold equalResponse at e
    rw [pow, dyadic_gap] at e
    norm_num at e
  refine ⟨nn, unit, phase, ?_, diff, ?_⟩
  · intro c s z bal eq
    unfold equalResponse
    rw [power_scalar, power_scalar, eq, ← two_mul, ← dyadic_double, ← mul_assoc,
        show 2 * s^2 = 1 by linarith, one_mul]
  · intro split
    exact diff (funext (square_unique nn unit split phase))

#print axioms sampleEquiv
#print axioms tick_samples
#print axioms J_sq
#print axioms four_ticks
#print axioms one_sample_insufficient
#print axioms coordinateEquiv
#print axioms readC_J
#print axioms readC_act
#print axioms processor_iff
#print axioms common_tick_iff
#print axioms mirror_breaks_tick
#print axioms calibrated_quadratic
#print axioms divider_iff
#print axioms cross_example
#print axioms lossless_iff
#print axioms phase_iff
#print axioms positive_additive
#print axioms ray_square
#print axioms axis_square
#print axioms square_iff
#print axioms quadrature_iff
#print axioms quadrature_square
#print axioms no_raw_probability
#print axioms tick_insufficient
#print axioms skew_equal_split
#print axioms rational_insufficient
#print axioms dyadic_bounds
#print axioms dyadic_gap
#print axioms equal_insufficient
end Echo.Carrier
