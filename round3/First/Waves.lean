import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp

/-! Radiation transfer in the dimensionless variable q = kℓ. The mode equation,
its physical interpretation and the primordial curvature coefficient are inputs. -/

noncomputable section
open Real Set Filter Topology
namespace First.Waves

/-- Single real Fourier component of the primordial curvature is denoted by z. -/
def kernel (q : ℝ) : ℝ := if q = 0 then 0 else sin q / q - cos q

def delta (z q : ℝ) : ℝ := 4 * z * kernel q

def pole (q : ℝ) : ℝ := cos q / q + sin q

@[simp] theorem kernel_zero : kernel 0 = 0 := by simp [kernel]

@[simp] theorem delta_zero (z : ℝ) : delta z 0 = 0 := by simp [delta]

theorem delta_of_ne_zero (z : ℝ) {q : ℝ} (hq : q ≠ 0) :
    delta z q = 4 * z * (sin q / q - cos q) := by simp [delta, kernel, hq]

theorem kernel_jet {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt kernel (sin q - kernel q / q) q := by
  have hd := ((hasDerivAt_sin q).div (hasDerivAt_id' q) hq).sub (hasDerivAt_cos q)
  have he : kernel =ᶠ[𝓝 q] (fun x => sin x / x - cos x) := by
    filter_upwards [eventually_ne_nhds hq] with x hx
    simp [kernel, hx]
  refine (hd.congr_of_eventuallyEq he : HasDerivAt kernel _ q) |>.congr_deriv ?_
  simp only [kernel, if_neg hq]
  field_simp
  ring

theorem pole_jet {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt pole (cos q - pole q / q) q := by
  have hd := ((hasDerivAt_cos q).div (hasDerivAt_id' q) hq).add (hasDerivAt_sin q)
  refine (hd : HasDerivAt pole _ q).congr_deriv ?_
  unfold pole
  field_simp
  ring

/-- An honest two-derivative condition, avoiding any appeal to a default value
of deriv at nondifferentiability. -/
def SolvesAt (f : ℝ → ℝ) (q : ℝ) : Prop :=
  DifferentiableAt ℝ f q ∧ HasDerivAt (deriv f) (-(1 - 2 / q ^ 2) * f q) q

private theorem oscillator {f u : ℝ → ℝ} {q : ℝ} (hq : q ≠ 0)
    (h : ∀ x : ℝ, x ≠ 0 → HasDerivAt f (u x - f x / x) x)
    (hu : HasDerivAt u (u q / q - f q) q) : SolvesAt f q := by
  refine ⟨(h q hq).differentiableAt, ?_⟩
  have he : deriv f =ᶠ[𝓝 q] (fun x => u x - f x / x) := by
    filter_upwards [eventually_ne_nhds hq] with x hx using (h x hx).deriv
  have hd := hu.sub ((h q hq).div (hasDerivAt_id' q) hq)
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  field_simp
  ring

theorem kernel_solves {q : ℝ} (hq : q ≠ 0) : SolvesAt kernel q := by
  apply oscillator (u := sin) hq (fun _ => kernel_jet)
  apply (hasDerivAt_sin q).congr_deriv
  simp [kernel, hq]

theorem pole_solves {q : ℝ} (hq : q ≠ 0) : SolvesAt pole q := by
  apply oscillator (u := cos) hq (fun _ => pole_jet)
  apply (hasDerivAt_cos q).congr_deriv
  simp [pole]

theorem delta_solves (z : ℝ) {q : ℝ} (hq : q ≠ 0) : SolvesAt (delta z) q := by
  have hk := kernel_solves hq
  refine ⟨(hk.1.hasDerivAt.const_mul (4 * z)).differentiableAt, ?_⟩
  have he : deriv (delta z) =ᶠ[𝓝 q] (fun x => 4 * z * deriv kernel x) := by
    filter_upwards [eventually_ne_nhds hq] with x hx
    exact ((kernel_solves hx).1.hasDerivAt.const_mul (4 * z)).deriv
  refine ((hk.2.const_mul (4 * z)).congr_of_eventuallyEq he).congr_deriv ?_
  unfold delta
  ring

theorem delta_ode (z : ℝ) {q : ℝ} (hq : q ≠ 0) :
    deriv (deriv (delta z)) q + (1 - 2 / q ^ 2) * delta z q = 0 := by
  rw [(delta_solves z hq).2.deriv]
  ring

private theorem from_zero {f d : ℝ → ℝ} (h : ∀ x, HasDerivAt f (d x) x)
    (hz : f 0 = 0) (hd : ∀ x, 0 ≤ x → 0 ≤ d x) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ f q := by
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (h x).continuousAt.continuousWithinAt)
      (fun x _ => (h x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(h x).deriv]; exact hd x (interior_subset hx))
  exact hz ▸ hm (left_mem_Ici) (mem_Ici.mpr hq) hq

private theorem sin_lower {q : ℝ} (hq : 0 ≤ q) : q - q ^ 3 / 6 ≤ sin q := by
  apply sub_nonneg.mp
  refine from_zero (f := fun x => sin x - (x - x ^ 3 / 6))
    (d := fun x => cos x - (1 - x ^ 2 / 2)) ?_ (by simp)
    (fun _ _ => sub_nonneg.mpr one_sub_sq_div_two_le_cos) hq
  intro x
  refine ((hasDerivAt_sin x).sub ((hasDerivAt_id' x).sub
    ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv ?_
  norm_num
  ring

private theorem num_deriv (x : ℝ) :
    HasDerivAt (fun t => sin t - t * cos t) (x * sin x) x := by
  refine ((hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x))).congr_deriv ?_
  ring

private theorem num_bounds {q : ℝ} (hq : 0 ≤ q) :
    q ^ 3 / 3 - q ^ 5 / 30 ≤ sin q - q * cos q ∧ sin q - q * cos q ≤ q ^ 3 / 3 := by
  constructor
  · apply sub_nonneg.mp
    refine from_zero (f := fun x => sin x - x * cos x - (x ^ 3 / 3 - x ^ 5 / 30))
      (d := fun x => x * (sin x - (x - x ^ 3 / 6))) ?_ (by simp)
      (fun _ hx => mul_nonneg hx (sub_nonneg.mpr (sin_lower hx))) hq
    intro x
    refine ((num_deriv x).sub (((hasDerivAt_pow 3 x).div_const 3).sub
      ((hasDerivAt_pow 5 x).div_const 30))).congr_deriv ?_
    norm_num
    ring
  · apply sub_nonneg.mp
    refine from_zero (f := fun x => x ^ 3 / 3 - (sin x - x * cos x))
      (d := fun x => x * (x - sin x)) ?_ (by simp)
      (fun _ hx => mul_nonneg hx (sub_nonneg.mpr (sin_le hx))) hq
    intro x
    refine (((hasDerivAt_pow 3 x).div_const 3).sub (num_deriv x)).congr_deriv ?_
    norm_num
    ring

theorem kernel_bounds (q : ℝ) :
    q ^ 2 / 3 - q ^ 4 / 30 ≤ kernel q ∧ kernel q ≤ q ^ 2 / 3 := by
  wlog hx : 0 ≤ q
  · have he : kernel (-q) = kernel q := by simp [kernel]
    simpa [he, show (-q) ^ 4 = q ^ 4 by ring] using this (-q) (neg_nonneg.mpr (le_of_not_ge hx))
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  have he : kernel q = (sin q - q * cos q) / q := by
    rw [kernel, if_neg h.ne']
    field_simp
  rw [he, le_div_iff₀ h, div_le_iff₀ h]
  constructor
  · linarith only [(num_bounds hx).1]
  · linarith only [(num_bounds hx).2]

/-- Uniform absolute error for the leading term. This is a real-arithmetic
bound and does not account for floating-point cancellation. -/
theorem delta_error (z q : ℝ) :
    |delta z q - 4 * z * q ^ 2 / 3| ≤ 4 * |z| * q ^ 4 / 30 := by
  have hb : |kernel q - q ^ 2 / 3| ≤ q ^ 4 / 30 := by
    rw [abs_le]
    constructor
    · linarith only [(kernel_bounds q).1]
    · linarith only [(kernel_bounds q).2, show 0 ≤ q ^ 4 by positivity]
  rw [show delta z q - 4 * z * q ^ 2 / 3 = 4 * z * (kernel q - q ^ 2 / 3) by
    unfold delta; ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc
    _ ≤ 4 * |z| * (q ^ 4 / 30) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem kernel_leading :
    Tendsto (fun q => kernel q / q ^ 2) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  have hlo : Tendsto (fun q : ℝ => 1 / 3 - q ^ 2 / 30) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
    have hc : Continuous (fun q : ℝ => 1 / 3 - q ^ 2 / 30) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_mem_nhdsWithin] with q hq
    have h : q ≠ 0 := hq
    rw [le_div_iff₀ (sq_pos_of_ne_zero h)]
    linarith only [(kernel_bounds q).1]
  · filter_upwards [eventually_mem_nhdsWithin] with q hq
    have h : q ≠ 0 := hq
    rw [div_le_iff₀ (sq_pos_of_ne_zero h)]
    linarith only [(kernel_bounds q).2]

theorem delta_leading (z : ℝ) :
    Tendsto (fun q => delta z q / q ^ 2) (𝓝[≠] 0) (𝓝 (4 * z / 3)) := by
  simpa only [delta, ← mul_div_assoc, mul_one] using kernel_leading.const_mul (4 * z)

theorem kernel_deriv_zero : HasDerivAt kernel 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hi : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := hi.mul kernel_leading
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with q hq
  have hn : q ≠ 0 := hq
  simp only [smul_eq_mul, zero_add, kernel_zero, sub_zero]
  field_simp
  ring

theorem kernel_deriv2_zero : HasDerivAt (deriv kernel) (2 / 3) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h := (hasDerivAt_sin 0).tendsto_slope_zero.sub kernel_leading
  rw [cos_zero, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with q hq
  have hn : q ≠ 0 := hq
  simp only [smul_eq_mul, zero_add, sin_zero, kernel_deriv_zero.deriv, sub_zero, (kernel_jet hn).deriv]
  field_simp
  ring

theorem delta_deriv_zero (z : ℝ) : HasDerivAt (delta z) 0 0 := by
  simpa only [mul_zero] using kernel_deriv_zero.const_mul (4 * z)

theorem delta_continuous_zero (z : ℝ) :
    Tendsto (delta z) (𝓝 0) (𝓝 0) := by
  simpa using (delta_deriv_zero z).continuousAt.tendsto

theorem delta_deriv2_zero (z : ℝ) : HasDerivAt (deriv (delta z)) (8 * z / 3) 0 := by
  have he : deriv (delta z) = (fun x => 4 * z * deriv kernel x) := by
    funext x
    rcases eq_or_ne x 0 with h | h
    · rw [h, (delta_deriv_zero z).deriv, kernel_deriv_zero.deriv, mul_zero]
    · exact ((kernel_solves h).1.hasDerivAt.const_mul (4 * z)).deriv
  rw [he]
  exact (kernel_deriv2_zero.const_mul (4 * z)).congr_deriv (by ring)

/-- W(f,g) = f'g - fg'. -/
def W (f g : ℝ → ℝ) (q : ℝ) : ℝ := deriv f q * g q - f q * deriv g q

theorem fundamental {q : ℝ} (hq : q ≠ 0) : W kernel pole q = 1 := by
  rw [W, (kernel_jet hq).deriv, (pole_jet hq).deriv]
  simp only [kernel, if_neg hq, pole]
  convert sin_sq_add_cos_sq q using 1
  ring

theorem W_constant {f g : ℝ → ℝ} (hf : ∀ q, 0 < q → SolvesAt f q)
    (hg : ∀ q, 0 < q → SolvesAt g q) : ∃ a, ∀ q, 0 < q → W f g q = a := by
  have hw : ∀ q, 0 < q → HasDerivAt (W f g) 0 q := by
    intro q hq
    obtain ⟨hf₁, hf₂⟩ := hf q hq
    obtain ⟨hg₁, hg₂⟩ := hg q hq
    refine ((hf₂.mul hg₁.hasDerivAt).sub (hf₁.hasDerivAt.mul hg₂)).congr_deriv ?_
    ring
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero (s := Ioi (0 : ℝ)) (f := W f g)
    isPreconnected_Ioi (fun q hq => (hw q hq).differentiableAt.differentiableWithinAt)
    (fun q hq => (hw q hq).deriv)

/-- The two branches span every classical solution on q > 0.
Nothing is assumed about its value or derivative at q = 0. -/
theorem general_solution {f : ℝ → ℝ} (hf : ∀ q, 0 < q → SolvesAt f q) :
    ∃ a b : ℝ, ∀ q, 0 < q → f q = a * kernel q + b * pole q := by
  obtain ⟨a, ha⟩ := W_constant hf (fun _ h => pole_solves h.ne')
  obtain ⟨b, hb⟩ := W_constant (fun _ h => kernel_solves h.ne') hf
  refine ⟨a, b, fun q hq => ?_⟩
  rw [← ha q hq, ← hb q hq]
  calc
    _ = f q * W kernel pole q := by rw [fundamental hq.ne', mul_one]
    _ = _ := by unfold W; ring

theorem pole_residue : Tendsto (fun q => q * pole q) (𝓝[≠] 0) (𝓝 1) := by
  have h : Continuous (fun q : ℝ => cos q + q * sin q) := by fun_prop
  have ht : Tendsto (fun q : ℝ => cos q + q * sin q) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  refine ht.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with q hq
  have hn : q ≠ 0 := hq
  rw [pole, mul_add, mul_div_cancel₀ _ hn]

theorem pole_no_finite_limit (c : ℝ) : ¬ Tendsto pole (𝓝[>] 0) (𝓝 c) := by
  intro h
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := tendsto_nhds_unique (hi.mul h) (pole_residue.mono_left (nhdsGT_le_nhdsNE _))
  simp at he

theorem finite_solution {f : ℝ → ℝ} (hf : ∀ q, 0 < q → SolvesAt f q)
    {c : ℝ} (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    ∃ a : ℝ, ∀ q, 0 < q → f q = a * kernel q := by
  obtain ⟨a, b, hab⟩ := general_solution hf
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hk : Tendsto kernel (𝓝[>] 0) (𝓝 0) := by
    simpa using kernel_deriv_zero.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hp := pole_residue.mono_left (nhdsGT_le_nhdsNE _)
  have hb : Tendsto (fun q => q * f q) (𝓝[>] 0) (𝓝 b) := by
    have h := ((hi.mul hk).const_mul a).add (hp.const_mul b)
    simp only [zero_mul, mul_zero, mul_one, zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [hab q hq]
    ring
  have he := tendsto_nhds_unique (hi.mul hc) hb
  rw [zero_mul] at he
  refine ⟨a, fun q hq => ?_⟩
  simpa only [← he, zero_mul, add_zero] using hab q hq

/-- The specified growing-mode normalization selects the unique solution on
the positive half-line. An assigned point value alone would be insufficient. -/
theorem unique_normalized {f : ℝ → ℝ} (hf : ∀ q, 0 < q → SolvesAt f q) (z : ℝ)
    (hn : Tendsto (fun q => f q / q ^ 2) (𝓝[>] 0) (𝓝 (4 * z / 3))) :
    ∀ q, 0 < q → f q = delta z q := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h := hn.mul (hi.pow 2)
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt (mem_Ioi.mp hq)))
  obtain ⟨a, ha⟩ := finite_solution hf hc
  have hl : Tendsto (fun q => f q / q ^ 2) (𝓝[>] 0) (𝓝 (a * (1 / 3))) := by
    refine ((kernel_leading.mono_left (nhdsGT_le_nhdsNE _)).const_mul a).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [ha q hq, mul_div_assoc]
  have he : a = 4 * z := by linarith only [tendsto_nhds_unique hl hn]
  intro q hq
  rw [ha q hq, he, delta]

/-- Radiation potential transfer function with its own removable value.
Its argument already includes the sound-speed factor. -/
def transfer (q : ℝ) : ℝ :=
  if q = 0 then 1 else 3 * (sin q - q * cos q) / q ^ 3

theorem transfer_normalization :
    Tendsto transfer (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto (fun q => 3 * (kernel q / q ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
    convert kernel_leading.const_mul 3 using 2
    norm_num
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with q hq
  have hn : q ≠ 0 := hq
  simp only [transfer, kernel, if_neg hn]
  field_simp
  ring_nf
  simp

/-- Radiation relation for y = k R_H and q = y / √3. The sign is fixed
by the curvature convention. An additional averaging window would change it. -/
theorem density_transfer (z y q : ℝ) (hy : y ^ 2 = 3 * q ^ 2) :
    4 / 9 * y ^ 2 * z * transfer q = delta z q := by
  rw [hy]
  rcases eq_or_ne q 0 with h | h
  · simp [h]
  rw [delta_of_ne_zero z h, transfer, if_neg h]
  field_simp
  ring

/-- The normalized angular integral after taking the wavevector as polar axis.
The uniform distribution of the direction cosine on [-1,1] is a geometric input. -/
def shell (z phase k r : ℝ) : ℝ :=
  z * ((∫ μ : ℝ in (-1)..1, cos (phase + k * r * μ)) / 2)

theorem shell_nonzero (z phase k r : ℝ) (h : k * r ≠ 0) :
    shell z phase k r = z * cos phase * (sin (k * r) / (k * r)) := by
  have hi : Continuous (fun μ : ℝ => cos (phase + k * r * μ)) := by fun_prop
  have hd : ∀ μ ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x => sin (phase + k * r * x) / (k * r))
        (cos (phase + k * r * μ)) μ := by
    intro μ _
    have hv := (((hasDerivAt_id' μ).const_mul (k * r)).const_add phase).sin
    refine (hv.div_const (k * r)).congr_deriv ?_
    simp [h]
  rw [shell, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)]
  simp only [mul_one, mul_neg, Real.sin_add, Real.sin_neg, Real.cos_neg]
  ring

theorem shell_zero (z phase k r : ℝ) (h : k * r = 0) :
    shell z phase k r = z * cos phase := by
  simp only [shell, h, zero_mul, add_zero, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem shell_jet (z phase k r : ℝ) :
    HasDerivAt (shell z phase k) (z * cos phase * ((deriv kernel (k * r) - sin (k * r)) * k)) r := by
  have he : shell z phase k =
      fun x => z * cos phase * (kernel (k * x) + cos (k * x)) := by
    funext x
    rcases eq_or_ne (k * x) 0 with h' | h'
    · rw [shell_zero z phase k x h', h', kernel_zero, cos_zero, zero_add, mul_one]
    · rw [shell_nonzero z phase k x h']
      simp [kernel, h']
  have hk : DifferentiableAt ℝ kernel (k * r) := by
    rcases eq_or_ne (k * r) 0 with h | h
    · rw [h]
      exact kernel_deriv_zero.differentiableAt
    · exact (kernel_solves h).1
  have hu := (hasDerivAt_id' r).const_mul k
  rw [he]
  refine (((hk.hasDerivAt.add (hasDerivAt_cos _)).comp r hu).const_mul
    (z * cos phase)).congr_deriv ?_
  ring

/-- Musco–Riotto (2026), Eq. 17, applied to the polar integral for
a cosine component of arbitrary phase. No smoothing window is applied. -/
theorem shell_identity (z phase k r : ℝ) :
    -4 * r * deriv (shell z phase k) r = delta z (k * r) * cos phase := by
  rw [(shell_jet z phase k r).deriv]
  rcases eq_or_ne (k * r) 0 with h | h
  · simp [h, kernel_deriv_zero.deriv]
  rw [(kernel_jet h).deriv, delta]
  have hk : k ≠ 0 := left_ne_zero_of_mul h
  have hr : r ≠ 0 := right_ne_zero_of_mul h
  field_simp
  ring

/-- A finite real Fourier dictionary, with no exchange of infinite limits. -/
theorem shell_sum {ι : Type*} (s : Finset ι) (z phase k : ι → ℝ) (r : ℝ) :
    -4 * r * deriv (fun x => ∑ i ∈ s, shell (z i) (phase i) (k i) x) r =
    ∑ i ∈ s, delta (z i) (k i * r) * cos (phase i) := by
  have hd : ∀ i ∈ s, DifferentiableAt ℝ (shell (z i) (phase i) (k i)) r :=
    fun i _ => (shell_jet (z i) (phase i) (k i) r).differentiableAt
  rw [deriv_sum hd, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => shell_identity _ _ _ _)

/- Remainders in the alternating sine and cosine polynomials.
Every residual Rₙ vanishes at zero and Rₙ' = Rₙ₋₁. -/
private def R₂ (x : ℝ) := cos x - (1 - x ^ 2 / 2)
private def R₃ (x : ℝ) := sin x - (x - x ^ 3 / 6)
private def R₄ (x : ℝ) := x ^ 4 / 24 - R₂ x
private def R₅ (x : ℝ) := x ^ 5 / 120 - R₃ x
private def R₆ (x : ℝ) := x ^ 6 / 720 - R₄ x
private def R₇ (x : ℝ) := x ^ 7 / 5040 - R₅ x
private def R₈ (x : ℝ) := x ^ 8 / 40320 - R₆ x
private def R₉ (x : ℝ) := x ^ 9 / 362880 - R₇ x

private theorem d₂ (x : ℝ) : HasDerivAt R₂ (x - sin x) x := by
  refine ((hasDerivAt_cos x).sub
    (((hasDerivAt_pow 2 x).div_const 2).const_sub 1)).congr_deriv ?_
  norm_num
  ring

private theorem d₃ (x : ℝ) : HasDerivAt R₃ (R₂ x) x := by
  refine ((hasDerivAt_sin x).sub ((hasDerivAt_id' x).sub
    ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv ?_
  unfold R₂
  norm_num
  ring

private theorem d₄ (x : ℝ) : HasDerivAt R₄ (R₃ x) x := by
  refine (((hasDerivAt_pow 4 x).div_const 24).sub (d₂ x)).congr_deriv ?_
  unfold R₃
  norm_num
  ring

private theorem d₅ (x : ℝ) : HasDerivAt R₅ (R₄ x) x := by
  refine (((hasDerivAt_pow 5 x).div_const 120).sub (d₃ x)).congr_deriv ?_
  unfold R₄
  norm_num
  ring

private theorem d₆ (x : ℝ) : HasDerivAt R₆ (R₅ x) x := by
  refine (((hasDerivAt_pow 6 x).div_const 720).sub (d₄ x)).congr_deriv ?_
  unfold R₅
  norm_num
  ring

private theorem d₇ (x : ℝ) : HasDerivAt R₇ (R₆ x) x := by
  refine (((hasDerivAt_pow 7 x).div_const 5040).sub (d₅ x)).congr_deriv ?_
  unfold R₆
  norm_num
  ring

private theorem d₈ (x : ℝ) : HasDerivAt R₈ (R₇ x) x := by
  refine (((hasDerivAt_pow 8 x).div_const 40320).sub (d₆ x)).congr_deriv ?_
  unfold R₇
  norm_num
  ring

private theorem d₉ (x : ℝ) : HasDerivAt R₉ (R₈ x) x := by
  refine (((hasDerivAt_pow 9 x).div_const 362880).sub (d₇ x)).congr_deriv ?_
  unfold R₈
  norm_num
  ring

private theorem R_bounds {q : ℝ} (hq : 0 ≤ q) : 0 ≤ R₇ q ∧ 0 ≤ R₉ q := by
  have h₂ : ∀ x, 0 ≤ x → 0 ≤ R₂ x :=
    fun _ _ => sub_nonneg.mpr one_sub_sq_div_two_le_cos
  have h₃ : ∀ x, 0 ≤ x → 0 ≤ R₃ x :=
    fun _ hx => from_zero d₃ (by simp [R₃]) h₂ hx
  have h₄ : ∀ x, 0 ≤ x → 0 ≤ R₄ x :=
    fun _ hx => from_zero d₄ (by simp [R₄, R₂]) h₃ hx
  have h₅ : ∀ x, 0 ≤ x → 0 ≤ R₅ x :=
    fun _ hx => from_zero d₅ (by simp [R₅, R₃]) h₄ hx
  have h₆ : ∀ x, 0 ≤ x → 0 ≤ R₆ x :=
    fun _ hx => from_zero d₆ (by simp [R₆, R₄, R₂]) h₅ hx
  have h₇ : ∀ x, 0 ≤ x → 0 ≤ R₇ x :=
    fun _ hx => from_zero d₇ (by simp [R₇, R₅, R₃]) h₆ hx
  have h₈ : ∀ x, 0 ≤ x → 0 ≤ R₈ x :=
    fun _ hx => from_zero d₈ (by simp [R₈, R₆, R₄, R₂]) h₇ hx
  have h₉ : ∀ x, 0 ≤ x → 0 ≤ R₉ x :=
    fun _ hx => from_zero d₉ (by simp [R₉, R₇, R₅, R₃]) h₈ hx
  exact ⟨h₇ q hq, h₉ q hq⟩

/-- Near-zero polynomial used for the mode weight in modes.comp, in exact
arithmetic. Multiplication by 4 z for the contrast is external. -/
def launch (q : ℝ) : ℝ :=
  q ^ 2 * (1 / 3 + q ^ 2 * (-1 / 30 + q ^ 2 * (1 / 840 - q ^ 2 / 45360)))

private def gap (q : ℝ) : ℝ :=
  sin q - q * cos q - (q ^ 3 / 3 - q ^ 5 / 30 + q ^ 7 / 840 - q ^ 9 / 45360)

private theorem gap_deriv (x : ℝ) : HasDerivAt gap (x * R₇ x) x := by
  have hd := ((((hasDerivAt_pow 3 x).div_const 3).sub
    ((hasDerivAt_pow 5 x).div_const 30)).add
    ((hasDerivAt_pow 7 x).div_const 840)).sub ((hasDerivAt_pow 9 x).div_const 45360)
  refine ((num_deriv x).sub hd).congr_deriv ?_
  unfold R₇ R₅ R₃
  norm_num
  ring

private theorem gap_bounds {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ gap q ∧ gap q ≤ q ^ 11 / 3991680 := by
  constructor
  · exact from_zero gap_deriv (by simp [gap])
      (fun _ hx => mul_nonneg hx (R_bounds hx).1) hq
  · apply sub_nonneg.mp
    refine from_zero (f := fun x => x ^ 11 / 3991680 - gap x)
      (d := fun x => x * R₉ x) ?_ (by simp [gap])
      (fun _ hx => mul_nonneg hx (R_bounds hx).2) hq
    intro x
    refine (((hasDerivAt_pow 11 x).div_const 3991680).sub (gap_deriv x)).congr_deriv ?_
    unfold R₉
    norm_num
    ring

theorem launch_bounds (q : ℝ) :
    0 ≤ kernel q - launch q ∧ kernel q - launch q ≤ q ^ 10 / 3991680 := by
  wlog hx : 0 ≤ q
  · have he : kernel (-q) = kernel q := by simp [kernel]
    simpa [he, launch, show (-q) ^ 10 = q ^ 10 by ring] using
      this (-q) (neg_nonneg.mpr (le_of_not_ge hx))
  rcases hx.eq_or_lt with h | h
  · simp [← h, launch]
  have he : kernel q - launch q = gap q / q := by
    rw [kernel, if_neg h.ne', gap, launch]
    field_simp
    ring
  rw [he, div_le_iff₀ h]
  exact ⟨div_nonneg (gap_bounds hx).1 hx, (gap_bounds hx).2.trans_eq (by ring)⟩

theorem launch_error {q : ℝ} (h : |q| ≤ 1 / 4) :
    |kernel q - launch q| < 24 / 10 ^ 14 := by
  rw [abs_of_nonneg (launch_bounds q).1]
  apply lt_of_le_of_lt (launch_bounds q).2
  have hp := pow_le_pow_left₀ (abs_nonneg q) h 10
  rw [show |q| ^ 10 = q ^ 10 by rw [← abs_pow, abs_of_nonneg (by positivity)]] at hp
  linarith only [hp]

#print axioms launch_bounds
#print axioms launch_error
#print axioms delta_solves
#print axioms delta_ode
#print axioms delta_zero
#print axioms delta_error
#print axioms delta_leading
#print axioms delta_continuous_zero
#print axioms delta_deriv2_zero
#print axioms pole_solves
#print axioms pole_no_finite_limit
#print axioms general_solution
#print axioms finite_solution
#print axioms unique_normalized
#print axioms transfer_normalization
#print axioms density_transfer
#print axioms shell_nonzero
#print axioms shell_jet
#print axioms shell_sum
#print axioms shell_identity

end First.Waves
