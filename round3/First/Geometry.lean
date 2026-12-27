import First.Pilot
import First.Waves

/-!
# Which dimension does a selected Fourier bank identify?

Coordinates count periods of a cubic torus. We work on its real cover
and prove invariance under arbitrary integer translations. The observer
can query every probe, every u, and even the entire pilot transition.
Only the selected modes are given. No higher-dimensional Einstein
equations or completeness of the excitation spectrum are assumed.
-/

noncomputable section
namespace First.Geometry
open Real Finset

abbrev Wave (d : ℕ) := Fin d → ℤ
abbrev Point (d : ℕ) := Fin d → ℝ

variable {d e p : ℕ} {ι : Type*}

def radiusSq (k : Wave d) : ℤ := ∑ j, k j ^ 2

def cycles (k : Wave d) (x : Point d) : ℝ := ∑ j, (k j : ℝ) * x j

/-- c is the sound radius at u = 1 in box periods. -/
def freq (c : ℝ) (k : ι → Wave d) (i : ι) : ℝ :=
  2 * π * c * √(radiusSq (k i) : ℝ)

variable [Fintype ι]

/-- Each mode has its own signed coefficient and phase in radians. -/
def contrast (c : ℝ) (k : ι → Wave d) (z φ : ι → ℝ) (u : ℝ) (x : Point d) : ℝ :=
  ∑ i, Waves.delta (z i) (freq c k i * u) * cos (φ i + 2 * π * cycles (k i) x)

theorem periodic (c : ℝ) (k : ι → Wave d) (z φ : ι → ℝ) (u : ℝ)
    (x : Point d) (m : Wave d) :
    contrast c k z φ u (fun j => x j + (m j : ℝ)) = contrast c k z φ u x := by
  apply sum_congr rfl
  intro i _
  have h : φ i + 2 * π * cycles (k i) (fun j => x j + (m j : ℝ)) =
      φ i + 2 * π * cycles (k i) x + ((∑ j, k i j * m j : ℤ) : ℝ) * (2 * π) := by
    simp only [cycles, mul_add, sum_add_distrib, Int.cast_sum, Int.cast_mul]
    ring
  rw [h, cos_add_int_mul_two_pi]

/-- A common data type for comparing different ambient dimensions. -/
structure Data (ι : Type*) (p : ℕ) where
  frequencies : ι → ℝ
  transition : ℝ → Pilot.State ι → Pilot.State ι
  field : ℝ → Point p → ℝ

def observe (c : ℝ) (k : ι → Wave d) (z φ : ι → ℝ) (probe : Point p → Point d) :
    Data ι p :=
  ⟨freq c k, Pilot.step (freq c k), fun u x => contrast c k z φ u (probe x)⟩

theorem matching (c : ℝ) (z φ : ι → ℝ) {k : ι → Wave d} {l : ι → Wave e}
    {a : Point p → Point d} {b : Point p → Point e}
    (hr : ∀ i, radiusSq (k i) = radiusSq (l i))
    (hx : ∀ i x, cycles (k i) (a x) = cycles (l i) (b x)) :
    observe c k z φ a = observe c l z φ b := by
  have hw : freq c k = freq c l := by funext i; rw [freq, freq, hr]
  simp only [observe, contrast, hw, hx]

def pad (k : Wave d) : Wave (d + 1) := Fin.cons 0 k

/-- The extra coordinate may vary with the probe in *any* way. -/
theorem padded_data (c : ℝ) (k : ι → Wave d) (z φ : ι → ℝ) (f : Point d → ℝ) :
    observe c (fun i => pad (k i)) z φ (fun x : Point d => Fin.cons (f x) x) =
      observe c k z φ id := by
  apply matching
  · intro i
    simp [radiusSq, pad, Fin.sum_univ_succ]
  · intro i x
    simp [cycles, pad, Fin.sum_univ_succ]

/-- The *same* proposed classifier fails in at least one of the two
worlds, for any given coefficients, including a nonconstant signal. -/
theorem no_dimension_decoder (c : ℝ) (k : ι → Wave d) (z φ : ι → ℝ) :
    ¬ ∃ read : Data ι d → ℕ,
      read (observe c k z φ id) = d ∧
      read (observe c (fun i => pad (k i)) z φ (fun x : Point d => Fin.cons 0 x)) = d + 1 := by
  rintro ⟨read, a, b⟩
  rw [padded_data c k z φ (fun _ => 0), a] at b
  exact Nat.ne_of_lt (Nat.lt_succ_self d) b

/-- Alternatively, route each first component to either of two axes.
This can increase the rank of the selected wavevectors. -/
def route (b : Bool) (k : Wave 3) : Wave 4 :=
  if b then ![0, k 0, k 1, k 2] else ![k 0, 0, k 1, k 2]

def diagonal (x : Point 3) : Point 4 := ![x 0, x 0, x 1, x 2]

/-- This probe map is not isometric. Independently known probe distances
would distinguish this example. No extra modes are needed. -/
theorem routed_data (c : ℝ) (k : ι → Wave 3) (z φ : ι → ℝ) (b : ι → Bool) :
    observe c (fun i => route (b i) (k i)) z φ diagonal = observe c k z φ id := by
  apply matching
  · intro i
    cases h : b i <;> simp [radiusSq, route, Fin.sum_univ_four, Fin.sum_univ_three]
  · intro i x
    cases h : b i <;> simp [cycles, route, diagonal, Fin.sum_univ_four, Fin.sum_univ_three]

/-- Four distinct retained labels of squared radii 1,1,1,2 suffice.
There is no nonzero real direction perpendicular to all the routed modes. -/
theorem no_common_normal (v : Point 4)
    (a : cycles (route false ![1,0,0]) v = 0)
    (b : cycles (route false ![0,1,0]) v = 0)
    (c : cycles (route false ![0,0,1]) v = 0)
    (d : cycles (route true ![1,1,0]) v = 0) :
    v = 0 := by
  norm_num [cycles, route, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at a b c d
  change v 3 = 0 at c
  have h : v 1 = 0 := by linarith
  funext i
  fin_cases i
  · exact a
  · exact h
  · exact b
  · exact c

#print axioms periodic
#print axioms matching
#print axioms padded_data
#print axioms no_dimension_decoder
#print axioms routed_data
#print axioms no_common_normal

/-- With the standard isometric coordinate slice, exact equality of
the linear phases mode by mode and equal radii force the padded lift.
Equality of summed intensities alone is not a hypothesis here. -/
theorem coordinate_rigidity {k : Wave d} {l : Wave (d + 1)}
    (hr : radiusSq l = radiusSq k)
    (hx : ∀ x : Point d, cycles l (Fin.cons 0 x) = cycles k x) :
    l = pad k := by
  have ht (j : Fin d) : l j.succ = k j := by
    have h := hx (fun i => if i = j then 1 else 0)
    simpa [cycles, Fin.sum_univ_succ, mul_ite] using h
  have h0 : l 0 = 0 := by
    rw [radiusSq, Fin.sum_univ_succ, radiusSq] at hr
    simp only [ht, add_eq_right, sq_eq_zero_iff] at hr
    exact hr
  funext i
  cases i using Fin.cases with
  | zero => simpa [pad] using h0
  | succ j => simpa [pad] using ht j

#print axioms coordinate_rigidity

/-- A *complete* shell counts each signed integer wavevector once. -/
abbrev Shell (d : ℕ) := { k : Wave d // radiusSq k = 1 }

def axis (r : Fin d × Bool) : Shell d :=
  ⟨fun j => if j = r.1 then (if r.2 then 1 else -1) else 0, by
    rcases r with ⟨i, b⟩
    cases b <;> simp [radiusSq, ite_pow]⟩

theorem axis_bijective (d : ℕ) : Function.Bijective (axis (d := d)) := by
  constructor
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    have he := congrArg (fun k : Shell d => k.val i) h
    by_cases hij : i = j
    · subst j
      cases b <;> cases c <;> norm_num [axis] at he ⊢
    · cases b <;> norm_num [axis, hij] at he
  · rintro ⟨k, hk⟩
    unfold radiusSq at hk
    obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
      by_contra! hn
      simp [hn] at hk
    have hpos := sq_pos_of_ne_zero hj
    have hsum := sum_erase_add univ (fun i => k i ^ 2) (mem_univ j)
    change (∑ i ∈ univ.erase j, k i ^ 2) + k j ^ 2 = ∑ i, k i ^ 2 at hsum
    rw [hk] at hsum
    have hnn : 0 ≤ ∑ i ∈ univ.erase j, k i ^ 2 :=
      sum_nonneg (fun i _ => sq_nonneg (k i))
    have hz : ∑ i ∈ univ.erase j, k i ^ 2 = 0 := by omega
    have hsq : k j ^ 2 = 1 := by omega
    have hrest (i : Fin d) (hi : i ≠ j) : k i = 0 := by
      have he := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (k i))).mp hz i
        (mem_erase.mpr ⟨hi, mem_univ i⟩)
      exact sq_eq_zero_iff.mp he
    obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then 1 else -1 : ℤ) = k j := by
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact ⟨true, h.symm⟩
      · exact ⟨false, h.symm⟩
    refine ⟨(j, b), Subtype.ext ?_⟩
    funext i
    by_cases hi : i = j
    · subst i
      simp [axis, hb]
    · simp [axis, hi, hrest i hi]

theorem complete_shell_size (d : ℕ) : Nat.card (Shell d) = d * 2 := by
  rw [← Nat.card_congr (Equiv.ofBijective axis (axis_bijective d))]
  simp [Nat.card_eq_fintype_card]

theorem complete_shell_identifies :
    Function.Injective (fun d => Nat.card (Shell d)) := by
  intro m n h
  simp only [complete_shell_size] at h
  omega

#print axioms axis_bijective
#print axioms complete_shell_size
#print axioms complete_shell_identifies

/-- One concrete four-mode example. The last mode takes the second
copy of the first coordinate, the first three take the first copy. -/
def fourModes : Fin 4 → Wave 3 :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0]]

def liftedModes (i : Fin 4) : Wave 4 := route (decide (i = 3)) (fourModes i)

private theorem positive_gain {c u z : ℝ} (hz : 0 < z)
    (h : 0 < 2 * π * c * u) (h' : 2 * π * c * u ≤ 1) (i : Fin 4) :
    0 < Waves.delta z (freq c liftedModes i * u) := by
  have hn : radiusSq (liftedModes i) = 1 ∨ radiusSq (liftedModes i) = 2 := by
    fin_cases i <;> decide
  have ha : (1 : ℝ) ≤ (radiusSq (liftedModes i) : ℝ) := by
    rcases hn with hn | hn <;> norm_num [hn]
  have hb : (radiusSq (liftedModes i) : ℝ) ≤ 2 := by
    rcases hn with hn | hn <;> norm_num [hn]
  set q := freq c liftedModes i * u
  have hq : q ^ 2 = (2 * π * c * u) ^ 2 * (radiusSq (liftedModes i) : ℝ) := by
    dsimp only [q, freq]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ (radiusSq (liftedModes i) : ℝ))]
    ring
  have hp : 0 < q ^ 2 := by
    rw [hq]
    exact mul_pos (sq_pos_of_pos h) (by linarith)
  have hle : q ^ 2 ≤ 2 := by
    rw [hq]
    exact (mul_le_of_le_one_left (by linarith) (by nlinarith : (2 * π * c * u) ^ 2 ≤ 1)).trans hb
  apply mul_pos (show (0 : ℝ) < 4 * z by positivity)
  apply lt_of_lt_of_le _ (Waves.kernel_bounds q).1
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hle)]

/-- An example with a genuinely varying signed contrast.
For positive coefficients, zero phase and an early nonzero argument,
the field differs from its value at the origin along every nonzero
direction, despite agreeing with a three-dimensional field on the probe. -/
theorem four_direction_witness {c u : ℝ} {z : Fin 4 → ℝ} (hz : ∀ i, 0 < z i)
    (h : 0 < 2 * π * c * u) (h' : 2 * π * c * u ≤ 1) :
    observe c liftedModes z 0 diagonal = observe c fourModes z 0 id ∧
    ∀ v : Point 4, (∀ t : ℝ, contrast c liftedModes z 0 u (t • v) =
      contrast c liftedModes z 0 u 0) → v = 0 := by
  refine ⟨routed_data c fourModes z 0 (fun i => decide (i = 3)), ?_⟩
  intro v hv
  let w (i : Fin 4) := Waves.delta (z i) (freq c liftedModes i * u)
  have hw (i : Fin 4) : 0 < w i := positive_gain (hz i) h h' i
  have he (i : Fin 4) (t : ℝ) :
      cos (2 * π * cycles (liftedModes i) (t • v)) = 1 := by
    have hsum : (∑ j, w j * cos (2 * π * cycles (liftedModes j) (t • v))) = ∑ j, w j := by
      simpa [w, contrast, cycles] using hv t
    have hle (j : Fin 4) (_ : j ∈ univ) :
        w j * cos (2 * π * cycles (liftedModes j) (t • v)) ≤ w j :=
      mul_le_of_le_one_right (hw j).le (cos_le_one _)
    apply mul_left_cancel₀ (hw i).ne'
    rw [mul_one]
    exact (sum_eq_sum_iff_of_le hle).mp hsum i (mem_univ _)
  have hn (i : Fin 4) : cycles (liftedModes i) v = 0 := by
    by_contra hn
    let t := 1 / (2 * cycles (liftedModes i) v)
    have hs : cycles (liftedModes i) (t • v) = t * cycles (liftedModes i) v := by
      simp only [cycles, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact sum_congr rfl (by intros; ring)
    have hp : 2 * π * (t * cycles (liftedModes i) v) = π := by
      dsimp only [t]
      field_simp
      ring
    have bad := he i t
    rw [hs, hp, cos_pi] at bad
    norm_num at bad
  exact no_common_normal v (hn 0) (hn 1) (hn 2) (hn 3)

#print axioms four_direction_witness

private theorem small_square (a : ℤ) (h : a ^ 2 ≤ 7) :
    a ^ 2 = 0 ∨ a ^ 2 = 1 ∨ a ^ 2 = 4 := by
  have hlo : -2 ≤ a := by
    by_contra! hn
    have : a ≤ -3 := by omega
    nlinarith
  have hhi : a ≤ 2 := by
    by_contra! hn
    have : 3 ≤ a := by omega
    nlinarith
  have : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- A second discriminator needs no multiplicities if the squared
radius scale is calibrated. Absence is informative only with coverage. -/
theorem seventh_shell :
    (¬ ∃ k : Wave 3, radiusSq k = 7) ∧ (∃ k : Wave 4, radiusSq k = 7) := by
  constructor
  · rintro ⟨k, hk⟩
    rw [radiusSq, Fin.sum_univ_three] at hk
    have a := small_square (k 0) (by linarith [sq_nonneg (k 1), sq_nonneg (k 2)])
    have b := small_square (k 1) (by linarith [sq_nonneg (k 0), sq_nonneg (k 2)])
    have c := small_square (k 2) (by linarith [sq_nonneg (k 0), sq_nonneg (k 1)])
    omega
  · exact ⟨![2,1,1,1], by decide⟩

#print axioms seventh_shell

end First.Geometry
