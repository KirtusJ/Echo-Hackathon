import First.Channel
/-! Actual partial derivatives of the finite spatial field. Work on the
    Euclidean cover with periodic phases if the supplied wave vectors are
    reciprocal-lattice vectors. The directions d are supplied as an ON basis.
    Radius is the comoving sound distance. No claim at radius zero. -/
noncomputable section
namespace First.Acoustic
open Real Waves Channel

variable {ι d : Type*} (s : Finset ι) (z k θ : ι → ℝ)

def signal (r : ℝ) : ℝ :=
  ∑ i ∈ s, delta (z i) (k i * r) * cos (θ i)

theorem sensor (c t : ℝ) :
    signal s z k θ (Background.distance c t) =
      contrast s (fun i => k i * (2 * c)) z θ t := by
  simp only [contrast, signal, Background.distance, mul_assoc]

private theorem wave_diff (a b r : ℝ) :
    HasDerivAt (fun x => delta a (b*x)) (deriv (delta a) (b*r) * b) r := by
  have h : DifferentiableAt ℝ (delta a) (b*r) := by
    by_cases hn : b*r = 0
    · rw [hn]; exact (delta_deriv_zero a).differentiableAt
    · exact (delta_solves a hn).1
  simpa using h.hasDerivAt.comp r ((hasDerivAt_id' r).const_mul b)

theorem radius_curvature {r : ℝ} (hr : r ≠ 0) (hk : ∀ i ∈ s, k i ≠ 0) :
    deriv (deriv (signal s z k θ)) r =
    ∑ i ∈ s, (2 / r^2 - k i ^ 2) * delta (z i) (k i * r) * cos (θ i) := by
  have he : deriv (signal s z k θ) =
      fun u => ∑ i ∈ s, deriv (delta (z i)) (k i * u) * k i * cos (θ i) := by
    funext u
    have ha := fun i => (wave_diff (z i) (k i) u).mul_const (cos (θ i))
    unfold signal
    rw [deriv_sum (fun i _ => (ha i).differentiableAt)]
    exact Finset.sum_congr rfl (fun i _ => (ha i).deriv)
  have hh (i : ι) (hi : i ∈ s) :
      HasDerivAt (fun u => deriv (delta (z i)) (k i * u) * k i * cos (θ i))
        ((2 / r^2 - k i ^ 2) * delta (z i) (k i * r) * cos (θ i)) r := by
    have hki := hk i hi
    have ha := (delta_solves (z i) (mul_ne_zero hki hr)).2
    have hb := ha.comp r ((hasDerivAt_id' r).const_mul (k i))
    refine ((hb.mul_const (k i)).mul_const (cos (θ i))).congr_deriv ?_
    field_simp
    ring
  rw [he, deriv_sum (fun i hi => (hh i hi).differentiableAt)]
  exact Finset.sum_congr rfl (fun i hi => (hh i hi).deriv)

/-- The trace of a field along an axis at signed offset x. -/
def line (a : ι → ℝ) (r x : ℝ) : ℝ :=
  signal s z k (fun i => θ i + a i * x) r

theorem spatial_curvature (a : ι → ℝ) (r : ℝ) :
    deriv (deriv (line s z k θ a r)) 0 =
      ∑ i ∈ s, -(a i ^ 2) * delta (z i) (k i * r) * cos (θ i) := by
  let A := fun i => delta (z i) (k i * r)
  have angle (i : ι) (x : ℝ) :
      HasDerivAt (fun y => θ i + a i * y) (a i) x := by
    simpa using (((hasDerivAt_id' x).const_mul (a i)).const_add (θ i))
  have e : deriv (line s z k θ a r) =
      fun x => ∑ i ∈ s, A i * (-sin (θ i + a i * x) * a i) := by
    funext x
    have ha := fun i => ((angle i x).cos).const_mul (A i)
    unfold line signal
    rw [deriv_sum (fun i _ => (ha i).differentiableAt)]
    exact Finset.sum_congr rfl (fun i _ => (ha i).deriv)
  have hb (i : ι) := (((angle i 0).sin.neg).mul_const (a i)).const_mul (A i)
  rw [e, deriv_sum (fun i _ => (hb i).differentiableAt)]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [(hb i).deriv]
  simp only [A, mul_zero, add_zero]
  ring

/-- With this dispersion relation the finite sum solves a hyperbolic PDE in
    sound distance, rather than only satisfying independent time tests. -/
theorem equation [Fintype d] (b : d → ι → ℝ) (disp : ∀ i ∈ s, ∑ j, b j i ^ 2 = k i ^ 2)
    (hk : ∀ i ∈ s, k i ≠ 0) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (signal s z k θ)) r -
      (∑ j, deriv (deriv (line s z k θ (b j) r)) 0) =
      2 / r ^ 2 * signal s z k θ r := by
  simp only [radius_curvature s z k θ hr.ne' hk, spatial_curvature]
  rw [Finset.sum_comm (s := Finset.univ) (t := s), ← Finset.sum_sub_distrib,
      signal, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_neg_distrib, disp i hi]
  ring

#print axioms sensor
#print axioms radius_curvature
#print axioms spatial_curvature
#print axioms equation
end First.Acoustic
