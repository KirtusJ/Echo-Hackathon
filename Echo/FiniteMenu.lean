import Echo.Carrier
import Mathlib.Algebra.Group.Nat.Even

/-!
# One divider and an order premise

For a phase-invariant detector with a nondecreasing real-axis reading,
unit calibration and one fixed divider at a third suffice. Halving fails
under the same remaining tests. The proof uses bounded averaging and the
multiplicative independence of two and three. The test applies at every
nonnegative input amplitude. No continuity assumption is used.
-/

noncomputable section
namespace Echo.FiniteMenu
open Echo.Carrier

/-- A positive scale respected by an intensity response. -/
def Scale (w : ℝ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ x : ℝ, 0 ≤ x → w (r*x) = r * w x

variable {w : ℝ → ℝ} {r s : ℝ}

private theorem scale_one : Scale w 1 := ⟨zero_lt_one, by simp⟩

private theorem scale_mul (hr : Scale w r) (hs : Scale w s) : Scale w (r*s) := by
  refine ⟨mul_pos hr.1 hs.1, ?_⟩
  intro x hx
  rw [mul_assoc, hr.2 _ (mul_nonneg hs.1.le hx), hs.2 _ hx, mul_assoc]

private theorem scale_inv (hr : Scale w r) : Scale w r⁻¹ := by
  refine ⟨inv_pos.mpr hr.1, ?_⟩
  intro x hx
  have h := hr.2 (r⁻¹*x) (mul_nonneg (inv_pos.mpr hr.1).le hx)
  rw [mul_inv_cancel_left₀ hr.1.ne'] at h
  rw [h, inv_mul_cancel_left₀ hr.1.ne']

private theorem scale_div (hr : Scale w r) (hs : Scale w s) : Scale w (r/s) := by
  rw [div_eq_mul_inv]
  exact scale_mul hr (scale_inv hs)

private theorem scale_pow (hr : Scale w r) (n : ℕ) : Scale w (r^n) := by
  induction n with
  | zero => rw [pow_zero]; exact scale_one
  | succ n ih => rw [pow_succ]; exact scale_mul ih hr

private theorem scale_zpow (hr : Scale w r) (n : ℤ) : Scale w (r^n) := by
  cases n with
  | ofNat m => simpa using scale_pow hr m
  | negSucc m =>
    rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    exact scale_inv (scale_pow hr _)

/-- A least scale above one would generate every scale above one. -/
private theorem power_of_least (hr : Scale w r) (h1 : 1 < r)
    (least : ∀ a, Scale w a → 1 < a → r ≤ a) (hs : Scale w s) (h2 : 1 < s) :
    ∃ n : ℕ, s = r^n := by
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near h2.le h1
  refine ⟨n, le_antisymm ?_ lo⟩
  apply le_of_not_gt
  intro h
  have pos := pow_pos hr.1 n
  have lt := least _ (scale_div hs (scale_pow hr n)) ((one_lt_div pos).mpr h)
  rw [le_div_iff₀ pos, mul_comm, ← pow_succ] at lt
  exact (not_le_of_gt hi) lt

/-- Two and three cannot both be powers of a common generator. -/
private theorem incompatible (r : ℝ) (m n : ℕ) (h : 2 = r^m) (k : 3 = r^n) : False := by
  have nn : n ≠ 0 := by
    intro e
    norm_num [e] at k
  have same : (2:ℝ)^n = 3^m := by rw [h, k, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have sameNat : (2:ℕ)^n = 3^m := by exact_mod_cast same
  have even : Even ((2:ℕ)^n) := Nat.even_pow.mpr ⟨by norm_num, nn⟩
  rw [sameNat, Nat.even_pow] at even
  have ev3 := even.1
  rw [Nat.even_iff] at ev3
  omega

/-- If a neighbourhood above one contained no scale, the infimum argument
would yield a least one. The powers of two and three preclude this. -/
theorem small_scale (d2 : Scale w 2) (d3 : Scale w 3) (b : ℝ) (hb : 1 < b) :
    ∃ a, Scale w a ∧ 1 < a ∧ a < b := by
  by_contra no
  let S := {a : ℝ | Scale w a ∧ 1 < a}
  have ne : S.Nonempty := ⟨2, d2, by norm_num⟩
  have lower (a : ℝ) (ha : a ∈ S) : b ≤ a :=
    le_of_not_gt fun h => no ⟨a, ha.1, ha.2, h⟩
  have bounded : BddBelow S := ⟨b, fun a ha => lower a ha⟩
  have positive : 0 < sInf S :=
    lt_trans zero_lt_one (hb.trans_le (le_csInf ne lower))
  obtain ⟨u, hu, top⟩ := exists_lt_of_csInf_lt ne (lt_mul_of_one_lt_left positive hb)
  have least (a : ℝ) (ha : Scale w a) (ha1 : 1 < a) : u ≤ a := by
    apply le_of_not_gt
    intro h
    have bad := lower (u/a) ⟨scale_div hu.1 ha, (one_lt_div ha.1).mpr h⟩
    have low : sInf S ≤ a := csInf_le bounded ⟨ha, ha1⟩
    have cmp := mul_le_mul_of_nonneg_left low (zero_le_one.trans hb.le)
    exact (not_le_of_gt (top.trans_le cmp)) ((le_div_iff₀ ha.1).mp bad)
  obtain ⟨m, hm⟩ := power_of_least hu.1 hu.2 least d2 (by norm_num)
  obtain ⟨n, hn⟩ := power_of_least hu.1 hu.2 least d3 (by norm_num)
  exact incompatible u m n hm hn

theorem scale_between (d2 : Scale w 2) (d3 : Scale w 3) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : ∃ u, Scale w u ∧ a < u ∧ u < b := by
  have hb := ha.trans_lt hab
  have step : ∃ r, Scale w r ∧ 1 < r ∧ a*r < b := by
    rcases ha.eq_or_lt with h | h
    · exact ⟨2, d2, by norm_num, by simpa [← h] using hb⟩
    · obtain ⟨r, hr, gt, lt⟩ := small_scale d2 d3 _ ((one_lt_div h).mpr hab)
      exact ⟨r, hr, gt, by rw [mul_comm]; exact (lt_div_iff₀ h).mp lt⟩
  obtain ⟨r, hr, gt, lt⟩ := step
  have gap : a < b*r⁻¹ := by rw [← div_eq_mul_inv, lt_div_iff₀ hr.1]; exact lt
  have inv := scale_inv hr
  obtain ⟨n, lo, hi⟩ := exists_zpow_btwn_of_lt_mul gap hb inv.1 (inv_lt_one_of_one_lt₀ gt)
  exact ⟨_, scale_zpow inv n, lo, hi⟩

/-- Once each interval contains a calibrated point, order fixes every
reading, including readings between those points. -/
theorem forced (unit : w 1 = 1) (mono : ∀ x y, 0 ≤ x → x ≤ y → w x ≤ w y)
    (d2 : Scale w 2) (d3 : Scale w 3) (x : ℝ) (hx : 0 ≤ x) : w x = x := by
  have zero : w 0 = 0 := by
    have h := d2.2 0 le_rfl
    rw [mul_zero] at h
    linarith
  have nn : 0 ≤ w x := zero ▸ mono 0 x le_rfl hx
  have fix (r : ℝ) (h : Scale w r) : w r = r := by simpa [unit] using h.2 1 zero_le_one
  rcases lt_trichotomy (w x) x with h | h | h
  · obtain ⟨r, hr, lo, hi⟩ := scale_between d2 d3 nn h
    exact False.elim ((not_le_of_gt lo) ((fix r hr) ▸ mono r x hr.1.le hi.le))
  · exact h
  · obtain ⟨r, hr, lo, hi⟩ := scale_between d2 d3 hx h
    exact False.elim ((not_le_of_gt hi) ((fix r hr) ▸ mono x r hx lo.le))

/-- A single divider on a real input with a specified squared fraction.
The test is required at all nonnegative real input amplitudes. -/
def Divides (R : Mode → ℝ) (q : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → R (a,0) =
    R (Real.sqrt q * a,0) + R (Real.sqrt (1-q) * a,0)

/-- Weak order on nonnegative real amplitudes. -/
def AxisOrder (R : Mode → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → R (a,0) ≤ R (b,0)

private theorem ray_order {R : Mode → ℝ} (order : AxisOrder R) (x y : ℝ)
    (_ : 0 ≤ x) (le : x ≤ y) : ray R (1,0) x ≤ ray R (1,0) y := by
  simpa [ray] using order _ _ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt le)

private theorem third_law {R : Mode → ℝ} (third : Divides R (1/3)) (x : ℝ) (_ : 0 ≤ x) :
    ray R (1,0) (3*x) = ray R (1,0) x + ray R (1,0) (2*x) := by
  have h := third (Real.sqrt (3*x)) (Real.sqrt_nonneg _)
  rw [show (1:ℝ)-1/3 = 2/3 by norm_num,
      ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/3),
      ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2/3),
      show 1/3*(3*x) = x by ring, show 2/3*(3*x) = 2*x by ring] at h
  simpa [ray] using h

private theorem from_double {R : Mode → ℝ} (unit : R (1,0) = 1) (phase : PhaseInvariant R)
    (order : AxisOrder R) (third : Divides R (1/3)) (d2 : Scale (ray R (1,0)) 2) :
    R = power := by
  have d3 : Scale (ray R (1,0)) 3 := by
    refine ⟨by norm_num, ?_⟩
    intro x hx
    rw [third_law third x hx, d2.2 x hx]
    ring
  funext z
  rw [radial phase]
  exact forced (by simp [ray, unit]) (ray_order order) d2 d3 _ (power_nonneg z)

/-- First use two settings. The second proof below removes the half. -/
theorem two_settings {R : Mode → ℝ} (unit : R (1,0) = 1) (phase : PhaseInvariant R)
    (order : AxisOrder R) (half : Divides R (1/2)) (third : Divides R (1/3)) :
    R = power := by
  apply from_double unit phase order third
  refine ⟨by norm_num, ?_⟩
  intro x _
  have h := half (Real.sqrt (2*x)) (Real.sqrt_nonneg _)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,
      ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2),
      show 1/2*(2*x) = x by ring] at h
  simpa [ray, two_mul] using h

/-! ## Removing even the half divider -/

/-- Real inputs of size at least a can be divided recursively into a window
[a,3a]. Positivity on the window therefore propagates upwards. -/
private theorem propagate (f : ℝ → ℝ) (law : ∀ x, 0 ≤ x → f (3*x) = f x + f (2*x))
    (a : ℝ) (ha : 0 < a) (base : ∀ x, a ≤ x → x ≤ 3*a → 0 ≤ f x)
    (x : ℝ) (hx : a ≤ x) : 0 ≤ f x := by
  have grow (n : ℕ) : ∀ t : ℝ, a ≤ t → t ≤ (3/2)^n*a → 0 ≤ f t := by
    induction n with
    | zero =>
      intro t ht up
      rw [pow_zero, one_mul] at up
      exact base _ ht (by linarith)
    | succ n ih =>
      intro t ht up
      rcases le_or_gt t (3*a) with small | large
      · exact base t ht small
      rw [pow_succ] at up
      have e := law (t/3) (by linarith)
      rw [show 3*(t/3) = t by ring] at e
      rw [e]
      exact add_nonneg (ih _ (by linarith) (by linarith))
        (ih _ (by linarith) (by linarith))
  obtain ⟨n, big⟩ := pow_unbounded_of_one_lt (x/a) (by norm_num : (1:ℝ) < 3/2)
  exact grow n x hx ((div_lt_iff₀ ha).mp big).le

/-- Large inputs compare to the window [1,3]. For small x, propagate a
lower bound from [x,3x] up to 1 to obtain an upper bound at x. -/
private theorem ratio_bound (unit : w 1 = 1)
    (mono : ∀ x y, 0 ≤ x → x ≤ y → w x ≤ w y)
    (law : ∀ x, 0 ≤ x → w (3*x) = w x + w (2*x)) (x : ℝ) (hx : 0 < x) :
    -(w 3 + 3) ≤ w x / x ∧ w x / x ≤ w 3 + 3 := by
  have zero : w 0 = 0 := by
    have e := law 0 le_rfl
    simp only [mul_zero] at e
    linarith
  have nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ w t := zero ▸ mono 0 t le_rfl ht
  have h3 := nn 3 (by norm_num)
  constructor
  · exact le_trans (by linarith : -(w 3 + 3) ≤ 0) (div_nonneg (nn x hx.le) hx.le)
  rw [div_le_iff₀ hx]
  rcases le_total 1 x with big | small
  · have h : 0 ≤ w 3*x - w x := by
      apply propagate (fun t => w 3*t - w t) _ 1 zero_lt_one _ x big
      · intro t ht
        dsimp only
        rw [law t ht]
        ring
      · intro t lo hi
        rw [mul_one] at hi
        exact sub_nonneg.mpr ((mono t 3 (by linarith) hi).trans
          (le_mul_of_one_le_right h3 lo))
    linarith
  · have h : 0 ≤ 3*x*w 1 - 1*w x := by
      apply propagate (fun t => 3*x*w t - t*w x) _ x hx _ 1 small
      · intro t ht
        dsimp only
        rw [law t ht]
        ring
      · intro t lo hi
        exact sub_nonneg.mpr (mul_le_mul hi (mono x t hx.le lo) (nn x hx.le) (by linarith))
    rw [unit] at h
    linarith [mul_nonneg h3 hx.le]

/-- Both children of a near-maximal parent are near maximal. -/
private theorem spread {a b c M ε : ℝ} (he : 0 < ε) (near : M-ε/3 < c)
    (avg : 3*c = a + 2*b) (lower : a ≤ M) (upper : b ≤ M) : M-ε < a ∧ M-ε < b := by
  constructor <;> linarith

/-- A bounded solution of the averaging equation cannot have a positive
dyadic increment. The argument propagates a near-extremal increment through
a finite tree and telescopes over its last level. -/
private theorem cannot_increase (g : ℝ → ℝ) (K : ℝ)
    (bound : ∀ x, 0 < x → -K ≤ g x ∧ g x ≤ K)
    (avg : ∀ x, 0 < x → 3*g (3*x) = g x + 2*g (2*x)) (z : ℝ) (hz : 0 < z) :
    g (2*z) ≤ g z := by
  let d (x : ℝ) := g (2*x) - g x
  have step (x : ℝ) (hx : 0 < x) : 3*d (3*x) = d x + 2*d (2*x) := by
    have e := avg (2*x) (by positivity)
    rw [show 3*(2*x) = 2*(3*x) by ring] at e
    unfold d
    linarith only [avg x hx, e]
  let S := {v : ℝ | ∃ x : ℝ, 0 < x ∧ d x = v}
  let M := sSup S
  have ne : S.Nonempty := ⟨d z, z, hz, rfl⟩
  have bounded : BddAbove S := by
    refine ⟨2*K, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    unfold d
    linarith only [(bound x hx).1, (bound (2*x) (by positivity)).2]
  have cap (x : ℝ) (hx : 0 < x) : d x ≤ M := le_csSup bounded ⟨x, hx, rfl⟩
  -- At depth n the distinct descendants form a chain x, 2x, ..., 2^n x.
  have near (n : ℕ) : ∀ ε : ℝ, 0 < ε →
      ∃ x : ℝ, 0 < x ∧ ∀ j : ℕ, j ≤ n → M-ε < d (2^j*x) := by
    induction n with
    | zero =>
      intro ε he
      obtain ⟨v, ⟨x, hx, rfl⟩, hv⟩ := exists_lt_of_lt_csSup ne (show M-ε < M by linarith)
      refine ⟨x, hx, ?_⟩
      intro j hj
      rw [show j = 0 by omega, pow_zero, one_mul]
      exact hv
    | succ n ih =>
      intro ε he
      obtain ⟨x, hx, close⟩ := ih (ε/3) (by positivity)
      refine ⟨x/3, by positivity, ?_⟩
      have children (i : ℕ) (hi : i ≤ n) :
          M-ε < d (2^i*(x/3)) ∧ M-ε < d (2^(i+1)*(x/3)) := by
        let y := 2^i*(x/3)
        have hy : 0 < y := by unfold y; positivity
        have h := close i hi
        rw [show 2^i*x = 3*y by unfold y; ring] at h
        rw [show 2^(i+1)*(x/3) = 2*y by unfold y; ring]
        change M-ε < d y ∧ M-ε < d (2*y)
        exact spread he h (step y hy) (cap y hy) (cap (2*y) (by positivity))
      intro j hj
      cases j with
      | zero => exact (children 0 (Nat.zero_le n)).1
      | succ j => exact (children j (by omega)).2
  apply le_of_not_gt
  intro gt
  have pos : 0 < M := lt_of_lt_of_le (sub_pos.mpr gt) (cap z hz)
  obtain ⟨n, hn⟩ := exists_nat_gt ((2*K)/(M/2))
  have high := (div_lt_iff₀ (by positivity : 0 < M/2)).mp hn
  obtain ⟨x, hx, close⟩ := near n (M/2) (by positivity)
  have climb (j : ℕ) (hj : j ≤ n) : (j:ℝ)*(M/2) ≤ g (2^j*x) - g x := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := close j (by omega)
      unfold d at h
      rw [show 2^(j+1)*x = 2*(2^j*x) by ring, Nat.cast_succ]
      linarith only [h, ih (by omega)]
  linarith only [high, climb n le_rfl, (bound x hx).1, (bound (2^n*x) (by positivity)).2]

/-- A monotone calibrated response satisfying the third-split recursion
automatically satisfies the half-split recursion. -/
theorem third_forces_half (unit : w 1 = 1) (mono : ∀ x y, 0 ≤ x → x ≤ y → w x ≤ w y)
    (law : ∀ x, 0 ≤ x → w (3*x) = w x + w (2*x)) : Scale w 2 := by
  let g (x : ℝ) := w x / x
  let K := w 3 + 3
  have bounded : ∀ x, 0 < x → -K ≤ g x ∧ g x ≤ K := ratio_bound unit mono law
  have back (x : ℝ) (hx : 0 < x) : g x * x = w x := div_mul_cancel₀ _ hx.ne'
  have avg (x : ℝ) (hx : 0 < x) : 3*g (3*x) = g x + 2*g (2*x) := by
    apply mul_right_cancel₀ hx.ne'
    linarith only [back x hx, back (2*x) (by positivity), back (3*x) (by positivity), law x hx.le]
  refine ⟨by norm_num, ?_⟩
  intro x hx
  rcases hx.eq_or_lt with h | h
  · have e := law 0 le_rfl
    simp only [mul_zero] at e
    rw [← h, mul_zero]
    linarith
  have hi := cannot_increase g K bounded avg x h
  have lo : -g (2*x) ≤ -g x := by
    apply cannot_increase (fun t => -g t) K _ _ x h
    · intro t ht
      obtain ⟨a, b⟩ := bounded t ht
      dsimp only
      constructor <;> linarith
    · intro t ht
      dsimp only
      linarith only [avg t ht]
  have eq : g (2*x) = g x := by linarith
  rw [← back (2*x) (by positivity), ← back x h, eq]
  ring

/-- With order on the nonnegative real axis, one divider at *one third*
suffices. The input amplitude remains arbitrary. -/
theorem one_setting {R : Mode → ℝ} (unit : R (1,0) = 1) (phase : PhaseInvariant R)
    (order : AxisOrder R) (third : Divides R (1/3)) : R = power :=
  from_double unit phase order third
    (third_forces_half (by simp [ray, unit]) (ray_order order) (third_law third))

private theorem power_order : AxisOrder power := by
  intro a b ha hab
  simp [power]
  nlinarith

/-- Check existence under exactly the same tests as uniqueness. -/
theorem one_iff (R : Mode → ℝ) :
    (R (1,0) = 1 ∧ PhaseInvariant R ∧ AxisOrder R ∧ Divides R (1/3)) ↔ R = power := by
  constructor
  · rintro ⟨unit, phase, order, third⟩
    exact one_setting unit phase order third
  · rintro rfl
    refine ⟨power_unit, power_phase, power_order, ?_⟩
    intro a _
    have bal : (Real.sqrt (1/3))^2 + (Real.sqrt (1-1/3))^2 = 1 := by
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    simpa using power_split _ _ (a,0) bal

/-! ## Exact controls for the two changed hypotheses -/

/-- Halving cannot replace the third, even with order. -/
theorem wrong_setting :
    equalResponse (1,0) = 1 ∧ PhaseInvariant equalResponse ∧ AxisOrder equalResponse ∧
    Divides equalResponse (1/2) ∧ ¬ Divides equalResponse (1/3) ∧ equalResponse ≠ power := by
  obtain ⟨_, unit, phase, eq, diff, _⟩ := equal_insufficient
  have order : AxisOrder equalResponse := by
    intro a b ha hab
    have h := power_order _ _ ha hab
    unfold equalResponse
    linarith [(dyadic_bounds h).1]
  refine ⟨unit, phase, order, ?_, fun d => diff (one_setting unit phase order d), diff⟩
  intro a _
  have h : (Real.sqrt (1/2))^2 + (Real.sqrt (1/2))^2 = 1 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
  simpa using eq _ _ (a,0) h rfl

/-- Nonnegativity cannot replace order, even at the successful ratio. -/
theorem no_order :
    skewResponse (1,0) = 1 ∧ PhaseInvariant skewResponse ∧ (∀ z, 0 ≤ skewResponse z) ∧
    Divides skewResponse (1/3) ∧ ¬ AxisOrder skewResponse ∧ skewResponse ≠ power := by
  obtain ⟨bounds, unit, phase, split, diff, _⟩ := rational_insufficient
  have d : Divides skewResponse (1/3) := by
    intro a _
    have bal : (Real.sqrt (1/3))^2 + (Real.sqrt (1-1/3))^2 = 1 := by
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have q : (Real.sqrt (1/3))^2 = ((1/3:ℚ):ℝ) := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    simpa using split _ _ (a,0) (1/3) bal q
  exact ⟨unit, phase, fun z => (bounds z).1, d, fun h => diff (one_setting unit phase h d), diff⟩

#print axioms one_iff
#print axioms wrong_setting
#print axioms no_order
#print axioms third_forces_half
#print axioms one_setting
#print axioms small_scale
#print axioms scale_between
#print axioms forced
#print axioms two_settings
end Echo.FiniteMenu
