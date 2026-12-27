import Echo.Carrier
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Can a stationary budget supply the clock?

The data are two consecutive real samples, a time-independent real
second-order recurrence and a strictly positive homogeneous quadratic
budget conserved on every input pair. No rotation angle is stipulated.
-/

noncomputable section
namespace Echo.Oscillator
open Echo.Carrier

/-- One forward tick for s(t+2) = p s(t) + q s(t+1). -/
def step (p q : ℝ) : Mode →ₗ[ℝ] Mode where
  toFun z := (z.2, p*z.1 + q*z.2)
  map_add' := by intros; apply Prod.ext <;> simp; ring
  map_smul' := by intros; apply Prod.ext <;> simp; ring

@[simp] theorem step_apply (p q : ℝ) (z : Mode) : step p q z = (z.2, p*z.1 + q*z.2) := rfl

/-- The coefficients of an arbitrary real homogeneous quadratic polynomial. -/
def form (a b d : ℝ) (z : Mode) := a*z.1^2 + 2*b*z.1*z.2 + d*z.2^2

def Positive (a b d : ℝ) : Prop := ∀ z : Mode, z ≠ 0 → 0 < form a b d z
def Stationary (p q a b d : ℝ) : Prop := ∀ z, form a b d (step p q z) = form a b d z
def Admits (p q : ℝ) : Prop := ∃ a b d, Positive a b d ∧ Stationary p q a b d

variable {p q a b d : ℝ}

theorem positive_iff : Positive a b d ↔ 0 < d ∧ 0 < a*d-b^2 := by
  constructor
  · intro h
    have hd : 0 < d := by simpa [form] using h (0,1) (by simp)
    have nz : ((d,-b) : Mode) ≠ 0 := by
      intro e
      exact hd.ne' (congrArg Prod.fst e)
    have e := h _ nz
    simp only [form] at e
    exact ⟨hd, pos_of_mul_pos_right (by linarith only [e] : 0 < d*(a*d-b^2)) hd.le⟩
  · rintro ⟨hd, det⟩ ⟨x,y⟩ nz
    by_cases hx : x = 0
    · subst x
      have hy : y ≠ 0 := by intro h; subst y; exact nz rfl
      simpa [form] using mul_pos hd (sq_pos_of_ne_zero hy)
    · have e := add_pos_of_pos_of_nonneg (mul_pos det (sq_pos_of_ne_zero hx))
          (sq_nonneg (b*x + d*y))
      apply pos_of_mul_pos_right _ hd.le
      simp only [form]
      linarith only [e]

/-- Three evaluations recover the entire invariance identity. -/
theorem stationary_iff : Stationary p q a b d ↔
    d*p^2 = a ∧ b*p + d*p*q = b ∧ a + 2*b*q + d*q^2 = d := by
  constructor
  · intro h
    have x := h (1,0)
    have y := h (0,1)
    have xy := h (1,1)
    norm_num [form] at x y xy
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨x, xy, y⟩ z
    calc
      form a b d (step p q z) =
        (d*p^2)*z.1^2 + 2*(b*p+d*p*q)*z.1*z.2 + (a+2*b*q+d*q^2)*z.2^2 := by
          simp only [form, step_apply]
          ring
      _ = form a b d z := by rw [x, xy, y]; rfl

/-- The swap and elliptic branches, including all invariant positive forms. -/
theorem classification :
    (Positive a b d ∧ Stationary p q a b d) ↔
    0 < d ∧ a = d ∧ ((p = 1 ∧ q = 0 ∧ |b| < d) ∨
      (p = -1 ∧ |q| < 2 ∧ b = -d*q/2)) := by
  rw [positive_iff, stationary_iff]
  constructor
  · rintro ⟨⟨hd, det⟩, x, xy, y⟩
    have determinant : p^2*(a*d-b^2) = a*d-b^2 := by
      calc
        _ = (d*p^2)*(a+2*b*q+d*q^2) - (b*p+d*p*q)^2 := by ring
        _ = _ := by rw [x, y, xy]
    have hp : p^2 = 1 :=
      mul_right_cancel₀ det.ne' (by rw [determinant, one_mul])
    rw [hp, mul_one] at x
    subst a
    refine ⟨hd, rfl, ?_⟩
    rcases sq_eq_one_iff.mp hp with h | h
    · subst p
      have dq : d*q = 0 := by linarith only [xy]
      have small : |b| < |d| := sq_lt_sq.mp (by linarith only [det])
      exact Or.inl ⟨rfl, (mul_eq_zero.mp dq).resolve_left hd.ne', by simpa [abs_of_pos hd] using small⟩
    · subst p
      have hb : b = -d*q/2 := by linarith only [xy]
      rw [hb] at det
      have s : 0 < d^2*(2^2-q^2) := by linarith only [det]
      have bound := pos_of_mul_pos_right s (sq_nonneg d)
      have small : |q| < |(2:ℝ)| := sq_lt_sq.mp (by linarith only [bound])
      exact Or.inr ⟨rfl, by simpa using small, hb⟩
  · rintro ⟨hd, rfl, (⟨rfl, rfl, small⟩ | ⟨rfl, small, rfl⟩)⟩
    · have s : b^2 < a^2 := sq_lt_sq.mpr (by simpa [abs_of_pos hd] using small)
      exact ⟨⟨hd, by linarith⟩, by ring, by ring, by ring⟩
    · have s : q^2 < (2:ℝ)^2 := sq_lt_sq.mpr (by simpa using small)
      have pos := mul_pos (sq_pos_of_ne_zero hd.ne') (sub_pos.mpr s)
      exact ⟨⟨hd, by linarith only [pos]⟩, by ring, by ring, by ring⟩

theorem admits_iff : Admits p q ↔ (p = 1 ∧ q = 0) ∨ (p = -1 ∧ |q| < 2) := by
  constructor
  · rintro ⟨a,b,d,h⟩
    rcases (classification.mp h).2.2 with ⟨hp,hq,_⟩ | ⟨hp,hq,_⟩
    · exact Or.inl ⟨hp,hq⟩
    · exact Or.inr ⟨hp,hq⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,hq⟩)
    · exact ⟨1,0,1, classification.mpr ⟨zero_lt_one, rfl, Or.inl ⟨rfl,rfl,by norm_num⟩⟩⟩
    · exact ⟨1,-1*q/2,1, classification.mpr ⟨zero_lt_one, rfl, Or.inr ⟨rfl,hq,rfl⟩⟩⟩

def budget (q : ℝ) (z : Mode) := z.1^2 + z.2^2 - q*z.1*z.2

theorem unique_budget (h : Positive a b d) (s : Stationary (-1) q a b d) (z : Mode) :
    form a b d z = d * budget q z := by
  obtain ⟨_, rfl, bad | ⟨_, _, rfl⟩⟩ := classification.mp ⟨h, s⟩
  · norm_num at bad
  · unfold form budget
    ring

/-- This identity also holds outside the positive region. -/
theorem invariant (q : ℝ) (z : Mode) : budget q (step (-1) q z) = budget q z := by
  simp [budget]
  ring

theorem swap_twice (z : Mode) : step 1 0 (step 1 0 z) = z := by simp

/-- A real-linear map respecting the swap preserves its real fixed line.
Its square cannot restrict to minus the identity on that line. -/
theorem swap_no_clock (L : Mode →ₗ[ℝ] Mode)
    (comm : ∀ z, L (step 1 0 z) = step 1 0 (L z)) : ¬ ∀ z, L (L z) = -z := by
  intro bad
  have h := congrArg Prod.fst (comm (1,1))
  simp at h
  let x := (L (1,1)).1
  have hx : L (1,1) = x • ((1,1) : Mode) := by
    apply Prod.ext <;> simp [x, h]
  have e := bad (1,1)
  rw [hx, map_smul, hx, smul_smul] at e
  have b := congrArg Prod.fst e
  simp at b
  nlinarith [sq_nonneg x]

/-! ## Coordinates, normalized clock, and direction of time -/

/-- The positive sine associated with the chosen forward orientation. -/
def height (q : ℝ) := Real.sqrt (1 - (q/2)^2)

theorem height_pos (hq : |q| < 2) : 0 < height q := by
  have e : q^2 < (2:ℝ)^2 := sq_lt_sq.mpr (by simpa using hq)
  exact Real.sqrt_pos.mpr (by linarith)

theorem height_sq (hq : |q| < 2) : height q ^ 2 = 1 - (q/2)^2 := by
  have e : q^2 < (2:ℝ)^2 := sq_lt_sq.mpr (by simpa using hq)
  exact Real.sq_sqrt (by linarith)

/-- In these coordinates the stationary budget becomes ordinary power.
The sign of the second component fixes the orientation of complex multiplication. -/
def chart (q : ℝ) : Mode →ₗ[ℝ] Mode where
  toFun z := (height q*z.1, (q/2)*z.1-z.2)
  map_add' := by intros; apply Prod.ext <;> simp <;> ring
  map_smul' := by intros; apply Prod.ext <;> simp <;> ring

def unchart (q : ℝ) : Mode →ₗ[ℝ] Mode where
  toFun z := (z.1 / height q, (q/2)*(z.1 / height q)-z.2)
  map_add' := by intros; apply Prod.ext <;> simp <;> ring
  map_smul' := by intros; apply Prod.ext <;> simp <;> ring

theorem chart_left (hq : |q| < 2) (z : Mode) : unchart q (chart q z) = z := by
  simp [chart, unchart, mul_div_cancel_left₀ _ (height_pos hq).ne']

theorem chart_right (hq : |q| < 2) (z : Mode) : chart q (unchart q z) = z := by
  simp [chart, unchart, mul_div_cancel₀ _ (height_pos hq).ne']

def coordinates (hq : |q| < 2) : Mode ≃ₗ[ℝ] Mode where
  toFun := chart q
  invFun := unchart q
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := chart_left hq
  right_inv := chart_right hq

theorem chart_injective (hq : |q| < 2) : Function.Injective (chart q) :=
  (coordinates hq).injective

theorem chart_power (hq : |q| < 2) (z : Mode) : power (chart q z) = budget q z := by
  simp [chart, power, budget, mul_pow, height_sq hq]
  ring

theorem coefficient_unit (hq : |q| < 2) : power (q/2, height q) = 1 := by
  simp [power, height_sq hq]

theorem chart_step (hq : |q| < 2) (z : Mode) :
    chart q (step (-1) q z) = act (q/2, height q) (chart q z) := by
  apply Prod.ext
  · simp [act, chart]
    ring
  · simp [act, chart]
    rw [← mul_assoc (height q) (height q), ← sq, height_sq hq]
    ring

/-- Remove the scalar part and divide by the positive height.
This is a linear combination of operations. It need not be a delay. -/
def K (q : ℝ) : Mode →ₗ[ℝ] Mode :=
  (height q)⁻¹ • (step (-1) q - (q/2) • LinearMap.id)

theorem step_decompose (hq : |q| < 2) (z : Mode) :
    step (-1) q z = (q/2) • z + height q • K q z := by
  change _ = _ + height q • (height q)⁻¹ • (step (-1) q z - (q/2) • z)
  rw [smul_inv_smul₀ (height_pos hq).ne', add_sub_cancel]

theorem chart_K (hq : |q| < 2) (z : Mode) : chart q (K q z) = J (chart q z) := by
  have e := chart_step hq z
  rw [step_decompose hq, map_add, map_smul, map_smul, act_expand] at e
  exact smul_right_injective Mode (height_pos hq).ne' (add_left_cancel e)

theorem K_sq (hq : |q| < 2) (z : Mode) : K q (K q z) = -z := by
  apply chart_injective hq
  rw [chart_K hq, chart_K hq, J_sq, map_neg]

/-- Inverse of the elliptic companion matrix. This formula works even
outside the positive region when p = -1. -/
def back (q : ℝ) (z : Mode) : Mode := (q*z.1-z.2,z.1)

theorem inverse_steps (q : ℝ) (z : Mode) :
    step (-1) q (back q z) = z ∧ back q (step (-1) q z) = z := by
  simp [back]

/-- Reversal changes the sign of the normalized linear combination.
It is a complex structure only in the elliptic region. -/
theorem orientation (q : ℝ) (z : Mode) :
    (height q)⁻¹ • (back q z - (q/2) • z) = -K q z := by
  have e : back q z - (q/2) • z = -(step (-1) q z - (q/2) • z) := by
    apply Prod.ext <;> simp [back] <;> ring
  rw [e, smul_neg]
  rfl

theorem original_clock (z : Mode) :
    step (-1) 0 z = -J z ∧ K 0 z = -J z ∧ back 0 z = J z := by
  simp [K, height, back, J]

/-! ## Real-linear processors and the two commuting square roots of -I -/

theorem centralizer (hq : |q| < 2) (L : Mode →ₗ[ℝ] Mode) :
    (∀ z, L (step (-1) q z) = step (-1) q (L z)) ↔
    ∃ u, ∀ z, chart q (L z) = act u (chart q z) := by
  let F := (chart q).comp (L.comp (unchart q))
  have hF (z : Mode) : F (chart q z) = chart q (L z) := by
    simp only [F, LinearMap.comp_apply, chart_left hq]
  constructor
  · intro clock
    have commute (z : Mode) : L (K q z) = K q (L z) := by
      have e := clock z
      rw [step_decompose hq, step_decompose hq, map_add, map_smul, map_smul] at e
      exact smul_right_injective Mode (height_pos hq).ne' (add_left_cancel e)
    have j (w : Mode) : F (J w) = J (F w) := by
      obtain ⟨z, rfl⟩ : ∃ z, chart q z = w := ⟨unchart q w, chart_right hq w⟩
      rw [← chart_K hq, hF, hF, commute, chart_K hq]
    exact ⟨F (1,0), fun z => (hF z).symm.trans ((processor_iff F).mp j _)⟩
  · rintro ⟨u, law⟩ z
    apply chart_injective hq
    rw [law, chart_step hq, chart_step hq, law]
    apply Prod.ext <;> simp [act] <;> ring

theorem unique_clock (hq : |q| < 2) (L : Mode →ₗ[ℝ] Mode)
    (clock : ∀ z, L (step (-1) q z) = step (-1) q (L z))
    (square : ∀ z, L (L z) = -z) :
    (∀ z, L z = K q z) ∨ (∀ z, L z = -K q z) := by
  obtain ⟨⟨x,y⟩, law⟩ := (centralizer hq L).mp clock
  have e := congrArg (chart q) (square (unchart q (1,0)))
  rw [law, law, map_neg, chart_right hq] at e
  have re := congrArg Prod.fst e
  have im := congrArg Prod.snd e
  simp [act] at re im
  have hx : x = 0 := by
    have hxy : x*y = 0 := by linarith only [im]
    rcases mul_eq_zero.mp hxy with h | h
    · exact h
    · subst y
      nlinarith [sq_nonneg x]
  subst x
  have hy : y^2 = 1 := by linarith only [re]
  rcases sq_eq_one_iff.mp hy with h | h
  · left
    intro z
    apply chart_injective hq
    rw [law, chart_K hq]
    simp [act, J, h]
  · right
    intro z
    apply chart_injective hq
    rw [law, map_neg, chart_K hq]
    simp [act, J, h]

theorem K_commutes (hq : |q| < 2) (z : Mode) :
    K q (step (-1) q z) = step (-1) q (K q z) := by
  rw [step_decompose hq z, step_decompose hq (K q z), map_add, map_smul, map_smul]

/-- Both orientations work and the list is exhaustive. -/
theorem clocks_iff (hq : |q| < 2) (L : Mode →ₗ[ℝ] Mode) :
    ((∀ z, L (step (-1) q z) = step (-1) q (L z)) ∧ ∀ z, L (L z) = -z) ↔
    (∀ z, L z = K q z) ∨ (∀ z, L z = -K q z) := by
  constructor
  · exact fun h => unique_clock hq L h.1 h.2
  · rintro (h | h)
    · constructor
      · intro z
        rw [h, h z, K_commutes hq]
      · intro z
        rw [h, h z, K_sq hq]
    · constructor
      · intro z
        rw [h, h z, K_commutes hq, map_neg]
      · intro z
        rw [h, h z, map_neg, neg_neg, K_sq hq]

/-! ## Algebraic availability versus a signed integer delay -/

/-- A positive delay runs forward. A negative delay uses the inverse. -/
def delay (q : ℝ) (n : ℤ) : Mode → Mode :=
  if 0 ≤ n then (step (-1) q)^[n.natAbs] else (back q)^[n.natAbs]

private theorem cube_iterate (f : Mode → Mode) (cube : ∀ z, f (f (f z)) = z)
    (n : ℕ) (z : Mode) : f^[n] (f^[n] (f^[n] z)) = z := by
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show n+n+n = 3*n by omega, Function.iterate_mul]
  exact Function.iterate_fixed (show f^[3] z = z from cube z) n

theorem period_three (n : ℤ) (z : Mode) :
    delay (-1) n (delay (-1) n (delay (-1) n z)) = z := by
  unfold delay
  split
  · apply cube_iterate
    intro v
    apply Prod.ext <;> simp
  · apply cube_iterate
    intro v
    apply Prod.ext <;> simp [back]
    ring

/-- Despite the stationary positive budget and commuting square roots,
no integer delay implements either square root when q = -1. -/
theorem no_delay_quarter :
    Admits (-1) (-1) ∧ ∀ n : ℤ, ¬∀ z, delay (-1) n (delay (-1) n z) = -z := by
  refine ⟨admits_iff.mpr (Or.inr ⟨rfl, by norm_num⟩), ?_⟩
  intro n bad
  have neg (z : Mode) : delay (-1) n z = -z := by
    have h := bad (delay (-1) n z)
    rw [period_three] at h
    exact (neg_eq_iff_eq_neg.mp h.symm)
  have h := bad (1,0)
  rw [neg, neg, neg_neg] at h
  have x := congrArg Prod.fst h
  norm_num at x

/-! ## Loss of positivity at and beyond the two endpoints -/

private theorem edge_orbit {s : ℝ} (hs : s^2 = 1) (n : ℕ) :
    (step (-1) (2*s))^[n] (0,s) = (s^n) • ((n:ℝ),s*((n:ℝ)+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, pow_succ, mul_smul]
    apply congrArg (fun z : Mode => s^n • z)
    apply Prod.ext
    · simp
    · simp
      linarith only [hs, congrArg (fun x => x * (n:ℝ)) hs]

/-- At q = ±2 the invariant budget is a square with a null line.
A specific trajectory has first sample of magnitude n after n ticks. -/
theorem boundary (hq : |q| = 2) :
    ¬ Admits (-1) q ∧ (∀ z, budget q z = (z.1-(q/2)*z.2)^2) ∧
    ∀ n : ℕ, |((step (-1) q)^[n] (0,q/2)).1| = (n:ℝ) := by
  have ab : |q/2| = 1 := by rw [abs_div, hq]; norm_num
  have sq : (q/2)^2 = 1 := by rw [← sq_abs, ab]; norm_num
  refine ⟨by rw [admits_iff, hq]; norm_num, ?_, ?_⟩
  · intro z
    unfold budget
    have e := congrArg (fun x => x * z.2^2) sq
    dsimp only at e
    linarith only [e]
  · intro n
    have e := edge_orbit sq n
    rw [show 2*(q/2) = q by ring] at e
    rw [e]
    simp [abs_mul, abs_pow, ab]

/-- Outside the elliptic interval there is a real exponentially growing
eigenmode. The invariant polynomial survives but takes negative values. -/
theorem exterior (hq : 2 < |q|) :
    ¬ Admits (-1) q ∧ budget q (1,q/2) < 0 ∧
    ∃ r : ℝ, 1 < |r| ∧ (∀ n : ℕ, (step (-1) q)^[n] (1,r) = r^n • ((1,r) : Mode)) ∧
      ∀ B : ℝ, ∃ n : ℕ, B < |((step (-1) q)^[n] (1,r)).1| := by
  have big : (2:ℝ)^2 < q^2 := sq_lt_sq.mpr (by simpa using hq)
  have disc : 0 < (q/2)^2-1 := by linarith
  let t := Real.sqrt ((q/2)^2-1)
  have pos : 0 < t := Real.sqrt_pos.mpr disc
  have sq : t^2 = (q/2)^2-1 := Real.sq_sqrt disc.le
  have root : ∃ r : ℝ, 1 < |r| ∧ r^2 = q*r-1 := by
    rcases lt_or_ge q 0 with h | h
    · rw [abs_of_neg h] at hq
      refine ⟨q/2-t, ?_, by linarith only [sq]⟩
      rw [abs_of_neg (by linarith : q/2-t < 0)]
      linarith
    · rw [abs_of_nonneg h] at hq
      refine ⟨q/2+t, ?_, by linarith only [sq]⟩
      rw [abs_of_pos (by linarith : 0 < q/2+t)]
      linarith
  obtain ⟨r, large, eq⟩ := root
  have eig : step (-1) q (1,r) = r • ((1,r) : Mode) := by
    apply Prod.ext <;> simp
    linarith only [eq]
  have orbit (n : ℕ) : (step (-1) q)^[n] (1,r) = r^n • ((1,r) : Mode) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_smul, eig, smul_smul, pow_succ]
  refine ⟨?_, ?_, r, large, orbit, ?_⟩
  · rw [admits_iff]
    norm_num
    exact hq.le
  · simp only [budget]
    linarith only [big]
  · intro B
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B large
    exact ⟨n, by simpa [orbit, abs_pow] using hn⟩

/-! ## A scalar, dynamical replacement for the quadratic assumption

The following test quantifies over every initial sample pair. Each pair
must extend through all integer times with a bound of its own. No common
bound, quadratic budget, or orthogonality of samples is postulated.
-/

def Recurs (p q : ℝ) (s : ℤ → ℝ) : Prop :=
  ∀ n, s (n+2) = p*s n + q*s (n+1)

def Bilateral (p q : ℝ) : Prop :=
  ∀ a b : ℝ, ∃ s : ℤ → ℝ, s 0 = a ∧ s 1 = b ∧ Recurs p q s ∧
    ∃ B : ℝ, ∀ t, |s t| ≤ B

/-- A bounded bilateral geometric progression through one has unit modulus. -/
private theorem bounded_geometric {r : ℝ} {u : ℤ → ℝ} (start : u 0 = 1)
    (scale : ∀ n, u (n+1) = r * u n) (B : ℝ) (cap : ∀ n, |u n| ≤ B) : |r| = 1 := by
  have nz : r ≠ 0 := by
    intro e
    have bad := scale (-1)
    norm_num [e, start] at bad
  have pos (n : ℕ) : u (n:ℤ) = r^n := by
    induction n with
    | zero => simpa using start
    | succ n ih => rw [Nat.cast_succ, scale, ih, pow_succ, mul_comm]
  have neg (n : ℕ) : u (-(n:ℤ)) = (r⁻¹)^n := by
    induction n with
    | zero => simpa using start
    | succ n ih =>
      have e := scale (-((n+1:ℕ):ℤ))
      rw [show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega, ih] at e
      rw [pow_succ, e, mul_comm, inv_mul_cancel_left₀ nz]
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h
    have h' := cap (n:ℤ)
    rw [pos, abs_pow] at h'
    exact (not_le_of_gt hn) h'
  · apply le_of_not_gt
    intro h
    have hi : 1 < |r⁻¹| := by rw [abs_inv]; exact one_lt_inv₀ (abs_pos.mpr nz) |>.mpr h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hi
    have h' := cap (-(n:ℤ))
    rw [neg, abs_pow] at h'
    exact (not_le_of_gt hn) h'

/-- The determinant of two sample pairs scales by -p at each tick.
It is bounded in both time directions as a polynomial in bounded samples. -/
theorem coefficient_rigidity (all : Bilateral p q) : |p| = 1 := by
  obtain ⟨x, x0, x1, recx, A, capx⟩ := all 1 0
  obtain ⟨y, y0, y1, recy, B, capy⟩ := all 0 1
  let u (n : ℤ) := x n*y (n+1) - x (n+1)*y n
  have first : u 0 = 1 := by simp [u, x0, x1, y0, y1]
  have scale (n : ℤ) : u (n+1) = -p * u n := by
    unfold u
    rw [show n+1+1 = n+2 by omega, recx, recy]
    ring
  have abb : 0 ≤ A := le_trans (abs_nonneg _) (capx 0)
  have pair (i j : ℤ) : |x i * y j| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul (capx i) (capy j) (abs_nonneg _) abb
  have cap (n : ℤ) : |u n| ≤ A*B + A*B :=
    le_trans (abs_sub _ _) (add_le_add (pair n (n+1)) (pair (n+1) n))
  simpa using bounded_geometric first scale _ cap

theorem forward_bound (all : Bilateral p q) (z : Mode) :
    ∃ B : ℝ, ∀ n : ℕ, |((step p q)^[n] z).1| ≤ B := by
  obtain ⟨s, a, b, recu, B, cap⟩ := all z.1 z.2
  have h (n : ℕ) : (step p q)^[n] z = (s n, s ((n:ℤ)+1)) := by
    induction n with
    | zero => simp [a,b]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Nat.cast_succ, step_apply,
          show (n:ℤ)+1+1 = n+2 by omega, recu]
  refine ⟨B, fun n => ?_⟩
  rw [h]
  exact cap _

/-- If p = 1 and q is nonzero, at least one real root has magnitude above one. -/
private theorem swap_forced (all : Bilateral 1 q) : q = 0 := by
  by_contra nz
  let t := Real.sqrt ((q/2)^2+1)
  have sq : t^2 = (q/2)^2+1 := Real.sq_sqrt (by positivity)
  have ht : 1 ≤ t := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (q/2)])
  have root : ∃ r : ℝ, 1 < |r| ∧ r^2 = 1+q*r := by
    rcases lt_or_gt_of_ne nz with h | h
    · refine ⟨q/2-t, ?_, by linarith only [sq]⟩
      rw [abs_of_neg (by linarith : q/2-t < 0)]
      linarith
    · refine ⟨q/2+t, ?_, by linarith only [sq]⟩
      rw [abs_of_pos (by linarith : 0 < q/2+t)]
      linarith
  obtain ⟨r, large, eq⟩ := root
  have eig : step 1 q (1,r) = r • ((1,r) : Mode) := by
    apply Prod.ext <;> simp
    linarith only [eq]
  have orbit (n : ℕ) : (step 1 q)^[n] (1,r) = r^n • ((1,r) : Mode) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_smul, eig, smul_smul, pow_succ]
  obtain ⟨B, cap⟩ := forward_bound all (1,r)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B large
  exact (not_le_of_gt hn) (by simpa [orbit, abs_pow] using cap n)

/-- The trace condition alone implies existence of a positive stationary
quadratic budget. Equal samples or periodic time were never stipulated. -/
theorem admits_of_bilateral (all : Bilateral p q) : Admits p q := by
  have hp : p^2 = 1 := by rw [← sq_abs, coefficient_rigidity all]; norm_num
  rw [admits_iff]
  rcases sq_eq_one_iff.mp hp with h | h
  · subst p
    exact Or.inl ⟨rfl, swap_forced all⟩
  · subst p
    right
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy |q| 2 with lt | eq | gt
    · exact lt
    · obtain ⟨B, cap⟩ := forward_bound all (0,q/2)
      obtain ⟨n, hn⟩ := exists_nat_gt B
      have e := cap n
      rw [(boundary eq).2.2] at e
      exact False.elim ((not_le_of_gt hn) e)
    · obtain ⟨r, _, _, grows⟩ := (exterior gt).2.2
      obtain ⟨B, cap⟩ := forward_bound all (1,r)
      obtain ⟨n, hn⟩ := grows B
      exact False.elim ((not_le_of_gt hn) (cap n))

/-- Construct all integer times from the forward rule and a right inverse. -/
private def walk (f g : Mode → Mode) (z : Mode) : ℤ → Mode
  | .ofNat n => f^[n] z
  | .negSucc n => g^[n+1] z

private theorem advances (f g : Mode → Mode) (inverse : ∀ z, f (g z) = z)
    (z : Mode) (n : ℤ) : walk f g z (n+1) = f (walk f g z n) := by
  cases n with
  | ofNat n =>
    change f^[n+1] z = f (f^[n] z)
    exact Function.iterate_succ_apply' _ _ _
  | negSucc n =>
    cases n with
    | zero => exact (inverse z).symm
    | succ n =>
      change g^[n+1] z = f (g^[n+1+1] z)
      rw [Function.iterate_succ_apply' g (n+1), inverse]

/-- A conserved elliptic budget gives a scalar bound for the constructed
trace. The bound is allowed to depend on the initial sample pair. -/
theorem bilateral_of_admits (h : Admits p q) : Bilateral p q := by
  have data : |q| < 2 ∧ (∃ g : Mode → Mode, ∀ z, step p q (g z) = z) ∧
      ∀ z, budget q (step p q z) = budget q z := by
    rcases admits_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, hq⟩
    · refine ⟨by norm_num, ⟨step 1 0, swap_twice⟩, ?_⟩
      intro z
      simp [budget, add_comm]
    · exact ⟨hq, ⟨back q, fun z => (inverse_steps q z).1⟩, invariant q⟩
  obtain ⟨hq, ⟨g, ig⟩, inv⟩ := data
  intro a b
  let u := walk (step p q) g (a,b)
  have first : u 0 = (a,b) := rfl
  have tick (n : ℤ) : u (n+1) = step p q (u n) := advances _ _ ig _ n
  have const (n : ℤ) : budget q (u n) = budget q (a,b) := by
    induction n using Int.induction_on with
    | hz => rw [first]
    | hp k ih => rw [tick, inv, ih]
    | hn k ih =>
      have e := tick (-(k:ℤ)-1)
      rw [sub_add_cancel] at e
      rw [e, inv] at ih
      exact ih
  refine ⟨fun n => (u n).1, rfl, ?_, ?_, Real.sqrt (budget q (a,b)/(height q)^2), ?_⟩
  · have e := tick 0
    rw [first] at e
    exact congrArg Prod.fst e
  · intro n
    dsimp only
    rw [show n+2 = n+1+1 by omega, tick (n+1), tick n]
    rfl
  · intro n
    apply Real.abs_le_sqrt
    rw [le_div_iff₀ (sq_pos_of_ne_zero (height_pos hq).ne'), ← const n, ← chart_power hq]
    simp only [power, chart, LinearMap.coe_mk, AddHom.coe_mk]
    linarith only [sq_nonneg ((q/2)*(u n).1 - (u n).2)]

theorem bilateral_iff : Bilateral p q ↔ Admits p q :=
  ⟨admits_of_bilateral, bilateral_of_admits⟩

/-! ## How much temporal evidence is required? -/

/-- Two bounded two-sided signals whose initial sample pairs are independent. -/
def TwoSignals (p q : ℝ) : Prop :=
  ∃ x y : ℤ → ℝ, Recurs p q x ∧ Recurs p q y ∧
    (∃ A : ℝ, ∀ t, |x t| ≤ A) ∧ (∃ B : ℝ, ∀ t, |y t| ≤ B) ∧
    x 0*y 1 - x 1*y 0 ≠ 0

/-- These two signals suffice since every sample pair has unique real
coordinates in their span. -/
theorem two_signals_iff : TwoSignals p q ↔ Bilateral p q := by
  constructor
  · rintro ⟨x, y, recx, recy, ⟨A, capx⟩, ⟨B, capy⟩, det⟩ a b
    let D := x 0*y 1 - x 1*y 0
    let c := (a*y 1 - b*y 0)/D
    let h := (b*x 0 - a*x 1)/D
    have nz : D ≠ 0 := det
    refine ⟨fun t => c*x t + h*y t, ?_, ?_, ?_, |c| * A + |h| * B, ?_⟩
    · dsimp only [c, h]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff nz]
      unfold D
      ring
    · dsimp only [c, h]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff nz]
      unfold D
      ring
    · intro n
      dsimp only
      rw [recx, recy]
      ring
    · intro n
      dsimp only
      apply le_trans (abs_add_le _ _)
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (capx n) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (capy n) (abs_nonneg _))
  · intro all
    obtain ⟨x, x0, x1, recx, capx⟩ := all 1 0
    obtain ⟨y, y0, y1, recy, capy⟩ := all 0 1
    exact ⟨x, y, recx, recy, capx, capy, by simp [x0,x1,y0,y1]⟩

/-- A single witnessed departure from two-periodicity rules out the swap.
This observation imposes no angle and does not require an aperiodic clock. -/
def Departure (p q : ℝ) : Prop :=
  ∃ s : ℤ → ℝ, Recurs p q s ∧ (∃ B : ℝ, ∀ n, |s n| ≤ B) ∧ s 2 ≠ s 0

theorem elliptic_iff :
    (TwoSignals p q ∧ Departure p q) ↔ p = -1 ∧ |q| < 2 := by
  constructor
  · rintro ⟨two, s, recu, _, diff⟩
    rcases admits_iff.mp (bilateral_iff.mp (two_signals_iff.mp two)) with e | e
    · obtain ⟨rfl, rfl⟩ := e
      exact False.elim (diff (by simpa using recu 0))
    · exact e
  · intro h
    have all := bilateral_iff.mpr (admits_iff.mpr (Or.inr h))
    obtain ⟨s, a, b, recu, cap⟩ := all 1 0
    refine ⟨two_signals_iff.mpr all, s, recu, cap, ?_⟩
    have e := recu 0
    norm_num [h.1, a, b] at e
    rw [a, e]
    norm_num

/-- Forward boundedness for all sample pairs plus one nonzero bilateral
signal still allows contraction. -/
theorem averaging_counterexample :
    (∀ z, ∃ B : ℝ, ∀ n : ℕ, |((step (1/2) (1/2))^[n] z).1| ≤ B) ∧
    (∃ s : ℤ → ℝ, s 0 = 1 ∧ Recurs (1/2) (1/2) s ∧ ∀ t, |s t| ≤ 1) ∧
    ¬ Admits (1/2) (1/2) ∧ ¬ TwoSignals (1/2) (1/2) := by
  have bad : ¬ Admits (1/2) (1/2) := by rw [admits_iff]; norm_num
  refine ⟨?_, ⟨fun _ => 1, rfl, ?_, by simp⟩, bad,
    fun e => bad (bilateral_iff.mp (two_signals_iff.mp e))⟩
  · intro z
    let M := max |z.1| |z.2|
    let f := step (1/2) (1/2)
    have pair (n : ℕ) : |(f^[n] z).1| ≤ M ∧ |(f^[n] z).2| ≤ M := by
      induction n with
      | zero => exact ⟨le_max_left _ _, le_max_right _ _⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨ih.2, ?_⟩
        change |1/2 * (f^[n] z).1 + 1/2 * (f^[n] z).2| ≤ M
        rw [abs_le]
        obtain ⟨l, u⟩ := abs_le.mp ih.1
        obtain ⟨l', u'⟩ := abs_le.mp ih.2
        constructor <;> linarith
    exact ⟨M, fun n => (pair n).1⟩
  · intro n
    norm_num

/-! ## One nontrivial bounded scalar record suffices -/

/-- Even if the multiplier is zero, bilateral time leaves no past tail
for a first-order recurrence whose initial value is zero. -/
private theorem first_order_zero (e : ℤ → ℝ) (a : ℝ) (first : e 0 = 0)
    (law : ∀ n, e (n+1) = a*e n) : ∀ n, e n = 0 := by
  intro n
  by_cases ha : a = 0
  · have h := law (n-1)
    simpa [ha] using h
  induction n using Int.induction_on with
  | hz => exact first
  | hp k ih => rw [law, ih, mul_zero]
  | hn k ih =>
    have h := law (-(k:ℤ)-1)
    rw [sub_add_cancel, ih] at h
    exact (mul_eq_zero.mp h.symm).resolve_left ha

/-- A zero Hankel determinant would make the record geometric. A bounded
bilateral geometric record has ratio ±1 and fails the departure test. -/
theorem hankel_ne_zero {s : ℤ → ℝ} (recu : Recurs p q s)
    (cap : ∃ B : ℝ, ∀ t, |s t| ≤ B) (diff : s 2 ≠ s 0) :
    s 0*s 2 - (s 1)^2 ≠ 0 := by
  intro det
  have e := recu 0
  norm_num at e
  have nz : s 0 ≠ 0 := by
    intro h
    rw [h] at det
    have z : s 1 = 0 := by nlinarith
    exact diff (by simpa [h,z] using e)
  let r := s 1 / s 0
  have h1 : r*s 0 = s 1 := div_mul_cancel₀ _ nz
  have h2 : r*s 1 = s 2 := by
    unfold r
    rw [div_mul_eq_mul_div, div_eq_iff nz]
    linarith only [det]
  have root : r^2 = p+q*r := by
    apply mul_right_cancel₀ nz
    rw [sq, mul_assoc, h1, h2, add_mul, mul_assoc, h1]
    exact e
  let err (n : ℤ) := s (n+1) - r*s n
  have err0 : err 0 = 0 := by simp [err, h1]
  have next (n : ℤ) : err (n+1) = (q-r)*err n := by
    unfold err
    rw [show n+1+1 = n+2 by omega, recu]
    have h := congrArg (fun u => u*s n) root
    dsimp only at h
    linarith only [h]
  have seq (n : ℤ) : s (n+1) = r*s n :=
    sub_eq_zero.mp (first_order_zero err _ err0 next n)
  let u (n : ℤ) := s n / s 0
  have u0 : u 0 = 1 := div_self nz
  have stepU (n : ℤ) : u (n+1) = r*u n := by
    unfold u
    rw [seq n, mul_div_assoc]
  obtain ⟨B, bound⟩ := cap
  have ub (n : ℤ) : |u n| ≤ B / |s 0| := by
    unfold u
    rw [abs_div]
    exact div_le_div_of_nonneg_right (bound n) (abs_nonneg _)
  have unit := bounded_geometric u0 stepU _ ub
  have rr : r^2 = 1 := by rw [← sq_abs, unit]; norm_num
  exact diff (by rw [← h2, ← h1, ← mul_assoc, ← sq, rr, one_mul])

/-- The observed trace and its own shift supply the required independent pair. -/
theorem departure_two (h : Departure p q) : TwoSignals p q := by
  obtain ⟨s, recu, cap, diff⟩ := h
  have nz := hankel_ne_zero recu cap diff
  refine ⟨s, fun n => s (n+1), recu, ?_, cap, ?_, ?_⟩
  · intro n
    dsimp only
    rw [show n+2+1 = n+1+2 by omega]
    exact recu (n+1)
  · obtain ⟨B, bound⟩ := cap
    exact ⟨B, fun n => bound _⟩
  · simpa [sq] using nz

/-- One bounded two-sided record with s(2) different from s(0) exactly
selects the elliptic branch among real companion recurrences. -/
theorem one_trace : Departure p q ↔ p = -1 ∧ |q| < 2 :=
  ⟨fun h => elliptic_iff.mp ⟨departure_two h, h⟩, fun h => (elliptic_iff.mpr h).2⟩

/-- Under the global trace hypotheses, four samples identify the recurrence.
The four samples alone cannot certify the global hypotheses. -/
theorem identify {s : ℤ → ℝ} (recu : Recurs p q s)
    (cap : ∃ B : ℝ, ∀ t, |s t| ≤ B) (diff : s 2 ≠ s 0) :
    p = ((s 2)^2 - s 1*s 3) / (s 0*s 2 - (s 1)^2) ∧
    q = (s 0*s 3 - s 1*s 2) / (s 0*s 2 - (s 1)^2) := by
  have nz := hankel_ne_zero recu cap diff
  have e := recu 0
  have f := recu 1
  norm_num at e f
  constructor <;> rw [eq_div_iff nz, f, e] <;> ring

/-! ## What direct scalar observations do and do not identify -/

/-- The positive invariant is readable from three adjacent scalar samples
without explicitly estimating the recurrence coefficients. -/
def lagBudget (s : ℤ → ℝ) (n : ℤ) : ℝ := (s (n+1))^2 - s n*s (n+2)

theorem lag_formula {s : ℤ → ℝ} (recu : Recurs (-1) q s) (n : ℤ) :
    lagBudget s n = budget q (s n, s (n+1)) := by
  rw [lagBudget, recu]
  simp only [budget]
  ring

theorem record_budget {s : ℤ → ℝ} (recu : Recurs p q s)
    (cap : ∃ B : ℝ, ∀ t, |s t| ≤ B) (diff : s 2 ≠ s 0) :
    0 < lagBudget s 0 ∧ ∀ n, lagBudget s n = lagBudget s 0 := by
  have nz := hankel_ne_zero recu cap diff
  obtain ⟨rfl, hq⟩ := one_trace.mp (show Departure p q from ⟨s, recu, cap, diff⟩)
  have tick (n : ℤ) : lagBudget s (n+1) = lagBudget s n := by
    rw [lag_formula recu, lag_formula recu, show n+1+1 = n+2 by omega, recu n]
    exact invariant q (s n, s (n+1))
  constructor
  · have nn : 0 ≤ lagBudget s 0 := by
      rw [lag_formula recu, ← chart_power hq]
      exact power_nonneg _
    apply lt_of_le_of_ne nn
    intro e
    apply nz
    norm_num [lagBudget] at e
    linarith
  · intro n
    induction n using Int.induction_on with
    | hz => rfl
    | hp k ih => rw [tick, ih]
    | hn k ih =>
      have e := tick (-(k:ℤ)-1)
      rw [sub_add_cancel] at e
      exact e.symm.trans ih

/-- The same first three readings can belong to any elliptic q.
The fourth sample discriminates these preparations. -/
theorem shared_prefix (hq : |q| < 2) :
    ∃ s, Recurs (-1) q s ∧ (∃ B : ℝ, ∀ n, |s n| ≤ B) ∧
      s 0 = 1 ∧ s 1 = 0 ∧ s 2 = -1 ∧ s 3 = -q := by
  have h := bilateral_iff.mpr (admits_iff.mpr (Or.inr ⟨rfl, hq⟩) : Admits (-1) q)
  obtain ⟨s, a, b, recu, cap⟩ := h 1 0
  have c : s 2 = -1 := by simpa [a,b] using recu 0
  exact ⟨s, recu, cap, a, b, c, by simpa [b,c] using recu 1⟩

/-- Two adjacent sign-reversal tests select the original E0 clock, given
the full record assumptions. One sign reversal is not sufficient. -/
theorem sign_test {s : ℤ → ℝ} (recu : Recurs p q s)
    (cap : ∃ B : ℝ, ∀ t, |s t| ≤ B) (diff : s 2 ≠ s 0) :
    (s 2 = -s 0 ∧ s 3 = -s 1) ↔ q = 0 := by
  constructor
  · rintro ⟨a,b⟩
    rw [(identify recu cap diff).2, a, b, show s 0*(-s 1)-s 1*(-s 0) = 0 by ring, zero_div]
  · intro h
    have hp := (one_trace.mp (show Departure p q from ⟨s, recu, cap, diff⟩)).1
    exact ⟨by simpa [hp,h] using recu 0, by simpa [hp,h] using recu 1⟩

/-! ## Building the normalized operator on the signal itself -/

def quadrature (q : ℝ) (s : ℤ → ℝ) (n : ℤ) :=
  (height q)⁻¹ * (s (n+1) - q/2 * s n)

theorem quadrature_recurs {s : ℤ → ℝ} (recu : Recurs (-1) q s) :
    Recurs (-1) q (quadrature q s) := by
  intro n
  unfold quadrature
  rw [show n+2+1 = n+1+2 by omega, recu (n+1), show n+1+1 = n+2 by omega, recu n]
  ring

theorem quadrature_difference {s : ℤ → ℝ} (recu : Recurs (-1) q s) (n : ℤ) :
    quadrature q s n = (height q)⁻¹ * ((s (n+1) - s (n-1))/2) := by
  have e := recu (n-1)
  rw [show n-1+2 = n+1 by omega, sub_add_cancel] at e
  unfold quadrature
  rw [e]
  ring

theorem quadrature_pair {s : ℤ → ℝ} (recu : Recurs (-1) q s) (n : ℤ) :
    (quadrature q s n, quadrature q s (n+1)) = K q (s n, s (n+1)) := by
  unfold quadrature
  rw [show n+1+1 = n+2 by omega, recu n]
  rfl

theorem quadrature_sq (hq : |q| < 2) {s : ℤ → ℝ} (recu : Recurs (-1) q s) :
    quadrature q (quadrature q s) = -s := by
  funext n
  have e := quadrature_pair (quadrature_recurs recu) n
  rw [quadrature_pair recu, K_sq hq] at e
  exact congrArg Prod.fst e

theorem quadrature_lossless (hq : |q| < 2) (z : Mode) :
    budget q (K q z) = budget q z := by
  rw [← chart_power hq, ← chart_power hq, chart_K hq]
  simp [power, J, add_comm]

/-- For q different from zero, the literal coefficients of T and I in K
have squared sum above one. A pair of neighbouring samples is constrained.
One cannot simply reuse these gains on independent ports as a balanced row. -/
theorem coefficient_cost (hq : |q| < 2) (nz : q ≠ 0) :
    1 < (1/height q)^2 + ((q/2)/height q)^2 := by
  rw [div_pow, div_pow, ← add_div, lt_div_iff₀ (sq_pos_of_ne_zero (height_pos hq).ne'),
      height_sq hq]
  linarith only [sq_pos_of_ne_zero nz]

/-- Once q is fixed, the current and preceding samples suffice. -/
theorem quadrature_past {s : ℤ → ℝ} (recu : Recurs (-1) q s) (n : ℤ) :
    quadrature q s n = (height q)⁻¹ * ((q/2)*s n - s (n-1)) := by
  have e := recu (n-1)
  rw [show n-1+2 = n+1 by omega, sub_add_cancel] at e
  rw [quadrature, e]
  ring

/-- Direct link from the scalar record to instantaneous real and quadrature
readings. The factor is the square of the positive chart height. -/
theorem lag_quadrature (hq : |q| < 2) {s : ℤ → ℝ} (recu : Recurs (-1) q s) (n : ℤ) :
    lagBudget s n = (height q)^2 * ((s n)^2 + (quadrature q s n)^2) := by
  have e : chart q (s n, s (n+1)) = height q • (s n, -quadrature q s n) := by
    apply Prod.ext
    · rfl
    · change (q/2)*s n - s (n+1) = height q * (-((height q)⁻¹ * (s (n+1) - q/2*s n)))
      rw [mul_neg, mul_inv_cancel_left₀ (height_pos hq).ne', neg_sub]
  rw [lag_formula recu, ← chart_power hq, e, power_scalar]
  simp [power]

/-- End-to-end statement. A single scalar record satisfying the three
stated hypotheses selects a commuting complex structure up to sign.
The witness acts directly on the record by a causal linear combination. -/
theorem trace_clock {s : ℤ → ℝ} (recu : Recurs p q s)
    (cap : ∃ B : ℝ, ∀ t, |s t| ≤ B) (diff : s 2 ≠ s 0) :
    (∀ n, quadrature q s n = (height q)⁻¹ * ((q/2)*s n - s (n-1))) ∧
    quadrature q (quadrature q s) = -s ∧
    (∀ n, lagBudget s n = (height q)^2 * ((s n)^2 + (quadrature q s n)^2)) ∧
    ∀ L : Mode →ₗ[ℝ] Mode,
      ((∀ z, L (step p q z) = step p q (L z)) ∧ ∀ z, L (L z) = -z) ↔
      (∀ z, L z = K q z) ∨ (∀ z, L z = -K q z) := by
  obtain ⟨rfl, hq⟩ := one_trace.mp (show Departure p q from ⟨s, recu, cap, diff⟩)
  exact ⟨quadrature_past recu, quadrature_sq hq recu, lag_quadrature hq recu, clocks_iff hq⟩

#print axioms trace_clock
#print axioms quadrature_past
#print axioms lag_quadrature
#print axioms record_budget
#print axioms shared_prefix
#print axioms sign_test
#print axioms quadrature_recurs
#print axioms quadrature_difference
#print axioms quadrature_sq
#print axioms quadrature_lossless
#print axioms coefficient_cost
#print axioms hankel_ne_zero
#print axioms one_trace
#print axioms identify
#print axioms two_signals_iff
#print axioms elliptic_iff
#print axioms averaging_counterexample
#print axioms coefficient_rigidity
#print axioms admits_of_bilateral
#print axioms bilateral_of_admits
#print axioms bilateral_iff
#print axioms clocks_iff
#print axioms period_three
#print axioms no_delay_quarter
#print axioms boundary
#print axioms exterior
#print axioms coordinates
#print axioms chart_power
#print axioms coefficient_unit
#print axioms chart_step
#print axioms chart_K
#print axioms K_sq
#print axioms inverse_steps
#print axioms orientation
#print axioms original_clock
#print axioms centralizer
#print axioms unique_clock
#print axioms classification
#print axioms admits_iff
#print axioms unique_budget
#print axioms invariant
#print axioms swap_twice
#print axioms swap_no_clock
end Echo.Oscillator
