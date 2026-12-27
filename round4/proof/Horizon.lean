import proof.Scatter
import Mathlib.Data.Nat.Choose.Basic

/-!
# A sharp horizon for the six-port walk

The radius is measured in axial lattice steps. The result is about the
support of the exact signal, not a visibility threshold or a physical metric.
-/
noncomputable section
namespace Echo.Horizon
open Echo.Scatter

def radius (v : Vertex) : ℕ :=
  max v.1.natAbs (max v.2.natAbs (v.1 + v.2).natAbs)

theorem inside (v : Vertex) (n : ℕ) :
    radius v ≤ n ↔ v.1.natAbs ≤ n ∧ v.2.natAbs ≤ n ∧ (v.1 + v.2).natAbs ≤ n := by
  simp only [radius, max_le_iff]

theorem edge_radius : ∀ d, radius (edge d) = 1 := by decide

theorem one_step {v : Vertex} {n : ℕ} (hv : radius v ≤ n) (d : Dir) :
    radius (v + edge d) ≤ n+1 := by
  have he := (inside (edge d) 1).mp (edge_radius d).le
  apply (inside _ _).mpr
  simp only [Prod.fst_add, Prod.snd_add]
  rw [inside] at hv
  omega

theorem silent_coin (d : Dir) : coin 0 d = 0 := by
  simp [coin_rule]

theorem outside (n : ℕ) (v : Vertex) (hv : n < radius v) :
    state n v = 0 := by
  induction n generalizing v with
  | zero =>
    have ne : v ≠ (0,0) := by
      rintro rfl
      exact (Nat.lt_irrefl 0) hv
    funext d
    change start v d = 0
    exact if_neg ne
  | succ n ih =>
    funext d
    have hprev : n < radius (v - edge d) := by
      by_contra! hc
      have hu := one_step hc d
      rw [sub_add_cancel] at hu
      omega
    change coin (state n (v - edge d)) d = 0
    rw [ih _ hprev, silent_coin]

/-- Distance n along one of the six rays. -/
def corner (n : ℕ) (d : Dir) : Vertex :=
  ((n : ℤ)*(edge d).1, (n : ℤ)*(edge d).2)

theorem corner_succ (n : ℕ) (d : Dir) :
    corner (n+1) d = corner n d + edge d := by
  ext <;> simp [corner, add_mul]

theorem corner_radius (n : ℕ) (d : Dir) : radius (corner n d) = n := by
  fin_cases d <;> simp [radius, corner, edge]

/-- Twice the axial projection in the direction d. -/
def projection (d : Dir) (v : Vertex) : ℤ :=
  match d.val with
  | 0 => 2*v.1 + v.2
  | 1 => v.1 + 2*v.2
  | 2 => -v.1 + v.2
  | 3 => -2*v.1 - v.2
  | 4 => -v.1 - 2*v.2
  | _ => v.1 - v.2

theorem projection_bound (d : Dir) (v : Vertex) (n : ℕ) (h : radius v ≤ n) :
    projection d v ≤ 2*(n : ℤ) := by
  rw [inside] at h
  unfold projection
  split <;> omega

theorem projection_sub (d : Dir) (u v : Vertex) :
    projection d (u-v) = projection d u - projection d v := by
  unfold projection
  simp only [Prod.fst_sub, Prod.snd_sub]
  split <;> ring

theorem projection_corner (n : ℕ) (d : Dir) :
    projection d (corner n d) = 2*(n : ℤ) := by
  fin_cases d <;> simp [projection, corner, edge] <;> ring

theorem projection_other : ∀ d e, d ≠ e → projection d (edge e) ≤ 1 := by decide

/-- All other candidate predecessors would have to outrun the previous front. -/
theorem corner_other (n : ℕ) (d e : Dir) (h : e ≠ d) :
    state (n+1) (corner (n+1) d) e = 0 := by
  have hp : n < radius (corner (n+1) d - edge e) := by
    by_contra! hc
    have hu := projection_bound d _ n hc
    rw [projection_sub, projection_corner] at hu
    have ho := projection_other _ _ (Ne.symm h)
    omega
  change coin (state n (corner (n+1) d - edge e)) e = 0
  rw [outside n _ hp, silent_coin]

theorem corner_trace (n : ℕ) (d : Dir) :
    Echo.Scatter.trace (n+1) (corner (n+1) d) = state (n+1) (corner (n+1) d) d := by
  unfold Echo.Scatter.trace charge
  exact Finset.sum_eq_single_of_mem d (Finset.mem_univ d) fun e _ h => corner_other n d e h

theorem flip_ne : ∀ d, flipDir d ≠ d := by decide

theorem tip (n : ℕ) (d : Dir) :
    state (n+1) (corner (n+1) d) d = (1/3 : ℝ)^n := by
  induction n with
  | zero =>
    rw [pow_zero, show corner (0+1) d = edge d by simp [corner]]
    exact launch d
  | succ n ih =>
    rw [corner_succ (n+1) d]
    change step (state (n+1)) (corner (n+1) d + edge d) d = _
    rw [pushed, coin_rule, corner_other n d _ (flip_ne d)]
    change Echo.Scatter.trace (n+1) (corner (n+1) d) / 3 - 0 = _
    rw [corner_trace, ih, pow_succ]
    ring

theorem sharp (n : ℕ) (d : Dir) :
    radius (corner n d) = n ∧ state n (corner n d) d ≠ 0 := by
  refine ⟨corner_radius n d, ?_⟩
  cases n with
  | zero => simp [corner, state, run, start]
  | succ n => rw [tip]; exact pow_ne_zero _ (by norm_num)

theorem inward (n : ℕ) (v : Vertex) (h : radius v = n+1) :
    ∃ d, radius (v - edge d) = n := by
  have hv := (inside _ _).mp h.le
  have blocker : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra! hu
    simp [radius, hu.1, hu.2] at h
  have coarse : ∃ d, radius (v - edge d) ≤ n := by
    rcases lt_trichotomy v.1 0 with hx|hx|hx <;>
      rcases lt_trichotomy v.2 0 with hy|hy|hy
    · exact ⟨3, (inside _ _).mpr (by simp [edge]; omega)⟩
    · exact ⟨3, (inside _ _).mpr (by simp [edge]; omega)⟩
    · exact ⟨2, (inside _ _).mpr (by simp [edge]; omega)⟩
    · exact ⟨4, (inside _ _).mpr (by simp [edge]; omega)⟩
    · omega
    · exact ⟨1, (inside _ _).mpr (by simp [edge]; omega)⟩
    · exact ⟨5, (inside _ _).mpr (by simp [edge]; omega)⟩
    · exact ⟨0, (inside _ _).mpr (by simp [edge]; omega)⟩
    · exact ⟨0, (inside _ _).mpr (by simp [edge]; omega)⟩
  obtain ⟨d, hd⟩ := coarse
  have z := one_step (le_refl (radius (v - edge d))) d
  rw [sub_add_cancel] at z
  exact ⟨d, by omega⟩

/-- A labelled path starting at the origin, with no idle steps. -/
def path : ℕ → Vertex → Prop
  | 0, v => v = 0
  | n+1, v => ∃ d, path n (v - edge d)

theorem path_bound {n : ℕ} {v : Vertex} (h : path n v) : radius v ≤ n := by
  induction n generalizing v with
  | zero =>
    change v = 0 at h
    subst v
    exact le_rfl
  | succ n ih =>
    rw [path] at h
    obtain ⟨d, hd⟩ := h
    simpa only [sub_add_cancel] using one_step (ih hd) d

theorem geodesic (n : ℕ) (v : Vertex) (h : radius v = n) : path n v := by
  induction n generalizing v with
  | zero =>
    have hu := (inside _ _).mp h.le
    rw [path]
    exact Prod.ext (by change v.1 = 0; omega) (by change v.2 = 0; omega)
  | succ n ih =>
    obtain ⟨d, hd⟩ := inward n v h
    rw [path]
    exact ⟨d, ih _ hd⟩

theorem first_arrival (v : Vertex) :
    path (radius v) v ∧ ∀ n, path n v → radius v ≤ n :=
  ⟨geodesic _ _ rfl, fun _ h => path_bound h⟩

theorem outside_trace (n : ℕ) (v : Vertex) (h : n < radius v) :
    Echo.Scatter.trace n v = 0 := by
  simp [Echo.Scatter.trace, outside n v h, charge]

/-- The whole new ring is reached at once. The least signed trace
on that ring is the trace at a corner. No threshold is applied. -/
theorem full_front (n : ℕ) (v : Vertex) (h : radius v = n+1) :
    (1/3 : ℝ)^n ≤ Echo.Scatter.trace (n+1) v := by
  induction n generalizing v with
  | zero =>
    obtain ⟨d, hd⟩ := inward _ _ h
    have he : v = edge d := by
      apply sub_eq_zero.mp
      have hu := (inside _ _).mp hd.le
      exact Prod.ext (by change (v - edge d).1 = 0; omega)
        (by change (v - edge d).2 = 0; omega)
    rw [pow_zero, trace_one]
    have h1 := Finset.single_le_sum (f := fun e => if v = edge e then (1:ℝ) else 0)
      (fun i _ => by dsimp only; split <;> norm_num) (Finset.mem_univ d)
    simpa only [if_pos he] using h1
  | succ n ih =>
    have nn : ∀ e, 0 ≤ Echo.Scatter.trace (n+1) (v - edge e) := by
      intro e
      have z := one_step (le_refl (radius (v - edge e))) e
      rw [sub_add_cancel] at z
      by_cases hp : radius (v - edge e) = n+1
      · exact le_trans (pow_nonneg (by norm_num) _) (ih _ hp)
      · rw [outside_trace _ _ (by omega)]
    obtain ⟨d, hd⟩ := inward _ _ h
    have hu := Finset.single_le_sum (f := fun e => Echo.Scatter.trace (n+1) (v - edge e))
      (fun e _ => nn e) (Finset.mem_univ d)
    rw [trace_wave, outside_trace n v (by omega), sub_zero, pow_succ]
    linarith only [le_trans (ih _ hd) hu]

/-- Normals to the six sides, ordered so that edges d and d+1 point
out through that side. -/
def side (d : Dir) (v : Vertex) : ℤ :=
  match d.val with
  | 0 => v.1 + v.2
  | 1 => v.2
  | 2 => -v.1
  | 3 => -v.1 - v.2
  | 4 => -v.2
  | _ => v.1

theorem side_bounds (d : Dir) (v : Vertex) :
    side d v ≤ (radius v : ℤ) := by
  have h := (inside v (radius v)).mp le_rfl
  unfold side
  split <;> omega

theorem side_touched (v : Vertex) : ∃ d, side d v = (radius v : ℤ) := by
  by_contra! h
  have a := h 0
  have b := h 1
  have c := h 2
  have e := h 3
  have f := h 4
  have g := h 5
  change v.1 + v.2 ≠ (radius v : ℤ) at a
  change v.2 ≠ (radius v : ℤ) at b
  change -v.1 ≠ (radius v : ℤ) at c
  change -v.1 - v.2 ≠ (radius v : ℤ) at e
  change -v.2 ≠ (radius v : ℤ) at f
  change v.1 ≠ (radius v : ℤ) at g
  unfold radius at a b c e f g
  omega

theorem side_sub (d : Dir) (u v : Vertex) :
    side d (u-v) = side d u - side d v := by
  unfold side
  simp only [Prod.fst_sub, Prod.snd_sub]
  split <;> ring

theorem side_other : ∀ d e, e ≠ d → e ≠ d+1 → side d (edge e) ≤ 0 := by decide

theorem two_terms (f : Dir → ℝ) (b : ℝ) (hb : 0 ≤ b) (d : Dir)
    (bound : ∀ e, f e ≤ b) (only_two : ∀ e, e ≠ d → e ≠ d+1 → f e = 0) :
    ∑ e, f e ≤ 2*b := by
  calc
    _ ≤ ∑ e : Dir, ((if e=d then b else 0) + (if e=d+1 then b else 0)) := by
      apply Finset.sum_le_sum
      intro e _
      split <;> split
      · exact le_trans (bound _) (le_add_of_nonneg_right hb)
      · simpa using bound e
      · simpa using bound e
      · rename_i h1 h2
        simp [only_two e h1 h2]
    _ = 2*b := by simp [Finset.sum_add_distrib, two_mul]

/-- Along any face there are at most two ways to reach the new ring. -/
theorem front_upper (n : ℕ) (v : Vertex) (h : radius v = n+1) :
    Echo.Scatter.trace (n+1) v ≤ (2/3 : ℝ)^n := by
  induction n generalizing v with
  | zero =>
    obtain ⟨d, hd⟩ := inward _ _ h
    have he : v = edge d := by
      apply sub_eq_zero.mp
      have hu := (inside _ _).mp hd.le
      exact Prod.ext (by change (v - edge d).1 = 0; omega)
        (by change (v - edge d).2 = 0; omega)
    have z : v = corner (0+1) d := by simpa [corner] using he
    rw [z, corner_trace, tip, pow_zero, pow_zero]
  | succ n ih =>
    let f := fun e => Echo.Scatter.trace (n+1) (v - edge e)
    have hb : (0:ℝ) ≤ (2/3 : ℝ)^n := pow_nonneg (by norm_num) _
    obtain ⟨d, hd⟩ := side_touched v
    have bound : ∀ e, f e ≤ (2/3 : ℝ)^n := by
      intro e
      unfold f
      have z := one_step (le_refl (radius (v - edge e))) e
      rw [sub_add_cancel] at z
      by_cases hp : radius (v - edge e) = n+1
      · exact ih _ hp
      · rw [outside_trace _ _ (by omega)]
        exact hb
    have only_two : ∀ e, e ≠ d → e ≠ d+1 → f e = 0 := by
      intro e h1 h2
      have hi := side_bounds d (v - edge e)
      rw [side_sub] at hi
      have hc := side_other d e h1 h2
      exact outside_trace _ _ (by omega)
    have hh := two_terms f _ hb d bound only_two
    unfold f at hh
    rw [trace_wave, outside_trace n v (by omega), sub_zero, pow_succ]
    linarith only [hh]

theorem faint_edge (v : Vertex) (h : radius v = 72) :
    0 < Echo.Scatter.trace 72 v ∧ Echo.Scatter.trace 72 v < 1/1000000000000 := by
  constructor
  · exact lt_of_lt_of_le (pow_pos (by norm_num) _) (full_front 71 v h)
  · exact lt_of_le_of_lt (front_upper 71 v h) (by norm_num)

/-- Before a new outer site is hit, no amplitude there could return on
a reversed edge. Its new incoming ports therefore have the same sign. -/
theorem frontier_port (n : ℕ) (v : Vertex) (d : Dir) (h : radius v = n+2) :
    0 ≤ state (n+2) v d := by
  change 0 ≤ coin (state (n+1) (v - edge d)) d
  rw [coin_rule]
  change 0 ≤ Echo.Scatter.trace (n+1) (v - edge d) / 3 -
    step (state n) (v - edge d) (flipDir d)
  rw [backwards_port, outside n v (by omega), silent_coin, sub_zero]
  apply div_nonneg _ (by norm_num)
  have z := one_step (le_refl (radius (v - edge d))) d
  rw [sub_add_cancel] at z
  by_cases hp : radius (v - edge d) = n+1
  · exact le_trans (pow_nonneg (by norm_num) _) (full_front n _ hp)
  · rw [outside_trace _ _ (by omega)]

theorem all_ports_faint (v : Vertex) (h : radius v = 72) (d : Dir) :
    0 ≤ state 72 v d ∧ state 72 v d < 1/1000000000000 := by
  refine ⟨frontier_port 70 _ d h, ?_⟩
  apply lt_of_le_of_lt _ (faint_edge _ h).2
  exact Finset.single_le_sum (f := state 72 v)
    (fun i _ => frontier_port 70 _ i h) (Finset.mem_univ d)

/-- Horizontal position along a face in local axial coordinates. -/
def face (d : Dir) (a b : ℕ) : Vertex := corner a d + corner b (d+1)

theorem face_side (d : Dir) (a b : ℕ) :
    side d (face d a b) = (a : ℤ) + b := by
  fin_cases d <;> simp [side, face, corner, edge] <;> ring

theorem adjacent_ne : ∀ d : Dir, d ≠ d+1 := by decide

theorem side_recursion (n : ℕ) (v : Vertex) (d : Dir)
    (h : side d v = (n : ℤ) + 2) :
    Echo.Scatter.trace (n+2) v =
      (Echo.Scatter.trace (n+1) (v - edge d) +
       Echo.Scatter.trace (n+1) (v - edge (d+1))) / 3 := by
  let f := fun e => Echo.Scatter.trace (n+1) (v - edge e)
  have hv := side_bounds d v
  have hz : ∀ e, e ≠ d → e ≠ d+1 → f e = 0 := by
    intro e h1 h2
    have hi := side_bounds d (v - edge e)
    rw [side_sub] at hi
    have hc := side_other d e h1 h2
    exact outside_trace _ _ (by omega)
  have hs : ∑ e, f e = f d + f (d+1) := by
    calc
      _ = ∑ e : Dir, ((if e=d then f d else 0) +
          (if e=d+1 then f (d+1) else 0)) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases h1 : e = d
        · simp [h1, adjacent_ne d]
        by_cases h2 : e = d+1
        · simp [if_neg h1, if_pos h2, h2, Ne.symm (adjacent_ne d)]
        simp [h1, h2, hz e h1 h2]
      _ = f d + f (d+1) := by simp [Finset.sum_add_distrib]
  unfold f at hs
  rw [trace_wave, hs, outside_trace n v (by omega), sub_zero]

/-- The first trace at the point a edges along d and b along d+1 equals
the number of shortest paths times the amplitude on a straight ray. -/
theorem pascal (n a b : ℕ) (d : Dir) (h : a+b = n+1) :
    Echo.Scatter.trace (n+1) (face d a b) =
      (Nat.choose (n+1) b : ℝ) * (1/3 : ℝ)^n := by
  induction n generalizing a b with
  | zero =>
    have z : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by omega
    have c : ∀ e, corner 0 e = 0 := by simp [corner]
    rcases z with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [face, c, zero_add (corner _ _), corner_trace 0, tip, Nat.choose_self]
      norm_num
    · rw [face, c, add_zero, corner_trace 0, tip, Nat.choose_zero_right]
      norm_num
  | succ n ih =>
    have c : ∀ e, corner 0 e = 0 := by simp [corner]
    cases a with
    | zero =>
      have hb : b = n+2 := by omega
      rw [hb, face, c, zero_add (corner _ _), corner_trace, tip, Nat.choose_self]
      norm_num
    | succ a =>
      cases b with
      | zero =>
        have ha : a+1 = n+2 := by omega
        rw [face, ha, c, add_zero, corner_trace, tip, Nat.choose_zero_right]
        norm_num
      | succ b =>
        have hd : face d (a+1) (b+1) - edge d = face d a (b+1) := by
          rw [face, corner_succ, add_right_comm, add_sub_cancel_right]
          rfl
        have he : face d (a+1) (b+1) - edge (d+1) = face d (a+1) b := by
          rw [face, corner_succ b, ← add_assoc, add_sub_cancel_right]
          rfl
        rw [side_recursion n _ d (by rw [face_side]; omega), hd, he,
          ih a (b+1) (by omega), ih (a+1) b (by omega), Nat.choose_succ_succ' (n+1) b,
          Nat.cast_add, pow_succ]
        ring

theorem integer_pascal (n a b : ℕ) (d : Dir) (h : a+b = n+1) :
    exactTrace (n+1) (face d a b) = 3 * (Nat.choose (n+1) b : ℤ) := by
  apply Int.cast_injective (α := ℝ)
  rw [exact_scaled, scaled, pascal n a b d h, pow_succ]
  push_cast
  have hc : (3 : ℝ)^n * (1/3 : ℝ)^n = 1 := by
    rw [← mul_pow, show (3:ℝ)*(1/3) = 1 by norm_num, one_pow]
  calc
    _ = 3 * (Nat.choose (n+1) b : ℝ) * ((3 : ℝ)^n * (1/3 : ℝ)^n) := by ring
    _ = _ := by rw [hc, mul_one]

/-! Integer port oracle. The two-step recurrence used by Exact.lean includes
the signed trace as input. It can check a port even when its trace cancels. -/
theorem port_wave (n : ℕ) (v : Vertex) (d : Dir) :
    state (n+2) v d = Echo.Scatter.trace (n+1) (v - edge d) / 3 -
                      Echo.Scatter.trace n v / 3 + state n v d := by
  change coin (state (n+1) (v - edge d)) d = _
  rw [coin_rule]
  change _ - step (state n) (v - edge d) (flipDir d) = _
  rw [backwards_port, coin_rule, flip_twice]
  unfold Echo.Scatter.trace charge
  ring

def exactPort : ℕ → Vertex → Dir → ℤ
  | 0, v, _ => if v = 0 then 1 else 0
  | 1, v, d => if v - edge d = 0 then 3 else 0
  | n+2, v, d => exactTrace (n+1) (v - edge d) - 3 * exactTrace n v + 9 * exactPort n v d

theorem port_scaled : ∀ n v d, (exactPort n v d : ℝ) = (3:ℝ)^n * state n v d
  | 0, v, d => by simp [exactPort, state, run, start]
  | 1, v, d => by
    rw [exactPort]
    split
    · rename_i h
      rw [sub_eq_zero.mp h, launch]
      norm_num
    · rename_i h
      change (↑(0 : ℤ) : ℝ) = 3^1 * coin (start (v - edge d)) d
      have hu : start (v - edge d) = 0 := by
        funext i
        exact if_neg h
      rw [hu, silent_coin]
      norm_num
  | n+2, v, d => by
    rw [exactPort]
    push_cast
    rw [exact_scaled, exact_scaled, port_scaled n, port_wave]
    simp only [scaled, pow_succ]
    ring

theorem port_sum (n : ℕ) (v : Vertex) :
    (∑ d, exactPort n v d) = exactTrace n v := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum, exact_scaled]
  simp only [port_scaled, ← Finset.mul_sum]
  rfl

/-! The finite crop is applied to donors. Each port has exactly one donor. -/
def trim (R : ℕ) (F : Field) (v : Vertex) : Fan :=
  if v.1.natAbs < R ∧ v.2.natAbs < R then F v else 0

def boxed (R : ℕ) : ℕ → Field
  | 0 => start
  | n+1 => step (trim R (boxed R n))

theorem no_loss {R n : ℕ} (h : n < R) : trim R (state n) = state n := by
  funext v
  unfold trim
  split
  · rfl
  · rename_i hn
    symm
    apply outside
    by_contra! hc
    rw [inside] at hc
    omega

/-- The equality includes the final shell, even though one more step is unsafe. -/
theorem cropped_exact (R n : ℕ) (h : n ≤ R) : boxed R n = state n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [boxed, ih (by omega), no_loss (show n < R by omega)]
    rfl

theorem cropped_short (R : ℕ) (d : Dir) :
    boxed R (R+1) (corner (R+1) d) d = 0 ∧
    state (R+1) (corner (R+1) d) d ≠ 0 := by
  refine ⟨?_, (sharp _ _).2⟩
  rw [boxed, corner_succ, pushed]
  have bad : ¬ (corner R d).1.natAbs < R ∨ ¬ (corner R d).2.natAbs < R := by
    fin_cases d <;> simp [corner, edge]
  rw [trim, if_neg (by omega)]
  exact silent_coin d

theorem radius72 (n : ℕ) (h : n ≤ 72) : boxed 72 n = state n :=
  cropped_exact _ _ h

/-- A second implementation can skip all donor sites whose radius is
at least R. This changes neither the final ring nor earlier observations. -/
def sparse (R : ℕ) : ℕ → Field
  | 0 => start
  | n+1 => step (fun v => if radius v < R then sparse R n v else 0)

theorem sparse_exact (R n : ℕ) (h : n ≤ R) : sparse R n = state n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sparse, ih (by omega)]
    have he : (fun v => if radius v < R then state n v else 0) = state n := by
      funext v
      split
      · rfl
      · exact (outside _ _ (by omega)).symm
    rw [he]
    rfl

theorem both_donor_sets (n : ℕ) (h : n ≤ 72) : sparse 72 n = boxed 72 n :=
  (sparse_exact _ _ h).trans (cropped_exact _ _ h).symm

/-- The offset is in words of 8 bytes. -/
def offset (n : ℕ) (v : Vertex) (d : Dir) : ℤ :=
  (((n : ℤ)*145 + (v.2 + 72))*145 + (v.1 + 72))*6 + (d.val : ℤ)

def recorded (n : ℕ) (v : Vertex) : Prop :=
  n ≤ 72 ∧ v.1.natAbs ≤ 72 ∧ v.2.natAbs ≤ 72

theorem live_recorded (n : ℕ) (v : Vertex) (ht : n ≤ 72) (h : state n v ≠ 0) :
    recorded n v := by
  have hv : radius v ≤ n := le_of_not_gt fun hc => h (outside n v hc)
  rw [inside] at hv
  unfold recorded
  omega

theorem address (n : ℕ) (v : Vertex) (d : Dir) (h : recorded n v) :
    0 ≤ 8 * offset n v d ∧ 8 * offset n v d + 7 < 73671600 := by
  unfold offset
  unfold recorded at h
  omega

theorem unique_address (n m : ℕ) (v w : Vertex) (d e : Dir)
    (hv : recorded n v) (hw : recorded m w) (h : offset n v d = offset m w e) :
    n = m ∧ v = w ∧ d = e := by
  unfold offset at h
  unfold recorded at hv hw
  have hd : d.val = e.val := by omega
  have hx : v.1 = w.1 := by omega
  have hy : v.2 = w.2 := by omega
  exact ⟨by omega, Prod.ext hx hy, Fin.ext hd⟩

/-! Clock of the changing frames. Video lead-in and final hold are separate. -/
def seconds (k : ℕ) : ℚ := ((k : ℚ) / 1152)^2 / 5

def marker (k : ℕ) : ℚ := (k : ℚ) / 16

theorem clock_calibration (k : ℕ) :
    seconds k = (marker k / 72)^2 / 5 := by
  unfold seconds marker
  ring

theorem clock_delta (k : ℕ) :
    seconds (k+1) - seconds k = (2*(k:ℚ)+1)/6635520 := by
  unfold seconds
  push_cast
  ring

theorem clock_increasing : StrictMono seconds := by
  apply strictMono_nat_of_lt_succ
  intro k
  apply sub_pos.mp
  rw [clock_delta]
  exact div_pos (by have h : 0 ≤ (k:ℚ) := Nat.cast_nonneg _; linarith) (by norm_num)

theorem endpoints : seconds 0 = 0 ∧ seconds 1152 = 1/5 ∧
    marker 0 = 0 ∧ marker 1152 = 72 ∧ (1152:ℚ)/24 = 48 := by
  norm_num [seconds, marker]

theorem reaches (n : ℕ) : marker (n * 16) = n := by
  simp [marker]

theorem front_increment (k : ℕ) : marker (k+1) - marker k = 1/16 := by
  simp [marker]
  ring

/-- Seven decimal digits as in the integer part of Plate.timeText. -/
def digits (k : ℕ) : ℕ := (k*k*2000000+663552)/1327104

theorem digits_increasing : StrictMono digits := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold digits
  simp only [add_mul, mul_add, one_mul, mul_one]
  omega

theorem display_endpoints : digits 0 = 0 ∧ digits 1152 = 2000000 := by decide

theorem display_accuracy (k : ℕ) :
    |(digits k : ℚ)/10000000 - seconds k| ≤ 1/20000000 := by
  have first : digits k * 1327104 ≤ k*k*2000000+663552 := by unfold digits; omega
  have second : k*k*2000000 ≤ digits k * 1327104 + 663552 := by unfold digits; omega
  have lo : (digits k : ℚ) * 1327104 ≤ (k : ℚ)*k*2000000+663552 := by
    exact_mod_cast first
  have hi : (k : ℚ)*k*2000000 ≤ (digits k : ℚ) * 1327104 + 663552 := by
    exact_mod_cast second
  rw [abs_le, seconds]
  constructor <;> linarith only [lo, hi]

theorem frame_window (k : ℕ) (h : k ≤ 1152) :
    k / 16 ≤ 72 ∧ (k / 16 = 72 ↔ k = 1152) ∧
      marker k = ((k / 16 : ℕ) : ℚ) + ((k % 16 : ℕ) : ℚ) / 16 := by
  refine ⟨by omega, by omega, ?_⟩
  have hn : k = k/16*16 + k%16 := by omega
  have hq : (k : ℚ) = ((k/16 : ℕ) : ℚ)*16 + ((k%16 : ℕ) : ℚ) := by exact_mod_cast hn
  unfold marker
  linarith only [hq]

#print axioms inside
#print axioms edge_radius
#print axioms one_step
#print axioms silent_coin
#print axioms outside
#print axioms corner_succ
#print axioms corner_radius
#print axioms projection_bound
#print axioms projection_sub
#print axioms projection_corner
#print axioms projection_other
#print axioms corner_other
#print axioms corner_trace
#print axioms flip_ne
#print axioms tip
#print axioms sharp
#print axioms inward
#print axioms path_bound
#print axioms geodesic
#print axioms first_arrival
#print axioms outside_trace
#print axioms full_front
#print axioms side_bounds
#print axioms side_touched
#print axioms side_sub
#print axioms side_other
#print axioms two_terms
#print axioms front_upper
#print axioms faint_edge
#print axioms frontier_port
#print axioms all_ports_faint
#print axioms face_side
#print axioms adjacent_ne
#print axioms side_recursion
#print axioms pascal
#print axioms integer_pascal
#print axioms port_wave
#print axioms port_scaled
#print axioms port_sum
#print axioms no_loss
#print axioms cropped_exact
#print axioms cropped_short
#print axioms radius72
#print axioms sparse_exact
#print axioms both_donor_sets
#print axioms live_recorded
#print axioms address
#print axioms unique_address
#print axioms clock_calibration
#print axioms clock_delta
#print axioms clock_increasing
#print axioms endpoints
#print axioms reaches
#print axioms front_increment
#print axioms digits_increasing
#print axioms display_endpoints
#print axioms display_accuracy
#print axioms frame_window
end Echo.Horizon
