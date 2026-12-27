import proof.Cubic

/-!
# ECHO IV postmortem · an alternative integer-line walk

The independent evolution below uses the same scattering rule and a
single integer address. Geometry enters through the step lengths. All
comparisons are about exact signed states at discrete integer hops.
-/

noncomputable section
namespace Echo.Fold
open Echo.Cubic

/-- A port-labelled, undirected line walk with three jump lengths. -/
def jump (d : Dir) : ℤ :=
  match d.val with
  | 0 => 1
  | 1 => 75
  | 2 => 5625
  | 3 => -1
  | 4 => -75
  | _ => -5625

theorem jump_reverse : ∀ d, jump (flipDir d) = -jump d := by decide

abbrev Wire := ℤ → Fan

def pulse (i : ℤ) (_ : Dir) : ℝ := if i = 0 then 1 else 0

def advance (A : Wire) (i : ℤ) (d : Dir) : ℝ := coin (A (i - jump d)) d

def line : ℕ → Wire
  | 0 => pulse
  | n+1 => advance (line n)

/-- The readout map plays no role in the evolution above. -/
def P (v : Vertex) : ℤ := v.1 + 75*v.2.1 + 5625*v.2.2

theorem P_add (v w : Vertex) : P (v+w) = P v + P w := by
  simp only [P, Prod.fst_add, Prod.snd_add]
  ring

theorem P_sub (v w : Vertex) : P (v-w) = P v - P w := by
  simp only [P, Prod.fst_sub, Prod.snd_sub]
  ring

theorem P_edge : ∀ d, P (edge d) = jump d := by decide

theorem P_step (v : Vertex) (d : Dir) : P (v + edge d) = P v + jump d := by
  rw [P_add, P_edge]

def inBox (v : Vertex) : Prop :=
  v.1.natAbs ≤ 37 ∧ v.2.1.natAbs ≤ 37 ∧ v.2.2.natAbs ≤ 37

theorem ball_box (v : Vertex) (h : radius v ≤ 37) : inBox v := by
  unfold inBox
  unfold radius at h
  omega

theorem injective_box {v w : Vertex} (hv : inBox v) (hw : inBox w) (hp : P v = P w) :
    v = w := by
  unfold inBox at hv hw
  unfold P at hp
  have hz : v.2.2 = w.2.2 := by omega
  have hy : v.2.1 = w.2.1 := by omega
  have hx : v.1 = w.1 := by omega
  exact Prod.ext hx (Prod.ext hy hz)

theorem injective_ball {v w : Vertex} (hv : radius v ≤ 37) (hw : radius w ≤ 37)
    (hp : P v = P w) : v = w :=
  injective_box (ball_box _ hv) (ball_box _ hw) hp

/-- Every nonzero line site has a lift within the hop budget. This holds
even after the encoding ceases to be one-to-one. -/
theorem lift_live (n : ℕ) (i : ℤ) (h : line n i ≠ 0) :
    ∃ v, radius v ≤ n ∧ P v = i := by
  induction n generalizing i with
  | zero =>
    have hi : i = 0 := by
      by_contra hc
      apply h
      funext d
      exact if_neg hc
    exact ⟨0, le_rfl, hi.symm⟩
  | succ n ih =>
    by_contra! hall
    apply h
    funext d
    have hs : line n (i - jump d) = 0 := by
      by_contra hn
      obtain ⟨u,hu,he⟩ := ih _ hn
      exact hall _ (one_step hu d) (by rw [P_step, he, sub_add_cancel])
    change coin (line n (i - jump d)) d = 0
    rw [hs, silent_coin]

/-- Equality holds separately
for all six signed ports, including silent sites in the entire box. -/
theorem equality (n : ℕ) (hn : n ≤ 37) (v : Vertex) (hv : inBox v) :
    line n (P v) = state n v := by
  classical
  induction n generalizing v with
  | zero =>
    have iff0 : P v = 0 ↔ v = 0 :=
      ⟨fun h => injective_box hv (show inBox 0 by unfold inBox; decide) h, by rintro rfl; rfl⟩
    funext d
    change (if P v = 0 then (1:ℝ) else 0) = (if v = 0 then 1 else 0)
    simp only [iff0]
  | succ n ih =>
    funext d
    change coin (line n (P v - jump d)) d = coin (state n (v - edge d)) d
    by_cases hu : radius (v - edge d) ≤ n
    · rw [← P_edge d, ← P_sub, ih (by omega) _ (ball_box _ (by omega))]
    · have hz : line n (P v - jump d) = 0 := by
        by_contra hc
        obtain ⟨w,hw,he⟩ := lift_live _ _ hc
        have hr : radius (w + edge d) ≤ 37 := le_trans (one_step hw d) hn
        have hg : w + edge d = v :=
          injective_box (ball_box _ hr) hv (by rw [P_step, he, sub_add_cancel])
        apply hu
        rw [← hg, add_sub_cancel_right]
        exact hw
      rw [hz, outside n _ (by omega)]

theorem flagship (n : ℕ) (hn : n ≤ 36) (v : Vertex) (hv : recorded n v) :
    line n (P v) = state n v := by
  apply equality n (by omega)
  unfold recorded at hv
  unfold inBox
  omega

theorem support_iff (n : ℕ) (hn : n ≤ 37) (i : ℤ) :
    line n i ≠ 0 ↔ ∃ v, radius v ≤ n ∧ P v = i ∧ state n v ≠ 0 := by
  constructor
  · intro hi
    obtain ⟨v,hv,he⟩ := lift_live _ _ hi
    refine ⟨v,hv,he,?_⟩
    rw [← equality n hn v (ball_box _ (by omega)), he]
    exact hi
  · rintro ⟨v,hv,rfl,ha⟩
    rw [equality n hn v (ball_box _ (by omega))]
    exact ha

/-- The spare layer allows checking every labelled adjacency of the
recorded box, including sites beyond the active octahedron. -/
theorem spare_layer (n : ℕ) (v : Vertex) (hv : recorded n v) (d : Dir) :
    inBox (v + edge d) := by
  have he := edge_radius d
  have hx := Int.natAbs_add_le v.1 (edge d).1
  have hy := Int.natAbs_add_le v.2.1 (edge d).2.1
  have hz := Int.natAbs_add_le v.2.2 (edge d).2.2
  unfold radius at he
  unfold recorded at hv
  simp only [inBox, Prod.fst_add, Prod.snd_add]
  omega

theorem local_adjacency (n : ℕ) (v w : Vertex) (d : Dir) (hv : recorded n v)
    (hw : inBox w) : P w = P v + jump d ↔ w = v + edge d := by
  rw [← P_step]
  exact ⟨injective_box hw (spare_layer n v hv d), congrArg P⟩

/-- A fixed decoder applies the same finite aperture to every hop. -/
def decode (L : Wire) (v : Vertex) : Fan :=
  if radius v ≤ 37 then L (P v) else 0

theorem full_field (n : ℕ) (hn : n ≤ 37) : decode (line n) = state n := by
  funext v
  unfold decode
  split
  · rename_i h
    exact equality n hn v (ball_box _ h)
  · exact (outside _ _ (by omega)).symm

/-- Any deterministic observation of the decoded 37-frame history
agrees, even if it inspects different coordinates at different times. -/
theorem observed_history {α : Type} (measure : (Fin 37 → Field) → α) :
    measure (fun k => decode (line k.val)) = measure (fun k => state k.val) := by
  apply congrArg measure
  funext k
  exact full_field _ (Nat.le_of_lt k.isLt)

/-- Every nonzero kernel displacement costs at least 76 cubic steps. -/
theorem least_relation (v : Vertex) (h : P v = 0) (hne : v ≠ 0) :
    76 ≤ radius v := by
  by_contra! hs
  unfold radius at hs
  unfold P at h
  have hz : v.2.2 = 0 := by omega
  have hy : v.2.1 = 0 := by omega
  apply hne
  exact Prod.ext (show v.1 = 0 by omega) (Prod.ext hy hz)

theorem relation_witness : P (75,-1,0) = 0 ∧ radius (75,-1,0) = 76 := by decide

/-- First collision of two distinct reached sites. -/
def east : Vertex := (38,0,0)
def west : Vertex := (-37,1,0)

theorem collision : east ≠ west ∧ radius east = 38 ∧ radius west = 38 ∧
    P east = 38 ∧ P west = 38 := by decide

theorem both_reached : 0 < trace 38 east ∧ 0 < trace 38 west := by
  constructor
  · exact lt_of_lt_of_le (pow_pos (by norm_num) _) (full_front 37 east (by decide))
  · exact lt_of_lt_of_le (pow_pos (by norm_num) _) (full_front 37 west (by decide))

theorem opposing_readings : state 38 east 0 = (1/3 : ℝ)^37 ∧ state 38 west 0 = 0 := by
  constructor
  · exact tip 37 0
  · change coin (state 37 (west - edge 0)) 0 = 0
    rw [outside 37 _ (by decide), silent_coin]

theorem no_shared_reading (A : Wire) :
    ¬ ∀ v, radius v ≤ 38 → A (P v) = state 38 v := by
  intro h
  have he := h east (by decide)
  have hw := h west (by decide)
  rw [show P east = P west by decide, hw] at he
  have hc := congrFun he 0
  rw [opposing_readings.1, opposing_readings.2] at hc
  exact (pow_ne_zero 37 (by norm_num : (1:ℝ)/3 ≠ 0)) hc.symm

/-- Preserve all ports from the same predecessor if its code is unique.
This also applies to the two endpoint readings involved in the collision. -/
theorem last_push (u : Vertex) (hu : radius u ≤ 37) (d : Dir) :
    line 38 (P (u + edge d)) d = state 38 (u + edge d) d := by
  rw [P_step]
  change coin (line 37 (P u + jump d - jump d)) d = step (state 37) (u + edge d) d
  rw [add_sub_cancel_right, equality 37 (by decide) u (ball_box _ hu), pushed]

theorem actual_disagreement :
    line 38 (P west) 0 = (1/3 : ℝ)^37 ∧ state 38 west 0 = 0 := by
  have h : line 38 (P east) 0 = state 38 east 0 :=
    last_push (37,0,0) (by decide) 0
  rw [show P east = P west by decide, opposing_readings.1] at h
  exact ⟨h, opposing_readings.2⟩

/-- A single address can store an entire fan, but the decoding of fixed
port readings cannot separate these two live states. -/
theorem sharp_window (r : ℕ) :
    (∀ n, n ≤ r → ∀ v, radius v ≤ n → line n (P v) = state n v) ↔ r ≤ 37 := by
  constructor
  · intro h
    by_contra! hbad
    exact no_shared_reading _ (h 38 (by omega))
  · intro hr n hn v hv
    exact equality _ (by omega) _ (ball_box _ (by omega))

/-- The alternate law is reversible with no reference to the cubic field. -/
def retreat (A : Wire) (i : ℤ) : Fan := coin fun d => A (i + jump d) d

theorem retreat_advance (A : Wire) : retreat (advance A) = A := by
  funext i
  simp [retreat, advance]

theorem advance_retreat (A : Wire) : advance (retreat A) = A := by
  funext i d
  simp [retreat, advance]

/-! The same line evolution equals the pushforward for all times. Each
infinite sum below has finite support inside the current cubic ball. -/

def fibre (n : ℕ) (i : ℤ) (v : Vertex) : Fan :=
  if P v = i then state n v else 0

def packed (n : ℕ) (i : ℤ) (d : Dir) : ℝ := ∑' v, fibre n i v d

theorem fibre_outside (n : ℕ) (i : ℤ) (v : Vertex) (hv : n < radius v) : fibre n i v = 0 := by
  simp [fibre, outside n v hv]

theorem fibre_coin (n : ℕ) (i : ℤ) (d : Dir) :
    coin (packed n i) d = ∑' v, coin (fibre n i v) d := by
  have hs (e : Dir) := finite_frame _ n (fibre_outside n i) e
  have ht : Summable (fun v => (∑ e, fibre n i v e) / 3) := by
    let b : Field := fun v _ => (∑ e, fibre n i v e) / 3
    have hb : ∀ v, n < radius v → b v = 0 := by
      intro v hv
      funext e
      simp [b, fibre_outside n i v hv]
    exact finite_frame _ n hb 0
  have he := Summable.tsum_finsetSum (s := Finset.univ)
    (f := fun e v => fibre n i v e) (fun e _ => hs e)
  simp only [coin_rule, packed]
  rw [ht.tsum_sub (hs (flipDir d)), tsum_div_const, he]

theorem packed_step (n : ℕ) : advance (packed n) = packed (n+1) := by
  funext i d
  rw [advance, fibre_coin, packed]
  have hh (v : Vertex) : coin (fibre n (i - jump d) v) d =
      fibre (n+1) i (v + edge d) d := by
    unfold fibre
    simp only [P_step, eq_sub_iff_add_eq]
    by_cases ht : P v + jump d = i
    · rw [if_pos ht, if_pos ht]
      exact (pushed (state n) v d).symm
    · rw [if_neg ht, if_neg ht]
      exact silent_coin d
  simp_rw [hh]
  exact (Equiv.addRight (edge d)).tsum_eq fun v => fibre (n+1) i v d

theorem line_pushforward (n : ℕ) : line n = packed n := by
  induction n with
  | zero =>
    funext i d
    rw [packed, tsum_eq_single (0 : Vertex)]
    · by_cases h : i = 0
      · subst i
        simp [line, pulse, fibre, P, state, run, start]
      · have ht : P 0 ≠ i := Ne.symm h
        simp [line, pulse, fibre, h, ht]
    · intro v hv
      unfold fibre
      split <;> simp [state, run, start, hv]
  | succ n ih => rw [line, ih, packed_step]

/-! A finite counting obstruction to any adjacency-preserving embedding,
even when the port labels may be changed independently at every site. -/

def respectsEdges (f : Vertex → ℤ) : Prop :=
  ∀ v d, ∃ e, f (v + edge d) = f v + jump e

theorem projects_edges : respectsEdges P := fun v d => ⟨d, P_step v d⟩

theorem jump_bound : ∀ d, -5625 ≤ jump d ∧ jump d ≤ 5625 := by decide

theorem image_bound {f : Vertex → ℤ} (hf : respectsEdges f) (n : ℕ)
    (v : Vertex) (hv : path n v) : (f v - f 0).natAbs ≤ 5625*n := by
  induction n generalizing v with
  | zero =>
    rw [path] at hv
    subst v
    simp
  | succ n ih =>
    rw [path] at hv
    obtain ⟨d,hd⟩ := hv
    have hp := ih _ hd
    obtain ⟨e,he⟩ := hf (v-edge d) d
    rw [sub_add_cancel] at he
    have hb := jump_bound e
    omega

set_option maxRecDepth 4096 in
theorem no_global_embedding (f : Vertex → ℤ) (hf : respectsEdges f) :
    ¬ Function.Injective f := by
  intro inj
  let interval := Finset.Icc (f 0 - 1687500) (f 0 + 1687500)
  have mem : ∀ v ∈ frameBox 100, f v ∈ interval := by
    intro v hv
    have hr : radius v ≤ 300 := by
      simp only [frameBox, Finset.mem_product, Finset.mem_Icc] at hv
      unfold radius
      omega
    have hb := image_bound hf _ _ (first_arrival v).1
    unfold interval
    rw [Finset.mem_Icc]
    omega
  have hc := Finset.card_le_card_of_injOn f mem inj.injOn
  have size : (frameBox 100).card = 8120601 := by
    simp only [frameBox, Finset.card_product, Int.card_Icc]
    decide
  have small : interval.card = 3375001 := by
    unfold interval
    rw [Int.card_Icc]
    omega
  rw [size, small] at hc
  exact (by decide : ¬ 8120601 ≤ 3375001) hc

/-- The whole interfering pair can be recovered analytically. -/
theorem preimages38 (v : Vertex) (hr : radius v ≤ 38) (hp : P v = 38) :
    v = east ∨ v = west := by
  unfold radius at hr
  unfold P at hp
  have hz : v.2.2 = 0 := by omega
  have hy : v.2.1 = 0 ∨ v.2.1 = 1 := by omega
  rcases hy with ha|ha
  · left
    exact Prod.ext (show v.1 = 38 by omega) (Prod.ext ha hz)
  · right
    exact Prod.ext (show v.1 = -37 by omega) (Prod.ext ha hz)

theorem folded_pair : line 38 38 = state 38 east + state 38 west := by
  funext d
  rw [line_pushforward, packed, tsum_eq_sum (s := {east, west})]
  · rw [Finset.sum_pair collision.1]
    simp only [fibre, collision.2.2.2.1, collision.2.2.2.2, if_true, Pi.add_apply]
  · intro v hv
    by_cases h : 38 < radius v
    · rw [fibre_outside _ _ _ h]
      rfl
    · have ne : P v ≠ 38 := by
        intro hp
        apply hv
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          preimages38 _ (by omega) hp
      rw [fibre, if_neg ne]
      rfl

theorem east_exact : exactTrace 38 east = 3 := by
  apply mul_left_cancel₀ (show (multiplicityDenominator east : ℤ) ≠ 0 by decide)
  rw [multinomial 37 east (by decide)]
  decide

theorem west_exact : exactTrace 38 west = 114 := by
  apply mul_left_cancel₀ (show (multiplicityDenominator west : ℤ) ≠ 0 by decide)
  rw [multinomial 37 west (by decide)]
  decide

theorem folded_trace : charge (line 38 38) = 117 / (3:ℝ)^38 := by
  rw [folded_pair, charge]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  change trace 38 east + trace 38 west = _
  rw [exact_reading, exact_reading, east_exact, west_exact]
  norm_num

theorem no_scalar_readout (q : ℤ → ℝ) :
    ¬ ∀ v, radius v ≤ 38 → q (P v) = trace 38 v := by
  intro h
  have he := h east (by decide)
  have hw := h west (by decide)
  rw [show P east = P west by decide, hw] at he
  rw [exact_reading, exact_reading, east_exact, west_exact] at he
  norm_num at he

#print axioms jump_reverse
#print axioms P_add
#print axioms P_sub
#print axioms P_edge
#print axioms P_step
#print axioms ball_box
#print axioms injective_box
#print axioms injective_ball
#print axioms lift_live
#print axioms equality
#print axioms flagship
#print axioms support_iff
#print axioms spare_layer
#print axioms local_adjacency
#print axioms full_field
#print axioms observed_history
#print axioms least_relation
#print axioms relation_witness
#print axioms collision
#print axioms both_reached
#print axioms opposing_readings
#print axioms no_shared_reading
#print axioms last_push
#print axioms actual_disagreement
#print axioms sharp_window
#print axioms retreat_advance
#print axioms advance_retreat
#print axioms fibre_outside
#print axioms fibre_coin
#print axioms packed_step
#print axioms line_pushforward
#print axioms projects_edges
#print axioms jump_bound
#print axioms image_bound
#print axioms no_global_embedding
#print axioms preimages38
#print axioms folded_pair
#print axioms east_exact
#print axioms west_exact
#print axioms folded_trace
#print axioms no_scalar_readout
end Echo.Fold
