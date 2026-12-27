import Echo.History
import Echo.Exact
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Colex

/-!
# ECHO: a packed time slot can serve as an address

Stage i routes one child immediately and the other after d i slots. The
same delay is used at every fork of that stage. A path is the set of stages
at which it took the delayed child. A slot is a synchronized frame, not
a sample of an eternal periodic trace. No geometric locations occur here.
-/

namespace Echo.Delays

open Finset

abbrev Schedule (n : ℕ) := Fin n → ℕ
abbrev Path (n : ℕ) := Finset (Fin n)

variable {n k : ℕ} {d : Schedule n} {s t : Path n} {i : Fin n}

def arrival (d : Schedule n) (s : Path n) : ℕ := ∑ i ∈ s, d i

@[simp] theorem empty_time (d : Schedule n) : arrival d ∅ = 0 := by simp [arrival]

@[simp] theorem one_time (d : Schedule n) (i : Fin n) : arrival d {i} = d i := by
  simp [arrival]

theorem insert_time (hi : i ∉ s) : arrival d (insert i s) = d i + arrival d s :=
  sum_insert hi

theorem time_mono (h : s ⊆ t) : arrival d s ≤ arrival d t :=
  sum_le_sum_of_subset h

theorem stage_le (hi : i ∈ s) : d i ≤ arrival d s := by
  simpa using (time_mono (d := d) (singleton_subset_iff.mpr hi))

/-- Demand even less than a bijection. Every in-range slot has some path. -/
def Gapless (d : Schedule n) : Prop :=
  ∀ j : Fin (2 ^ n), ∃ s : Path n, arrival d s = j.val

def Packed (d : Schedule n) : Prop :=
  Gapless d ∧ Function.Injective (arrival d) ∧ ∀ s, arrival d s < 2 ^ n

def Binary (d : Schedule n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ j, d (σ j) = 2 ^ j.val

/-- There are exactly as many paths as target slots, including at depth zero. -/
theorem gapless_packed (h : Gapless d) : Packed d := by
  let f : Fin (2 ^ n) → Path n := fun j => Classical.choose (h j)
  have spec : ∀ j, arrival d (f j) = j.val := fun j => Classical.choose_spec (h j)
  have inj : Function.Injective f := by
    intro j l he
    apply Fin.ext
    rw [← spec j, ← spec l, he]
  have onto : Function.Surjective f := by
    apply ((Fintype.bijective_iff_injective_and_card f).mpr ?_).2
    exact ⟨inj, by simp [Path, Fintype.card_finset]⟩
  refine ⟨h, ?_, ?_⟩
  · intro s t
    obtain ⟨j, rfl⟩ := onto s
    obtain ⟨l, rfl⟩ := onto t
    rw [spec, spec]
    exact fun he => congrArg f (Fin.ext he)
  · intro s
    obtain ⟨j, rfl⟩ := onto s
    rw [spec]
    exact j.isLt

/-- The currently selected stages already fill their initial interval. -/
private structure Block (d : Schedule n) (k : ℕ) (s : Path n) : Prop where
  size : arrival d s + 1 = 2 ^ k
  cover : ∀ a < 2 ^ k, ∃ t ⊆ s, arrival d t = a

private theorem initial (d : Schedule n) : Block d 0 ∅ := by
  refine ⟨by simp, ?_⟩
  intro a ha
  simp at ha
  exact ⟨∅, Subset.refl _, by simp [ha]⟩

/-- Append a translated copy of the interval, starting at its first gap. -/
private theorem extend (b : Block d k s) (hi : d i = 2 ^ k) :
    Block d (k + 1) (insert i s) := by
  have bound := b.size
  have outside : i ∉ s := by
    intro h
    have small := stage_le (d := d) h
    omega
  constructor
  · rw [insert_time outside, hi, pow_succ]
    omega
  · intro a ha
    rw [pow_succ] at ha
    by_cases small : a < 2 ^ k
    · obtain ⟨t, ht, h⟩ := b.cover a small
      exact ⟨t, Subset.trans ht (subset_insert i s), h⟩
    · obtain ⟨t, ht, h⟩ := b.cover (a - 2 ^ k) (by omega)
      refine ⟨insert i t, insert_subset_insert i ht, ?_⟩
      rw [insert_time (fun h => outside (ht h)), hi, h]
      omega

/-- A path to the first missing time needs an outside stage. Its delay is
at most that time. Anything smaller repeats a slot of the old block. -/
private theorem forced (h : Gapless d) (hk : k < n) (b : Block d k s) :
    ∃ i, d i = 2 ^ k := by
  obtain ⟨t, ht⟩ := h ⟨2 ^ k, Nat.pow_lt_pow_right (by decide) hk⟩
  change arrival d t = 2 ^ k at ht
  have outside : ¬ t ⊆ s := by
    intro sub
    have small := time_mono (d := d) sub
    have bound := b.size
    omega
  obtain ⟨i, hi, out⟩ := not_subset.mp outside
  refine ⟨i, le_antisymm ((stage_le hi).trans_eq ht) (le_of_not_gt ?_)⟩
  intro small
  obtain ⟨u, hu, hu'⟩ := b.cover (d i) small
  have he : u = {i} := (gapless_packed h).2.1 (by rw [hu', one_time])
  exact out (hu (by simp [he]))

private theorem build (h : Gapless d) (hk : k ≤ n) : ∃ s, Block d k s := by
  induction k with
  | zero => exact ⟨∅, initial d⟩
  | succ k ih =>
    obtain ⟨s, b⟩ := ih (by omega)
    obtain ⟨i, hi⟩ := forced h hk b
    exact ⟨insert i s, extend b hi⟩

theorem gapless_binary (h : Gapless d) : Binary d := by
  have occurs : ∀ j : Fin n, ∃ i, d i = 2 ^ j.val := by
    intro j
    obtain ⟨s, b⟩ := build h j.isLt.le
    exact forced h j.isLt b
  let f : Fin n → Fin n := fun j => Classical.choose (occurs j)
  have spec : ∀ j, d (f j) = 2 ^ j.val := fun j => Classical.choose_spec (occurs j)
  have inj : Function.Injective f := by
    intro j l he
    apply Fin.ext
    apply Nat.pow_right_injective (le_refl 2)
    change 2 ^ j.val = 2 ^ l.val
    rw [← spec j, ← spec l, he]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), spec⟩

theorem binary_gapless (h : Binary d) : Gapless d := by
  obtain ⟨σ, spec⟩ := h
  have blocks : ∀ j ≤ n, ∃ s, Block d j s := by
    intro j hj
    induction j with
    | zero => exact ⟨∅, initial d⟩
    | succ j ih =>
      obtain ⟨s, b⟩ := ih (by omega)
      exact ⟨_, extend b (spec ⟨j, hj⟩)⟩
  obtain ⟨s, b⟩ := blocks n (le_refl _)
  intro j
  obtain ⟨t, _, ht⟩ := b.cover j.val j.isLt
  exact ⟨t, ht⟩

/-- Complete classification, with no assumption on the order of stages.
Allowing zero candidate delays does not enlarge the successful family. -/
theorem schedule_iff (d : Schedule n) : Packed d ↔ Binary d :=
  ⟨fun h => gapless_binary h.1, fun h => gapless_packed (binary_gapless h)⟩

theorem slot_total (h : Gapless d) : arrival d univ + 1 = 2 ^ n := by
  have pos : 0 < (2 : ℕ) ^ n := Nat.pow_pos (by decide)
  obtain ⟨s, hs⟩ := h ⟨2 ^ n - 1, by omega⟩
  change arrival d s = 2 ^ n - 1 at hs
  have max := time_mono (d := d) (subset_univ s)
  have bound := (gapless_packed h).2.2 univ
  omega

/-- Decode the occupied binary positions of the clock value and undo the
stage permutation. No per-pulse address field is read. -/
def decode (σ : Equiv.Perm (Fin n)) (a : ℕ) : Path n :=
  univ.filter fun i => (σ.symm i).val ∈ a.bitIndices.toFinset

theorem arrival_bits (σ : Equiv.Perm (Fin n))
    (spec : ∀ j, d (σ j) = 2 ^ j.val) (s : Path n) :
    (arrival d s).bitIndices.toFinset = s.image (fun i => (σ.symm i).val) := by
  let rank : Fin n → ℕ := fun i => (σ.symm i).val
  have inj : Function.Injective rank :=
    fun _ _ he => σ.symm.injective (Fin.ext he)
  have hs : arrival d s = ∑ k ∈ s.image rank, (2 : ℕ) ^ k := by
    rw [sum_image inj.injOn, arrival]
    apply sum_congr rfl
    intro i _
    simpa [rank] using spec (σ.symm i)
  rw [hs]
  exact toFinset_bitIndices_twoPowSum (s.image rank)

theorem decode_arrival (σ : Equiv.Perm (Fin n))
    (spec : ∀ j, d (σ j) = 2 ^ j.val) (s : Path n) :
    decode σ (arrival d s) = s := by
  have inj : Function.Injective (fun i => (σ.symm i).val) :=
    fun _ _ he => σ.symm.injective (Fin.ext he)
  rw [decode, arrival_bits σ spec]
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨j, hj, e⟩
    exact inj e ▸ hj
  · intro hi
    exact ⟨i, hi, rfl⟩

theorem arrival_decode (σ : Equiv.Perm (Fin n))
    (spec : ∀ j, d (σ j) = 2 ^ j.val) (a : Fin (2 ^ n)) :
    arrival d (decode σ a.val) = a.val := by
  obtain ⟨s, hs⟩ := binary_gapless (d := d) ⟨σ, spec⟩ a
  rw [← hs, decode_arrival σ spec]

/-- Dropping the common-delay assumption changes the answer. At depth
two use a root delay of one. The next delay is one or three, depending
on the child. The four ordered times are 0, 3, 1, 2. -/
def switched (a b : Bool) : ℕ :=
  (if a then 1 else 0) + (if b then (if a then 1 else 3) else 0)

theorem switched_counterexample :
    (∀ a b, switched a b < 4) ∧
    (∀ a b c e, switched a b = switched c e → a = c ∧ b = e) ∧
    (∀ j : Fin 4, ∃ a b, switched a b = j.val) ∧
    ¬ ∃ x y : ℕ, ∀ a b, switched a b = (if a then x else 0) + (if b then y else 0) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨x, y, he⟩
  have hx := he true false
  have hy := he false true
  have hxy := he true true
  simp [switched] at hx hy hxy
  omega

/-! ## Causal pairing and latency

The reverse circuit processes the stages in reverse order. At a recovered
stage the previously undelayed path now waits. The set R indicates stages
already processed. Matched siblings are mixed at the time they coincide.
-/

def aligned (d : Schedule n) (R s : Path n) : ℕ :=
  arrival d s + arrival d (R \ s)

theorem aligned_time (d : Schedule n) (R s : Path n) :
    aligned d R s = arrival d (s ∪ R) := by
  have dis : Disjoint s (R \ s) := by
    rw [disjoint_left]
    exact fun _ hs hr => (mem_sdiff.mp hr).2 hs
  have eq : s ∪ (R \ s) = s ∪ R := by
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  unfold aligned arrival
  rw [← sum_union dis, eq]

/-- Only paths agreeing outside the recovered stages coincide. -/
theorem coincide_iff (h : Gapless d) (R s t : Path n) :
    aligned d R s = aligned d R t ↔ s \ R = t \ R := by
  rw [aligned_time, aligned_time, (gapless_packed h).2.1.eq_iff]
  constructor <;> intro he <;> ext i
  · have hi := Finset.ext_iff.mp he i
    by_cases hr : i ∈ R
    · simp [hr]
    · simpa [hr] using hi
  · have hi := Finset.ext_iff.mp he i
    by_cases hr : i ∈ R
    · simp [hr]
    · simpa [hr] using hi

/-- For a fresh reverse gate the early child waits d i slots, the late
child waits zero. Both reach exactly the same processing time. -/
theorem pair_time (d : Schedule n) (R s : Path n) (i : Fin n)
    (fresh : i ∉ R) (early : i ∉ s) :
    aligned d (insert i R) s = aligned d R s + d i ∧
    aligned d (insert i R) (insert i s) = aligned d R (insert i s) ∧
    aligned d (insert i R) s = aligned d (insert i R) (insert i s) := by
  have ho : i ∉ s ∪ R := by simp [fresh, early]
  have e1 : s ∪ insert i R = insert i (s ∪ R) := by
    ext j
    by_cases he : j = i <;> simp [he]
  have e2 : insert i s ∪ insert i R = insert i (s ∪ R) := by
    ext j
    by_cases he : j = i <;> simp [he]
  have e3 : insert i s ∪ R = insert i (s ∪ R) := by
    ext j
    by_cases he : j = i <;> simp [he]
  simp only [aligned_time, e1, e2, e3, insert_time ho, add_comm]
  simp

theorem common_time (h : Gapless d) (s : Path n) :
    arrival d s + arrival d (univ \ s) = 2 ^ n - 1 := by
  have total := slot_total h
  change aligned d univ s = _
  have hu : s ∪ (univ : Path n) = univ := by ext; simp
  rw [aligned_time, hu]
  omega

/-- Every nonnegative schedule reaching a common instant is this complement
plus a path-independent slack. This is a slot bound, ignoring gate time. -/
theorem optimal (h : Gapless d) (q : Path n → ℕ) (T : ℕ)
    (finish : ∀ s, arrival d s + q s = T) :
    2 ^ n - 1 ≤ T ∧ ∀ s, q s = arrival d (univ \ s) + (T - (2 ^ n - 1)) := by
  have bound : 2 ^ n - 1 ≤ T := by
    have h1 := slot_total h
    have h2 := finish univ
    omega
  refine ⟨bound, fun s => ?_⟩
  have h1 := common_time h s
  have h2 := finish s
  omega

/-! ## Temporal neighbors and Hamming neighbors -/

def word (s : Path n) : History.Word n := fun i => decide (i ∈ s)

def toggle (i : Fin n) (s : Path n) : Path n :=
  if i ∈ s then s.erase i else insert i s

theorem toggle_inverse (i : Fin n) : Function.Involutive (toggle i) := by
  intro s
  by_cases hi : i ∈ s <;> simp [toggle, hi]

theorem toggle_neighbor (i : Fin n) (s : Path n) :
    hammingDist (word s) (word (toggle i s)) = 1 := by
  rw [hammingDist, card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  by_cases hi : i ∈ s <;> by_cases hj : j = i <;> simp [word, toggle, hi, hj]

theorem neighbor_bound (h : Gapless d)
    (near : hammingDist (word s) (word t) ≤ 1) :
    arrival d t ≤ arrival d s + 2 ^ (n - 1) := by
  by_cases sub : t ⊆ s
  · exact (time_mono sub).trans (Nat.le_add_right _ _)
  obtain ⟨i, hi, out⟩ := not_subset.mp sub
  have incl : t ⊆ insert i s := by
    intro j hj
    by_cases hs : j ∈ s
    · exact mem_insert_of_mem hs
    · have eq := (History.local_iff _ _).mpr near j i
        (by simp [word, hj, hs]) (by simp [word, hi, out])
      simp [eq]
  obtain ⟨σ, spec⟩ := gapless_binary h
  obtain ⟨j, hj⟩ := σ.surjective i
  have bound : d i ≤ 2 ^ (n - 1) := by
    rw [← hj, spec]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (time_mono incl).trans
  rw [insert_time out, add_comm]
  exact Nat.add_le_add_left bound _

theorem complementary_bits (s : Path n) :
    hammingDist (word (univ \ s)) (word s) = n := by
  have h : word (univ \ s) = History.flipAll (word s) := by
    funext i
    by_cases hi : i ∈ s <;> simp [word, History.flipAll, hi]
  rw [h, hammingDist_comm]
  exact (History.unrestricted_jump _).2

/-- In any order of the stages the middle chronological edge crosses
the entire Hamming diameter. A single bit can jump half the time window. -/
theorem middle_carry (h : Gapless d) (hn : 0 < n) :
    ∃ i : Fin n, arrival d {i} = 2 ^ (n - 1) ∧
      arrival d (univ \ {i}) + 1 = arrival d {i} ∧
      hammingDist (word (univ \ {i})) (word {i}) = n ∧
      hammingDist (word ∅) (word {i}) = 1 := by
  obtain ⟨σ, hs⟩ := gapless_binary h
  let i := σ ⟨n - 1, by omega⟩
  have hi : arrival d {i} = 2 ^ (n - 1) := by
    rw [one_time]
    exact hs ⟨n - 1, by omega⟩
  refine ⟨i, hi, ?_, complementary_bits {i}, ?_⟩
  · have ht := common_time h {i}
    have he : (2 : ℕ) ^ n = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have pos : 0 < (2 : ℕ) ^ n := Nat.pow_pos (by decide)
    omega
  · rw [hammingDist, card_eq_one]
    exact ⟨i, by ext j; simp [word]⟩

/-! ## Constructing the timed signal by actual gates

After stages I the occupied slots arise from subsets of I. The formulas
below give a causal forward recurrence from a single pulse and the
corresponding two-input reverse recurrence at a scheduled gate.
-/

def slots (d : Schedule n) (I : Path n) : Finset ℕ := I.powerset.image (arrival d)

variable {I : Path n}

theorem mem_slots (a : ℕ) : a ∈ slots d I ↔ ∃ u ⊆ I, arrival d u = a := by
  simp [slots]

theorem slots_step (d : Schedule n) (i : Fin n) (I : Path n) (a : ℕ)
    (fresh : i ∉ I) :
    a ∈ slots d (insert i I) ↔
      a ∈ slots d I ∨ d i ≤ a ∧ a - d i ∈ slots d I := by
  simp only [mem_slots]
  constructor
  · rintro ⟨u, hu, ha⟩
    by_cases hi : i ∈ u
    · right
      have ht : u.erase i ⊆ I := by
        intro j hj
        obtain ⟨hne, hm⟩ := mem_erase.mp hj
        exact (mem_insert.mp (hu hm)).resolve_left hne
      have eq : arrival d u = d i + arrival d (u.erase i) := by
        rw [← insert_time (not_mem_erase i u), insert_erase hi]
      exact ⟨by omega, u.erase i, ht, by omega⟩
    · left
      refine ⟨u, ?_, ha⟩
      intro j hj
      exact (mem_insert.mp (hu hj)).resolve_left (fun e => hi (e ▸ hj))
  · rintro (⟨u, hu, ha⟩ | ⟨late, u, hu, ha⟩)
    · exact ⟨u, Subset.trans hu (subset_insert i I), ha⟩
    · refine ⟨insert i u, insert_subset_insert i hu, ?_⟩
      rw [insert_time (fun hm => fresh (hu hm))]
      omega

theorem unique_branch (h : Gapless d) (fresh : i ∉ I) {a : ℕ}
    (early : a ∈ slots d I) (late : d i ≤ a) : a - d i ∉ slots d I := by
  intro other
  obtain ⟨s, hs, he⟩ := (mem_slots _).mp early
  obtain ⟨t, ht, hl⟩ := (mem_slots _).mp other
  have eq : s = insert i t := by
    apply (gapless_packed h).2.1
    rw [he, insert_time (fun hm => fresh (ht hm)), hl]
    omega
  exact fresh (hs (by simp [eq]))

noncomputable section

open History

def train (d : Schedule n) (I : Path n) (z : Mode) (a : ℕ) : Mode :=
  if a ∈ slots d I then scale (gain ^ I.card) z else 0

theorem first_pulse (d : Schedule n) (z : Mode) (a : ℕ) :
    train d ∅ z a = if a = 0 then z else 0 := by
  simp [train, slots, scale]

/-- Immediate first output and the delayed second output. The latter
uses only data stored from a previous slot when the delay is positive. -/
def branch (delay : ℕ) (f : ℕ → Mode) (a : ℕ) : Mode :=
  (mix (f a, 0)).1 + if delay ≤ a then (mix (f (a - delay), 0)).2 else 0

private theorem emitted (d : Schedule n) (I : Path n) (z : Mode) (a : ℕ) :
    mix (train d I z a, 0) = if a ∈ slots d I then
      (scale (gain ^ (I.card + 1)) z, scale (gain ^ (I.card + 1)) z) else (0, 0) := by
  by_cases ha : a ∈ slots d I <;>
    simp [train, ha, mix, scale, pow_succ', mul_assoc, Prod.ext_iff]

/-- The complete forward train, including silent slots, follows by
branching once at each stage from the single pulse. -/
theorem branch_step (h : Gapless d) (fresh : i ∉ I) (z : Mode) (a : ℕ) :
    train d (insert i I) z a = branch (d i) (train d I z) a := by
  rw [train, branch, emitted, emitted, card_insert_of_not_mem fresh]
  simp only [slots_step d i I a fresh]
  by_cases early : a ∈ slots d I
  · by_cases late : d i ≤ a
    · have off := unique_branch h fresh early late
      simp [early, late, off]
    · simp [early, late]
  · by_cases late : d i ≤ a
    · by_cases active : a - d i ∈ slots d I <;> simp [early, late, active]
    · simp [early, late]

/-- Fire only at the specified pair times. At instant t both inputs
are available from the current slot and the delay buffer. -/
def receive (d : Schedule n) (I : Path n) (i : Fin n) (f : ℕ → Mode)
    (t : ℕ) : Mode × Mode :=
  if d i ≤ t ∧ t - d i ∈ slots d I then mix (f (t - d i), f t) else (0, 0)

/-- Removing one stage of the prepared trajectory restores the entire
previous train, shifted by d i, and returns an identically blank detail. -/
theorem receive_step (d : Schedule n) (fresh : i ∉ I) (z : Mode) (a : ℕ) :
    receive d I i (train d (insert i I) z) (a + d i) = (train d I z a, 0) := by
  have le : d i ≤ a + d i := by omega
  simp only [receive, le, true_and, Nat.add_sub_cancel]
  by_cases active : a ∈ slots d I
  · rw [if_pos active]
    have e1 : a ∈ slots d (insert i I) :=
      (slots_step d i I a fresh).mpr (Or.inl active)
    have e2 : a + d i ∈ slots d (insert i I) :=
      (slots_step d i I _ fresh).mpr (Or.inr ⟨le, by simpa using active⟩)
    have both : (train d (insert i I) z a, train d (insert i I) z (a + d i)) =
        mix (train d I z a, 0) := by
      rw [emitted, if_pos active]
      simp [train, e1, e2, card_insert_of_not_mem fresh]
    rw [both, mix_twice]
  · simp [active, train]

/-- The list is in recovery order. The forward gates run tail first. -/
def launch (d : Schedule n) (z : Mode) : List (Fin n) → ℕ → Mode
  | [] => fun a => if a = 0 then z else 0
  | i :: is => branch (d i) (launch d z is)

theorem launch_train (h : Gapless d) (z : Mode) (stages : List (Fin n))
    (once : stages.Nodup) : launch d z stages = train d stages.toFinset z := by
  induction stages with
  | nil =>
    funext a
    simp [launch, first_pulse]
  | cons i is ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp once
    funext a
    rw [launch, ih rest, List.toFinset_cons]
    exact (branch_step h (by simpa using fresh) z a).symm

/-- One main output and one detail train per stage. At each step the next
stage works in a local clock offset by the waiting time just incurred. -/
def collect (d : Schedule n) :
    List (Fin n) → (ℕ → Mode) → ℕ → Mode × List Mode
  | [], f, t => (f t, [])
  | i :: is, f, t =>
    if d i ≤ t then
      let g := receive d is.toFinset i f
      let later := collect d is (fun a => (g (a + d i)).1) (t - d i)
      (later.1, (g t).2 :: later.2)
    else (0, List.replicate (is.length + 1) 0)

/-- The apparent lookahead in the shifted clock never reads a future slot. -/
theorem collect_causal (d : Schedule n) (stages : List (Fin n))
    (f g : ℕ → Mode) (t : ℕ) (same : ∀ u ≤ t, f u = g u) :
    collect d stages f t = collect d stages g t := by
  induction stages generalizing f g t with
  | nil => simp [collect, same t (le_refl _)]
  | cons i is ih =>
    have agree : ∀ u ≤ t,
        receive d is.toFinset i f u = receive d is.toFinset i g u := by
      intro u hu
      rw [receive, receive, same u hu, same (u - d i) (by omega)]
    by_cases ht : d i ≤ t
    · have recur := ih (fun a => (receive d is.toFinset i f (a + d i)).1)
        (fun a => (receive d is.toFinset i g (a + d i)).1) (t - d i)
        (fun a ha => congrArg Prod.fst (agree (a + d i) (by omega)))
      simp only [collect, if_pos ht, recur, agree t (le_refl _)]
    · simp [collect, ht]

/-- The entire returned train is a single delayed pulse. Every stage's
detail output is zero at every instant. No waiting is needed at depth zero. -/
theorem timed_echo (h : Gapless d) (z : Mode) (stages : List (Fin n))
    (once : stages.Nodup) (t : ℕ) :
    collect d stages (launch d z stages) t =
      (if t = arrival d stages.toFinset then z else 0, List.replicate stages.length 0) := by
  induction stages generalizing t with
  | nil => simp [collect, launch]
  | cons i is ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp once
    have out : i ∉ is.toFinset := by simpa using fresh
    have gate : ∀ a, receive d is.toFinset i (launch d z (i :: is)) (a + d i) =
        (launch d z is a, 0) := by
      intro a
      rw [launch_train h z _ once, launch_train h z _ rest, List.toFinset_cons]
      exact receive_step d out z a
    rw [collect, List.toFinset_cons, insert_time out]
    by_cases ready : d i ≤ t
    · have now := gate (t - d i)
      rw [Nat.sub_add_cancel ready] at now
      have shift : (t - d i = arrival d is.toFinset) ↔
          t = d i + arrival d is.toFinset := by omega
      simp only [if_pos ready, gate, now, ih rest, shift, List.length_cons, List.replicate_succ]
    · have diff : t ≠ d i + arrival d is.toFinset := by omega
      simp [ready, diff]

theorem full_timed_echo (h : Gapless d) (z : Mode) (stages : List (Fin n))
    (once : stages.Nodup) (all : stages.toFinset = univ) (t : ℕ) :
    collect d stages (launch d z stages) t =
      (if t = 2 ^ n - 1 then z else 0, List.replicate stages.length 0) := by
  have total := slot_total h
  rw [timed_echo h z stages once, all, show arrival d univ = 2 ^ n - 1 by omega]

end

/-! ## One real output at each tick

An explicitly framed wave has four consecutive samples per occupied slot.
The values on a complete frame form one oscillator cycle. The envelope
can change between frames. There is no path tag in the transmitted values.
-/

noncomputable section

open History

def frame (z : Mode) (j : ℕ) : ℝ :=
  if j = 0 then z.1 else if j = 1 then z.2 else if j = 2 then -z.1 else -z.2

def stream (d : Schedule n) (waves : Path n → Mode) (t : ℕ) : ℝ :=
  ∑ s : Path n, if t / 4 = arrival d s then frame (waves s) (t % 4) else 0

def readSlot (f : ℕ → ℝ) (a : ℕ) : Mode := (f (4 * a), f (4 * a + 1))

theorem sample (h : Gapless d) (waves : Path n → Mode) (s : Path n)
    (j : ℕ) (hj : j < 4) :
    stream d waves (4 * arrival d s + j) = frame (waves s) j := by
  unfold stream
  rw [show (4 * arrival d s + j) / 4 = arrival d s by omega,
    show (4 * arrival d s + j) % 4 = j by omega]
  rw [sum_eq_single_of_mem s (mem_univ _)]
  · simp
  · intro u _ hne
    exact if_neg (fun e => hne ((gapless_packed h).2.1 e.symm))

/-- The single scalar stream carries both quadratures of every path. -/
theorem recover (h : Gapless d) (waves : Path n → Mode) (s : Path n) :
    readSlot (stream d waves) (arrival d s) = waves s := by
  apply Prod.ext
  · exact sample h waves s 0 (by decide)
  · exact sample h waves s 1 (by decide)

/-- In the clean equal split, every occupied frame carries the same
data. The address comes from a clock and its origin. -/
theorem equal_train (h : Gapless d) (z : Mode) (a : Fin (2 ^ n)) :
    readSlot (stream d (fun s => leaf (split z (blanks n)) (word s))) a.val =
      scale (gain ^ n) z := by
  obtain ⟨s, hs⟩ := h a
  rw [← hs, recover h, equal_split]

theorem quiet (h : Gapless d) (waves : Path n → Mode) (t : ℕ) (ht : 4 * 2^n ≤ t) :
    stream d waves t = 0 := by
  apply sum_eq_zero
  intro s _
  have bound := (gapless_packed h).2.2 s
  exact if_neg (by omega)

/-- Agreement at all times of the gate-generated envelope and the
framed stream of the reversible History tree, including after its end. -/
theorem train_matches (h : Gapless d) (z : Mode) (a : ℕ) :
    readSlot (stream d (fun s => leaf (split z (blanks n)) (word s))) a =
      train d univ z a := by
  by_cases live : a < 2 ^ n
  · obtain ⟨s, hs⟩ := h ⟨a, live⟩
    have active : a ∈ slots d univ := (mem_slots _).mpr ⟨s, subset_univ _, hs⟩
    rw [train, if_pos active]
    simpa using equal_train h z ⟨a, live⟩
  · have silent : a ∉ slots d univ := by
      intro ha
      obtain ⟨s, _, hs⟩ := (mem_slots _).mp ha
      exact live (hs ▸ (gapless_packed h).2.2 s)
    rw [train, if_neg silent]
    exact Prod.ext (quiet h _ _ (by omega)) (quiet h _ _ (by omega))

def Anti (f : ℕ → ℝ) : Prop := ∀ t, f (t + 2) = -f t

/-- The globally periodic carrier has no way to distinguish whole slots. -/
theorem period_alias (f : ℕ → ℝ) (h : Anti f) (a t : ℕ) : f (t + 4 * a) = f t := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show t + 4 * (a + 1) = t + 4 * a + 2 + 2 by omega, h, h, neg_neg, ih]

/-- The finite framed train genuinely adds an envelope or switching rule. -/
theorem needs_envelope (h : Gapless d) (waves : Path n → Mode)
    (live : ∃ s, waves s ≠ 0) : ¬ Anti (stream d waves) := by
  intro ha
  have zero : ∀ t, stream d waves t = 0 := by
    intro t
    rw [← period_alias _ ha (2 ^ n) t]
    exact quiet h waves _ (by omega)
  obtain ⟨s, hs⟩ := live
  apply hs
  rw [← recover h waves s]
  simp [readSlot, zero, Prod.ext_iff]

/-! ## The phase-coded trajectory

One quarter turn per delayed edge is equivalent on a clean preparation
to a single output rotation controlled by the recovered address. The
controller below acts on a whole frame. It has a synchronized clock,
the stage permutation and access to the two signed samples.
-/

def turn : ℕ → Mode → Mode
  | 0, z => z
  | k + 1, z => tick (turn k z)

def unturn : ℕ → Mode → Mode
  | 0, z => z
  | k + 1, z => unturn k (-tick z)

theorem unturn_turn (k : ℕ) (z : Mode) : unturn k (turn k z) = z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : ∀ w : Mode, -tick (tick w) = w := by
      intro w
      simp [tick, Prod.ext_iff]
    rw [turn, unturn, he, ih]

@[simp] theorem turn_zero (k : ℕ) : turn k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [turn, ih]; simp [tick, Prod.ext_iff]

theorem turn_tick (k : ℕ) (z : Mode) : turn k (tick z) = tick (turn k z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [turn, ih, turn]

theorem turn_scale (k : ℕ) (r : ℝ) (z : Mode) :
    turn k (scale r z) = scale r (turn k z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [turn, ih, turn]
    simp [scale, tick]

def modulate (σ : Equiv.Perm (Fin n)) (f : ℕ → Mode) (a : ℕ) : Mode :=
  turn (decode σ a).card (f a)

def demodulate (σ : Equiv.Perm (Fin n)) (f : ℕ → Mode) (a : ℕ) : Mode :=
  unturn (decode σ a).card (f a)

theorem modulation_inverse (σ : Equiv.Perm (Fin n)) (f : ℕ → Mode) :
    demodulate σ (modulate σ f) = f := by
  funext a
  exact unturn_turn _ _

/-- The alternative implementation turns the delayed output of each
splitter once. It uses no slot lookup for the outward rotation. -/
def codedBranch (delay : ℕ) (f : ℕ → Mode) (a : ℕ) : Mode :=
  (mix (f a, 0)).1 + if delay ≤ a then tick (mix (f (a - delay), 0)).2 else 0

def codedLaunch (d : Schedule n) (z : Mode) : List (Fin n) → ℕ → Mode
  | [] => fun a => if a = 0 then z else 0
  | i :: is => codedBranch (d i) (codedLaunch d z is)

private theorem gain_zero : scale gain 0 = 0 := by simp [scale, Prod.ext_iff]

private theorem tick_zero : tick 0 = 0 := by simp [tick, Prod.ext_iff]

theorem modulate_branch (σ : Equiv.Perm (Fin n)) (spec : ∀ j, d (σ j) = 2 ^ j.val)
    (fresh : i ∉ I) (z : Mode) (a : ℕ) :
    modulate σ (branch (d i) (train d I z)) a =
      codedBranch (d i) (modulate σ (train d I z)) a := by
  have h : Gapless d := binary_gapless ⟨σ, spec⟩
  simp only [modulate, branch, codedBranch, mix_blank]
  by_cases late : d i ≤ a
  · rw [if_pos late, if_pos late]
    by_cases active : a - d i ∈ slots d I
    · have early : a ∉ slots d I := fun ha => unique_branch h fresh ha late active
      have silent : train d I z a = 0 := if_neg early
      obtain ⟨s, hs, eq⟩ := (mem_slots _).mp active
      have out : i ∉ s := fun hi => fresh (hs hi)
      have endtime : arrival d (insert i s) = a := by
        rw [insert_time out, eq]
        omega
      have left : decode σ a = insert i s := by
        rw [← endtime, decode_arrival σ spec]
      have right : decode σ (a - d i) = s := by
        rw [← eq, decode_arrival σ spec]
      simp only [silent, gain_zero, turn_zero, zero_add, left, right,
        card_insert_of_not_mem out, turn, turn_scale]
      simp [scale, tick]
    · have silent : train d I z (a - d i) = 0 := if_neg active
      simp only [silent, gain_zero, turn_zero, tick_zero, add_zero, turn_scale]
  · rw [if_neg late, if_neg late, add_zero, add_zero, turn_scale]

theorem coded_launch (σ : Equiv.Perm (Fin n)) (spec : ∀ j, d (σ j) = 2 ^ j.val)
    (z : Mode) (stages : List (Fin n)) (once : stages.Nodup) :
    codedLaunch d z stages = modulate σ (launch d z stages) := by
  have h : Gapless d := binary_gapless ⟨σ, spec⟩
  induction stages with
  | nil =>
    have h0 : decode σ 0 = ∅ := by simpa using decode_arrival σ spec ∅
    funext a
    by_cases ha : a = 0 <;> simp [modulate, codedLaunch, launch, ha, h0, turn]
  | cons i is ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp once
    rw [codedLaunch, ih rest, launch, launch_train h z is rest]
    funext a
    exact (modulate_branch σ spec (by simpa using fresh) z a).symm

def codedStream (d : Schedule n) (z : Mode) : ℕ → ℝ :=
  stream d (fun s => turn s.card (leaf (split z (blanks n)) (word s)))

/-- The emitted code at a clock value uses only the number of its set bits.
This agrees for all packed assignments of powers to named stages. -/
theorem population_code (h : Gapless d) (z : Mode) (a : Fin (2 ^ n))
    (j : ℕ) (hj : j < 4) :
    codedStream d z (4 * a.val + j) =
      frame (turn a.val.bitIndices.toFinset.card (scale (gain ^ n) z)) j := by
  obtain ⟨σ, spec⟩ := gapless_binary h
  obtain ⟨s, hs⟩ := h a
  have inj : Function.Injective (fun i => (σ.symm i).val) :=
    fun _ _ he => σ.symm.injective (Fin.ext he)
  rw [codedStream, ← hs, sample h _ s j hj, equal_split,
    arrival_bits σ spec, card_image_of_injective _ inj]

/-- Even a perfect recording of this prepared scalar train cannot identify
the delay assigned to a particular named stage. -/
theorem permutation_blind {e : Schedule n} (h : Gapless d) (he : Gapless e) (z : Mode) :
    codedStream d z = codedStream e z := by
  funext t
  by_cases active : t / 4 < 2 ^ n
  · let a : Fin (2 ^ n) := ⟨t / 4, active⟩
    have index : 4 * a.val + t % 4 = t := by
      change 4 * (t / 4) + t % 4 = t
      omega
    have eq := (population_code h z a (t % 4) (by omega)).trans
      (population_code he z a (t % 4) (by omega)).symm
    rw [index] at eq
    exact eq
  · unfold codedStream
    rw [quiet h _ t (by omega), quiet he _ t (by omega)]

/-- The clock-programmed modulator produces exactly the signed History
leaf values with one quarter turn for every delayed choice. -/
theorem coded_train (σ : Equiv.Perm (Fin n)) (spec : ∀ j, d (σ j) = 2 ^ j.val)
    (z : Mode) (stages : List (Fin n)) (once : stages.Nodup) (all : stages.toFinset = univ) :
    readSlot (codedStream d z) = modulate σ (launch d z stages) := by
  have h : Gapless d := binary_gapless ⟨σ, spec⟩
  rw [launch_train h z _ once, all]
  funext a
  rw [modulate, ← train_matches h]
  unfold codedStream
  by_cases live : a < 2 ^ n
  · obtain ⟨s, hs⟩ := h ⟨a, live⟩
    change arrival d s = a at hs
    rw [← hs, recover h, recover h, decode_arrival σ spec]
  · have zero : ∀ w : Path n → Mode, readSlot (stream d w) a = 0 := by
      intro w
      exact Prod.ext (quiet h _ _ (by omega)) (quiet h _ _ (by omega))
    rw [zero, zero, turn_zero]

/-- A framewise controller and reverse circuit use no future frames. -/
theorem coded_causal (d : Schedule n) (σ : Equiv.Perm (Fin n))
    (stages : List (Fin n)) (f g : ℕ → Mode) (t : ℕ)
    (same : ∀ u ≤ t, f u = g u) :
    modulate σ f t = modulate σ g t ∧
    collect d stages (demodulate σ f) t = collect d stages (demodulate σ g) t := by
  constructor
  · rw [modulate, modulate, same t (le_refl _)]
  · apply collect_causal
    intro u hu
    rw [demodulate, demodulate, same u hu]

theorem coded_echo (σ : Equiv.Perm (Fin n)) (spec : ∀ j, d (σ j) = 2 ^ j.val)
    (z : Mode) (stages : List (Fin n)) (once : stages.Nodup) (all : stages.toFinset = univ)
    (t : ℕ) :
    collect d stages (demodulate σ (readSlot (codedStream d z))) t =
      (if t = 2 ^ n - 1 then z else 0, List.replicate stages.length 0) := by
  rw [coded_train σ spec z stages once all, modulation_inverse]
  exact full_timed_echo (binary_gapless ⟨σ, spec⟩) z stages once all t

/-- Read the integer tree by following the outward stage order. Malformed
tree shapes receive a default value. Exact.emit always has matching depth. -/
def follow (s : Path n) : List (Fin n) → Exact.Tree → Exact.IQ
  | [], .tip p => p
  | i :: is, .pair l r => follow s is (if i ∈ s then r else l)
  | _, _ => (0, 0)

def realIQ (p : Exact.IQ) : Mode := ((p.1 : ℝ), (p.2 : ℝ))

theorem follow_emit (s : Path n) (order : List (Fin n)) (once : order.Nodup)
    (p : Exact.IQ) :
    realIQ (follow s order (Exact.emit order.length p)) =
      turn (order.toFinset.filter fun i => i ∈ s).card (realIQ p) := by
  induction order generalizing p with
  | nil => simp [follow, Exact.emit, turn]
  | cons i is ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp once
    have out : i ∉ is.toFinset.filter (fun k => k ∈ s) := by simp [fresh]
    rw [List.length_cons, Exact.emit, follow, List.toFinset_cons, filter_insert]
    by_cases delayed : i ∈ s
    · have hj : realIQ (Exact.j p) = tick (realIQ p) := by simp [realIQ, Exact.j, tick]
      rw [if_pos delayed, if_pos delayed, ih rest, card_insert_of_not_mem out,
        hj, turn_tick, turn]
    · rw [if_neg delayed, if_neg delayed, ih rest]

/-- The serialized tree of normalized integer outputs in the film agrees
at every scalar tick with the coded signed History tree. -/
theorem exact_stream (d : Schedule n) (order : List (Fin n)) (once : order.Nodup)
    (all : order.toFinset = univ) (p : Exact.IQ) :
    stream d (fun s => scale (gain ^ n)
      (realIQ (follow s order (Exact.emit n p)))) = codedStream d (realIQ p) := by
  have len : order.length = n := by
    rw [← List.toFinset_card_of_nodup once, all, card_univ, Fintype.card_fin]
  unfold codedStream
  apply congrArg (stream d)
  funext s
  have eq := follow_emit s order once p
  have filter_all : (univ.filter fun i => i ∈ s) = s := by ext; simp
  rw [len, all, filter_all] at eq
  rw [eq, equal_split, turn_scale]

/-- Encode the integer preparation one real sample at a time, walking
the tree outward in the reverse of the collector's gate order. -/
def replay (d : Schedule n) (stages : List (Fin n)) (p : Exact.IQ) : ℕ → ℝ :=
  stream d (fun s => scale (gain ^ n)
    (realIQ (follow s stages.reverse (Exact.emit n p))))

/-- The integer data, per-fork phase code, global clock decoder, and
all-time return agree for every valid schedule and stage order. -/
theorem film_echo (σ : Equiv.Perm (Fin n)) (spec : ∀ j, d (σ j) = 2 ^ j.val)
    (p : Exact.IQ) (stages : List (Fin n)) (once : stages.Nodup)
    (all : stages.toFinset = univ) :
    readSlot (replay d stages p) = codedLaunch d (realIQ p) stages ∧
    ∀ t, collect d stages (demodulate σ (readSlot (replay d stages p))) t =
      (if t = 2 ^ n - 1 then realIQ p else 0, List.replicate stages.length 0) := by
  have outward : stages.reverse.toFinset = univ := by
    rw [← all]
    ext
    simp
  unfold replay
  rw [exact_stream d stages.reverse (List.nodup_reverse.mpr once) outward]
  exact ⟨(coded_train σ spec _ _ once all).trans (coded_launch σ spec _ _ once).symm,
    coded_echo σ spec _ _ once all⟩

/-! ## How late must a causal processor be?

The input consists of arbitrary independent payloads at all path slots.
A deterministic processor may read the present and past, and may store
them. Its output at the slot of s, shifted by L whole frames, is the
payload of p s. There is no assumption of linearity in the lower bound.
-/

abbrev Processor := (ℕ → ℝ) → ℕ → ℝ

def Causal (U : Processor) : Prop :=
  ∀ f g t, (∀ u ≤ t, f u = g u) → U f t = U g t

/-- A complete frame controller may need the second sample before writing
the first. Pay one extra scalar tick to make this receiver sample-causal. -/
def serialReceiver (d : Schedule n) (σ : Equiv.Perm (Fin n))
    (stages : List (Fin n)) : Processor :=
  fun f t => if t = 0 then 0 else
    frame (collect d stages (demodulate σ (readSlot f)) ((t - 1) / 4)).1 ((t - 1) % 4)

theorem serial_causal (d : Schedule n) (σ : Equiv.Perm (Fin n))
    (stages : List (Fin n)) : Causal (serialReceiver d σ stages) := by
  intro f g t same
  by_cases start : t = 0
  · simp [serialReceiver, start]
  have agree : ∀ u ≤ (t - 1) / 4, readSlot f u = readSlot g u := by
    intro u hu
    exact Prod.ext (same _ (by omega)) (same _ (by omega))
  have he := (coded_causal d σ stages _ _ _ agree).2
  simp only [serialReceiver, if_neg start, he]

theorem serial_echo (σ : Equiv.Perm (Fin n)) (spec : ∀ j, d (σ j) = 2 ^ j.val)
    (p : Exact.IQ) (stages : List (Fin n)) (once : stages.Nodup)
    (all : stages.toFinset = univ) (t : ℕ) :
    serialReceiver d σ stages (replay d stages p) (t + 1) =
      if t / 4 = 2 ^ n - 1 then frame (realIQ p) (t % 4) else 0 := by
  have he := (film_echo σ spec p stages once all).2 (t / 4)
  simp only [serialReceiver, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, he]
  by_cases due : t / 4 = 2 ^ n - 1 <;> simp [due, frame]

def Routes (d : Schedule n) (p : Path n → Path n) (L : ℕ) (U : Processor) : Prop :=
  ∀ waves : Path n → Mode, ∀ s j, j < 4 →
    U (stream d waves) (4 * (arrival d s + L) + j) = frame (waves (p s)) j

def route (d : Schedule n) (p : Path n → Path n) (L : ℕ) : Processor :=
  fun f t => ∑ s : Path n,
    if t / 4 = arrival d s + L then f (4 * arrival d (p s) + t % 4) else 0

theorem route_causal (p : Path n → Path n) (L : ℕ)
    (bound : ∀ s, arrival d (p s) ≤ arrival d s + L) : Causal (route d p L) := by
  intro f g t same
  unfold route
  apply sum_congr rfl
  intro s _
  by_cases due : t / 4 = arrival d s + L
  · rw [if_pos due, if_pos due]
    have hs := bound s
    apply same
    omega
  · rw [if_neg due, if_neg due]

theorem route_correct (h : Gapless d) (p : Path n → Path n) (L : ℕ) :
    Routes d p L (route d p L) := by
  intro waves s j hj
  unfold route
  rw [show (4 * (arrival d s + L) + j) / 4 = arrival d s + L by omega,
    show (4 * (arrival d s + L) + j) % 4 = j by omega]
  rw [sum_eq_single_of_mem s (mem_univ _)]
  · rw [if_pos rfl]
    exact sample h waves (p s) j hj
  · intro u _ hu
    exact if_neg (fun e => hu ((gapless_packed h).2.1 (Nat.add_right_cancel e.symm)))

/-- Altering one payload cannot affect a sample before its time. -/
private theorem agree_before (a b : Path n → Mode) (r : Path n)
    (same : ∀ s, s ≠ r → a s = b s) (t : ℕ) (ht : t < 4 * arrival d r) :
    stream d a t = stream d b t := by
  apply sum_congr rfl
  intro s _
  by_cases he : s = r
  · subst s
    have hne : t / 4 ≠ arrival d r := by omega
    simp [hne]
  · rw [same s he]

theorem routing_iff (h : Gapless d) (p : Path n → Path n) (L : ℕ) :
    (∃ U, Causal U ∧ Routes d p L U) ↔
      ∀ s, arrival d (p s) ≤ arrival d s + L := by
  constructor
  · rintro ⟨U, causal, routes⟩ s
    by_contra late
    let a : Path n → Mode := fun _ => 0
    let b : Path n → Mode := fun t => if t = p s then (1, 0) else 0
    have he : ∀ t, t ≠ p s → a t = b t := by
      intro t ht
      simp [a, b, ht]
    have eq := causal (stream d a) (stream d b) (4 * (arrival d s + L) + 0)
      (fun t ht => agree_before a b (p s) he t (by omega))
    rw [routes a s 0 (by decide), routes b s 0 (by decide)] at eq
    simp [frame, a, b] at eq
  · intro bound
    exact ⟨route d p L, route_causal p L bound, route_correct h p L⟩

/-- An involutive single-bit exchange has exact minimum latency d i. -/
theorem toggle_latency (h : Gapless d) (i : Fin n) (L : ℕ) :
    (∃ U, Causal U ∧ Routes d (toggle i) L U) ↔ d i ≤ L := by
  rw [routing_iff h]
  constructor
  · intro bound
    simpa [toggle] using bound ∅
  · intro bound s
    by_cases hi : i ∈ s
    · rw [toggle, if_pos hi]
      exact (time_mono (erase_subset i s)).trans (Nat.le_add_right _ _)
    · rw [toggle, if_neg hi, insert_time hi, add_comm]
      exact Nat.add_le_add_left bound _

/-- Sharp latency for supporting every choice of a source at graph distance
at most one. This includes the permutation swapping the slowest bit. -/
theorem local_latency (h : Gapless d) (hn : 0 < n) (L : ℕ) :
    (∀ p : Path n → Path n, (∀ s, hammingDist (word s) (word (p s)) ≤ 1) →
      ∃ U, Causal U ∧ Routes d p L U) ↔ 2 ^ (n - 1) ≤ L := by
  constructor
  · intro all
    obtain ⟨i, hi, _⟩ := middle_carry h hn
    rw [one_time] at hi
    rw [← hi]
    exact (toggle_latency h i L).mp (all (toggle i) fun s => (toggle_neighbor i s).le)
  · intro bound p near
    apply (routing_iff h p L).mpr
    intro s
    exact (neighbor_bound h (near s)).trans (Nat.add_le_add_left bound _)

end

#print axioms gapless_packed
#print axioms gapless_binary
#print axioms binary_gapless
#print axioms schedule_iff
#print axioms slot_total
#print axioms decode_arrival
#print axioms arrival_bits
#print axioms arrival_decode
#print axioms switched_counterexample
#print axioms aligned_time
#print axioms coincide_iff
#print axioms pair_time
#print axioms common_time
#print axioms optimal
#print axioms middle_carry
#print axioms toggle_inverse
#print axioms toggle_neighbor
#print axioms neighbor_bound
#print axioms slots_step
#print axioms unique_branch
#print axioms first_pulse
#print axioms branch_step
#print axioms receive_step
#print axioms launch_train
#print axioms collect_causal
#print axioms timed_echo
#print axioms full_timed_echo
#print axioms sample
#print axioms recover
#print axioms equal_train
#print axioms quiet
#print axioms train_matches
#print axioms period_alias
#print axioms needs_envelope
#print axioms modulation_inverse
#print axioms modulate_branch
#print axioms coded_launch
#print axioms coded_train
#print axioms population_code
#print axioms permutation_blind
#print axioms coded_causal
#print axioms coded_echo
#print axioms follow_emit
#print axioms exact_stream
#print axioms film_echo
#print axioms serial_causal
#print axioms serial_echo
#print axioms routing_iff
#print axioms toggle_latency
#print axioms local_latency

end Echo.Delays
