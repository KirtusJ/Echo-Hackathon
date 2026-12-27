import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Echo E0: which histories can be distinguished, and what returns?

Every mode retains its two signed real quadratures. The conditional half-turn,
the coherent two-path preparation, the splitter and the port readout are
explicitly supplied operations. There are no spatial positions or random trials
in the model. This file is standalone within Echo.
-/

namespace Echo.History

noncomputable section

abbrev Mode := ℝ × ℝ
abbrev Word (n : ℕ) := Fin n → Bool

def power (z : Mode) : ℝ := z.1 ^ 2 + z.2 ^ 2

theorem power_nonneg (z : Mode) : 0 ≤ power z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp] theorem power_zero : power 0 = 0 := by simp [power]

@[simp] theorem power_neg (z : Mode) : power (-z) = power z := by
  simp [power, neg_sq]

theorem power_eq_zero (z : Mode) : power z = 0 ↔ z = 0 := by
  rw [power, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [Prod.ext_iff]

theorem power_positive (z : Mode) : 0 < power z ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (power_nonneg z), ne_comm]
  exact not_congr (power_eq_zero z)

/-- The balanced splitter gain, applied to both quadratures. -/
def gain : ℝ := Real.sqrt 2 / 2

theorem gain_sq : gain ^ 2 = 1 / 2 := by
  rw [gain, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

def scale (t : ℝ) (z : Mode) : Mode := (t * z.1, t * z.2)

def mix (p : Mode × Mode) : Mode × Mode :=
  (scale gain (p.1 + p.2), scale gain (p.1 - p.2))

@[simp] theorem mix_blank (z : Mode) : mix (z, 0) = (scale gain z, scale gain z) := by
  simp [mix]

private theorem scalar_return (x y : ℝ) :
    gain * (gain * (x + y) + gain * (x - y)) = x ∧
    gain * (gain * (x + y) - gain * (x - y)) = y := by
  constructor
  · calc
      _ = 2 * (gain ^ 2) * x := by ring
      _ = x := by rw [gain_sq]; ring
  · calc
      _ = 2 * (gain ^ 2) * y := by ring
      _ = y := by rw [gain_sq]; ring

@[simp] theorem mix_twice (p : Mode × Mode) : mix (mix p) = p := by
  apply Prod.ext
  · exact Prod.ext (scalar_return p.1.1 p.2.1).1 (scalar_return p.1.2 p.2.2).1
  · exact Prod.ext (scalar_return p.1.1 p.2.1).2 (scalar_return p.1.2 p.2.2).2

def total (p : Mode × Mode) : ℝ := power p.1 + power p.2

theorem mix_preserves (p : Mode × Mode) : total (mix p) = total p := by
  calc
    _ = 2 * gain ^ 2 * total p := by
      simp only [total, power, mix, scale, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      ring
    _ = total p := by rw [gain_sq]; ring

def tick (z : Mode) : Mode := (-z.2, z.1)

/-- A half-turn if the queried bit is set. -/
def phase (b : Bool) (z : Mode) : Mode := if b then -z else z

theorem two_ticks (z : Mode) : tick (tick z) = phase true z := by
  simp [tick, phase, Prod.ext_iff]

@[simp] theorem phase_power (b : Bool) (z : Mode) : power (phase b z) = power z := by
  cases b <;> simp [phase]

/-- Split a common signal, tag the two paths, recombine. The second port is
dark when the two signs agree. Even equal words require two test paths. -/
def probe (z : Mode) (b c : Bool) : Mode × Mode :=
  let branches := mix (z, 0)
  mix (phase b branches.1, phase c branches.2)

@[simp] theorem scale_neg (r : ℝ) (z : Mode) : scale r (-z) = -scale r z := by
  simp [scale]

theorem probe_ports (z : Mode) (b c : Bool) :
    probe z b c = if b = c then (phase b z, 0) else (0, phase b z) := by
  cases b <;> cases c <;>
    simp [probe, phase, mix, scale, Prod.ext_iff] <;>
    constructor <;> ring_nf <;> rw [gain_sq] <;> ring

theorem port_test (z : Mode) (b c : Bool) :
    (0 < power (probe z b c).2) ↔ z ≠ 0 ∧ b ≠ c := by
  rw [probe_ports]
  by_cases h : b = c <;> simp [h, power_positive]

/-- For a fixed source only these three response tests matter. The square
law and a stochastic interpretation are unnecessary for discrimination. -/
theorem detector_iff (R : Mode → ℝ) (z : Mode) :
    (∀ b c, 0 < R (probe z b c).2 ↔ b ≠ c) ↔ R 0 ≤ 0 ∧ 0 < R z ∧ 0 < R (-z) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [probe_ports, phase] using h false false
    · simpa [probe_ports, phase] using h false true
    · simpa [probe_ports, phase] using h true false
  · rintro ⟨h0, hp, hn⟩ b c
    cases b <;> cases c <;> simp [probe_ports, phase, hp, hn, h0]

theorem aggregate_blind (z : Mode) (b c : Bool) :
    total (probe z b c) = power z := by
  rw [probe_ports]
  by_cases h : b = c <;> simp [h, total]

variable {n : ℕ}

theorem detector_hamming (R : Mode → ℝ) (z : Mode)
    (h0 : R 0 ≤ 0) (hp : 0 < R z) (hn : 0 < R (-z)) (x y : Word n) :
    (Finset.univ.filter fun j => 0 < R (probe z (x j) (y j)).2).card = hammingDist x y := by
  have hw := (detector_iff R z).mpr ⟨h0, hp, hn⟩
  simp only [hammingDist, hw]

/-- Count positive difference-port responses. There is no noise threshold. -/
def measured (z : Mode) (x y : Word n) : ℕ :=
  (Finset.univ.filter fun j => 0 < power (probe z (x j) (y j)).2).card

theorem measured_hamming (z : Mode) (x y : Word n) :
    measured z x y = if z = 0 then 0 else hammingDist x y := by
  by_cases hz : z = 0 <;> simp [measured, port_test, hz, hammingDist]

/-- A calibrated nonzero source suffices at every finite depth, including zero. -/
theorem measured_metric {z : Mode} (hz : z ≠ 0) (x y w : Word n) :
    (measured z x y = 0 ↔ x = y) ∧ measured z x y = measured z y x ∧
    measured z x w ≤ measured z x y + measured z y w ∧ measured z x y ≤ n := by
  simp only [measured_hamming, if_neg hz]
  exact ⟨hammingDist_eq_zero, hammingDist_comm _ _, hammingDist_triangle _ _ _,
    by simpa using (hammingDist_le_card_fintype (x := x) (y := y))⟩

def parity (x : Word n) : Bool :=
  decide ((Finset.univ.filter fun j => x j = true).card % 2 = 1)

/-- The full signed output of a single parity query cannot distinguish
00 compared to 11 from 00 compared to itself. -/
theorem parity_alias (z : Mode) :
    ∃ x y : Word 2, x ≠ y ∧ hammingDist x y = 2 ∧
      probe z (parity x) (parity y) = probe z (parity x) (parity x) := by
  refine ⟨fun _ => false, fun _ => true, ?_, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true (congrFun h 0)
  · simp [hammingDist]
  · simp [parity]

/-- For a fixed menu of single-tag requests every omitted tag leaves a blind pair.
This concerns the entire signed result, even if the source amplitude is varied. -/
theorem omission_alias (menu : Finset (Fin n)) (i : Fin n) (hi : i ∉ menu) :
    ∃ x y : Word n, x ≠ y ∧ ∀ j ∈ menu, ∀ z : Mode,
      probe z (x j) (y j) = probe z (x j) (x j) := by
  refine ⟨fun _ => false, fun j => decide (j = i), ?_, ?_⟩
  · intro h
    simpa using congrFun h i
  · intro j hj z
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    simp [hne]

/-- Reorder the requests and optionally exchange both responses' bit names
independently at each position. -/
def relabel (σ : Equiv.Perm (Fin n)) (mask x : Word n) : Word n :=
  fun i => if mask i then !(x (σ i)) else x (σ i)

private theorem relabel_ne (σ : Equiv.Perm (Fin n)) (mask x y : Word n) (i : Fin n) :
    relabel σ mask x i ≠ relabel σ mask y i ↔ x (σ i) ≠ y (σ i) := by
  cases h : mask i <;> simp [relabel, h]

theorem relabel_hamming (σ : Equiv.Perm (Fin n)) (mask x y : Word n) :
    hammingDist (relabel σ mask x) (relabel σ mask y) = hammingDist x y := by
  unfold hammingDist
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simpa [relabel_ne] using hi
  · exact fun _ _ _ _ h => σ.injective h
  · intro j hj
    exact ⟨σ.symm j, by simpa [relabel_ne] using hj, σ.apply_symm_apply j⟩

theorem measured_relabel (z : Mode) (σ : Equiv.Perm (Fin n)) (mask x y : Word n) :
    measured z (relabel σ mask x) (relabel σ mask y) = measured z x y := by
  simp only [measured_hamming, relabel_hamming]

/-- Comparing distances to the endpoints of a unit edge reads one bit. -/
private theorem closer (x : Word n) {a b : Word n} {i : Fin n}
    (hd : ∀ j, a j ≠ b j ↔ j = i) :
    hammingDist x a < hammingDist x b ↔ x i = a i := by
  have other : ∀ j, j ≠ i → a j = b j :=
    fun j h => not_not.mp ((hd j).not.mpr h)
  constructor
  · intro hlt
    by_contra h
    refine (not_lt_of_ge ?_ hlt)
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases he : j = i
    · subst j
      exact h
    · rwa [other j he]
  · intro h
    apply Finset.card_lt_card
    constructor
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases he : j = i
      · subst j
        exact (hj h).elim
      · rwa [← other j he]
    · intro sub
      have hi : x i ≠ b i := by rw [h]; exact (hd i).mpr rfl
      exact (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))).2 h

/-- Complete classification of distance-preserving recodings on fixed
histories. The image of the all-false word fixes the mask, and the images
of its n neighbors fix how the coordinates are permuted. -/
theorem rigidity {z : Mode} (hz : z ≠ 0) (f : Word n → Word n) :
    (∀ x y, measured z (f x) (f y) = measured z x y) ↔
      ∃ σ : Equiv.Perm (Fin n), ∃ mask : Word n, f = relabel σ mask := by
  constructor
  · intro iso
    simp only [measured_hamming, if_neg hz] at iso
    let origin : Word n := fun _ => false
    let unit : Fin n → Word n := fun i j => decide (j = i)
    have hu : ∀ i j, origin j ≠ unit i j ↔ j = i := by
      intro i j
      simp [origin, unit]
    have dirs : ∀ i, ∃ k, ∀ j, f origin j ≠ f (unit i) j ↔ j = k := by
      intro i
      have one : hammingDist (f origin) (f (unit i)) = 1 := by
        rw [iso, hammingDist, Finset.card_eq_one]
        exact ⟨i, by ext j; simp [hu]⟩
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp one
      refine ⟨k, fun j => ?_⟩
      have h := Finset.ext_iff.mp hk j
      simpa using h
    let ρ : Fin n → Fin n := fun i => Classical.choose (dirs i)
    have hρ : ∀ i j, f origin j ≠ f (unit i) j ↔ j = ρ i :=
      fun i => Classical.choose_spec (dirs i)
    have readBit : ∀ x i, f x (ρ i) = f origin (ρ i) ↔ x i = false := by
      intro x i
      rw [← closer (f x) (hρ i), iso, iso]
      exact closer x (hu i)
    have inj : Function.Injective ρ := by
      intro i j hij
      by_contra h
      have hji : j ≠ i := Ne.symm h
      have he := (readBit (unit i) j).mpr (by simp [unit, hji])
      rw [← hij] at he
      simpa [unit] using (readBit (unit i) i).mp he
    let σ := Equiv.ofBijective ρ (Finite.injective_iff_bijective.mp inj)
    refine ⟨σ.symm, f origin, ?_⟩
    funext x k
    have h := readBit x (σ.symm k)
    change f x (σ (σ.symm k)) = f origin (σ (σ.symm k)) ↔ x (σ.symm k) = false at h
    rw [σ.apply_symm_apply] at h
    unfold relabel
    cases ha : f x k <;> cases hb : f origin k <;> cases hc : x (σ.symm k) <;>
      simp [ha, hb, hc] at h ⊢
  · rintro ⟨σ, mask, rfl⟩
    exact measured_relabel z σ mask

/-- A new menu of elementary tests replaces bit j by bit j XOR bit i. -/
def shear (i j : Fin n) (x : Word n) : Word n :=
  fun k => if k = j then (if x i then !(x k) else x k) else x k

theorem shear_reversible (i j : Fin n) (hij : i ≠ j) : Function.Involutive (shear i j) := by
  intro x
  funext k
  by_cases hk : k = j
  · subst k
    cases hi : x i <;> simp [shear, hij, hi]
  · simp [shear, hk]

/-- Invertible access to all tag values need not preserve the count of
elementary mismatches. The witness is zero and the i-th unit word. -/
theorem shear_stretches (i j : Fin n) (hij : i ≠ j) {z : Mode} (hz : z ≠ 0) :
    ∃ x y : Word n, measured z x y = 1 ∧ measured z (shear i j x) (shear i j y) = 2 := by
  let x : Word n := fun _ => false
  let y : Word n := fun k => decide (k = i)
  refine ⟨x, y, ?_⟩
  have h1 : (Finset.univ.filter fun k => x k ≠ y k) = {i} := by
    ext k
    simp [x, y]
  have h2 : (Finset.univ.filter fun k => shear i j x k ≠ shear i j y k) = {i, j} := by
    ext k
    by_cases hk : k = j
    · subst k
      simp [x, y, shear, hij.symm]
    · simp [x, y, shear, hk]
  simp only [measured_hamming, if_neg hz, hammingDist, h1, h2]
  simp [hij]

/-- A fixed list of m binary predicates separating all histories must use
at least n slots. With equality the response words cover the entire cube,
so the abstract metric is Hamming up to the bijection f. -/
theorem minimal_menu {m : ℕ} {z : Mode} (hz : z ≠ 0) (f : Word n → Word m)
    (sep : ∀ x y, measured z (f x) (f y) = 0 → x = y) :
    n ≤ m ∧ (n = m → Function.Bijective f) := by
  have inj : Function.Injective f := by
    intro x y h
    apply sep x y
    simp [measured_hamming, hz, h]
  constructor
  · have h := Fintype.card_le_of_injective f inj
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    simpa [Word, Fintype.card_fun] using h
  · intro h
    subst m
    exact Finite.injective_iff_bijective.mp inj

/-- An informative menu with one redundant predicate. Equal weight is
assigned to each slot, including the extra parity query. -/
def augmented (z : Mode) (x y : Word n) : ℕ :=
  measured z x y + if 0 < power (probe z (parity x) (parity y)).2 then 1 else 0

private theorem discrete_triangle (a b c : Bool) :
    (if a ≠ c then 1 else 0 : ℕ) ≤ (if a ≠ b then 1 else 0) + (if b ≠ c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem augmented_metric {z : Mode} (hz : z ≠ 0) (x y w : Word n) :
    (augmented z x y = 0 ↔ x = y) ∧ augmented z x y = augmented z y x ∧
    augmented z x w ≤ augmented z x y + augmented z y w ∧ augmented z x y ≤ n + 1 := by
  obtain ⟨sep, symm, tri, bound⟩ := measured_metric hz x y w
  simp only [augmented, port_test, iff_true_intro hz, true_and]
  refine ⟨?_, ?_, ?_, Nat.add_le_add bound (by split <;> decide)⟩
  · constructor
    · intro h
      apply sep.mp
      omega
    · rintro rfl
      simp [measured_hamming, hz]
  · simp only [symm, @ne_comm Bool (parity x) (parity y)]
  · rw [add_add_add_comm]
    exact Nat.add_le_add tri (discrete_triangle _ _ _)

/-- At odd depths the same identifiable histories now have diameter n+1. -/
theorem augmented_diameter (odd : n % 2 = 1) {z : Mode} (hz : z ≠ 0) :
    ∃ x y : Word n, augmented z x y = n + 1 := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  simp [augmented, measured_hamming, hz, hammingDist, port_test, parity, odd]

/-- The all-false history loses all unit neighbors. This works also at
even depths, where diameter alone would miss the obstruction. -/
theorem augmented_gap {z : Mode} (hz : z ≠ 0) (y : Word n) :
    augmented z (fun _ => false) y ≠ 1 := by
  let k := (Finset.univ.filter fun i => y i = true).card
  have h : measured z (fun _ => false) y = k := by
    simp [measured_hamming, hz, hammingDist, k]
  have p : parity y = decide (k % 2 = 1) := rfl
  have p0 : parity (fun _ : Fin n => false) = false := by simp [parity]
  simp only [augmented, h, port_test, iff_true_intro hz, true_and, p, p0]
  by_cases h0 : k = 0
  · simp [h0]
  by_cases h1 : k = 1
  · simp [h1]
  split <;> omega

/-- With at least one tag no relabeling can undo the extra test. -/
theorem extra_probe_obstruction (hn : 0 < n) {z : Mode} (hz : z ≠ 0)
    (f : Word n → Word n) : ¬ ∀ x y, augmented z x y = measured z (f x) (f y) := by
  intro h
  have inj : Function.Injective f := by
    intro x y he
    apply (augmented_metric hz x y x).1.mp
    simp [h, he, measured_hamming, hz]
  let i : Fin n := ⟨0, hn⟩
  let origin : Word n := fun _ => false
  let v : Word n := fun j => if j = i then !(f origin j) else f origin j
  have dm : measured z (f origin) v = 1 := by
    rw [measured_hamming, if_neg hz, hammingDist, Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i <;> simp [v, hj]
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective inj v
  have h' := h origin y
  rw [hy, dm] at h'
  exact augmented_gap hz y h'

/-- A proposed locality rule. At most one tag can change in one step. -/
def LocalStep (x y : Word n) : Prop :=
  ∀ i j, x i ≠ y i → x j ≠ y j → i = j

theorem local_iff (x y : Word n) : LocalStep x y ↔ hammingDist x y ≤ 1 := by
  rw [hammingDist, Finset.card_le_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i hi j hj => h i j hi hj, fun h i j hi hj => h i hi j hj⟩

theorem local_speed (p : ℕ → Word n) (k : ℕ)
    (rule : ∀ t < k, LocalStep (p t) (p (t+1))) : hammingDist (p 0) (p k) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact (hammingDist_triangle (p 0) (p k) (p (k+1))).trans
      (Nat.add_le_add (ih fun t ht => rule t (Nat.lt_succ_of_lt ht))
        ((local_iff _ _).mp (rule k (Nat.lt_succ_self k))))

/-- Exactly the metric ball is reachable in k steps, allowing waits. Each
nontrivial step of a shortest path corrects one differing coordinate. -/
theorem reachable_iff (x y : Word n) (k : ℕ) :
    (∃ p : ℕ → Word n, p 0 = x ∧ p k = y ∧ ∀ t < k, LocalStep (p t) (p (t+1))) ↔
      hammingDist x y ≤ k := by
  constructor
  · rintro ⟨p, hx, hy, rule⟩
    rw [← hx, ← hy]
    exact local_speed p k rule
  · intro h
    induction k generalizing x with
    | zero =>
      have he : x = y := hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      exact ⟨fun _ => x, rfl, he, by simp⟩
    | succ k ih =>
      by_cases he : x = y
      · exact ⟨fun _ => x, rfl, he, fun _ _ => (local_iff _ _).mpr (by simp)⟩
      · have pos : 0 < hammingDist x y := hammingDist_pos.mpr he
        obtain ⟨i, hi⟩ := Finset.card_pos.mp pos
        let z : Word n := fun j => if j = i then y j else x j
        have diff : ∀ j, x j ≠ z j → j = i := by
          intro j hj
          by_contra hne
          exact hj (by simp [z, hne])
        have hs : LocalStep x z := fun a b ha hb => (diff a ha).trans (diff b hb).symm
        have erase : (Finset.univ.filter fun j => z j ≠ y j) =
            (Finset.univ.filter fun j => x j ≠ y j).erase i := by
          ext j
          by_cases hji : j = i
          · subst j
            simp [z]
          · simp [z, hji]
        have hz : hammingDist z y ≤ k := by
          unfold hammingDist
          rw [erase, Finset.card_erase_of_mem hi]
          change hammingDist x y - 1 ≤ k
          omega
        obtain ⟨p, h0, hk, hr⟩ := ih z hz
        let q : ℕ → Word n := fun
          | 0 => x
          | t + 1 => p t
        refine ⟨q, rfl, hk, ?_⟩
        rintro (_ | t) ht
        · change LocalStep x (p 0)
          rw [h0]
          exact hs
        · exact hr t (Nat.lt_of_succ_lt_succ ht)

abbrev Signals (n : ℕ) := Word n → Mode

/-- Locality as a restriction on functional dependence, imposed separately. -/
def IsLocal (U : Signals n → Signals n) : Prop :=
  ∀ a b x, (∀ y, LocalStep x y → a y = b y) → U a x = U b x

def evolve (U : ℕ → Signals n → Signals n) (a : Signals n) : ℕ → Signals n
  | 0 => a
  | k + 1 => U k (evolve U a k)

/-- A finite domain of dependence, without assuming linearity or homogeneity. -/
theorem propagation (U : ℕ → Signals n → Signals n) (hU : ∀ t, IsLocal (U t))
    (a b : Signals n) (x : Word n) (k : ℕ)
    (same : ∀ y, hammingDist x y ≤ k → a y = b y) :
    evolve U a k x = evolve U b k x := by
  induction k generalizing x with
  | zero => exact same x (by simp)
  | succ k ih =>
    apply hU k
    intro y hxy
    apply ih y
    intro z hyz
    apply same z
    have h1 := (local_iff x y).mp hxy
    have h2 := hammingDist_triangle x y z
    omega

/-- A reversible relabeling alone can move a word the entire diameter. -/
def flipAll (x : Word n) : Word n := fun i => !(x i)

theorem unrestricted_jump (x : Word n) :
    flipAll (flipAll x) = x ∧ hammingDist x (flipAll x) = n := by
  constructor
  · funext i
    simp [flipAll]
  · simp [hammingDist, flipAll]

/-! ## The reversible register

The output is a perfect binary tree of signed modes. The input is one root
mode and one auxiliary mode at each internal node. Blank preparation sets
every auxiliary mode to zero. The general inverse also accepts nonzero details.
-/

inductive Leaves : ℕ → Type
  | tip (z : Mode) : Leaves 0
  | fork {k : ℕ} (left right : Leaves k) : Leaves (k + 1)

inductive Details : ℕ → Type
  | empty : Details 0
  | node {k : ℕ} (d : Mode) (left right : Details k) : Details (k + 1)

def blanks : (k : ℕ) → Details k
  | 0 => .empty
  | k + 1 => .node 0 (blanks k) (blanks k)

/-- A balanced two-port gate at each internal node, upper levels first. -/
def split : {k : ℕ} → Mode → Details k → Leaves k
  | _, z, .empty => .tip z
  | _, z, .node d l r =>
      .fork (split (mix (z, d)).1 l) (split (mix (z, d)).2 r)

/-- Process siblings first. Keep the difference port at *every* gate. -/
def gather : {k : ℕ} → Leaves k → Mode × Details k
  | _, .tip z => (z, .empty)
  | _, .fork l r =>
      let p := mix ((gather l).1, (gather r).1)
      (p.1, .node p.2 (gather l).2 (gather r).2)

theorem gather_split (z : Mode) (d : Details n) : gather (split z d) = (z, d) := by
  induction d generalizing z with
  | empty => rfl
  | node u l r ihl ihr =>
    simp only [split, gather, ihl, ihr, Prod.mk.eta, mix_twice]

theorem split_gather (s : Leaves n) : split (gather s).1 (gather s).2 = s := by
  induction s with
  | tip z => rfl
  | fork l r ihl ihr =>
    simp only [gather, split, Prod.mk.eta, mix_twice, ihl, ihr]

/-- Simultaneous equality of both returned quadratures and every blank. -/
theorem full_echo (k : ℕ) (z : Mode) :
    gather (split z (blanks k)) = (z, blanks k) :=
  gather_split _ _

def leaf : {k : ℕ} → Leaves k → Word k → Mode
  | _, .tip z, _ => z
  | _, .fork l r, w => leaf (if w 0 then r else l) (fun i => w i.succ)

theorem equal_split (k : ℕ) (z : Mode) (w : Word k) :
    leaf (split z (blanks k)) w = scale (gain ^ k) z := by
  induction k generalizing z with
  | zero => simp [blanks, split, leaf, scale]
  | succ k ih =>
    simp only [blanks, split, mix_blank, leaf, ite_self, ih]
    simp [scale, pow_succ, mul_assoc]

def leafPower : {k : ℕ} → Leaves k → ℝ
  | _, .tip z => power z
  | _, .fork l r => leafPower l + leafPower r

def detailPower : {k : ℕ} → Details k → ℝ
  | _, .empty => 0
  | _, .node d l r => power d + detailPower l + detailPower r

theorem split_power (z : Mode) (d : Details n) :
    leafPower (split z d) = power z + detailPower d := by
  induction d generalizing z with
  | empty => simp [split, leafPower, detailPower]
  | node u l r ihl ihr =>
    simp only [split, leafPower, detailPower, ihl, ihr]
    calc
      _ = total (mix (z, u)) + detailPower l + detailPower r := by unfold total; ring
      _ = _ := by rw [mix_preserves]; unfold total; ring

theorem gather_power (s : Leaves n) :
    leafPower s = power (gather s).1 + detailPower (gather s).2 := by
  simpa only [split_gather] using split_power (gather s).1 (gather s).2

def leafCount : {k : ℕ} → Leaves k → ℕ
  | _, .tip _ => 1
  | _, .fork l r => leafCount l + leafCount r

def detailCount : {k : ℕ} → Details k → ℕ
  | _, .empty => 0
  | _, .node _ l r => 1 + detailCount l + detailCount r

theorem leaf_cost (s : Leaves n) : leafCount s = 2 ^ n := by
  induction s with
  | tip z => rfl
  | fork l r ihl ihr => rw [leafCount, ihl, ihr, pow_succ, Nat.mul_two]

/-- There is one auxiliary mode per gate. Including the root balances the count. -/
theorem register_cost (d : Details n) : detailCount d + 1 = 2 ^ n := by
  induction d with
  | empty => rfl
  | node z l r ihl ihr =>
    rw [detailCount, pow_succ, Nat.mul_two]
    omega

def negateAll : {k : ℕ} → Leaves k → Leaves k
  | _, .tip z => .tip (-z)
  | _, .fork l r => .fork (negateAll l) (negateAll r)

theorem negate_prepared (k : ℕ) (z : Mode) :
    negateAll (split z (blanks k)) = split (-z) (blanks k) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [blanks, split, mix_blank, negateAll, ih, scale_neg]

/-- A missed common half-turn on exactly the right half of the leaves. -/
def phaseFault : {k : ℕ} → Leaves (k + 1) → Leaves (k + 1)
  | _, .fork l r => .fork l (negateAll r)

theorem fault_as_input (k : ℕ) (z : Mode) :
    phaseFault (split z (blanks (k + 1))) =
      split 0 (.node z (blanks k) (blanks k)) := by
  simp only [blanks, split, mix_blank, phaseFault, negate_prepared]
  simp [mix, scale_neg]

theorem phase_defect (k : ℕ) (z : Mode) :
    gather (phaseFault (split z (blanks (k + 1)))) =
      (0, .node z (blanks k) (blanks k)) := by
  rw [fault_as_input, gather_split]

theorem fault_invisible (k : ℕ) (z : Mode) (w : Word (k + 1)) :
    power (leaf (phaseFault (split z (blanks (k + 1)))) w) =
      power (leaf (split z (blanks (k + 1))) w) := by
  simp only [blanks, split, phaseFault, mix_blank, negate_prepared, leaf]
  cases h : w 0 <;> simp [equal_split, scale_neg]

#print axioms probe_ports
#print axioms detector_iff
#print axioms detector_hamming
#print axioms measured_hamming
#print axioms measured_metric
#print axioms parity_alias
#print axioms omission_alias
#print axioms measured_relabel
#print axioms rigidity
#print axioms shear_reversible
#print axioms shear_stretches
#print axioms minimal_menu
#print axioms augmented_metric
#print axioms augmented_diameter
#print axioms augmented_gap
#print axioms extra_probe_obstruction
#print axioms aggregate_blind
#print axioms local_speed
#print axioms reachable_iff
#print axioms propagation
#print axioms unrestricted_jump
#print axioms gather_split
#print axioms split_gather
#print axioms full_echo
#print axioms equal_split
#print axioms split_power
#print axioms gather_power
#print axioms leaf_cost
#print axioms register_cost
#print axioms phase_defect
#print axioms fault_invisible

end
end Echo.History
