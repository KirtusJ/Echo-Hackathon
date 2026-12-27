import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# A local signed source for any finite Hermitian band

For M selected frequencies, use M possible source sites. Their weights
are the coefficients of a polynomial of degree < M. Evaluation nodes
are Fourier phases for one step between sites. No positivity, size
bound on weights, or control of discarded modes enters this theorem.
-/

noncomputable section
namespace First.Local
open Polynomial
open scoped ComplexConjugate

variable {M : ℕ}

/-- For fixed, distinct nodes the vector of complex weights is unique.
This includes the empty set and the identically zero target. -/
theorem complex_weights (β A : Fin M → ℂ) (hβ : Function.Injective β) :
    ∃! w : Fin M → ℂ, ∀ i, (∑ j, w j * β i ^ (j : ℕ)) = A i := by
  let p := Lagrange.interpolate Finset.univ β A
  have hp : p ∈ degreeLT ℂ M := by
    rw [mem_degreeLT]
    simpa using Lagrange.degree_interpolate_lt A
      (hβ.injOn (s := (Finset.univ : Finset (Fin M))))
  let w := degreeLTEquiv ℂ M ⟨p, hp⟩
  have hw (i : Fin M) : (∑ j, w j * β i ^ (j : ℕ)) = A i := by
    rw [← eval_eq_sum_degreeLTEquiv hp]
    exact Lagrange.eval_interpolate_at_node A hβ.injOn (Finset.mem_univ i)
  refine ⟨w, hw, fun v hv => ?_⟩
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hβ
  intro i
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hv, hw, sub_self]

/-- Conjugating a solution and using the partner row gives a second
solution. Uniqueness forces real weights. Self-paired nodes are allowed. -/
theorem real_weights (β A : Fin M → ℂ) (hβ : Function.Injective β)
    (partner : Fin M → Fin M) (hb : ∀ i, β (partner i) = conj (β i))
    (ha : ∀ i, A (partner i) = conj (A i)) :
    ∃ w : Fin M → ℝ, ∀ i, (∑ j, (w j : ℂ) * β i ^ (j : ℕ)) = A i := by
  obtain ⟨w, hw, hu⟩ := complex_weights β A hβ
  have hc : (fun j => conj (w j)) = w := by
    apply hu
    intro i
    have h := congrArg (starRingEnd ℂ) (hw (partner i))
    simpa only [map_sum, map_mul, map_pow, hb, ha, starRingEnd_apply, star_star] using h
  refine ⟨fun j => (w j).re, fun i => ?_⟩
  have hreal (j : Fin M) : ((w j).re : ℂ) = w j :=
    Complex.conj_eq_iff_re.mp (congrFun hc j)
  simpa only [hreal] using hw i

/-- Fourier transform at x cycles, with the negative sign convention. -/
def phase (x : ℝ) : ℂ := Complex.exp (((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  rw [phase, phase, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg,
    neg_mul, map_neg, neg_neg]

theorem phase_multiple (x : ℝ) (j : ℕ) : phase (j * x) = phase x ^ j := by
  rw [phase, phase, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem phase_injective {x y : ℝ} (hx : |x| < 1 / 2) (hy : |y| < 1 / 2)
    (he : phase x = phase y) : x = y := by
  have h (t : ℝ) (ht : |t| < 1 / 2) :
      -Real.pi < (((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I).im ∧
      (((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I).im ≤ Real.pi := by
    obtain ⟨l, r⟩ := abs_lt.mp ht
    simp only [Complex.mul_I_im, Complex.ofReal_re]
    constructor <;> nlinarith [Real.pi_pos]
  have ha := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (h x hx).1 (h x hx).2 (h y hy).1 (h y hy).2 he
  have hm := congrArg Complex.im ha
  simp only [Complex.mul_I_im, Complex.ofReal_re] at hm
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero) hm

#print axioms complex_weights
#print axioms real_weights
#print axioms phase_neg
#print axioms phase_multiple
#print axioms phase_injective

abbrev Mode := Fin 3 → ℤ
abbrev Site := Fin 3 → ℝ

/-- The whole cube contains the production ball. -/
def InCube (k : Mode) : Prop := ∀ a, -44 ≤ k a ∧ k a ≤ 44

/-- Balanced radix 89, since 89 = 2*44 + 1. -/
def code (k : Mode) : ℤ := k 0 + 89 * k 1 + 7921 * k 2

theorem code_bound {k : Mode} (h : InCube k) : |code k| ≤ 352484 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  rw [abs_le]
  unfold code
  omega

theorem code_injective {k l : Mode} (hk : InCube k) (hl : InCube l)
    (h : code k = code l) : k = l := by
  unfold code at h
  have hk₀ := hk 0
  have hl₀ := hl 0
  have hk₁ := hk 1
  have hl₁ := hl 1
  have h₀ : k 0 = l 0 := by
    have e : (k 1 - l 1) + 89 * (k 2 - l 2) = 0 := by omega
    omega
  have h₂ : k 2 = l 2 := by omega
  have h₁ : k 1 = l 1 := by omega
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

def direction : Site := ![1, 89, 7921]

/-- Site j is j*d with d = δ(1,89,7921), in box periods. -/
def site (δ : ℝ) (j : ℕ) : Site := fun a => j * δ * direction a

def dot (k : Mode) (x : Site) : ℝ := ∑ a, (k a : ℝ) * x a

def node (δ : ℝ) (k : Mode) : ℂ := phase (δ * (code k : ℝ))

theorem node_neg (δ : ℝ) (k : Mode) : node δ (-k) = conj (node δ k) := by
  have h : code (-k) = -code k := by simp only [code, Pi.neg_apply]; ring
  rw [node, node, h, Int.cast_neg, mul_neg, phase_neg]

theorem site_phase (δ : ℝ) (j : ℕ) (k : Mode) :
    phase (dot k (site δ j)) = node δ k ^ j := by
  rw [node, ← phase_multiple]
  congr 1
  rw [dot, Fin.sum_univ_three]
  simp only [site, show direction 0 = 1 by rfl, show direction 1 = 89 by rfl,
    show direction 2 = 7921 by rfl, code]
  push_cast
  ring

theorem separated {δ : ℝ} (hδ : 0 < δ) (hs : δ < 1 / 704969)
    {k l : Mode} (hk : InCube k) (hl : InCube l) (he : node δ k = node δ l) : k = l := by
  have h (v : Mode) (hv : InCube v) : |δ * (code v : ℝ)| < 1 / 2 := by
    have hc : |(code v : ℝ)| ≤ 352484 := by exact_mod_cast code_bound hv
    rw [abs_mul, abs_of_pos hδ]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc hδ.le) (by linarith)
  have eq := mul_left_cancel₀ hδ.ne' (phase_injective (h k hk) (h l hl) he)
  apply code_injective hk hl
  exact_mod_cast eq

theorem site_bound {δ ε : ℝ} (hδ : 0 < δ) (hε : ((M : ℝ) + 1) * δ * 7921 < ε)
    (j : Fin M) (a : Fin 3) : |site δ j a| < ε := by
  have hd : |direction a| ≤ 7921 := by
    fin_cases a
    · change |(1 : ℝ)| ≤ 7921
      norm_num
    · change |(89 : ℝ)| ≤ 7921
      norm_num
    · change |(7921 : ℝ)| ≤ 7921
      norm_num
  have hj : (j.val : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : j.val ≤ M + 1)
  rw [site, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ j.val * δ by positivity)]
  exact lt_of_le_of_lt
    (mul_le_mul (mul_le_mul_of_nonneg_right hj hδ.le) hd (abs_nonneg _) (by positivity)) hε

/-- The Fourier coefficients of a signed atomic measure at the prescribed sites. -/
def coefficient (δ : ℝ) (w : Fin M → ℝ) (k : Mode) : ℂ :=
  ∑ j, (w j : ℂ) * phase (dot k (site δ j))

theorem local_source {δ : ℝ} (hδ : 0 < δ) (hs : δ < 1 / 704969)
    (k : Fin M → Mode) (A : Fin M → ℂ)
    (hk : Function.Injective k) (hc : ∀ i, InCube (k i))
    (partner : Fin M → Fin M) (hp : ∀ i, k (partner i) = -k i)
    (ha : ∀ i, A (partner i) = conj (A i)) :
    ∃ w : Fin M → ℝ, ∀ i, coefficient δ w (k i) = A i := by
  have hi : Function.Injective (fun i => node δ (k i)) :=
    fun i j he => hk (separated hδ hs (hc i) (hc j) he)
  obtain ⟨w, hw⟩ := real_weights _ A hi partner (fun i => by rw [hp, node_neg]) ha
  exact ⟨w, fun i => by simpa only [coefficient, site_phase] using hw i⟩

#print axioms code_bound
#print axioms code_injective
#print axioms node_neg
#print axioms site_phase
#print axioms separated
#print axioms site_bound
#print axioms local_source

/-- Bounding the sum of absolute coordinates also bounds Euclidean
distance on the cover and hence distance after reducing modulo periods. -/
def extent (x : Site) : ℝ := ∑ a, |x a|

theorem extent_lt {δ ε : ℝ} (hδ : 0 < δ)
    (hε : ((M : ℝ) + 1) * δ * 7921 < ε / 3) (j : Fin M) :
    extent (site δ j) < ε := by
  rw [extent, Fin.sum_univ_three]
  linarith only [site_bound hδ hε j 0, site_bound hδ hε j 1, site_bound hδ hε j 2]

/-- The spacing can be chosen before seeing any amplitudes.
The weights can vary with the target and with the requested radius. -/
theorem arbitrarily_local (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ j : Fin M, extent (site δ j) < ε) ∧
      ∀ (k : Fin M → Mode) (A : Fin M → ℂ), Function.Injective k →
        (∀ i, InCube (k i)) → ∀ partner : Fin M → Fin M,
        (∀ i, k (partner i) = -k i) → (∀ i, A (partner i) = conj (A i)) →
        ∃ w : Fin M → ℝ, ∀ i, coefficient δ w (k i) = A i := by
  have hp : (0 : ℝ) < ((M : ℝ) + 1) * 7921 := by positivity
  have hm : (0 : ℝ) < min (1 / 704969) (ε / 3 / (((M : ℝ) + 1) * 7921)) := by
    positivity
  obtain ⟨δ, hd, h⟩ := exists_between hm
  obtain ⟨hs, hb⟩ := lt_min_iff.mp h
  refine ⟨δ, hd, extent_lt hd ?_, local_source hd hs⟩
  rw [lt_div_iff₀ hp] at hb
  linarith

/-- Instantiation for the proposed count and placement. No enumeration
of the grid or conversion from floating-point amplitudes is assumed proved. -/
theorem echo_local (k : Fin 356636 → Mode) (A : Fin 356636 → ℂ)
    (hk : Function.Injective k) (hc : ∀ i, InCube (k i))
    (partner : Fin 356636 → Fin 356636) (hp : ∀ i, k (partner i) = -k i)
    (ha : ∀ i, A (partner i) = conj (A i)) :
    (∀ j : Fin 356636, extent (site (1 / 10 ^ 13) j) < 1 / 1000) ∧
    ∃ w : Fin 356636 → ℝ, ∀ i, coefficient (1 / 10 ^ 13) w (k i) = A i := by
  exact ⟨extent_lt (by norm_num) (by norm_num),
    local_source (by norm_num) (by norm_num) k A hk hc partner hp ha⟩

#print axioms extent_lt
#print axioms arbitrarily_local
#print axioms echo_local

/-- Hermitian pairing is necessary for exact real weights, even if
roundoff in a Fourier table is small. -/
theorem coefficient_neg (δ : ℝ) (w : Fin M → ℝ) (k : Mode) :
    coefficient δ w (-k) = conj (coefficient δ w k) := by
  simp only [coefficient, site_phase, node_neg, map_sum, map_mul, map_pow,
    Complex.conj_ofReal]

theorem local_iff_hermitian {δ : ℝ} (hδ : 0 < δ) (hs : δ < 1 / 704969)
    (k : Fin M → Mode) (A : Fin M → ℂ)
    (hk : Function.Injective k) (hc : ∀ i, InCube (k i))
    (partner : Fin M → Fin M) (hp : ∀ i, k (partner i) = -k i) :
    (∃ w : Fin M → ℝ, ∀ i, coefficient δ w (k i) = A i) ↔
      ∀ i, A (partner i) = conj (A i) := by
  refine ⟨?_, local_source hδ hs k A hk hc partner hp⟩
  rintro ⟨w, hw⟩ i
  rw [← hw, ← hw i, hp, coefficient_neg]

/-- Arbitrarily small positive spacing cannot simply be replaced by
zero spacing. At zero spacing all the sites coincide at the origin. -/
theorem collapsed (w : Fin M → ℝ) (k : Mode) :
    coefficient 0 w k = ∑ j, (w j : ℂ) := by
  simp [coefficient, dot, site, phase]

#print axioms coefficient_neg
#print axioms local_iff_hermitian
#print axioms collapsed

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- An arbitrary prescribed centre is possible. Retune the target by
the inverse phase prior to interpolation. The offsets and their size
bound stay fixed. -/
theorem centred_source {δ : ℝ} (hδ : 0 < δ) (hs : δ < 1 / 704969)
    (k : Fin M → Mode) (A : Fin M → ℂ)
    (hk : Function.Injective k) (hc : ∀ i, InCube (k i))
    (partner : Fin M → Fin M) (hp : ∀ i, k (partner i) = -k i)
    (ha : ∀ i, A (partner i) = conj (A i)) (x : Site) :
    ∃ w : Fin M → ℝ, ∀ i,
      (∑ j, (w j : ℂ) * phase (dot (k i) (site δ j + x))) = A i := by
  let B := fun i => A i * phase (-dot (k i) x)
  have hb (i : Fin M) : B (partner i) = conj (B i) := by
    have hn : dot (-k i) x = -dot (k i) x := by
      simp only [dot, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    dsimp only [B]
    rw [ha, hp, hn, map_mul, ← phase_neg]
  obtain ⟨w, hw⟩ := local_source hδ hs k B hk hc partner hp hb
  refine ⟨w, fun i => ?_⟩
  have hdot (y : Site) : dot (k i) (y + x) = dot (k i) y + dot (k i) x := by
    simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  simp only [hdot, phase_add, ← mul_assoc, ← Finset.sum_mul]
  change coefficient δ w (k i) * phase (dot (k i) x) = A i
  rw [hw i]
  dsimp only [B]
  rw [mul_assoc, ← phase_add, neg_add_cancel]
  simp [phase]

#print axioms centred_source

/-- For a table that is not exactly Hermitian, first project onto the
Hermitian part. This preserves the real part of every exact Fourier sum
with a conjugate-paired multiplier. It need not preserve its imaginary
part, or the output of a floating-point implementation. -/
theorem real_readout (A : Fin M → ℂ) (partner : Fin M → Fin M)
    (hp : Function.Involutive partner) :
    ∃ B : Fin M → ℂ, (∀ i, B (partner i) = conj (B i)) ∧
      ∀ R : Fin M → ℂ, (∀ i, R (partner i) = conj (R i)) →
        (∑ i, B i * R i) = (((∑ i, A i * R i).re : ℝ) : ℂ) := by
  let B := fun i => (A i + conj (A (partner i))) / 2
  refine ⟨B, ?_, ?_⟩
  · intro i
    dsimp only [B]
    rw [hp i, map_div₀, map_add, map_ofNat]
    simp only [starRingEnd_apply, star_star, add_comm]
  intro R hr
  let e : Equiv.Perm (Fin M) := ⟨partner, partner, hp, hp⟩
  have hs : (∑ i, conj (A (partner i)) * R i) = conj (∑ i, A i * R i) := by
    rw [← Equiv.sum_comp e (fun i => A i * R i), map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change conj (A (partner i)) * R i = conj (A (partner i) * R (partner i))
    rw [map_mul, hr]
    simp only [starRingEnd_apply, star_star]
  rw [Complex.re_eq_add_conj, ← hs, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only [B]
  ring

/-- One real source vector works simultaneously for every such readout.
The weights are chosen before the multiplier, which can include time
evolution and a probe phase. -/
theorem local_real_readout {δ : ℝ} (hδ : 0 < δ) (hs : δ < 1 / 704969)
    (k : Fin M → Mode) (A : Fin M → ℂ)
    (hk : Function.Injective k) (hc : ∀ i, InCube (k i))
    (partner : Fin M → Fin M) (hp : ∀ i, k (partner i) = -k i) :
    ∃ w : Fin M → ℝ, ∀ R : Fin M → ℂ, (∀ i, R (partner i) = conj (R i)) →
      (∑ i, coefficient δ w (k i) * R i) = (((∑ i, A i * R i).re : ℝ) : ℂ) := by
  have invol : Function.Involutive partner := fun i => hk (by rw [hp, hp, neg_neg])
  obtain ⟨B, hb, hr⟩ := real_readout A partner invol
  obtain ⟨w, hw⟩ := local_source hδ hs k B hk hc partner hp hb
  refine ⟨w, fun R hR => ?_⟩
  simp only [hw]
  exact hr R hR

#print axioms real_readout
#print axioms local_real_readout

end First.Local
