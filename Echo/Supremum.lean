import Echo.Distance

/-!
The sharp operational distance. The supremum over our synthesizable
filter subfamily equals the familiar pure-state trace distance. No
completeness-of-measurements postulate or spectral theorem is needed.
The maximum may be reached only in the closure of this subfamily.
-/
noncomputable section
namespace Echo.Supremum
open Filter Topology Echo.Control Echo.History Echo.Projection Echo.Closure Echo.Distance
variable {n : ℕ}

def star (a : Mode) : Mode := (a.1,-a.2)
def scalar (r : ℝ) : Mode := (r,0)

def minus : {n : ℕ} → Leaves n → Leaves n → Leaves n
  | _, .tip x,.tip y => .tip (x-y)
  | _, .fork x y,.fork u v => .fork (minus x u) (minus y v)

theorem inner_flip (x y : Leaves n) : inner y x = star (inner x y) := by
  induction x with
  | tip x =>
    cases y
    ext <;> simp [star,inner,product] <;> ring
  | fork _ _ l r =>
    cases y
    simp only [inner,l,r]
    ext <;> simp [star]
    ring

theorem abs_flip (x y : Leaves n) : power (inner y x) = power (inner x y) := by
  rw [inner_flip x y]
  simp [star,power]

theorem norm (x : Leaves n) : inner x x = scalar (leafPower x) := by
  induction x with
  | tip z => ext <;> simp [inner,product,leafPower,scalar,power] <;> ring
  | fork _ _ l r => simp [inner,l,r,leafPower,scalar]

theorem minus_inner (t u v : Leaves n) :
    inner t (minus u v) = inner t u - inner t v := by
  induction t with
  | tip x => cases u; cases v; ext <;> simp [inner,minus,product] <;> ring
  | fork _ _ l r =>
    cases u; cases v
    simp only [minus,inner,l,r]
    ext <;> simp <;> ring

theorem scale_norm (a : ℝ) (z : Leaves n) :
    leafPower (twist (scalar a) z) = a^2*leafPower z := by
  induction z with
  | tip _ => simp [leafPower,twist,scalar,power,Carrier.act]; ring
  | fork _ _ l r => simp only [leafPower,twist,l,r]; ring

def vec (x y : Leaves n) (d : ℝ) :=
  minus (twist (scalar (1+d)) x) (twist (star (inner x y)) y)

theorem first (x y : State n) (d : ℝ) (e : d^2+power (inner x.val y.val)=1) :
    inner x.val (vec x.val y.val d) = scalar (d*(1+d)) := by
  rw [vec,minus_inner,phase_inner,phase_inner,norm,x.property]
  unfold power at e
  ext <;> simp [star,scalar,Carrier.act] <;> linarith

theorem second (x y : State n) (d : ℝ) :
    inner y.val (vec x.val y.val d) = Carrier.act (scalar d) (star (inner x.val y.val)) := by
  rw [vec,minus_inner,phase_inner,phase_inner,norm,y.property,inner_flip x.val y.val]
  ext <;> simp [star,scalar,Carrier.act] <;> ring

theorem vec_energy (x y : State n) (d : ℝ) (e : d^2+power (inner x.val y.val)=1) :
    leafPower (vec x.val y.val d) = 2*d^2*(1+d) := by
  let z := vec x.val y.val d
  have a : inner z x.val = star (scalar (d*(1+d))) := by
    rw [inner_flip x.val z, first x y d e]
  have b : inner z y.val = star (Carrier.act (scalar d) (star (inner x.val y.val))) := by
    rw [inner_flip y.val z,second x y d]
  have r : inner z z = inner z (minus (twist (scalar (1+d)) x.val)
      (twist (star (inner x.val y.val)) y.val)) := rfl
  rw [norm,minus_inner,phase_inner,phase_inner,a,b] at r
  have v := congrArg Prod.fst r
  change leafPower z = _
  simp [scalar,star,Carrier.act] at v
  unfold power at e
  linear_combination v - d*e

/-- A real polynomial sum-of-squares certificate for the spectral bound. -/
theorem gap_identity (a b c : Mode) (d : ℝ) (e : d^2+power c=1) :
    power (Carrier.act (scalar (1+d)) a - Carrier.act (star c) b) -
    power (Carrier.act (scalar (1+d)) b - Carrier.act c a) =
    2*d*(1+d)*(power a-power b) := by
  unfold power at e
  simp [power,scalar,star,Carrier.act]
  linear_combination -(a.1^2+a.2^2-b.1^2-b.2^2)*e

theorem bound (x y : State n) (f : Leaves n) (hf : leafPower f = 1)
    (d : ℝ) (hd : 0 < d) (e : d^2+power (inner x.val y.val)=1) :
    power (inner f x.val) - power (inner f y.val) ≤ d := by
  have b := cauchy_unit f (vec x.val y.val d) hf
  rw [vec_energy x y d e,vec,minus_inner,phase_inner,phase_inner] at b
  have k := gap_identity (inner f x.val) (inner f y.val) (inner x.val y.val) d e
  apply le_of_mul_le_mul_left _ (show 0 < 2*d*(1+d) by positivity)
  linarith [power_nonneg (Carrier.act (scalar (1+d)) (inner f y.val) -
    Carrier.act (inner x.val y.val) (inner f x.val))]

theorem upper (x y : State n) (d : ℝ) (hd : 0 < d)
    (e : d^2+power (inner x.val y.val)=1) : separation x y ≤ d := by
  apply separation_le
  intro p _
  have i : leafPower (template p) = 1 := by
    rw [template,energy,(detail_zero _).mpr rfl]
    norm_num [power]
  have j := bound x y _ i d hd e
  have k := bound y x _ i d hd (by rw [abs_flip x.val y.val]; exact e)
  unfold weight
  rw [root,root,abs_le]
  exact ⟨by linarith,j⟩

theorem reach (x y : State n) (f : Leaves n) (hf : leafPower f = 1) :
    power (inner f x.val) - power (inner f y.val) ≤ separation x y := by
  obtain ⟨q,hq,_,h⟩ := dense_filter f hf
  apply le_of_tendsto ((h x.val).sub (h y.val))
  exact Eventually.of_forall (fun i => le_trans (le_abs_self _) (witness_le x y _ (hq i)))

theorem sharp (x y : State n) (d : ℝ) (hd : 0 < d)
    (e : d^2+power (inner x.val y.val)=1) : d ≤ separation x y := by
  let g := vec x.val y.val d
  let r := Real.sqrt (leafPower g)
  have m : leafPower g = 2*d^2*(1+d) := vec_energy x y d e
  have h : 0 < leafPower g := by rw [m]; positivity
  have u : r^2 = leafPower g := Real.sq_sqrt h.le
  have s : (r⁻¹)^2*leafPower g = 1 := by rw [inv_pow,u,inv_mul_cancel₀ h.ne']
  have f := reach x y (twist (scalar r⁻¹) g) (by rw [scale_norm,s])
  rw [abs_flip x.val,abs_flip y.val,phase_inner,phase_inner,first x y d e,second x y d] at f
  have l : (r⁻¹)^2*leafPower g*d = d := by rw [s,one_mul]
  rw [m] at l
  suffices eq : power (Carrier.act (scalar r⁻¹) (scalar (d*(1+d)))) -
      power (Carrier.act (scalar r⁻¹) (Carrier.act (scalar d) (star (inner x.val y.val)))) = d by
    rwa [eq] at f
  simp [power,Carrier.act,scalar,star]
  unfold power at e
  linear_combination l - (r⁻¹)^2*d^2*e

theorem formula (x y : State n) :
    separation x y = Real.sqrt (1-power (inner x.val y.val)) := by
  have h : 0 ≤ 1-power (inner x.val y.val) := by
    linarith [cauchy_unit _ y.val x.property,y.property]
  let d := Real.sqrt (1-power (inner x.val y.val))
  have e : d^2+power (inner x.val y.val)=1 := by rw [show d^2 = _ from Real.sq_sqrt h]; ring
  rcases (show 0 ≤ d from Real.sqrt_nonneg _).eq_or_lt with hz|hd
  · have q := (same_ray _ _ x.property y.property).mp (by nlinarith)
    exact ((quotient x y).mpr q).trans hz
  · exact le_antisymm (upper x y d hd e) (sharp x y d hd e)

#print axioms gap_identity
#print axioms upper
#print axioms sharp
#print axioms formula
end Echo.Supremum
