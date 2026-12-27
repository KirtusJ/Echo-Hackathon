import postmortem.Channel

namespace Echo.Channel

/- A readout which makes composition a sum of translations cannot see
   the area coordinate, even with arbitrarily many output axes. -/
variable {V : Type*} [AddCommGroup V] (f : H → V)
  (law : ∀ x y, f (join x y) = f x + f y)
include law

theorem invisible (x y : H) : f (comm x y) = f unitH := by
  have h : f (join x y) = f (join y x) := by rw [law,law,add_comm]
  unfold comm
  rw [law,law,h,← law,← law,assoc y x, (inverse x).1, (neutral y).1, (inverse y).1]

theorem forgets_area (x : H) : f x = f ⟨x.p,x.q,0⟩ := by
  have h := invisible f law ⟨x.a,0,0⟩ ⟨0,1,0⟩
  rw [bracket] at h
  simp only [mul_one,zero_mul,sub_zero] at h
  have j : join ⟨x.p,x.q,0⟩ ⟨0,0,x.a⟩ = x := by cases x; simp [join]
  calc
    f x = f (join ⟨x.p,x.q,0⟩ ⟨0,0,x.a⟩) := congrArg f j.symm
    _ = f ⟨x.p,x.q,0⟩ := by rw [law,h,← law,(neutral _).1]

theorem translation_failure : ¬ Function.Injective f := by
  intro inj
  have h := inj (invisible f law X Y)
  rw [independent] at h
  exact (by decide : (⟨0,0,1⟩ : H) ≠ unitH) h

#print axioms invisible
#print axioms forgets_area
#print axioms translation_failure
end Echo.Channel
