import Echo.Dials
import Echo.Projection

/-!
Finite words approximate arbitrary *preparations* and rank-one *weights*.
A sequence of finite settings is chosen for the template, once, and must
work for every test signal. Convergence of a reading is pointwise in that
signal. There is no uniform bound on the switching time claimed here.
-/
noncomputable section
namespace Echo.Closure
open Real Filter Topology Echo.DenseKit Echo.Dials Echo.Control Echo.History

variable {n : ℕ}

def available (d : Dial) : Prop := ∃ k : ℤ, d = dial (k*angle)

def allowed : {n : ℕ} → Plan n → Prop
  | _, .tip d => available d
  | _, .join d l r => available d ∧ allowed l ∧ allowed r

def near (u : ℕ → Mode) (v : Mode) :=
  Tendsto (fun i => (u i).1) atTop (𝓝 v.1) ∧ Tendsto (fun i => (u i).2) atTop (𝓝 v.2)

def good (d : ℕ → Dial) (t : Dial) :=
  Tendsto (fun i => (d i).c) atTop (𝓝 t.c) ∧ Tendsto (fun i => (d i).s) atTop (𝓝 t.s)

theorem compile_dial (t : Dial) :
    ∃ d : ℕ → Dial, (∀ i, available (d i)) ∧ good d t := by
  obtain ⟨k,h⟩ := limits t
  exact ⟨fun i => dial (k i * angle),fun i => ⟨k i,rfl⟩,h⟩

theorem near_phase {d : ℕ → Dial} {t : Dial} (h : good d t) {u : ℕ → Mode} {z : Mode}
    (a : near u z) : near (fun i => phaseOn (d i) (u i)) (phaseOn t z) :=
  ⟨(h.1.mul a.1).sub (h.2.mul a.2), (h.2.mul a.1).add (h.1.mul a.2)⟩

theorem near_back {d : ℕ → Dial} {t : Dial} (h : good d t) (z : Mode) :
    near (fun i => phaseOff (d i) z) (phaseOff t z) :=
  ⟨(h.1.mul tendsto_const_nhds).sub (h.2.neg.mul tendsto_const_nhds),
   (h.2.neg.mul tendsto_const_nhds).add (h.1.mul tendsto_const_nhds)⟩

theorem near_both {d : ℕ → Dial} {t : Dial} (h : good d t) {u v : ℕ → Mode} {x y : Mode}
    (a : near u x) (b : near v y) :
    near (fun i => (Control.fork (d i) (u i,v i)).1) (Control.fork t (x,y)).1 ∧
    near (fun i => (Control.fork (d i) (u i,v i)).2) (Control.fork t (x,y)).2 :=
  ⟨⟨(h.1.mul a.1).add (h.2.mul b.1), (h.1.mul a.2).add (h.2.mul b.2)⟩,
   ⟨(h.2.mul a.1).sub (h.1.mul b.1), (h.2.mul a.2).sub (h.1.mul b.2)⟩⟩

theorem near_const (z : Mode) : near (fun _ => z) z :=
  ⟨tendsto_const_nhds,tendsto_const_nhds⟩

theorem compile_plan (p : Plan n) :
    ∃ q : ℕ → Plan n, (∀ i, allowed (q i)) ∧
    (∀ u z, near u z → ∀ w, near (fun i => leaf (send (q i) (u i) (blanks n)) w)
      (leaf (send p z (blanks n)) w)) ∧
    (∀ y, near (fun i => (pull (q i) y).1) (pull p y).1) := by
  induction p with
  | tip t =>
    obtain ⟨d,ok,h⟩ := compile_dial t
    refine ⟨fun i => .tip (d i),ok,?_,?_⟩
    · intro u z a w
      exact near_phase h a
    · intro y
      cases y
      exact near_back h _
  | @join n t l r il ir =>
    obtain ⟨d,ok,h⟩ := compile_dial t
    obtain ⟨a,oa,sa,ra⟩ := il
    obtain ⟨b,ob,sb,rb⟩ := ir
    refine ⟨fun i => .join (d i) (a i) (b i),fun i => ⟨ok i,oa i,ob i⟩,?_,?_⟩
    · intro u z hz w
      have e := near_both h hz (near_const 0)
      simp only [send,blanks,leaf]
      cases he : w 0
      · exact sa _ _ e.1 _
      · exact sb _ _ e.2 _
    · intro y
      cases y with
      | fork u v => exact (near_both h (ra u) (rb v)).1

theorem dense_filter (x : Leaves n) (hx : leafPower x = 1) :
    ∃ q : ℕ → Plan n, (∀ i, allowed (q i)) ∧
     (∀ w, near (fun i => leaf (template (q i)) w) (leaf x w)) ∧
     (∀ y, Tendsto (fun i => power (pull (q i) y).1)
       atTop (𝓝 (power (Projection.inner x y)))) := by
  obtain ⟨p,rfl⟩ := universal x hx
  obtain ⟨q,oq,s,r⟩ := compile_plan p
  refine ⟨q,oq,s _ _ (near_const (1,0)),?_⟩
  intro y
  rw [← Projection.root]
  exact ((r y).1.pow 2).add ((r y).2.pow 2)

#print axioms compile_plan
#print axioms dense_filter
end Echo.Closure
