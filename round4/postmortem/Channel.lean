import postmortem.History

/- One scalar observation of a binary history. A true symbol is a pulse.
   A false symbol is a pause. The observer counts ordered pulse/pause
   pairs. The two-sided context test and the future-only test differ. -/
namespace Echo.Channel
open Echo.History

abbrev Word := List Bool
def ones : Word → ℕ
  | [] => 0
  | true :: t => ones t + 1
  | false :: t => ones t
def zeros : Word → ℕ
  | [] => 0
  | true :: t => zeros t
  | false :: t => zeros t + 1
def score : Word → ℕ
  | [] => 0
  | true :: t => score t + zeros t
  | false :: t => score t

theorem counts (w : Word) : ones w + zeros w = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ones,zeros] <;> omega

theorem pulses (u v : Word) : ones (u++v) = ones u + ones v := by
  induction u with
  | nil => simp [ones]
  | cons b ws ih => cases b <;> simp [ones,ih]; omega

theorem pauses (u v : Word) : zeros (u++v) = zeros u + zeros v := by
  induction u with
  | nil => simp [zeros]
  | cons b ws ih => cases b <;> simp [zeros,ih]; omega

theorem concat (u v : Word) :
    score (u++v) = score u + score v + ones u * zeros v := by
  induction u with
  | nil => simp [ones,score]
  | cons b ws ih => cases b <;> simp [ones,score,pauses,ih]; ring

def Context (u v : Word) : Prop :=
  ∀ l r : Word, score ((l++u)++r) = score ((l++v)++r)
def Future (u v : Word) : Prop :=
  ∀ r : Word, score (u++r) = score (v++r)

theorem future_test (u v : Word) :
    Future u v ↔ ones u = ones v ∧ score u = score v := by
  constructor
  · intro f
    have h := f []
    have z := f [false]
    simp at h
    simp [concat,score,zeros,h] at z
    exact ⟨z,h⟩
  · rintro ⟨p,a⟩ r
    simp only [concat,p,a]

theorem context_test (u v : Word) :
    Context u v ↔ ones u = ones v ∧ zeros u = zeros v ∧ score u = score v := by
  constructor
  · intro f
    have g : Future u v := fun r => f [] r
    obtain ⟨p,a⟩ := (future_test u v).mp g
    have l := f [true] []
    simp [score,a] at l
    exact ⟨p,l,a⟩
  · rintro ⟨p,q,a⟩ l r
    simp only [concat,pulses,p,q,a]

theorem future_forgets_time : Future [] [false] ∧ ¬Context [] [false] := by
  simp [future_test, context_test, ones, zeros, score]

theorem fixed_time {u v : Word} (t : u.length = v.length) :
    Context u v ↔ Future u v := by
  rw [future_test, context_test]
  have a := counts u
  have b := counts v
  omega

theorem image (w : Word) : Reaches (ones w) (zeros w) (score w) := by
  induction w using List.reverseRecOn with
  | nil => exact Reaches.start
  | append_singleton w b h =>
    cases b
    · simpa [pulses,pauses,concat,ones,zeros,score] using Reaches.pause h
    · simpa [pulses,pauses,concat,ones,zeros,score] using Reaches.pulse h

theorem realise {p q a : ℕ} (h : Reaches p q a) :
    ∃ w : Word, ones w = p ∧ zeros w = q ∧ score w = a := by
  induction h with
  | start => exact ⟨[],rfl,rfl,rfl⟩
  | pulse _ ih =>
    obtain ⟨w,rfl,rfl,rfl⟩ := ih
    exact ⟨w++[true],by simp [pulses,pauses,concat,ones,zeros,score]⟩
  | pause _ ih =>
    obtain ⟨w,rfl,rfl,rfl⟩ := ih
    exact ⟨w++[false],by simp [pulses,pauses,concat,ones,zeros,score]⟩

theorem merge : Context [true,false,false,true] [false,true,true,false] := by
  rw [context_test]
  decide

/-- A model choice: extend the action by inverse generators. -/
structure H where
  p : ℤ
  q : ℤ
  a : ℤ
  deriving DecidableEq, Repr

def enc (w : Word) : H := ⟨ones w,zeros w,score w⟩
def join (x y : H) : H := ⟨x.p+y.p, x.q+y.q, x.a+y.a+x.p*y.q⟩
def unitH : H := ⟨0,0,0⟩
def undo (x : H) : H := ⟨-x.p,-x.q,x.p*x.q-x.a⟩
def X : H := enc [true]
def Y : H := enc [false]
def comm (x y : H) := join (join (join x y) (undo x)) (undo y)

theorem image_product (u v : Word) : enc (u++v) = join (enc u) (enc v) := by
  simp [enc,join,pulses,pauses,concat]

theorem faithful (u v : Word) : Context u v ↔ enc u = enc v := by
  simp [context_test,enc]

theorem assoc (x y z : H) : join (join x y) z = join x (join y z) := by
  simp only [join, H.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem neutral (x : H) : join x unitH = x ∧ join unitH x = x := by
  cases x; simp [join,unitH]

theorem inverse (x : H) : join x (undo x) = unitH ∧ join (undo x) x = unitH := by
  simp [join,undo,unitH]

theorem bracket (x y : H) : comm x y = ⟨0,0,x.p*y.q-y.p*x.q⟩ := by
  simp only [comm,join,undo,H.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem independent : comm X Y = ⟨0,0,1⟩ := by decide

theorem central (x y z : H) : join (comm x y) z = join z (comm x y) := by
  rw [bracket]
  simp [join, add_comm]

theorem normal (x : H) :
    join (join ⟨0,x.q,0⟩ ⟨x.p,0,0⟩) ⟨0,0,x.a⟩ = x := by
  cases x; simp [join]

def dilate (r : ℤ) (x : H) : H := ⟨r*x.p,r*x.q,r^2*x.a⟩
theorem scales (r : ℤ) (x y : H) :
    dilate r (join x y) = join (dilate r x) (dilate r y) := by
  simp only [join,dilate,H.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

/-- Padding with pauses on the left leaves the response to every future
    suffix unchanged. Thus at-most-n future classes occur at time n too. -/
theorem padding (w : Word) (m : ℕ) :
    ∃ v : Word, Future v w ∧ v.length = w.length + m := by
  induction m with
  | zero => exact ⟨w,fun _ => rfl,rfl⟩
  | succ m ih =>
    obtain ⟨v,h,t⟩ := ih
    exact ⟨false :: v,fun r => h r, by simp [t, Nat.add_assoc]⟩

/-- Context counts at distinct word lengths are disjoint. -/
theorem lengths {u v : Word} (h : Context u v) : u.length = v.length := by
  obtain ⟨a,b,_⟩ := (context_test u v).mp h
  rw [← counts u, ← counts v, a,b]

open Finset
def upto (n : ℕ) := ∑ i ∈ range (n+1), volume i

theorem quartic (n : ℕ) :
    24 * upto n = (n+1)*(n^3+n^2+10*n+24) := by
  induction n with
  | zero => simp [upto,volume,row]
  | succ n ih =>
    have h : upto (n+1) = upto n + volume (n+1) := sum_range_succ volume (n+1)
    rw [h]
    have hn := cubic (n+1)
    nlinarith

theorem measured_upto : upto 36 = 74518 := by
  have h := quartic 36
  norm_num at h
  omega

#print axioms padding
#print axioms lengths
#print axioms quartic
#print axioms measured_upto
#print axioms counts
#print axioms pulses
#print axioms pauses
#print axioms concat
#print axioms future_test
#print axioms context_test
#print axioms future_forgets_time
#print axioms fixed_time
#print axioms image
#print axioms realise
#print axioms merge
#print axioms image_product
#print axioms faithful
#print axioms assoc
#print axioms neutral
#print axioms inverse
#print axioms bracket
#print axioms independent
#print axioms central
#print axioms normal
#print axioms scales
end Echo.Channel
