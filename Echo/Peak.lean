import Echo.Device

/-!
A challenge from issue 3 (comment 8128637289). A spare blank lets a
balanced sampler implement a phase unavailable on two isolated ports.
The inputs below are real row amplitudes from the equal-address
preparation. The result concerns co-located power differences.
-/
noncomputable section
namespace Echo.Peak
open Echo.Carrier Echo.Device

def back (x : Mode) := J (J (J x))

/-- The balanced loop returns its auxiliary even on arbitrary input. -/
def phase (y : Bool) (x : Mode) :=
  let w := loop r r x
  (if y then w.1 else back w.1, w.2)

theorem available (y : Bool) (x : Mode) :
    phase y x = (act (r, if y then r else -r) x, (0 : Mode)) := by
  rcases x with ⟨a,b⟩
  cases y <;> ext <;>
    simp [phase,phase_loop,back,act,J]
  all_goals ring

def analyse (y : Bool) (a b : ℝ) : Mode × Mode :=
  let p := H ((a,0), back (b,0))
  arm (H (p.1, (phase y p.2).1))

def diff (y : Bool) (a b : ℝ) : ℝ :=
  let p := analyse y a b
  power p.1 - power p.2

theorem contrast (y : Bool) (a b : ℝ) :
    diff y a b = r * (a^2-b^2+(if y then -2 else 2)*a*b) := by
  have five : r^5 = r/4 := by
    calc
      _ = r*(r^2)^2 := by ring
      _ = _ := by rw [r_sq]; ring
  cases y <;> simp [diff,analyse,available,back,arm,H,mixer,J,power,act] <;>
    ring_nf <;> rw [five] <;> ring

/-- First-address identity gives the rows (r,0),(0,r). First-address
H gives (1/2,1/2),(1/2,-1/2). Subtract the second row's contrast. -/
def corr (x y : Bool) :=
  if x then diff y (r*r) (r*r) - diff y (r*r) (-(r*r))
  else diff y r 0 - diff y 0 r

theorem settings (x y : Bool) :
    corr x y = if x && y then -r else r := by
  cases x <;> cases y <;> simp [corr,contrast,← pow_two,r_sq] <;>
    ring_nf

theorem score :
    corr false false + corr false true + corr true false - corr true true =
      2 * Real.sqrt 2 := by
  have h : 0 < Real.sqrt 2 := by positivity
  simp [settings,r]
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

#print axioms available
#print axioms contrast
#print axioms settings
#print axioms score
end Echo.Peak
