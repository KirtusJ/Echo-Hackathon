import Echo.History
import Echo.Device
import Echo.Optics
import Echo.Exact
import Echo.Records
import Echo.Retune

/-!
Link integer replay to real gates and close the two-mode preparation chart.
This proves the mathematical decoding identities. It is not a verification
of a compiler, video codec, or implementation of the file reader.
-/
noncomputable section
namespace Echo.Link

def read (k : ℕ) (p : Exact.IQ) : History.Mode :=
  (History.gain^k * p.1, History.gain^k * p.2)

theorem out_step (k : ℕ) (p : Exact.IQ) :
    let m := History.mix (read k p,0)
    (read (k+1) p,read (k+1) (Exact.j p)) = (m.1,History.tick m.2) := by
  ext <;> simp [read,History.tick,History.mix,History.scale,Exact.j,pow_succ] <;> ring

theorem in_step (k : ℕ) (x y : Exact.IQ) :
    (read (k+1) (Exact.merge x y).1,read (k+1) (Exact.merge x y).2) =
      History.mix (read k x, -History.tick (read k y)) := by
  ext <;> simp [read,History.tick,History.mix,History.scale,Exact.merge,Exact.unj,pow_succ] <;> ring

theorem gain_cancel (n : ℕ) : History.gain^(2*n) * (2:ℝ)^n = 1 := by
  rw [pow_mul, ← mul_pow, History.gain_sq, show (1:ℝ)/2 * 2 = 1 by norm_num, one_pow]

theorem decode_amp (n : ℕ) (p : Exact.IQ) :
    read (2*n) (Exact.amp n p) = read 0 p := by
  ext <;> simp [read, Exact.amp, ← mul_assoc, gain_cancel]

theorem final_echo (n : ℕ) (p : Exact.IQ) :
    let r := Exact.receive (Exact.emit n p)
    read (2*n) r.1 = read 0 p ∧ r.2 = Exact.blanks n := by
  simp [Exact.clean, decode_amp]

theorem diagnosed (n : ℕ) (p : Exact.IQ) :
    let r := Exact.receive (.pair (Exact.emit n p) (Exact.flip (Exact.emit n (Exact.j p))))
    read (2*(n+1)) r.1 = 0 ∧
    match r.2 with
    | .empty => False
    | .fork d _ _ => read (2*(n+1)) d = read 0 p := by
  simp only [Exact.scar, decode_amp]
  simp [read]

theorem from_devices (x y z : ℝ) (h : x^2+y^2+z^2=1) :
    ∃ c s a b d e : ℝ, c^2+s^2=1 ∧ a^2+b^2=1 ∧ d^2+e^2=1 ∧
      let base := Device.mixer c s ((1,0),0)
      let l := Device.loop a b base.1
      let r := Device.loop d e base.2
      let u : Optics.Pair := ⟨l.1.1,l.1.2,r.1.1,r.1.2⟩
      l.2 = 0 ∧ r.2 = 0 ∧ Optics.S u = 1 ∧ Optics.X u = x ∧ Optics.Y u = y ∧ Optics.Z u = z := by
  obtain ⟨w, hw, hx, hy, hz⟩ := Optics.onto x y z h
  have hn : Carrier.power (w.a,w.b) + Carrier.power (w.c,w.d) = 1 := by
    simpa [Optics.S, Carrier.power, add_assoc] using hw
  obtain ⟨c,s,a,b,d,e,hu,hv,ht,hl,hr⟩ := Device.prepare _ _ hn
  refine ⟨c,s,a,b,d,e,hu,hv,ht,?_⟩
  simp only [hl,hr]
  exact ⟨trivial,trivial,hw,hx,hy,hz⟩

open Echo.Bell Echo.Records Echo.Retune
set_option maxHeartbeats 800000 in
theorem calibrated {ι : Type} [Fintype ι] (p q : ι → ℝ) (hp : energy p = 1) (hq : energy q = 1)
    (c s : ℝ) (u : c^2+s^2=1) (x y a b : Bool) :
    let f := observedAt p q c s x y
    0 ≤ f a b ∧ f a false + f a true = 1/2 ∧ f false b + f true b = 1/2 := by
  dsimp
  constructor
  · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  simp only [observedAt, expansion,hp,hq]
  constructor
  · cases x <;> cases y <;> cases a <;> simp [A, H, rot] <;>
      ring_nf <;> simp [h_sq, show h^4 = 1/4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, h_sq]; norm_num] <;> linarith
  · cases x <;> cases y <;> cases b <;> simp [A, H, rot] <;>
      ring_nf <;> simp [h_sq, show h^4 = 1/4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, h_sq]; norm_num] <;> linarith

#print axioms out_step
#print axioms in_step
#print axioms final_echo
#print axioms diagnosed
#print axioms from_devices
#print axioms calibrated
end Echo.Link
