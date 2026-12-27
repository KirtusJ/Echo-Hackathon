import Std

/- The weights are UNORM16. This file uses only the Lean 4.19.0 standard library.
   Theorems concern arithmetic over mathematical naturals. The executable reads
   the bytes exposed by empstream and checks an independent Bernstein form.
   No compilation or host correctness theorem is implied. -/

namespace Coverage

def N : Nat := 65535
def numerator (i : Nat) := i*i*(3*N - 2*i)
-- 4294836225 = N², an odd denominator. Addition rounds without a tie.
def encode (y : Nat) := (y + 2147418112) / 4294836225
def weight (i : Nat) := encode (numerator i)
def nearest (y w : Nat) := 2*y < (2*w+1)*4294836225 ∧
  (2*w)*4294836225 < 2*y+4294836225

theorem unique_code (y w : Nat) : nearest y w ↔ w = encode y := by
  unfold nearest encode
  omega

theorem code_complement (a b : Nat) (h : a+b=N*N*N) : encode a + encode b = N := by
  unfold encode
  unfold N at *
  omega

theorem geometry (i : Nat) (hi : i ≤ N) :
    numerator i = i*i*(i+3*(N-i)) := by
  unfold numerator
  congr 1
  omega

theorem symmetry (i : Nat) (hi : i ≤ N) : weight i + weight (N-i) = N := by
  apply code_complement
  have h : i + (N-i) = N := by omega
  let x := N-i
  have hx : x ≤ N := by omega
  have hy : N-x = i := by omega
  change numerator i + numerator x = N*N*N
  rw [geometry i hi, geometry x hx, hy]
  change i*i*(i + 3*x)+x*x*(x + 3*i) = N*N*N
  calc
    _ = (i+x)*(i+x)*(i+x) := by
      simp only [show (3:Nat)=1+1+1 by decide, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      ac_rfl
    _ = _ := by rw [show i+x=N from h]

-- A step changes the unrounded numerator by 6*x*y + 3*N - 2,
-- with x+y=N-1. The product bound controls the rounded step.
private theorem first_difference (x y : Nat) :
    (x+1)*(x+1)*(x+1+3*y) =
      x*x*(x+3*(1+y)) + 6*(x*y) + 3*(x+1+y) - 2 := by
  have h : (x+1)*(x+1)*(x+1+3*y) + 2 =
      x*x*(x+3*(1+y)) + 6*(x*y) + 3*(x+1+y) := by
    simp only [show (6:Nat)=3+3 by decide, show (3:Nat)=1+1+1 by decide,
      show (2:Nat)=1+1 by decide, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    ac_rfl
  omega

private theorem product_bound_aux (x y : Nat) (h : x ≤ y) :
    4*(x*y) ≤ (x+y)*(x+y) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : (x+(x+d))*(x+(x+d)) = 4*(x*(x+d)) + d*d := by
    simp only [show (4:Nat)=1+1+1+1 by decide, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    ac_rfl
  omega

private theorem product_bound (x y : Nat) :
    4*(x*y) ≤ (x+y)*(x+y) := by
  rcases Nat.le_total x y with h|h
  · exact product_bound_aux x y h
  · rw [Nat.mul_comm x y, Nat.add_comm x y]
    exact product_bound_aux y x h

theorem steps (i : Nat) (hi : i < N) :
    weight i ≤ weight (i+1) ∧ weight (i+1) ≤ weight i + 2 := by
  let y := N-(i+1)
  have hxy : i+y = 65534 := by unfold y; unfold N at *; omega
  have hb := product_bound i y
  rw [hxy] at hb
  have he : numerator (i+1) = numerator i + 6*(i*y) + 3*N - 2 := by
    rw [geometry (i+1) hi, geometry i (Nat.le_of_lt hi), show N-i=1+y by unfold y; omega]
    change (i+1)*(i+1)*(i+1+3*y) = _
    rw [first_difference, show i+1+y=N by unfold y; omega]
  unfold weight encode
  rw [he]
  unfold N at *
  omega

theorem endpoints : weight 0 = 0 ∧ weight N = N := by decide

theorem in_range (i : Nat) (hi : i ≤ N) : weight i ≤ N := by
  have h := symmetry i hi
  omega

theorem no_overflow (i : Nat) (hi : i ≤ N) :
    2*i ≤ 3*N ∧ i*i < 2^32 ∧ numerator i + 2147418112 < 2^50 := by
  have e := Nat.mul_le_mul hi hi
  have g := Nat.mul_le_mul e (Nat.sub_le (3*N) (2*i))
  unfold numerator
  unfold N at *
  omega

theorem stream_address (turn i : Nat) (ht : turn < 1024) (hi : i < 64) :
    64*turn+i ≤ N ∧ 128+2*i+1 < 256 ∧ 128*turn+2*i+1 < 131072 ∧
    2*(64*turn+i) = 128*turn + 2*i := by
  unfold N
  omega

-- Finite precision creates a plateau even on a strictly increasing real curve.
theorem threshold (i : Nat) (hi : i ≤ N) : weight i = 0 ↔ i < 105 := by
  have monotone (a b : Nat) (hab : a ≤ b) (hb : b ≤ N) : weight a ≤ weight b := by
    induction hab with
    | refl => exact Nat.le_refl _
    | @step n _ ih =>
      have hn : n < N := hb
      exact Nat.le_trans (ih (Nat.le_of_lt hn)) (steps n hn).1
  by_cases hh : i ≤ 104
  · have hu := monotone i 104 hh (by decide)
    have h : weight 104 = 0 := by decide
    omega
  · have hu := monotone 105 i (by omega) hi
    have h : weight 105 = 1 := by decide
    omega

theorem characterization (i w : Nat) (hi : i ≤ N) :
    nearest (i*i*(i+3*(N-i))) w ↔ w = weight i := by
  rw [weight, geometry i hi, unique_code]

-- One turn writes 64 words. Every requested index has a turn and a slot.
theorem split_index (i : Nat) (hi : i ≤ N) :
    i/64 < 1024 ∧ i%64 < 64 ∧ 64*(i/64)+i%64 = i := by
  unfold N at *
  omega

theorem byte_pair (i : Nat) (hi : i ≤ N) :
    weight i % 256 < 256 ∧ weight i / 256 < 256 ∧
    weight i % 256 + 256*(weight i / 256) = weight i := by
  have h := in_range i hi
  unfold N at h
  omega

#print axioms unique_code
#print axioms symmetry
#print axioms steps
#print axioms endpoints
#print axioms in_range
#print axioms no_overflow
#print axioms stream_address

#print axioms threshold
#print axioms characterization
#print axioms split_index
#print axioms byte_pair
end Coverage

private def word (buf : ByteArray) (i : Nat) : Nat :=
  buf[2*i]!.toNat + 256 * buf[2*i+1]!.toNat

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "supply ease.bin")
  let buf ← IO.FS.readBinFile path
  let n := Coverage.N
  unless buf.size == 2*(n+1) do throw (IO.userError "expected precisely 131072 bytes")
  let mut prev := 0
  let mut flats := 0
  let mut doubles := 0
  let mut largest := 0
  let mut first := n
  for i in [0:n+1] do
    let w := word buf i
    -- Check using the Bernstein form, without trusting the quotient formula.
    let v := i*i*(i+3*(n-i))
    let scaled := w*n*n
    let err := (v-scaled)+(scaled-v)
    unless 2*err < n*n do throw (IO.userError s!"nearest violation at {i}")
    unless w + word buf (n-i) == n do throw (IO.userError s!"complement violation at {i}")
    unless prev ≤ w && w ≤ prev + 2 do throw (IO.userError s!"step violation at {i}")
    if i > 0 && w == prev then flats := flats+1
    if w == prev+2 then doubles := doubles+1
    if w > 0 then first := min i first
    largest := max largest err
    prev := w
  IO.println s!"65536 nearest words. First positive {first}. Zero steps {flats}, double steps {doubles}. Max rounding error {largest} / {n*n} units."
