import Std

/- Finite observation test, independent of the film and of binary64.
   Each integer represents its value multiplied by 3^n. -/
namespace Probe

structure Point where
  x : Int
  y : Int
  z : Int

def code (p : Point) := p.x + 75*p.y + 5625*p.z
def radius (p : Point) := p.x.natAbs + p.y.natAbs + p.z.natAbs
def translate (p q : Point) : Point := ⟨p.x+q.x,p.y+q.y,p.z+q.z⟩
def difference (p q : Point) : Point := ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩

theorem short (x y z : Int) (h : x+75*y+5625*z = 0)
    (r : x.natAbs+y.natAbs+z.natAbs < 76) : x=0 ∧ y=0 ∧ z=0 := by
  omega

theorem radius_add (p q : Point) :
    radius (translate p q) ≤ radius p + radius q := by
  have hx := Int.natAbs_add_le p.x q.x
  have hy := Int.natAbs_add_le p.y q.y
  have hz := Int.natAbs_add_le p.z q.z
  simp only [radius, translate]
  omega

theorem radius_sub (p q : Point) :
    radius (difference p q) ≤ radius p + radius q := by
  have hx := Int.natAbs_sub_le p.x q.x
  have hy := Int.natAbs_sub_le p.y q.y
  have hz := Int.natAbs_sub_le p.z q.z
  simp only [radius, difference]
  omega

/-- Unique coding below the first nontrivial relation length. -/
theorem unique (p q : Point) (bound : radius p + radius q < 76)
    (same : code p = code q) : p = q := by
  have h := Nat.lt_of_le_of_lt (radius_sub p q) bound
  simp only [radius, difference] at h
  unfold code at same
  obtain ⟨hx,hy,hz⟩ := short _ _ _ (by omega) h
  cases p
  cases q
  simp only at hx hy hz
  congr 1 <;> omega

/-- Zero displacement gives injectivity. Unit displacement checks all
    induced directed edges within a radius-37 ball. -/
theorem induced (p q d : Point) (a : radius p ≤ 37) (b : radius q ≤ 37)
    (c : radius d ≤ 1) :
    code p + code d = code q ↔ translate p d = q := by
  have linear : code p + code d = code (translate p d) := by
    simp only [code, translate]
    omega
  rw [linear]
  exact ⟨unique _ _ (by have := radius_add p d; omega), congrArg code⟩

theorem collision :
    code ⟨38,0,0⟩ = code ⟨-37,1,0⟩ ∧ radius ⟨38,0,0⟩ = 38 ∧
    radius ⟨-37,1,0⟩ = 38 ∧ (⟨38,0,0⟩ : Point).x ≠ (⟨-37,1,0⟩ : Point).x := by
  decide

#print axioms Probe.induced
#print axioms Probe.collision

def requireOK (p : Bool) (why : String) : IO Unit := do
  unless p do throw (IO.userError why)

structure Fan where
  q : Int
  ports : Array Int
  deriving Inhabited, BEq

def idle : Fan := ⟨0, Array.replicate 6 0⟩
def seed : Fan := ⟨6, Array.replicate 6 1⟩

def merge (a b : Fan) : Fan :=
  ⟨a.q+b.q, a.ports.zipWith (· + ·) b.ports⟩

def power (a : Fan) : Int := a.ports.foldl (fun z u => z+u*u) 0

/- The line simulation knows only six signed strides. Enumerate every
   endpoint of a walk even when destructive interference kills its fan. -/
def half : Nat := 39*5625
def size : Nat := 2*half+1
def delta : Array Int := #[1,75,5625,-1,-75,-5625]

structure Line where
  active : Array Nat
  cells : Array (Option Fan)

def initial : Line :=
  ⟨#[half], (Array.replicate size none).set! half (some seed)⟩

def nextLine (s : Line) : IO Line := do
  let mut sites := #[]
  let mut mark := Array.replicate size false
  for x in s.active do
    for t in delta do
      let y := (x : Int)+t
      if y < 5625 || y > 2*half-5625 then throw (IO.userError "line guard")
      if !mark[y.toNat]! then
        sites := sites.push y.toNat
        mark := mark.set! y.toNat true
  let mut out := Array.replicate size none
  for y in sites do
    let mut p := #[]
    let mut q : Int := 0
    for d in [0:6] do
      let x := ((y : Int)-delta[d]!).toNat
      let donor := s.cells[x]!.getD idle
      let w := donor.q - 3*donor.ports[(d+3)%6]!
      p := p.push w
      q := q+w
    out := out.set! y (some ⟨q,p⟩)
  return ⟨sites,out⟩

/- Independent two-step cubic recurrence. Opposite parity holds n−1.
   The receiver still holds n−2. There is a one-cell guard on all faces. -/
def stride : Array Int := #[1,79,6241,-1,-79,-6241]
def top : Nat := 39*(6241+79+1)
def dist (x : Nat) : Nat := max x 39-min x 39

def atCube (a : Array Fan) (n j : Nat) : Fan := Id.run do
  if n == 0 then return seed
  let prev := a[j]!
  let mut ports := #[]
  let mut q : Int := 0
  for d in [0:6] do
    let i := ((j : Int)-stride[d]!).toNat
    let w := if n == 1 then (if i == top then 3 else 0)
      else a[i]!.q - 3*prev.q + 9*prev.ports[d]!
    ports := ports.push w
    q := q+w
  return ⟨q,ports⟩

/-- Enumerate the relevant part of the integer kernel. x is forced by y,z. -/
def relations : IO Unit := do
  let mut found := 0
  for j in [0:153] do
    for k in [0:153] do
      let y := (j : Int)-76
      let z := (k : Int)-76
      let x := -75*y-5625*z
      let r := x.natAbs+y.natAbs+z.natAbs
      if r == 0 || r > 76 then continue
      requireOK (r == 76 && ((z == 0 && y.natAbs == 1) ||
        (x == 0 && z.natAbs == 1))) "unexpected short relation"
      found := found+1
  requireOK (found == 4) "missed relation"

/-- Integer coefficient check for the doubling identity. Degree m is the
    highest power at hop m, so testing through degree 2n is exhaustive. -/
def doubling : IO Unit := do
  let mut p : Array (Array Int) := #[#[6],#[0,3]]
  for m in [2:77] do
    let mut q := #[]
    for j in [0:m+1] do
      q := q.push ((if j == 0 then 0 else p[m-1]![j-1]!) -
        (if j+2 > m then 0 else 9*p[m-2]![j]!))
    p := p.push q
  for n in [0:39] do
    for j in [0:2*n+1] do
      let mut square : Int := 0
      for i in [j-n:min n j+1] do
        square := square + p[n]![i]! * p[n]![j-i]!
      let constant := if j == 0 then 18*(9:Int)^n else 0
      requireOK (square == 3*p[2*n]![j]! + constant) s!"doubling {n} {j}"

def run : IO Unit := do
  relations
  doubling
  let mut cube := Array.replicate (79^3) idle
  let mut line := initial
  let mut den : Int := 1
  let mut returns : Array Int := #[]
  let mut inspected := 0
  IO.println "hop,cube_candidates,line_candidates,cube_nonzero_ports,distinct_site_collisions,silent_line_cells,cube_scaled_trace_square_sum,line_scaled_trace_square_sum,return_hop,cube_scaled_return,line_scaled_return,scaled_difference"
  for n in [0:39] do
    if n != 0 then line ← nextLine line
    let mut image : Array (Option Fan) := Array.replicate size none
    let mut sites := 0
    let mut active := 0
    let mut aliases := 0
    let mut q2 : Int := 0
    let mut norm : Int := 0
    let mut mass : Int := 0
    let mut centre : Int := 0
    for z in [39-n:40+n] do
      let h := n-dist z
      for y in [39-h:40+h] do
        let left := h-dist y
        for x in [39-left:40+left:2] do
          let j := (z*79+y)*79+x
          let v := atCube cube n j
          cube := cube.set! j v
          if j == top then centre := v.q
          sites := sites+1
          q2 := q2+v.q*v.q
          norm := norm + power v
          mass := mass + v.q
          for w in v.ports do
            if w != 0 then active := active+1
          let addr := (x : Int)-39 + 75*((y : Int)-39)+5625*((z : Int)-39)
          let i := (addr+half).toNat
          match image[i]! with
          | none => image := image.set! i (some v)
          | some old =>
            requireOK (n == 38 && (addr.natAbs == 38 || addr.natAbs == 2850)
              && old.q+v.q == 117 && old.q*v.q == 342) "unexpected fold"
            aliases := aliases+1
            image := image.set! i (some (merge old v))
            IO.eprintln s!"line {addr} merges scaled traces {old.q}, {v.q}"
    let mut line2 : Int := 0
    let mut linePower : Int := 0
    let mut silent := 0
    -- Exhaust the complete fixed line interval. Require matching presence
    -- even when all ports of a structurally reachable site vanish.
    for i in [0:size] do
      match line.cells[i]!, image[i]! with
      | none, none => silent := silent+1
      | some u, some v =>
        if u != v then throw (IO.userError s!"signed mismatch hop={n} index={i}")
        line2 := line2+u.q*u.q
        linePower := linePower+power u
      | _, _ => throw (IO.userError s!"wrong domain hop={n} index={i}")
    requireOK (3*sites == (n+1)*(2*n^2+4*n+3)) s!"octahedron {n}"
    requireOK (aliases == (if n < 38 then 0 else 4) &&
      line.active.size+aliases == sites && silent+line.active.size == size) s!"count {n}"
    requireOK (mass == 6*den && norm == 6*den*den && linePower == norm) s!"power {n}"
    if n == 36 then
      -- Relabel a tiny +z tip as −z without changing its trace or power.
      let tip := line.cells[half + 36*5625]!.getD idle
      let bad : Fan := ⟨3,#[0,0,0,0,0,3]⟩
      requireOK (tip.q == bad.q && power tip == power bad && tip != bad)
        "admissible aggregate hid port relabelling"
    -- The polynomial doubling identity recovers hop 2n without a second
    -- spatial sweep. Cross-check against directly available centre values.
    requireOK (q2%3 == 0 && line2%3 == 0) "return division"
    let c2 := q2/3 - 6*den*den
    let l2 := line2/3 - 6*den*den
    returns := returns.push c2
    let direct := if n%2 == 0 then returns[n/2]! else 0
    requireOK (centre == direct && (line.cells[half]!.getD idle).q == direct) s!"return {n}"
    requireOK (l2-c2 == (if n == 38 then 912 else 0)) s!"discrepancy {n}"
    IO.println s!"{n},{sites},{line.active.size},{active},{aliases},{silent},{q2},{line2},{2*n},{c2},{l2},{l2-c2}"
    if n ≤ 36 then inspected := inspected+6*sites
    den := 3*den
  IO.eprintln s!"direct signed comparisons through 36: {inspected}"

end Probe

def main : IO Unit := Probe.run
