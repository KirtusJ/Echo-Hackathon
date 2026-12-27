import Std

/- ECHO IV · Independent checks of the display specification. No imports
   from the solver, movie, font or proof tree. See motion.md for scope. -/
namespace Motion

def demand (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

/- Distances are in millionths of a UHD pixel. The inverse lens maps a
   radial distance x to num(x) / den in Euclidean lattice units. -/
def unitPx : Nat := 1000000
def num (x : Nat) : Nat :=
  23 * x * unitPx^2 * 1008^2 + 27 * x^3
def den : Nat := 700 * unitPx^3 * 1008^2

/-- Integer form of the displacement bound. Both distances here are exact
    multiples of the chosen screen unit, not rounded samples. -/
theorem spacing {a b : Nat} (hab : a ≤ b)
    (budget : 16 * num b ≤ 16 * num a + den) :
    92 * b ≤ 92 * a + 175 * unitPx := by
  have hc : a^3 ≤ b^3 := Nat.pow_le_pow_left hab 3
  unfold num den unitPx at *
  omega

/-- For the vertical axis the axial norm contributes 2/sqrt(3). -/
def under (k : Nat) (vertical : Bool) (x : Nat) : Bool :=
  if vertical then 4 * (16 * num x)^2 ≤ 3 * (k * den)^2
  else 16 * num x ≤ k * den

def bracket (k : Nat) (vertical : Bool) : IO Nat := do
  let mut l := 0
  let mut h := 1009 * unitPx
  for _ in [0:30] do
    let m := (l+h)/2
    if under k vertical m then l := m else h := m
  demand (h == l+1 && under k vertical l && !under k vertical h) s!"root {k}"
  return l

def lens : IO Unit := do
  let mut x := 0
  let mut y := 0
  let mut xmax := 0
  let mut ymax := 0
  let mut clock := 0
  for k in [0:1153] do
    let a ← bracket k false
    let b ← bracket k true
    if k == 0 then
      demand (a == 0 && b == 0) "nonpoint launch"
    else
      demand (x < a && y < b && b ≤ a) s!"radial order {k}"
      xmax := max xmax (a+1-x)
      ymax := max ymax (b+1-y)
    x := a
    y := b
    let label := (k*k*2000000+663552)/1327104
    let target := 10^7 * k^2
    let quantum := 5 * 1152^2
    let shown := quantum * label
    demand (2*(max target shown - min target shown) ≤ quantum &&
        (if k == 0 then label == 0 else clock < label)) s!"clock {k}"
    clock := label
  demand (x == 1008 * unitPx && clock == 2000000) "endpoint"
  demand (max xmax ymax ≤ 2 * unitPx) "step"
  let haloBound := (y+unitPx)/unitPx + 8
  demand (haloBound < 980 && haloBound < 984 && 984+haloBound < 1961) "clearance"
  IO.println s!"endpoint axis floors in micro-px  {x}  {y}"
  IO.println s!"largest step upper bounds in micro-px  {xmax}  {ymax}"
  IO.println s!"outer y envelope  {984-haloBound}..{984+haloBound}"
  IO.println s!"clock markers  1153   last in 100 ns  {clock}"

/- Count closed walks of length m by a binomial transform. For the six
   lattice shifts A, A+3 = (1+X+Y)(1+1/X+1/Y). This never traverses sites. -/
def closed : Array Int := Id.run do
  let mut p : Array (Array Int) := #[#[1]]
  for n in [1:145] do
    let mut row : Array Int := #[1]
    for j in [1:n] do
      row := row.push (p[n-1]![j-1]! + p[n-1]![j]!)
    p := p.push (row.push 1)
  let mut coeff : Array Int := #[]
  let mut returns : Array Int := #[]
  for m in [0:73] do
    let mut h : Int := 0
    for j in [0:m+1] do
      h := h + p[m]![j]!^2 * p[2*j]![j]!
    coeff := coeff.push h
    let mut z : Int := 0
    for j in [0:m+1] do
      z := z + (-3 : Int)^(m-j) * p[m]![j]! * coeff[j]!
    returns := returns.push z
  return returns

/-- Exact centre numerator of the six-port trace with denominator 3^n.
    Propagate a univariate polynomial in A and take its constant term. -/
def numerator : Array Int := Id.run do
  let mut first : Array Int := #[6]
  let mut second : Array Int := #[0,3]
  let mut out : Array Int := #[6,0]
  for n in [2:73] do
    let mut next := #[]
    let mut z : Int := 0
    for j in [0:n+1] do
      let w := (if j == 0 then 0 else second[j-1]!) -
               (if j+2 > n then 0 else 9 * first[j]!)
      z := z + closed[j]! * w
      next := next.push w
    out := out.push z
    first := second
    second := next
  return out

def rounded (a : Int) (denom scale : Nat) : Int :=
  let k := (2 * scale * a.natAbs + denom) / (2*denom)
  if a < 0 then -Int.ofNat k else Int.ofNat k

def csv : IO Unit := do
  let lines := (← IO.FS.lines "review/exact.csv")
  demand (lines.size == 74) "CSV extent"
  for n in [0:73] do
    let cols := (lines[n+1]!.splitOn ",").toArray
    demand (cols.size == 8 && cols[0]! == toString n) s!"CSV index {n}"
    let pieces := cols[5]!.splitOn "."
    demand (pieces.length == 2 && pieces[1]!.length == 6 &&
      (String.join pieces).toInt? == some (rounded numerator[n]! (3^n) 1000000))
      s!"CSV centre {n}"
  IO.println "constant-term checks against six-decimal CSV  73"

def port (data : ByteArray) (n site d : Nat) : Float :=
  let i := 48 * (n*21025 + site) + 8*d
  Float.ofBits (data.extract i (i+8)).toUInt64LE!

def checkLabels (data table : ByteArray) : IO Unit := do
  let mut centres : FloatArray := FloatArray.empty
  for n in [0:73] do
    let mut raw := 0.0
    for d in [0:6] do
      raw := raw + port data n (72*145+72) d
    demand raw.isFinite s!"centre {n}"
    centres := centres.push raw
  let mut changes := 0
  let mut last : Int := 0
  for k in [0:1153] do
    let n := k/16
    let m := min 72 (n+1)
    let i := (65535*(k%16)+8)/16
    let w := table[2*i]!.toNat + 256*table[2*i+1]!.toNat
    let wRef := (2*i*i*(3*65535-2*i)+65535^2)/(2*65535^2)
    demand (w == wRef) s!"weight {k}"
    let u := w.toUInt32.toFloat / 65535.0
    let a := centres[n]!*(1-u) + centres[m]!*u
    let mag : Int := (a.abs*1000+0.5).toUInt32.toNat
    let actual := if a < 0 then -mag else mag
    let exact := numerator[n]! * (3 : Int)^(m-n) * Int.ofNat (65535-w) +
                 numerator[m]! * Int.ofNat w
    let expected := rounded exact (65535*3^m) 1000
    demand (a.isFinite && actual == expected) s!"centre label {k}"
    if k > 0 && actual != last then changes := changes + 1
    if k == 0 || k == 16 || k == 32 || k == 1152 then
      IO.println s!"k={k}   centre in thousandths  {actual}"
    last := actual
  IO.println s!"matched pre-type centre values  1153   changes  {changes}"

/- Check the two generators of the dihedral group on all reachable sites.
   Equality of transformed port vectors is stronger than equality of sums. -/
def symmetry (data : ByteArray) : IO Unit := do
  let mut count := 0
  let mut err := 0.0
  for n in [0:73] do
    for y in [72-n:73+n] do
      for x in [72-n:73+n] do
        if x+y < 144-n || x+y > 144+n then continue
        let here := y*145+x
        let rotated := (x+y-72)*145+(144-y)
        let mirrored := (144-y)*145+(x+y-72)
        for d in [0:6] do
          let a := port data n here d
          let b := port data n rotated ((d+1)%6)
          let c := port data n mirrored ((6-d)%6)
          let r := max (a-b).abs (a-c).abs
          if !a.isFinite || !b.isFinite || !c.isFinite || r > 1.0e-12 then
            throw (IO.userError s!"dihedral mismatch {n} {x} {y} {d}")
          err := max err r
          count := count + 1
  demand (count == 6*73^3) "symmetry domain"
  IO.println s!"signed comparisons  {2*count}   max difference times 1e16  {err*1e16}"

end Motion

def main (args : List String) : IO Unit := do
  Motion.demand (args == [] || args == ["full"]) "usage: Motion [full]"
  Motion.lens
  Motion.csv
  let data ← IO.FS.readBinFile "model/frames.bin"
  let table ← IO.FS.readBinFile "emperor/ease.bin"
  Motion.demand (data.size == 73671600 && table.size == 131072) "bad asset length"
  Motion.checkLabels data table
  if args == ["full"] then Motion.symmetry data
