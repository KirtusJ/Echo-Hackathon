import Std

/-! ECHO IV. Compile the static axial connectivity to straight-line Canary.
Only the recurrence in t is reused. The emitter visits each source with
max(|x|, |y|, |x+y|) ≤ 71 once, from the radius-72 storage rectangle.
The first slice of the buffer is read-only by construction. The second
receives one output per port. Only the next 72-step clock belongs to the pipeline. -/
def radius : Nat := 72
def side := 2*radius+1
def ports : Nat := 6
def stride := ports*side*side
def volume := 2*stride
def centre := (side+1)*radius*ports

def position (x y : Nat) := (y*side+x)*ports

def addresses (x y : Nat) : Array Nat :=
  #[position (x+1) y, position x (y+1), position (x-1) (y+1),
    position (x-1) y, position x (y-1), position (x+1) (y-1)]

def names := #["p","q","r","s","t","u"]

def site (x y : Nat) (first : Bool) : String := Id.run do
  let sig := if first then ": f64" else ""
  let mut code := ""
  for d in [:ports] do
    code := code ++ s!"    {names[d]!}{sig} = a[{position x y + d}]\n"
  code := code ++ s!"    z{sig} = p + q\n    z = z + r\n    z = z + s\n    z = z + t\n    z = z + u\n    z = z / 3.0\n"
  for j in [:ports] do
    let out := names[(j+3)%ports]!
    code := code ++ s!"    {out} = z - {out}\n    a[{stride + (addresses x y)[j]! + j}] = {out}\n"
  return code

def header (i : Nat) : String :=
  s!"fn fan{i}(a: write f64[n], n)\n    if n != {volume} -> done\n"

def footer := "  link done\n    return\n\n"

def driver (count : Nat) : String := Id.run do
  let mut code := s!"fn sweep(a: write f64[n], n) -> u64\n    if n != {volume} -> bad\n"
  for i in [:count] do
    code := code ++ s!"    fan{i}(a, n)\n"
  code := code ++ "    return n\n  link bad\n    return 0\n"
  return code

def point : String := Id.run do
  let mut code := s!"fn point(a: write f64[n], n) -> u64\n    if n != {stride} -> bad\n    k = 0\n    zero: f64 = 0.0\n  link clear\n    if k >= n -> seed\n    a[k] = zero\n    k += 1\n    -> clear\n  link seed\n    one: f64 = 1.0\n"
  for d in [:ports] do
    code := code ++ s!"    a[{centre+d}] = one\n"
  code := code ++ "    return n\n  link bad\n    return 0\n\n"
  return code

def band (y : Nat) : Nat := if y ≤ 41 then 0 else if y ≤ 72 then 1 else if y ≤ 103 then 2 else 3
def width := 48

def main : IO Unit := do
  let mut count := 0
  let mut sites := 0
  let mut visited : Array Bool := Array.replicate stride false
  for b in [:4] do
    let mut groups : Array String := #[]
    let mut block := ""
    let mut placed := 0
    let mut total := 0
    for y in [1:side-1] do
      if band y != b then continue
      for x in [1:side-1] do
        if x+y ≤ radius || x+y ≥ 3*radius then continue
        for d in [:ports] do
          let i := (addresses x y)[d]! + d
          if i ≥ stride || visited[i]! then throw (IO.userError "output range or collision")
          visited := visited.set! i true
        if placed == 0 then block := header groups.size
        block := block ++ site x y (placed == 0)
        total := total + 1
        placed := placed + 1
        if placed == width then
          groups := groups.push (block ++ footer)
          placed := 0
    if placed != 0 then groups := groups.push (block ++ footer)
    let text := (if b == 0 then point else "") ++ String.join groups.toList ++ driver groups.size
    IO.FS.writeBinFile s!"band{b}.rows" text.toUTF8
    IO.println s!"Band {b}: {total} sites, {groups.size} blocks, {total*24} transfer rows, {text.utf8ByteSize} bytes"
    count := count + groups.size
    sites := sites + total
  if sites != 1+3*radius*(radius-1) then throw (IO.userError "incomplete support")
  IO.println s!"{sites} sites, {count} blocks, {sites*24} transfer rows."
