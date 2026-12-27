import Std

/-! The finite cubic stencil compiled into numeric addresses.
The emitter traverses the L¹ ball of radius 35, partitioning sources
in increasing z,y,x order. Addresses in every worker are local to a
window with a one-plane margin so that all six outputs stay in range.
Checks in this file run at generation time. -/

def radius : Nat := 36
def side := 2*radius+1
def ports : Nat := 6
def row := ports*side
def plane := row*side
def stride := plane*side
def total := (radius+1)*stride
def centre := (plane+row+ports)*radius
def width := 48
def bands := 16

def position (x y z : Nat) := z*plane + y*row + x*ports
def dist (x : Nat) := max x radius - min x radius
def expected (n : Nat) := (4*n^3 + 6*n^2 + 8*n + 3)/3

def addresses (i : Nat) : Array Nat :=
  #[i + ports, i + row, i + plane, i - ports, i - row, i - plane]

def names := #["p","q","r","s","t","u"]

def site (base size i : Nat) (first : Bool) : String := Id.run do
  let sig := if first then ": f64" else ""
  let mut code := ""
  for d in [:ports] do
    code := code ++ s!"    {names[d]!}{sig} = a[{i-base+d}]\n"
  code := code ++ s!"    z{sig} = p + q\n    z = z + r\n    z = z + s\n    z = z + t\n    z = z + u\n    z = z / 3.0\n"
  for j in [:ports] do
    let out := names[(j+3)%ports]!
    let target := size + ((addresses i)[j]! + j - base)
    code := code ++ s!"    {out} = z - {out}\n    a[{target}] = {out}\n"
  return code

def header (i size : Nat) : String :=
  s!"fn fan{i}(a: write f64[n], n)\n    if n != {2*size} -> done\n"

def footer := "  link done\n    return\n\n"

def driver (count size : Nat) : String := Id.run do
  let mut code := s!"fn sweep(a: write f64[n], n) -> u64\n    if n != {2*size} -> bad\n"
  for i in [:count] do
    code := code ++ s!"    fan{i}(a, n)\n"
  code := code ++ "    return n\n  link bad\n    return 0\n"
  return code

def point : String := Id.run do
  let mut code := s!"fn point(a: write f64[n], n) -> u64\n    if n != {total} -> bad\n    k = 0\n    zero: f64 = 0.0\n  link clear\n    if k >= n -> seed\n    a[k] = zero\n    k += 1\n    -> clear\n  link seed\n    one: f64 = 1.0\n"
  for d in [:ports] do
    code := code ++ s!"    a[{centre+d}] = one\n"
  code := code ++ "    return n\n  link bad\n    return 0\n\n"
  return code

def main : IO Unit := do
  let mut sources : Array Nat := #[]
  for z in [1:side-1] do
    for y in [1:side-1] do
      for x in [1:side-1] do
        if dist x + dist y + dist z < radius then
          sources := sources.push (position x y z)
  if sources.size != expected (radius-1) then throw (IO.userError "incomplete support")
  let mut visited : Array Bool := Array.replicate stride false
  let mut count := 0
  let mut starts := "fn offset(b) {\n"
  let mut sizes := "fn extent(b) {\n"
  let mut stats := "band,sources,blocks,transfer_rows,all_lines,file_bytes,offset_bytes,extent_bytes\n"
  for b in [:bands] do
    let ini := b*sources.size/bands
    let fin := (b+1)*sources.size/bands
    let base := sources[ini]! - plane
    let stop := sources[fin-1]! + plane + ports
    if stop > stride || stop ≤ base then throw (IO.userError "window bounds")
    let size := stop-base
    starts := starts ++ s!"    if b == {b} " ++ "{ return " ++ toString (base*8) ++ " }\n"
    sizes := sizes ++ s!"    if b == {b} " ++ "{ return " ++ toString (size*8) ++ " }\n"
    let mut groups : Array String := #[]
    let mut block := ""
    let mut placed := 0
    for k in [ini:fin] do
      let i := sources[k]!
      if i < base || i+ports > stop then throw (IO.userError "source window")
      for d in [:ports] do
        let j := (addresses i)[d]! + d
        if j < base || j ≥ stop || visited[j]! then throw (IO.userError "output window or collision")
        visited := visited.set! j true
      if placed == 0 then block := header groups.size size
      block := block ++ site base size i (placed == 0)
      placed := placed + 1
      if placed == width then
        groups := groups.push (block ++ footer)
        placed := 0
    if placed != 0 then groups := groups.push (block ++ footer)
    let text := (if b == 0 then point else "") ++ String.join groups.toList ++ driver groups.size size
    IO.FS.writeBinFile s!"band{b}.rows" text.toUTF8
    let lines := (text.splitOn "\n").length - 1
    let report := s!"{b},{fin-ini},{groups.size},{(fin-ini)*24},{lines},{text.utf8ByteSize},{base*8},{size*8}"
    IO.println report
    stats := stats ++ report ++ "\n"
    count := count + groups.size
  let config := s!"const BANDS = {bands}\nconst STRIDE = {stride*8}\nconst HOPS = {radius}\n"
  let tail := "    stop(\"worker index\")\n}\n"
  IO.FS.writeBinFile "windows.txt" (config ++ starts ++ tail ++ sizes ++ tail).toUTF8
  IO.FS.writeBinFile "schedule.csv" stats.toUTF8
  IO.println s!"{sources.size} sites, {count} blocks, {sources.size*24} transfer rows."
