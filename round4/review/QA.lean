import Std
/- Compare two source tables and inspect central crops of the decoded film.
   No model or drawing code is imported. See quality.md for the cut and
   pixel conversion. These are executable consistency checks. -/
namespace QA

def counts (path label : String) : IO (Array Nat) := do
  let lines ← IO.FS.lines path
  unless lines.size == 38 do throw (IO.userError s!"extent of {path}")
  let names := lines[0]!.splitOn ","
  let col := names.idxOf label
  unless col < names.length do throw (IO.userError s!"missing {label}")
  let mut result := #[]
  for n in [0:37] do
    let row := lines[n+1]!.splitOn ","
    unless row.length == names.length && row[0]!.toNat? == some n do
      throw (IO.userError s!"index or width of {path} at hop {n}")
    let some v := row[col]!.toNat? | throw (IO.userError s!"missing count at {n}")
    result := result.push v
  return result

def compareCounts : IO Unit := do
  let c ← counts "cube/inspect.csv" "active_ports"
  let v ← counts "review/volume.csv" "nonzero_ports"
  let mut excess := 0
  let mut differing := 0
  let mut odd := #[]
  for n in [0:37] do
    unless v[n]! % 2 == 0 && v[n]! ≤ c[n]! do
      throw (IO.userError s!"inconsistent port counts at {n}")
    if c[n]! % 2 == 1 then odd := odd.push n
    if c[n]! != v[n]! then
      differing := differing+1
      excess := excess + (c[n]! - v[n]!)
      IO.println s!"hop {n}, floating {c[n]!}, exact {v[n]!}"
  IO.println s!"{differing} mismatches, {excess} extra floating nonzeros, odd counts at {odd}"

def side : Nat := 208
def stride : Nat := 4
def size : Nat := (side*stride)^2*3

def polarity (raw : ByteArray) (x y : Nat) : UInt8 :=
  let i := 3 * stride * ((side*stride)*y+x)
  let r := raw[i]!.toNat
  let b := raw[i+2]!.toNat
  if r>b+65 then 1 else if b>r+65 then 2 else 0

structure Marks where
  positive : Nat
  negative : Nat
  centre : UInt8
  width : Nat
  deriving Repr

/-- Four-connected colour regions on a four-pixel lattice. Small fragments
    are omitted. The width counts the x difference between extreme samples. -/
def marks (raw : ByteArray) : Marks := Id.run do
  let mut mask := ByteArray.emptyWithCapacity (side*side)
  let mut lo := side
  let mut hi := 0
  for y in [0:side] do
    for x in [0:side] do
      let c := polarity raw x y
      if c != 0 then
        lo := min lo x
        hi := max hi x
      mask := mask.push c
  let mut positive := 0
  let mut negative := 0
  for i in [0:side*side] do
    let c := mask[i]!
    if c == 0 then continue
    let mut todo := #[i]
    mask := mask.set! i 0
    let mut k := 0
    while k < todo.size do
      let j := todo[k]!
      k := k+1
      for t in #[if j>=side then j-side else j,j+side,if j%side>0 then j-1 else j,
          if j%side+1<side then j+1 else j] do
        if t < side*side && mask[t]! == c then
          todo := todo.push t
          mask := mask.set! t 0
    if k >= 20 then
      if c == 1 then positive := positive+1 else negative := negative+1
  return ⟨positive, negative, polarity raw (side/2) (side/2), stride*(hi-lo)⟩

def inspect (f : IO.FS.Handle) (k : Nat) : IO Unit := do
  let b ← f.read size.toUSize
  unless b.size == size do throw (IO.userError "short crop")
  let p := marks b
  IO.println s!"{k},{p.positive},{p.negative},{p.centre},{p.width}"
  let expected := match k with
    | 0 => some (1,0,1)
    | 20 => some (6,0,0)
    | 40 => some (18,1,2)
    | _ => none
  if let some (pos,neg,c) := expected then
    unless (p.positive,p.negative,p.centre.toNat) == (pos,neg,c) do
      throw (IO.userError s!"unexpected colours at {k}")

def readCrops (path : String) (indices : List Nat) : IO Unit := do
  let f ← IO.FS.Handle.mk path .read
  for k in indices do inspect f k
  unless (← f.read 1).isEmpty do throw (IO.userError "extra crop")

end QA

def main (args : List String) : IO Unit := do
  if args == ["counts"] then return ← QA.compareCounts
  let [first,second] := args | throw (IO.userError "supply first and second RGB crop files")
  IO.println "sample,gold,blue,centre,width_px"
  QA.readCrops first (0 :: List.range 21)
  QA.readCrops second [40]
