import Std

def check (path : String) (dur : Nat) : IO Unit := do
  let x ← IO.FS.lines path
  let mut n := 0
  for l in x do
    if l.startsWith "0," then
      let z := (l.splitOn ",").map (·.trim.toNat?)
      unless z[1]! == some (n*dur) && z[2]! == some (n*dur) && z[3]! == some dur do throw (IO.userError s!"fault {n}")
      n := n+1
  unless n == 816 do throw (IO.userError s!"count {n}")
  IO.println s!"{n} timing checks {path} passed"

def milli (x : String) : Nat := Id.run do
  let xs := x.splitOn "e-"
  let n := xs.head!.splitOn "."
  let k := if n.length>1 then n[1]!.length else 0
  let p := if xs.length>1 then xs[1]!.toNat! else 0
  return ((String.join n).toNat!*10^12)/(10^(k+p))

def main (args : List String) : IO Unit := do
  check "joined-crc.txt" 1000
  if args == [] then return ()
  check "all.md5" 1
  let lines ← IO.FS.lines "all-signal.txt"
  for ch in ["YDIF","UDIF","VDIF"] do
    let x := (lines.filter (fun x => x.startsWith s!"lavfi.signalstats.{ch}=")).map (fun x => (x.splitOn "=")[1]!)
    unless x.size == 816 do throw (IO.userError "decoded count")
    for (lo,hi) in [(1,49),(49,769),(769,816)] do
      let mut top := lo
      let mut bot := lo
      for k in [lo:hi] do
        if milli x[k]! > milli x[top]! then top := k
        if milli x[k]! < milli x[bot]! then bot := k
      IO.println s!"{ch} {lo}..{hi-1} range {x[bot]!} at {bot} to {x[top]!} at {top}"
