import Echo.Exact

/-!
Reference output for the Humboldt machine. This deliberately uses the
recursive, unbounded integer trees in Echo.Exact instead of a flat buffer.
At depth k, recover each subtree afresh, including the root of its detail
tree. This is slower than one downward sweep but gives a useful second path.
-/

open Echo.Exact

def descendants : Nat → Tree → List Tree
  | 0, t => [t]
  | _+1, .tip _ => []
  | n+1, .pair l r => descendants n l ++ descendants n r

def difference : Details → IQ
  | .empty => (0,0)
  | .fork v _ _ => v

def row (tag : String) (k i : Nat) (p : IQ) : String :=
  s!"{tag} {k} {i} {p.1} {p.2}\n"

def traceOf (n : Nat) (cut : Bool) : String := Id.run do
  let z : IQ := (3,4)
  let mut rows : Array String := #[]
  for k in [0:n+1] do
    for (p,i) in (flat (emit k z)).zipIdx do
      rows := rows.push (row "O" k i p)
  let apex := match emit n z with
    | .tip u => Tree.tip u
    | .pair l r => .pair l (if cut then flip r else r)
  for (p,i) in (flat apex).zipIdx do
    rows := rows.push (row "A" n i p)
  let mut bad := 0
  for h in [0:n] do
    let k := n-1-h
    for (t,i) in (descendants k apex).zipIdx do
      let u := receive t
      let d := difference u.2
      if k > 0 && d != (0,0) then bad := bad+1
      rows := (rows.push (row "R" k i u.1)).push (row "D" k i d)
  let p := receive apex
  let d := difference p.2
  rows := rows.push s!"END {n} {cut.toNat} {p.1.1} {p.1.2} {d.1} {d.2} {bad}\n"
  return String.join rows.toList

def main : IO Unit := do
  IO.FS.createDirAll "build/oracle"
  for n in [0:13] do
    for cut in [false,true] do
      if n > 0 || !cut then
        IO.FS.writeFile s!"build/oracle/{n}-{cut.toNat}.txt" (traceOf n cut)
  IO.println "Lean reference wrote all 25 complete streams at depths 0 through 12."
