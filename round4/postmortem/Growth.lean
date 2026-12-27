import Std
/- Exact breadth-first search of the two completed response graphs.
   Third entry stays zero for the reversal-symmetrized score.
   A separate four-port signed probe is evaluated up to hop 12. -/
namespace Growth
abbrev V := Int × Int × Int
def root : V := (0,0,0)
def step (order : Bool) (v : V) (d : Nat) : V :=
  let (p,q,a) := v
  let area := if order then p else 0
  match d with
  | 0 => (p+1,q,a)
  | 1 => (p,q+1,a+area)
  | 2 => (p-1,q,a)
  | _ => (p,q-1,a-area)

def run (order : Bool) : IO Unit := do
  let mut seen : Std.HashSet V := {}
  seen := seen.insert root
  let mut shell := #[root]
  let mut maxHeight := 0
  let mut wave : Std.HashMap V (Array Int) := {}
  let zero : Array Int := #[0,0,0,0]
  wave := wave.insert root #[1,1,1,1]
  for n in [0:33] do
    let mut echo := ""
    if !order && seen.size != 1 + 2*n*(n+1) then throw (IO.userError "diamond")
    if n<=12 then
      let mut s := 0
      let mut e := 0
      let mut field : Std.HashMap V (Array Int) := {}
      for (v,a) in wave do
        let q := a.foldl (·+·) 0
        s := s + q
        for d in [0:4] do
          e := e + a[d]!^2
          let toV := step order v d
          let f := field.getD toV zero
          field := field.insert toV (f.set! d (q - 2*a[(d+2)%4]!))
      if s != 4*2^n || e != 4*4^n then throw (IO.userError "signed check")
      let q0 := (wave.getD root zero).foldl (·+·) 0
      echo := toString q0
      wave := field
    let law := if order then "ordered" else "symmetric"
    IO.println s!"{law},{n},{shell.size},{seen.size},{maxHeight},{echo}"
    if n==32 then break
    let mut next := #[]
    for v in shell do
      for d in [0:4] do
        let w := step order v d
        if step order w ((d+2)%4) != v then throw (IO.userError "inverse")
        if !seen.contains w then
          if w.1==0 && w.2.1==0 then maxHeight := max maxHeight w.2.2.natAbs
          seen := seen.insert w
          next := next.push w
    shell := next
end Growth
def main : IO Unit := do
  IO.println "readout,radius,sphere,ball,max_abs_central,return_times_2_pow_radius"
  Growth.run false
  Growth.run true
