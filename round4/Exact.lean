import Std
/- ECHO IV. An integer oracle using the charge wave equation, independent of
   the forward scatter loop. Times 0 and 1 are initialized geometrically.
   A and S are multiplied by 3^n so all operations are integral. -/

def other (i d : Nat) : Nat :=
  let x := i % 145
  let y := i / 145
  match d with
  | 0 => if x > 0 then i-1 else 21025
  | 1 => if y > 0 then i-145 else 21025
  | 2 => if x < 144 && y > 0 then i-144 else 21025
  | 3 => if x < 144 then i+1 else 21025
  | 4 => if y < 144 then i+145 else 21025
  | _ => if y < 144 && x > 0 then i+144 else 21025

def level (i : Nat) : Nat :=
  let x := (i%145:Int) - 72
  let y := ((i/145:Nat):Int) - 72
  max x.natAbs (max y.natAbs (x+y).natAbs)

@[inline] def getWord (a : ByteArray) (i : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for j in [0:8] do
    v := (v <<< 8) ||| (a[i*8+7-j]!).toUInt64
  return v

def asReal (x : Int) : Float :=
  let a := x.natAbs
  let t := (a / 2^60).toUInt64.toFloat * 1152921504606846976.0 + (a % 2^60).toUInt64.toFloat
  if x < 0 then -t else t

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readBinFile (args.headD "model/frames.bin")
  unless data.size == 73671600 do throw (IO.userError "extent")
  let mut prev : Array Int := Array.replicate 21026 0
  let mut older : Array Int := Array.replicate 21026 0
  let mut p1 : Array Int := Array.replicate 126150 0
  let mut p2 : Array Int := Array.replicate 126150 0
  let mut scale : Int := 1
  let mut worst := 0.0
  let mut worstSum := 0.0
  let mut resolved := 0
  let mut lost := 0
  let mut nonzero := 0
  IO.println "step,reachable,active,scaledSignedSum,scaledSquaredNorm,centerCharge,largestCharge,furthestNonzero"
  for t in [0:73] do
    let mut now : Array Int := Array.replicate 21026 0
    let mut a : Array Int := Array.replicate 126150 0
    let denom := asReal scale
    let mut total := 0
    let mut energy := 0
    let mut top := 0.0
    let mut active := 0
    let mut far := 0
    for i in [0:21025] do
      let ring := level i
      let mut charge : Int := if t==0 then (if ring==0 then 6 else 0) else if t==1 then (if ring==1 then 3 else 0) else -9 * older[i]!
      let mut check : Int := 0
      let mut power : Int := 0
      let mut dataCharge := 0.0
      for d in [0:6] do
        let k := i*6+d
        let src := other i d
        if t >= 2 then charge := charge + prev[src]!
        let port : Int := if t==0 then (if ring==0 then 1 else 0) else if t==1 then
          (if src==10512 then 3 else 0) else prev[src]! - 3*older[i]! + 9*p2[k]!
        a := a.set! k port
        check := check + port
        power := power + port*port
        let value := Float.ofBits (getWord data (t*126150 + k))
        let ref := asReal port / denom
        if !value.isFinite || (ring > t && value != 0.0) then throw (IO.userError s!"support {t} {k}")
        worst := max worst (value-ref).abs
        if port != 0 then nonzero := nonzero + 1
        if ref.abs > 1.0e-12 then
          if value*ref <= 0 then throw (IO.userError s!"sign {t} {k}")
          resolved := resolved + 1
        else if port != 0 && value*ref <= 0 then lost := lost+1
        dataCharge := dataCharge + value
      if check != charge || (ring>t && power != 0) then throw (IO.userError s!"law {t} {i}")
      now := now.set! i charge
      top := max top (asReal charge / denom).abs
      worstSum := max worstSum (dataCharge - asReal charge / denom).abs
      total := total + charge
      energy := energy + power
      if power != 0 then
        far := max far ring
        active := active + 1
    if total != 6*scale || energy != 6*scale*scale || far != t then throw (IO.userError s!"invariant {t}")
    IO.println s!"{t},{1+3*t*(t+1)},{active},{total},{energy},{asReal now[10512]!/denom},{top},{far}"
    scale := scale*3
    older := prev
    prev := now
    p2 := p1
    p1 := a
  IO.eprintln s!"checked {73*126150} ports, {nonzero} exact nonzero, {resolved} above 1e-12, {lost} tiny sign failures"
  IO.eprintln s!"peak error × 1e16 {worst*1e16} for port, {worstSum*1e16} for charge"
  if lost != 0 then throw (IO.userError "tiny sign")
  if worst > 1.0e-12 || worstSum > 1.0e-12 then throw (IO.userError "tolerance")
