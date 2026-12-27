import Std
/- ECHO IV | Decode gate. Inputs are standardized RGB planes, the assembled
   master and a fresh set of direct renders cut at the specified indices.
   No imports from frame drawing or from the oracle. -/

namespace Reel
def demand (ok : Bool) (msg : String) : IO Unit := do
  if !ok then throw (IO.userError msg)

def read (f : IO.FS.Handle) (n : Nat) : IO ByteArray := do
  let b ← f.read n.toUSize
  demand (b.size==n) s!"need {n} bytes, received {b.size}"
  return b

@[inline] def delta (x y : UInt8) : Nat :=
  if x>y then (x-y).toNat else (y-x).toNat

@[inline] def distance (a b : ByteArray) (i : Nat) : Nat :=
  delta a[i]! b[i]! + delta a[i+1]! b[i+1]! + delta a[i+2]! b[i+2]!

@[inline] def signAt (a : ByteArray) (x y : Nat) : Nat :=
  let i := 3*(960*y+x)
  let red := a[i]!.toNat
  let blue := a[i+2]!.toNat
  if red>blue+45 then 1 else if blue>red+45 then 2 else 0

def keyError (first b : ByteArray) : Nat := Id.run do
  let mut val := 0
  for y in [12:90] do
    for x in [800:949] do
      val := val+distance first b (3*(y*960+x))
  return val

structure Stats where
  gold : Nat := 0
  blue : Nat := 0
  xmin : Nat := 960
  xmax : Nat := 0
  ymin : Nat := 540
  ymax : Nat := 0
  outside : Nat := 0
  energy : Nat := 0
  shift : Nat := 0
  deriving Inhabited

def scan (b prev : ByteArray) : Stats := Id.run do
  let mut gold := 0
  let mut blue := 0
  let mut x0 := 960
  let mut x1 := 0
  let mut y0 := 540
  let mut y1 := 0
  let mut outside := 0
  let mut strength := 0
  let mut step := 0
  -- Half pitch is sufficient for presence and empty-margin checks.
  for y in [0:540:2] do
    for x in [0:960:2] do
      if x>=800 && x<949 && y>=12 && y<90 then continue
      let i := 3*(y*960+x)
      let hi := max b[i]! (max b[i+1]! b[i+2]!)
      if hi>38 then
        x0 := min x0 x
        x1 := max x1 x
        y0 := min y0 y
        y1 := max y1 y
        if x<210 || x>=703 || y<12 || y>=505 then outside := outside+1
        let tag := signAt b x y
        if tag==1 then gold := gold+1
        if tag==2 then blue := blue+1
      if hi>32 || prev[i]!>32 || prev[i+1]!>32 || prev[i+2]!>32 then
        strength := strength + b[i]!.toNat + b[i+1]!.toNat + b[i+2]!.toNat
        step := step + distance b prev i
  return ⟨gold,blue,x0,x1,y0,y1,outside,strength,step⟩

def reel (path : String) (count : Nat) : IO Unit := do
  let f ← IO.FS.Handle.mk path .read
  let mut first := ByteArray.empty
  let mut prev := ByteArray.empty
  let mut maxKey := 0
  let mut maxChange := 0
  let mut peak := 0
  let mut holdChange := 0
  let mut bad := 0
  IO.println "frame,k,gold,blue,xmin,xmax,ymin,ymax,margin_hits,key_milli_mae,change_per_mille,centre"
  for j in [0:count] do
    let b ← read f (960*540*3)
    if j==0 then
      first := b
      prev := b
    let k := min (j-48) 720
    let err := keyError first b * 1000/(78*149*3)
    maxKey := max maxKey err
    let s := scan b prev
    let d := 1000*s.shift / max 1 s.energy
    if d>maxChange then
      maxChange := d
      peak := j
    if j<=48 || j>768 then holdChange := max holdChange d
    let tag := signAt b 468 270
    let symbols := signAt b 818 31 == 1 && signAt b 818 53 == 2
    let launch := (k != 0 || tag==1) && (k != 20 || tag==0) && (k != 40 || tag==2)
    if s.gold==0 || s.outside != 0 || err>3000 || !symbols || !launch then
      if bad<5 then IO.eprintln s!"mismatch {j} samples={s.gold} outside={s.outside} key={err} symbol={symbols} centre={tag}"
      bad := bad+1
    IO.println s!"{j},{k},{s.gold},{s.blue},{s.xmin},{s.xmax},{s.ymin},{s.ymax},{s.outside},{err},{d},{tag}"
    prev := b
  demand (← f.read 1).isEmpty "extra RGB plane"
  IO.eprintln s!"frames={count} bad={bad} keyMaxMilli={maxKey} maxChangePermille={maxChange} at={peak} maxHoldPermille={holdChange}"
  demand (bad==0) "reel gate"

def reference (original decoded : String) : IO Unit := do
  let a ← IO.FS.Handle.mk original .read
  let b ← IO.FS.Handle.mk decoded .read
  IO.println "k,active,mae_milli,strong_pixels,opposite"
  for k in #[0,20,40,360,720] do
    let u ← read a 99532800
    let v ← read b 99532800
    let mut n := 0
    let mut err := 0
    let mut signs := 0
    let mut wrong := 0
    for y in [120:4000:2] do
      for x in [1680:5600:2] do
        let i := 3*(y*7680+x)
        if max u[i]! (max u[i+1]! u[i+2]!) > 40 then
          n := n+1
          err := err + distance u v i
          if delta u[i]! u[i+2]! > 65 then
            signs := signs+1
            if (u[i]!>u[i+2]! && v[i+2]!>v[i]!) || (u[i]!<u[i+2]! && v[i+2]!<v[i]!) then
              wrong := wrong+1
    let mae := (1000*err)/(n*3)
    IO.println s!"{k},{n},{mae},{signs},{wrong}"
    demand (signs>10 && wrong*100<signs && mae<30000) s!"comparison at {k}"
  demand ((← a.read 1).isEmpty && (← b.read 1).isEmpty) "trailing anchor plane"

end Reel

def main (args : List String) : IO Unit := do
  match args with
  | [path] => Reel.reel path 816
  | ["sample",path,n] => Reel.reel path n.toNat!
  | ["compare",original,decoded] => Reel.reference original decoded
  | _ => throw (IO.userError "expected decoded reel, or compare and two RGB24 paths")
