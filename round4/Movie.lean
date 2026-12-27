import Plate
open Field Plate

def emit (frames weights : ByteArray) (font : Faces) (base : ByteArray)
    (js : Array Nat) (out : IO.FS.Stream) : IO Unit := do
  let start ← IO.monoMsNow
  let mut last := 99999
  let mut a : State := default
  let mut b : State := default
  for count in [0:js.size] do
    let tick ← IO.monoMsNow
    let k := js[count]!
    let step := k/16
    let part := fl (k%16)/16.0
    let z := ramp weights part
    let radius := fl k / 16.0
    if last != step then
      a := if step==last+1 then b else state frames step
      b := state frames (min (step+1) 72)
      last := step
    let charge := interpolate a.charge b.charge z
    let power := interpolate a.power b.power z
    let t1 ← IO.monoMsNow
    let mut pic := if k==0 then base else shade base charge power radius
    pic := origin pic radius
    pic := label pic font k
    pic := detail pic font charge k
    let t2 ← IO.monoMsNow
    out.write pic
    if js.size<=24 || count % 48==0 || count+1 == js.size then
      let current ← IO.monoMsNow
      IO.eprintln s!"{k} {count+1} load={t1-tick} draw={t2-t1} write={current-t2} total={current-start}ms"
  out.flush

def main (args : List String) : IO Unit := do
  let path := args.headD "-"
  let frames ← IO.FS.readBinFile "model/frames.bin"
  let weights ← IO.FS.readBinFile "emperor/ease.bin"
  unless weights.size==131072 && frames.size==73671600 do
    throw (IO.userError "Unexpected input size")
  let font ← Plate.load
  let base := Plate.plate font
  let out ← if path=="-" then IO.getStdout else do
    let file ← IO.FS.Handle.mk path .write
    pure (IO.FS.Stream.ofHandle file)
  let mut js : Array Nat := #[]
  match args.drop 1 with
  | ["range",lo,hi] =>
    for k in [lo.toNat!:hi.toNat!+1] do js := js.push k
  | values => js := (values.map String.toNat!).toArray
  if js.isEmpty || js.any (· > finalStep) then throw (IO.userError "Select samples 0..1152")
  emit frames weights font base js out
