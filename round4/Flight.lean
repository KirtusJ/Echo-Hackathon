import Light
import Guide
open Field Space

/-- One frame at a time. Hold only sparse signed charges after input. -/
def makeFrame (layers : Array Slice) (curve : ByteArray)
    (blank : ByteArray) (k : Nat) : ByteArray := Id.run do
  let a := layers[k/20]!
  let b := layers[min 36 (k/20+1)]!
  let z := ramp curve (fl (k%20)/20)
  let view := camera k
  return Light.draw blank view a b z

def main (args : List String) : IO Unit := do
  let path := args.headD "-"
  let mut js : Array Nat := #[]
  match args.drop 1 with
  | ["stride",lo,hi,step] =>
    for k in [lo.toNat!:hi.toNat!+1] do
      if (k-lo.toNat!) % step.toNat! == 0 then js := js.push k
  | ["range",lo,hi] =>
    for k in [lo.toNat!:hi.toNat!+1] do js := js.push k
  | values => js := (values.map String.toNat!).toArray
  if js.isEmpty || js.any (· > 720) then throw (IO.userError "Select samples 0..720")
  let start ← IO.monoMsNow
  let layers ← frames
  let curve ← IO.FS.readBinFile "emperor/ease.bin"
  unless curve.size==131072 do throw (IO.userError "coverage table")
  let zero ← Guide.base
  let file ← if path == "-" then pure none else do pure (some (← IO.FS.Handle.mk path .write))
  for j in [0:js.size] do
    let k := js[j]!
    let picture := makeFrame layers curve zero k
    if let some f := file then f.write picture
    else
      let out ← IO.getStdout
      -- Keep each byte write below the Windows pipe limit.
      for band in [0:96] do
        out.write (picture.extract (band*1036800) ((band+1)*1036800))
    if js.size<=24 || j%20==0 || j+1==js.size then
      IO.eprintln s!"sample={k} base_hop_centre={layers[k/20]!.central} elapsed={((← IO.monoMsNow)-start)} ms"
  if let some f := file then f.flush else (← IO.getStdout).flush
