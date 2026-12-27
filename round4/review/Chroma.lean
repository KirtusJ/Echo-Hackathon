import Std
/- Diagnostic only. The original comparison in Reel.lean is unmodified.
   Accept direct terminal RGB24 followed by any number of alternative
   single-frame decoded RGB24 paths, all 7680 by 4320. -/
def err8 (r b : UInt8) : Nat := if r>b then (r-b).toNat else (b-r).toNat

def oneImage (p : String) : IO ByteArray := do
  let a ← IO.FS.readBinFile p
  if a.size != 99532800 then throw (IO.userError "size")
  return a

def main (args : List String) : IO Unit := do
  let a ← oneImage (args.headD "")
  IO.println "file,active,mae_milli,strong_pixels,opposite"
  for path in args.drop 1 do
    let v ← oneImage path
    let mut n := 0
    let mut total := 0
    let mut strong := 0
    let mut wrong := 0
    for y in [120:4000:2] do
      for x in [1680:5600:2] do
        let i := 3*(7680*y+x)
        if max a[i]! (max a[i+1]! a[i+2]!) <= 40 then continue
        n := n+1
        total := total + err8 a[i]! v[i]! + err8 a[i+1]! v[i+1]! + err8 a[i+2]! v[i+2]!
        if err8 a[i]! a[i+2]! <= 65 then continue
        strong := strong+1
        if (a[i]!>a[i+2]! && v[i]!<v[i+2]!) || (a[i]!<a[i+2]! && v[i]!>v[i+2]!) then wrong := wrong+1
    IO.println s!"{(System.FilePath.mk path).fileName.getD "image"},{n},{1000*total/(n*3)},{strong},{wrong}"
