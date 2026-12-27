import Type4
import Field
namespace Guide
open Field

-- A fixed, off-axis key. Its three samples are the only UI in the master.
def canvas : ByteArray := Id.run do
  let count := 7680*4320*3
  let mut a := ByteArray.emptyWithCapacity count
  a := ((a.push 2).push 4).push 8
  for _ in [0:25] do
    let n := min (count-a.size) a.size
    a := a.copySlice 0 a a.size n false
  return a

def base : IO ByteArray := do
  let f ← Type4.load "../brand/vermilion/fonts/Inter.ttf"
  let mut b := canvas
  let x := 6520.0
  let text := 0xefece7
  let ink := 0x020408
  b := disc b x 230 47 0xffbc54
  b := line b (x-21) 230 (x+21) 230 9 ink
  b := line b x 209 x 251 9 ink
  b := Type4.draw b f "Positive signal" 6654 261 91 text
  b := disc b x 407 47 0x66bcff
  b := line b (x-21) 407 (x+21) 407 9 ink
  b := Type4.draw b f "Negative signal" 6654 438 91 text
  let y := 586.0
  for s in #[1.0,-1.0] do
    b := line b (x-49) y x (y+54*s) 6 text
    b := line b (x+49) y x (y+54*s) 6 text
  b := line b (x-49) y (x+16) (y+16) 5 text
  b := line b (x+49) y (x+16) (y+16) 5 text
  b := line b x (y-54) (x+16) (y+16) 5 text
  b := line b x (y+54) (x+16) (y+16) 5 text
  b := Type4.draw b f "Reach limit" 6654 615 91 text
  unless b.size==99532800 do throw (IO.userError "8K canvas")
  return b
end Guide
