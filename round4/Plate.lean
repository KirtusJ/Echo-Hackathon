import Field
import Type4
namespace Plate
open Field

structure Faces where
  display : Type4.Font
  sans : Type4.Font
  bold : Type4.Font
  mono : Type4.Font

def load : IO Faces := do
  let base := "../brand/vermilion/fonts/"
  return ⟨← Type4.load (base++"Bodoni.ttf"), ← Type4.load (base++"Inter.ttf"),
    ← Type4.load (base++"Bold.ttf"), ← Type4.load (base++"ibmplexmono.ttf")⟩

def baseCol : UInt32 := 0x05070b
def paper : UInt32 := 0xf6f3eb
def bright : UInt32 := 0xfffbf3
def muted : UInt32 := 0xb0b8c3
def light : UInt32 := 0xd4dbe4
def edge : UInt32 := 0x637182
def red : UInt32 := 0xff6447
def warm : UInt32 := 0xffbf61
def cold : UInt32 := 0x71c3ff

def blank : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (W*H*3)
  for _ in [0:W*H] do b := ((b.push 5).push 7).push 11
  return b

def cubic (a b c d t : Float) : Float :=
  let u := 1-t
  u*u*u*a+3*u*u*t*b+3*u*t*t*c+t*t*t*d

/-- Original ECHO signature blades. Control points from the owner's
    brand/vermilion/identity/seal.svg. Supersample the same paths. -/
def blade : Array (Float × Float) := Id.run do
  let mut p := #[]
  for i in [0:64] do
    let h := 1.25243*fl i/64
    p := p.push (48*h.sin,-48*h.cos)
  for i in [0:64] do
    let u := fl i/64
    p := p.push (cubic 45.6 31 6 (-13) u,cubic (-15) (-33) (-32) (-11) u)
  for i in [0:64] do
    let u := fl i/64
    p := p.push (cubic (-13) (-15) (-11) 0 u,cubic (-11) (-21) (-39) (-48) u)
  return p

def emblem (b : ByteArray) (cx cy : Nat) : ByteArray := Id.run do
  let mut out := b
  for y in [0:106] do
    let mut mask := Array.replicate 106 0
    for sy in [0:8] do
      let v := fl y + (fl sy+0.5)/8 - 53
      let mut spans : Array Float := #[]
      let mut last := blade.back!
      for pt in blade do
        if (pt.2>v && last.2<=v) || (pt.2<=v && last.2>v) then
          let u := pt.1+(last.1-pt.1)*(v-pt.2)/(last.2-pt.2)
          spans := spans.push u
        last := pt
      let span := spans.qsort (· < ·)
      for i in [0:span.size/2] do
        let x0 := span[2*i]!
        let x1 := span[2*i+1]!
        for k in [idx ((x0+53)*8+0.5):idx ((x1+53)*8+0.5)] do
          mask := mask.set! (k/8) (mask[k/8]!+1)
    for x in [0:106] do
      let a := fl mask[x]! / 64
      if a > 0 then
        out := plot out (cx+x-53) (cy+y-53) red a
        out := plot out (cx+52-y) (cy+x-53) red a
        out := plot out (cx+52-x) (cy+52-y) red a
        out := plot out (cx+y-53) (cy+52-x) red a
  return out

def row (b : ByteArray) (f : Type4.Font) (txt : String) (x y px : Nat)
    (color : UInt32) (track : Float := 0) :=
  Type4.draw b f txt x y (fl px) color track

def right (b : ByteArray) (f : Type4.Font) (txt : String) (x y px : Nat)
    (color : UInt32) (track : Float := 0) :=
  row b f txt (x-idx (Type4.width f txt (fl px) track + 0.5)) y px color track

def key (b : ByteArray) (f : Faces) : ByteArray := Id.run do
  let mut b := b
  let x := 3180
  b := row b f.mono "SIGNAL KEY" 3140 154 41 muted 3
  b := line b 3140 189 3710 189 2.0 edge
  b := disc b x 262 28 0xffffff 0.25 32
  b := disc b x 262 12 0xffffff
  b := row b f.sans "Origin" 3260 280 53 paper
  b := disc b x 373 26 warm
  b := line b 3168 373 3192 373 5 baseCol
  b := line b x 361 x 385 5 baseCol
  b := row b f.sans "Positive signal" 3260 391 53 paper
  b := disc b x 484 26 cold
  b := line b 3168 484 3192 484 5 baseCol
  b := row b f.sans "Negative signal" 3260 502 53 paper
  for d in [0:6] do
    let s := fl d * 1.0471975511965976
    let t := fl (d+1) * 1.0471975511965976
    b := line b (3180+30*s.cos) (595+30*s.sin) (3180+30*t.cos) (595+30*t.sin) 4 paper
  b := row b f.sans "Reach limit" 3260 613 53 paper
  return b

def plate (f : Faces) : ByteArray := Id.run do
  let mut b := blank
  b := emblem b 172 150
  b := row b f.display "ECHO" 236 194 122 paper (-6.0)
  b := row b f.mono "/  IV" 626 178 56 red (-1)
  b := row b f.mono "A FICTIONAL UNIVERSE" 122 290 36 muted 2
  b := key b f
  b := row b f.mono "ORIGIN DETAIL" 3140 867 41 muted 3
  b := line b 3140 902 3710 902 2 edge
  b := row b f.mono "MODEL TIME" 124 1730 41 muted 3
  b := row b f.mono "0 s" 124 2080 38 muted
  b := right b f.mono "0.2 s" 3710 2080 38 muted
  b := right b f.mono "HOPS" 3708 1730 41 muted 3
  b := line b 126 1974 3709 1974 3 edge 0.7
  for k in [0:21] do
    let x := 126+fl k*179.15
    b := line b x 1975 x (if k%5==0 then 1997 else 1986) 3 muted 0.8
  return b

def pad (n w : Nat) : String :=
  let t := toString n
  String.mk (List.replicate (w-t.length) '0') ++ t

def timeText (k : Nat) := "0." ++ pad ((k*k*2000000+663552)/1327104) 7

def shade (c : UInt32) (m : Float) : UInt32 :=
  let blend (x y : UInt32) := (x.toFloat*m + y.toFloat*(1-m)).toUInt32
  (blend (c >>> 16) 5 <<< 16) ||| (blend ((c >>> 8) &&& 255) 7 <<< 8) ||| blend (c &&& 255) 11

def story (b : ByteArray) (f : Faces) (k : Nat) : ByteArray := Id.run do
  let mut b := b
  let cards := #[
    (0,22,"One point.",#["Six equal signals","leave the origin."]),
    (22,130,"The return.",#["The first echo","comes back with","the opposite sign."]),
    (130,224,"The inset.",#["Watch the origin","and its six closest","neighbours."]),
    (224,448,"Overlap.",#["Like signs add.","Opposite signs","can cancel."]),
    (448,704,"The edge.",#["The pale outline","marks the farthest","possible reach."]),
    (704,960,"The gap.",#["Notice how far","the outer glow","trails the outline."]),
    (960,1153,"One rule.",#["Twice the mean","minus the opposite","input, every hop."])]
  for (lo,hi,t,lines) in cards do
    if lo <= k && k<hi then
      let u := if lo==0 then 1.0 else sat (fl (k-lo)/12.0)
      let v := if hi==1153 then 1.0 else sat (fl (hi-k)/12.0)
      let alpha := u*v
      b := line b 128 702 205 702 6 red alpha
      b := row b f.display t 121 847 104 (shade paper alpha) (-3)
      for i in [0:lines.size] do
        b := row b f.sans lines[i]! 128 (945+i*73) 55 (shade light alpha) (-1)
  return b

def label (b : ByteArray) (f : Faces) (k : Nat) : ByteArray := Id.run do
  let mut b := story b f k
  let u := fl k / fl finalStep
  b := row b f.mono (timeText k) 117 1873 103 paper (-3.0)
  b := row b f.sans "s" 689 1873 68 muted
  b := right b f.mono (pad (k/16) 2) 3425 1873 103 paper (-3)
  b := right b f.mono "/ 72" 3709 1873 78 muted
  let p := 126.0+3583.0*u*u
  b := line b 126 1974 p 1974 5 red
  b := disc b p 1974 12 red
  return b
/-- This inset samples the same signed sums as the main plate. Its fixed
    magnification keeps the first return readable under the origin marker. -/
def bead (b : ByteArray) (x y value : Float) (hub : Bool) : ByteArray := Id.run do
  let f := 12*value.abs
  let a := f/(1+f)
  let tone := if value<0 then cold else warm
  let rr := if hub then 57.0 else 43.0
  let mut pic := disc b x y (rr+3) (if hub then paper else edge)
  pic := disc pic x y rr baseCol
  pic := disc pic x y (rr-4) tone a 2
  if a>0.025 then
    let glyph := if a > 0.58 then baseCol else paper
    pic := line pic (x-15) y (x+15) y 5 glyph (sat (a*10))
    if value>0 then pic := line pic x (y-15) x (y+15) 5 glyph (sat (a*10))
  return pic

def detail (b : ByteArray) (f : Faces) (q : FloatArray) (k : Nat) : ByteArray := Id.run do
  let x := 3425.0
  let y := 1150.0
  let c := 10512
  let neighbours := #[c+1,c+145,c+144,c-1,c-145,c-144]
  let mut b := b
  let a := sat (fl k / 16.0)
  if k>0 then
    for d in [0:6] do
      let t := fl d * 1.0471975511965976
      let vx := 198*t.cos
      let vy := 198*t.sin
      b := line b x y (x+vx*a) (y+vy*a) 3 edge
      if k>=16 then
        b := bead b (x+vx) (y+vy) q[neighbours[d]!]! false
      else
        b := disc b (x+vx*a) (y+vy*a) (43*a) warm a
  b := bead b x y q[c]! true
  let raw := q[c]!
  let val := idx (raw.abs*1000+0.5)
  let sign := if val==0 then " " else if raw>0 then "+" else "-"
  let txt := sign ++ toString (val/1000) ++ "." ++ pad (val%1000) 3
  let ink := if val==0 then paper else if raw>0 then warm else cold
  b := row b f.sans "Centre" 3140 1470 53 paper
  b := right b f.mono txt 3709 1470 70 ink
  return b
end Plate
