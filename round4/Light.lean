import Space
namespace Light
open Space Field

structure Bead where
  p : Point
  rad : Float
  opacity : Float
  gold : Bool
  deriving Inhabited

/-- Blend luminous spheres back to front. Pixel-centre coverage uses a
    one-pixel transition. Lighting and depth cues belong to the camera. -/
def sphere (b : ByteArray) (s : Bead) : ByteArray := Id.run do
  let x := s.p.x
  let y := s.p.y
  let r := s.rad
  let op := s.opacity
  let gold := s.gold
  let mut b := b
  let m := r + 0.55
  let minX := idx (hi 0 (x-m))
  let maxX := min 7680 (idx (x+m)+1)
  let inv := 1.0/r
  let r0 := if gold then 255.0 else 40.0
  let g0 := if gold then 152.0 else 163.0
  let b0 := if gold then 42.0 else 255.0
  for j in [idx (hi 0 (y-m)):min 4320 (idx (y+m)+1)] do
    let dy := fl j-y
    let v := dy*inv
    for i in [minX:maxX] do
      let dx := fl i-x
      let d := dx*dx+dy*dy
      if d>=m*m then continue
      let u := dx*inv
      let z := (hi 0 (1.0-d*inv*inv)).sqrt
      let dot := sat (0.82*z - 0.34*u - 0.46*v)
      let gloss := sq (sq (sq (sq dot)))
      let fresnel := sq (1-z)
      let tint := 0.38 + 0.68*dot + 0.33*fresnel
      let white := 138*gloss + 27*fresnel
      let nr := byte (r0*tint+white)
      let ng := byte (g0*tint+white)
      let nb := byte (b0*tint+white)
      let k := (sat (m-d.sqrt)*op*256.0).toUInt32
      let offset := 3*(j*7680+i)
      b := mix b offset nr.toUInt32 k
      b := mix b (offset+1) ng.toUInt32 k
      b := mix b (offset+2) nb.toUInt32 k
  return b

def beads (points : Array Bead) (cam : View) (sites : Array Site)
    (weight : Float) : Array Bead := Id.run do
  if weight == 0 then return points
  let mut out := points
  let alpha := weight.sqrt
  let zoom := cam.pitch/80
  for s in sites do
    let m := s.q.abs*cam.gain
    if m < 0.012 then continue
    let a := m/(1+m)
    let p := project cam s.x s.y s.z
    let dist := sat (0.54+0.000325*p.d)
    let rad := (1.17 + 12.8*a.sqrt) * zoom * ((0.79+0.38*dist)*(0.50+0.50*alpha))
    let op := sat ((0.08+1.46*a.sqrt)*(0.49+0.83*dist)*alpha)
    out := out.push ⟨p,rad,op,s.q>0.0⟩
  return out

def draw (b : ByteArray) (cam : View) (a c : Slice) (z : Float) : ByteArray := Id.run do
  let mut b := boundary b cam
  let mut parts := #[]
  if cam.hop < 1 then
    -- Guide the eye along the six transport links for the first hop.
    for d in [0:6] do
      let p := spoke cam d z
      parts := parts.push ⟨p,50-21*z,1.0,true⟩
  else
    parts := beads parts cam a.sites (1-z)
    parts := beads parts cam c.sites z
  let ordered := parts.qsort (fun i j => i.p.d<j.p.d)
  if cam.hop < 7 then
    for p in ordered do
      let tint := if p.gold then 0xffac21 else 0x42beff
      let f := p.opacity*sat (1.0-cam.hop/7)
      b := disc b p.p.x p.p.y (p.rad*2.8) tint (0.033*f) (p.rad*5)
      b := disc b p.p.x p.p.y (p.rad*1.6) tint (0.106*f) (p.rad*2.8)
  for p in ordered do b := sphere b p
  return b
end Light
