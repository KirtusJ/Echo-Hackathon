import Std
/- ECHO IV. Coordinates are tied to one fixed viewing direction. The launch
   is symmetric under both screen axes, so we may shade a quadrant once.
   The optical stamps approximate charge. They are never fed to the walk. -/
namespace Field

def W : Nat := 3840
def H : Nat := 2160
def CX : Nat := 1840
def CY : Nat := 984
def finalStep : Nat := 1152

@[inline] def fl (n : Nat) : Float := n.toUInt32.toFloat
@[inline] def idx (v : Float) : Nat := v.toUInt32.toNat
@[inline] def sat (x : Float) : Float := if x < 0 then 0 else if x > 1 then 1 else x
@[inline] def sq (x : Float) : Float := x*x
@[inline] def lo (u v : Float) := if u < v then u else v
@[inline] def hi (u v : Float) := if u > v then u else v

def ramp (table : ByteArray) (x : Float) : Float :=
  if x <= 0.0 then 0.0 else if x >= 1.0 then 1.0 else
  let i := 2*idx (x*65535.0 + 0.5)
  fl ((table[i]!).toNat + 256*(table[i+1]!).toNat) / 65535.0

@[inline] def readF (raw : ByteArray) (k : Nat) : Float := Id.run do
  let mut bits : UInt64 := 0
  for d in [0:8] do
    bits := bits <<< 8 ||| raw[k*8+7-d]!.toUInt64
  return Float.ofBits bits

structure State where
  charge : FloatArray
  power : FloatArray
  ports : FloatArray
  deriving Inhabited

def state (raw : ByteArray) (n : Nat) : State := Id.run do
  let mut q := FloatArray.emptyWithCapacity 21025
  let mut p := FloatArray.emptyWithCapacity 21025
  let mut v := FloatArray.emptyWithCapacity 126150
  for i in [0:21025] do
    let mut s := 0.0
    let mut a := 0.0
    for d in [0:6] do
      let f := readF raw (n*126150+i*6+d)
      s := s+f
      a := a+f*f
      v := v.push f
    q := q.push s
    p := p.push a.sqrt
  return ⟨q,p,v⟩

def interpolate (a b : FloatArray) (z : Float) : FloatArray := Id.run do
  let mut r := FloatArray.emptyWithCapacity 21025
  for i in [0:21025] do
    r := r.push (a[i]!*(1-z) + b[i]!*z)
  return r

@[inline] def putRGB (dst : ByteArray) (offset : Nat) (r g b : UInt8) : ByteArray :=
  ((dst.set! offset r).set! (offset+1) g).set! (offset+2) b

@[inline] def byte (x : Float) : UInt8 := (lo 255.0 (hi 0.0 (x+0.5))).toUInt32.toUInt8

@[inline] def mix (buf : ByteArray) (i : Nat) (c k : UInt32) : ByteArray :=
  let cur := buf[i]!.toUInt32
  buf.set! i ((cur * (256-k) + c*k + 128) >>> 8).toUInt8

@[inline] def stridePx (b : ByteArray) : Nat := if b.size == 7680*4320*3 then 7680 else W
@[inline] def rowsPx (b : ByteArray) : Nat := if b.size == 7680*4320*3 then 4320 else H

@[inline] def plot (b : ByteArray) (x y : Nat) (col : UInt32) (opacity : Float) : ByteArray :=
  let i := (stridePx b*y+x)*3
  let k := (sat opacity*256.0).toUInt32
  let b := mix b i (col >>> 16) k
  let b := mix b (i+1) ((col >>> 8) &&& 255) k
  mix b (i+2) (col &&& 255) k

def disc (b : ByteArray) (cx cy rad : Float) (col : UInt32)
    (opacity : Float := 1.0) (blur : Float := 1.0) : ByteArray := Id.run do
  let m := rad + blur*0.5
  let mut buf := b
  for y in [idx (hi 0 (cy-m)):min (rowsPx b) (idx (cy+m)+1)] do
    let dy := sq (fl y - cy)
    for x in [idx (hi 0 (cx-m)):min (stridePx b) (idx (cx+m)+1)] do
      let d := sq (fl x - cx) + dy
      if d < m*m then
        buf := plot buf x y col (opacity * sat ((m-d.sqrt)/blur))
  return buf

def line (b : ByteArray) (x0 y0 x1 y1 width : Float) (col : UInt32) (opacity : Float := 1.0) : ByteArray := Id.run do
  let mut buf := b
  let vx := x1-x0
  let vy := y1-y0
  let m := width*0.5 + 0.5
  let den := hi 0.00001 (vx*vx + vy*vy)
  let left := idx (hi 0 (lo x0 x1 - m))
  let right := min (stridePx b) (idx (hi 0 (hi x0 x1 + m))+1)
  for y in [idx (hi 0 (lo y0 y1-m)):min (rowsPx b) (idx (hi 0 (hi y0 y1+m))+1)] do
    let dy := fl y-y0
    for x in [left:right] do
      let dx := fl x-x0
      let z := sat ((dx*vx+dy*vy) / den)
      let v := sq (dx-z*vx) + sq (dy-z*vy)
      if v < m*m then buf := plot buf x y col (opacity * sat (m-v.sqrt))
  return buf

/-- Soft lens for the fixed view. Screen offsets 1008 px on-axis map
    to exactly 72 hops. The inner pitch is 14/0.46 px, rim derivative 14/2.08 px. -/
@[inline] def worldScale (r2 : Float) : Float :=
  (0.46 + 0.54 * r2 / 1016064.0) / 14.0

def projected (r : Float) : Float := Id.run do
  let mut p := 14.0*r
  for _ in [0:6] do
    p := p - (p*(0.46+0.54*p*p/1016064.0)-14*r)/(0.46+1.62*p*p/1016064.0)
  return p

/-- A fixed white point. The envelope at zero is an instrument halo.
    The signed layers remain confined to the drawn front. -/
def origin (b : ByteArray) (r : Float) : ByteArray := Id.run do
  let x := fl CX
  let y := fl CY
  let mut pic := b
  let opening := 1.0/(1.0+0.055*r)
  for dy in [0:182] do
    let yy := sq (fl dy)
    let ry := CY+dy
    let ly := CY-dy
    for dx in [0:182] do
      let d2 := sq (fl dx)+yy
      let d := d2.sqrt
      let bright := opening*sat (1.0-d/181.0)
      let halo := bright * (0.5/(1.0+0.002*d2) + 0.09/(1.0+0.0002*d2))
      let rim := sat (1.1-(d-16.0).abs)*bright
      let level := sat (halo + 0.86*rim)
      if level > 0.002 then
        pic := plot pic (CX+dx) ry 0xffedd1 level
        if dx>0 then pic := plot pic (CX-dx) ry 0xffedd1 level
        if dy>0 then
          pic := plot pic (CX+dx) ly 0xffedd1 level
          if dx>0 then pic := plot pic (CX-dx) ly 0xffedd1 level
  return disc pic x y (5.3+5.7*opening) 0xffffff

/-- Native film sampling. A piecewise affine field on the regular triangular
   faces, combined with edge-, node- and height-contour coverage. -/
def shade (pic : ByteArray) (charges powers : FloatArray) (radius : Float) : ByteArray := Id.run do
  let mut b := pic
  let size := min 1100 (idx (projected radius)+14)
  let yEnd := min 980 size
  for dy in [0:yEnd+1] do
    let sy := fl dy
    let yy := sy*sy
    let t1 := (CY-dy)*W + CX
    let t2 := (CY+dy)*W + CX
    for dx in [0:size+1] do
      let sx := fl dx
      let rr := sx*sx + yy
      let scale := worldScale rr
      let fy := sy*scale*1.1547005383792515
      let fx := sx*scale - fy*0.5
      let reach := hi fy (fx+fy)
      let distance := (radius-reach)/scale
      if distance < -8.0 then continue
      let u := fx+72.0
      let v := fy+72.0
      let i := idx u
      let j := idx v
      let a := u-fl i
      let c := v-fl j
      let s := 1.0-a-c
      let upper := s < 0.0
      let cell := j*145+i
      let inside := i < 144 && j < 144
      let originIdx := if upper then cell+146 else cell
      let w0 := s.abs
      let w1 := if upper then 1.0-c else a
      let w2 := if upper then 1.0-a else c
      let z := if inside then charges[originIdx]!*w0+charges[cell+1]!*w1+charges[cell+145]!*w2 else 0.0
      let energy := if inside then powers[originIdx]!*w0+powers[cell+1]!*w1+powers[cell+145]!*w2 else 0.0
      let grid := sat (1.02 - lo w0 (lo w1 w2) * 0.8660254 / scale)
      let node := sat (1.55 - (1.0-hi w0 (hi w1 w2))*0.9/scale)
      let m := z.abs * 23.0
      let amp := m/(1.0+m)
      let p := 22.0*energy/(1+22.0*energy)
      let warm := z >= 0.0
      let rim := sat (2.05 - distance.abs)
      let haze := sat (1.0 - distance.abs/8.0)
      let gate := sat (distance+0.45)
      let veil := gate * (0.14+0.18*p+0.36*grid+0.35*node)
      let lineVal := sat (1.0-(amp-0.53).abs*19.0)
      let color := gate * (amp*0.85 + amp*0.28*grid + 0.19*lineVal + 0.24*amp*node)
      let white := 0.88*rim + 0.07*haze*haze + gate * (0.30*sq amp + node*0.15)
      let red := byte (5 + 27*veil + 241*white + color*(if warm then 255 else 44))
      let green := byte (7 + 41*veil + 245*white + color*(if warm then 158 else 158))
      let blue := byte (11 + 55*veil + 248*white + color*(if warm then 53 else 255))
      b := putRGB b (3*(t1+dx)) red green blue
      b := putRGB b (3*(t1-dx)) red green blue
      b := putRGB b (3*(t2+dx)) red green blue
      b := putRGB b (3*(t2-dx)) red green blue
  return b
end Field
