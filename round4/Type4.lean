import Std

/-!
TrueType type for ECHO IV. Pure Lean, for the bundled trusted static faces.
Read Unicode code points, horizontal metrics, quadratic contours and common
XY-translated components. No hinting, layout engine, substitution or ligatures.
Each oriented edge contributes a signed trapezoid to its right, integrated
over each unit pixel. Scan conversion uses a horizontal difference buffer.
-/
namespace Type4

@[inline] private def real (x : Nat) : Float := x.toUInt32.toFloat
@[inline] private def nat (x : Float) : Nat := x.toUInt32.toNat
@[inline] private def u8 (d : ByteArray) (i : Nat) : Nat := d[i]!.toNat
@[inline] private def u16 (d : ByteArray) (i : Nat) : Nat := 256 * u8 d i + u8 d (i+1)
@[inline] private def u32 (d : ByteArray) (i : Nat) : Nat := 65536 * u16 d i + u16 d (i+2)
@[inline] private def s16 (d : ByteArray) (i : Nat) : Float :=
  let v := u16 d i
  if v < 32768 then real v else real v - 65536
@[inline] private def s8 (d : ByteArray) (i : Nat) : Float :=
  let v := u8 d i
  if v < 128 then real v else real v - 256
@[inline] private def bit (v flag : Nat) : Bool := v &&& flag != 0

private def table (d : ByteArray) (tag : String) : Nat := Id.run do
  let target := u32 tag.toUTF8 0
  for k in [0:u16 d 4] do
    let i := 12 + 16*k
    if u32 d i == target then return u32 d (i+8)
  return 0

private def cmap (d : ByteArray) (p : Nat) : Nat := Id.run do
  let mut fallback := 0
  for i in [0:u16 d (p+2)] do
    let recOff := p + 4 + 8*i
    let platform := u16 d recOff
    if platform == 0 || platform == 3 then
      let q := p + u32 d (recOff+4)
      if u16 d q == 12 then return q
      if u16 d q == 4 then fallback := q
  return fallback

private def glyphIndex (d : ByteArray) (p cp : Nat) : Nat := Id.run do
  if u16 d p == 12 then
    for i in [0:u32 d (p+12)] do
      let a := p + 16 + 12*i
      let lo := u32 d a
      if cp < lo then return 0
      if cp <= u32 d (a+4) then return u32 d (a+8) + cp-lo
    return 0
  let segs := u16 d (p+6) / 2
  for i in [0:segs] do
    let e := p + 14 + 2*i
    if cp > u16 d e then continue
    let lo := u16 d (e+2+2*segs)
    if cp < lo then return 0
    let delta := u16 d (e+2+4*segs)
    let offsetPos := e + 2 + 6*segs
    let offset := u16 d offsetPos
    if offset == 0 then return (cp+delta)%65536
    let g := u16 d (offsetPos + offset + 2*(cp-lo))
    return if g == 0 then 0 else (g+delta)%65536
  return 0

private structure Pt where
  x : Float
  y : Float
  onCurve : Bool := true
  deriving Inhabited

private structure Edge where
  x : Float
  y : Float
  u : Float
  v : Float
  deriving Inhabited

private structure Glyph where
  advance : Float := 0
  x0 : Float := 0
  y0 : Float := 0
  x1 : Float := 0
  y1 : Float := 0
  edges : Array Edge := #[]
  deriving Inhabited

structure Font where
  private glyphs : Array Glyph
  deriving Inhabited

private def axis (d : ByteArray) (start : Nat) (flags : Array Nat)
    (short same : Nat) : FloatArray × Nat := Id.run do
  let mut p := start
  let mut cur := 0.0
  let mut coords := FloatArray.empty
  for f in flags do
    if bit f short then
      let dx := real (u8 d p)
      p := p+1
      cur := if bit f same then cur+dx else cur-dx
    else if !(bit f same) then
      cur := cur + s16 d p
      p := p+2
    coords := coords.push cur
  return (coords,p)

private def outlines (d : ByteArray) (pos n : Nat) : Array (Array Pt) := Id.run do
  if n == 0 then return #[]
  let count := 1 + u16 d (pos+10+2*(n-1))
  let lenOff := pos+10+2*n
  let mut p := lenOff+2+u16 d lenOff
  let mut flags : Array Nat := #[]
  for _ in [0:count] do
    if flags.size >= count then break
    let f := u8 d p
    p := p+1
    flags := flags.push f
    if bit f 8 then
      for _ in [0:u8 d p] do flags := flags.push f
      p := p+1
  let (xs, yp) := axis d p flags 2 16
  let (ys, _) := axis d yp flags 4 32
  let mut first := 0
  let mut shapes := #[]
  for j in [0:n] do
    let stop := u16 d (pos + 10 + 2*j) + 1
    let mut pts : Array Pt := #[]
    for i in [first:stop] do
      pts := pts.push { x := xs[i]!, y := ys[i]!, onCurve := bit flags[i]! 1 }
    shapes := shapes.push pts
    first := stop
  return shapes

private structure Face where
  bytes : ByteArray
  glyf : Nat
  loca : Nat
  longOffsets : Bool
  hmtx : Nat
  metrics : Nat
  em : Float
  count : Nat

private def offset (face : Face) (g : Nat) : Nat :=
  face.glyf + (if face.longOffsets then u32 face.bytes (face.loca + 4*g)
    else 2 * u16 face.bytes (face.loca + 2*g))

private def components (face : Face) (g : Nat) : Nat → Array (Array Pt)
  | 0 => #[]
  | depth+1 => Id.run do
    if g >= face.count then return #[]
    let d := face.bytes
    let pos := offset face g
    let stop := offset face (g+1)
    if pos == stop then return #[]
    let n := u16 d pos
    if n < 32768 then return outlines d pos n
    let mut result : Array (Array Pt) := #[]
    let mut p := pos + 10
    for _ in [0:(stop-pos)/6] do
      let f := u16 d p
      let idx := u16 d (p+2)
      p := p+4
      if !(bit f 2) then return #[]
      let (dx,dy,next) := if bit f 1 then (s16 d p,s16 d (p+2),p+4)
                           else (s8 d p,s8 d (p+1),p+2)
      p := next
      let mut m00 := 1.0
      let mut m01 := 0.0
      let mut m10 := 0.0
      let mut m11 := 1.0
      if bit f 8 then
        m00 := s16 d p / 16384
        m11 := m00
        p := p+2
      else if bit f 64 then
        m00 := s16 d p / 16384
        m11 := s16 d (p+2) / 16384
        p := p+4
      else if bit f 128 then
        m00 := s16 d p / 16384
        m01 := s16 d (p+2) / 16384
        m10 := s16 d (p+4) / 16384
        m11 := s16 d (p+6) / 16384
        p := p+8
      for shape in components face idx depth do
        result := result.push (shape.map fun pt =>
          {x := m00*pt.x + m10*pt.y + dx, y := m01*pt.x + m11*pt.y + dy,
           onCurve := pt.onCurve})
      if !(bit f 32) then break
    return result

private def mid (a b : Pt) : Pt := {x := (a.x+b.x)*0.5, y := (a.y+b.y)*0.5}

private def line (edges : Array Edge) (p q : Pt) : Array Edge :=
  if p.y == q.y then edges else edges.push ⟨p.x,p.y,q.x,q.y⟩

private def curve (edges : Array Edge) (a b c : Pt) : Array Edge := Id.run do
  -- Chord error at 256 px/em is bounded by roughly .04 px.
  let curvature := max (a.x-2*b.x+c.x).abs (a.y-2*b.y+c.y).abs
  let count := max 1 (nat (Float.sqrt (curvature*1600)).ceil)
  let mut buf := edges
  let mut prev := a
  for i in [1:count+1] do
    let t := real i / real count
    let s := 1-t
    let next : Pt := {x := s*s*a.x + 2*s*t*b.x + t*t*c.x, y := s*s*a.y + 2*s*t*b.y + t*t*c.y}
    buf := line buf prev next
    prev := next
  return buf

private def flatten (edges : Array Edge) (pts : Array Pt) : Array Edge := Id.run do
  if pts.size < 2 then return edges
  let first := pts[0]!
  let last := pts[pts.size-1]!
  let start := if first.onCurve then first else if last.onCurve then last else mid first last
  let mut cur := start
  let mut ctrl : Option Pt := none
  let mut buf := edges
  for pt in pts do
    match ctrl with
    | none =>
      if pt.onCurve then
        buf := line buf cur pt
        cur := pt
      else ctrl := some pt
    | some q =>
      let dest := if pt.onCurve then pt else mid q pt
      buf := curve buf cur q dest
      ctrl := if pt.onCurve then none else some pt
      cur := dest
  return match ctrl with
    | some q => curve buf cur q start
    | none => line buf cur start

private def parseGlyph (face : Face) (g : Nat) : Glyph := Id.run do
  if g == 0 || g >= face.count then return {}
  let advance := real (u16 face.bytes (face.hmtx + 4*min g (face.metrics-1))) / face.em
  let mut result : Glyph := {advance := advance}
  let mut edges : Array Edge := #[]
  for shape in components face g 6 do
    let mut pts : Array Pt := #[]
    for pt in shape do
      let x := pt.x / face.em
      let y := -pt.y / face.em
      result := {result with x0 := min result.x0 x, x1 := max result.x1 x,
                             y0 := min result.y0 y, y1 := max result.y1 y}
      pts := pts.push {pt with x := x, y := y}
    edges := flatten edges pts
  return {result with edges := edges}

def load (file : String) : IO Font := do
  let d ← IO.FS.readBinFile file
  let h := table d "head"
  let cm := cmap d (table d "cmap")
  let face : Face := ⟨d,table d "glyf",table d "loca",u16 d (h+50) != 0,table d "hmtx",
    u16 d (table d "hhea"+34),real (u16 d (h+18)),u16 d (table d "maxp"+4)⟩
  if cm == 0 || face.glyf == 0 || face.loca == 0 || face.metrics == 0 then
    throw (IO.userError s!"Unsupported typeface {file}")
  let mut gs : Array Glyph := Array.replicate 0x2800 {}
  for i in [32:256] do
    gs := gs.set! i (parseGlyph face (glyphIndex d cm i))
  for c in "—–'“”…×−→←↑↓•↔∆Δ≃≈≥≤⌁○●◯△▽□■⊕⊖∘∑√π√αβγθλμρστφω".toList do
    gs := gs.set! c.toNat (parseGlyph face (glyphIndex d cm c.toNat))
  return ⟨gs⟩

def has (font : Font) (ch : Char) : Bool :=
  ch.toNat < font.glyphs.size && font.glyphs[ch.toNat]!.advance > 0

private def lookup (font : Font) (ch : Char) : Glyph :=
  if has font ch then font.glyphs[ch.toNat]! else font.glyphs[63]!

def width (font : Font) (s : String) (px : Float) (tracking : Float := 0.0) : Float :=
  if s.isEmpty then 0 else s.foldl (fun w c => w + (lookup font c).advance*px + tracking) (-tracking)

@[inline] private def add (acc : FloatArray) (i : Nat) (v : Float) : FloatArray :=
  acc.set! i (acc[i]!+v)

private def trapezoid (acc : FloatArray) (i : Nat) (a b dy : Float) : FloatArray := Id.run do
  -- Intersect the edge fragment [a,b] with horizontal pixel intervals.
  let l := min a b
  let r := max a b
  let first := nat l
  let last := nat r
  if first == last then
    let w := dy * (real first + 1 - 0.5*(l+r))
    let acc := add acc (i+first) w
    return add acc (i+first+1) (dy-w)
  let mut prev := 0.0
  let mut out := acc
  let k := dy / (r-l)
  for j in [first:last+1] do
    let x := real j
    let lo := max l x
    let hi := min r (x+1)
    let w := k*((lo-l) + (hi-lo)*(x+1-(hi+lo)*0.5))
    out := add out (i+j) (w-prev)
    prev := w
  return add out (i+last+1) (dy-prev)

private def fill (g : Glyph) (px x y : Float) (stride height : Nat) : FloatArray := Id.run do
  let mut acc := FloatArray.emptyWithCapacity (stride*height)
  for _ in [0:stride*height] do acc := acc.push 0
  for edge in g.edges do
    let y0 := y+px*edge.y
    let y1 := y+px*edge.v
    if y0 == y1 then continue
    let x0 := x+px*edge.x
    let dx := px*(edge.u-edge.x)/(y1-y0)
    let lo := min y0 y1
    let hi := max y0 y1
    let sign : Float := if y1 > y0 then 1 else -1
    for j in [nat lo:nat hi.ceil] do
      let a := max lo (real j)
      let b := min hi (real j + 1)
      if b > a then
        acc := trapezoid acc (j*stride) (x0+(a-y0)*dx) (x0+(b-y0)*dx) ((b-a)*sign)
  return acc

@[inline] private def writeChannel (b : ByteArray) (i : Nat) (v k : UInt32) : ByteArray :=
  let c := b[i]!.toUInt32
  b.set! i ((c*(256-k) + v*k + 128) >>> 8).toUInt8

private def stamp (b : ByteArray) (g : Glyph) (x y px : Float) (color : UInt32) : ByteArray := Id.run do
  if g.edges.isEmpty || px <= 0 then return b
  let left := (x+px*g.x0).floor-1
  let top := (y+px*g.y0).floor-1
  let stride := nat (x+px*g.x1-left).ceil+2
  let rows := nat (y+px*g.y1-top).ceil+1
  let stridePx := if b.size == 7680*4320*3 then 7680 else 3840
  let heightPx := if stridePx == 7680 then 4320 else 2160
  if left >= real stridePx || top >= real heightPx || left + real stride <= 0 || top + real rows <= 0 then return b
  let alpha := fill g px (x-left) (y-top) stride rows
  let red := (color >>> 16) &&& 255
  let green := (color >>> 8) &&& 255
  let blue := color &&& 255
  let mut img := b
  let base := nat left
  let skip := nat (-left)
  for j in [0:rows] do
    let row := top + real j
    if row < 0 || row >= real heightPx then continue
    let offset := stridePx*nat row + base
    let mut a := 0.0
    for i in [0:stride] do
      a := a + alpha[j*stride+i]!
      if i < skip || i-skip+base >= stridePx then continue
      let k := min 256 (a.abs*256 + 0.5).toUInt32
      if k == 0 then continue
      let p := 3*(offset + (i-skip))
      img := writeChannel img p red k
      img := writeChannel img (p+1) green k
      img := writeChannel img (p+2) blue k
  return img

/-- Coordinates refer to the baseline on a top-down RGB24 UHD or 8K plane.
    px is the em height. Tracking adds UHD pixels between characters. -/
def draw (b : ByteArray) (font : Font) (s : String) (x baseline : Nat)
    (px : Float) (color : UInt32) (tracking : Float := 0.0) : ByteArray := Id.run do
  let mut origin := real x
  let mut img := b
  for c in s.toList do
    let g := lookup font c
    img := stamp img g origin (real baseline) px color
    origin := origin + g.advance*px + tracking
  return img

end Type4
