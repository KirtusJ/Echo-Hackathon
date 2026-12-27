import Field
namespace Space
open Field

/-- Travel order is +x,+y,+z,−x,−y,−z. Coordinates are centred on (36,36,36).
    The file is dense. Only positions of the correct parity inside the current
    octahedron can carry a charge. The renderer stores their signed sums. -/
structure Site where
  x : Float
  y : Float
  z : Float
  q : Float
  deriving Inhabited

structure Slice where
  sites : Array Site
  central : Float
  neighbours : FloatArray
  deriving Inhabited

def traceAt (data : ByteArray) (i : Nat) : Float := Id.run do
  let mut t := 0.0
  for d in [0:6] do
    t := t + readF data (6*i+d)
  return t

def extract (data : ByteArray) (n : Nat) : Slice := Id.run do
  let mut points := #[]
  for z in [36-n:37+n] do
    let yz := n-((z:Int)-36).natAbs
    for y in [36-yz:37+yz] do
      let h := yz-((y:Int)-36).natAbs
      for x in [36-h:37+h:2] do
        let q := traceAt data ((z*73+y)*73+x)
        if q != 0 then points := points.push ⟨fl x-36.0,fl y-36.0,fl z-36.0,q⟩
  let c := 194508
  let mut a := FloatArray.emptyWithCapacity 6
  for i in #[c+1,c+73,c+5329,c-1,c-73,c-5329] do
    a := a.push (traceAt data i)
  return ⟨points, traceAt data c, a⟩

def frames : IO (Array Slice) := do
  let f ← IO.FS.Handle.mk "cube/frames.bin" .read
  let mut states := #[]
  for n in [0:37] do
    let data ← f.read 18672816
    unless data.size == 18672816 do throw (IO.userError s!"short input at {n}")
    let layer := extract data n
    if n%2==1 && layer.central != 0 then throw (IO.userError s!"odd echo {n}")
    states := states.push layer
  unless (← f.read 1).size==0 do throw (IO.userError "trailing bytes")
  return states

structure View where
  yawCos : Float
  yawSin : Float
  upCos : Float
  upSin : Float
  pitch : Float
  hop : Float
  gain : Float
  deriving Inhabited

def camera (k : Nat) : View :=
  let u := fl k/720
  let n := fl k/20
  let turn := u*u*(3-2*u)
  let az := 0.37 + 0.92*turn
  let el := 0.58-0.26*turn
  ⟨az.cos,az.sin,el.cos,el.sin,218.0/(1+0.087*n),n,1.4+0.50*n*n.sqrt⟩

structure Point where
  x : Float
  y : Float
  d : Float
  deriving Inhabited

@[inline] def project (cam : View) (x y z : Float) : Point :=
  let u := cam.yawCos*x-cam.yawSin*y
  let w := cam.yawSin*x+cam.yawCos*y
  let v := cam.upSin*w-cam.upCos*z
  let d := (cam.upCos*w + cam.upSin*z)*cam.pitch
  let lens := cam.pitch/(1.0-d/10200.0)
  ⟨3744+u*lens,2160+v*lens,d⟩

def spoke (cam : View) (i : Nat) (n : Float) : Point :=
  match i with
  | 0 => project cam n 0 0
  | 1 => project cam 0 n 0
  | 2 => project cam 0 0 n
  | 3 => project cam (-n) 0 0
  | 4 => project cam 0 (-n) 0
  | _ => project cam 0 0 (-n)

def boundary (b : ByteArray) (cam : View) : ByteArray := Id.run do
  let mut b := b
  let fade := sat ((cam.hop-1.0)/5.0)
  if fade<=0 then return b
  for i in [0:6] do
    let a := spoke cam i cam.hop
    for j in [i+1:6] do
      if j-i==3 then continue
      let t := spoke cam j cam.hop
      let depth := sat (0.49 + (a.d+t.d)/(2.0*cam.hop*cam.pitch))
      let strength := fade*(0.21+0.55*depth)
      -- Short segments keep the work proportional to edge length.
      let m := idx ((hi (a.x-t.x).abs (a.y-t.y).abs)/24.0)+1
      let dx := (t.x-a.x)/fl m
      let dy := (t.y-a.y)/fl m
      for j in [0:m] do
        b := line b (a.x+fl j*dx) (a.y+fl j*dy)
          (a.x+fl (j+1)*dx) (a.y+fl (j+1)*dy)
          (3.6+depth*2.6) 0xcfd9ed strength
  return b
end Space
