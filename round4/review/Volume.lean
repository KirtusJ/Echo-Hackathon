import Std

/- Independent cubic trajectory checker. See volume.md for the reference
   derivation, the binary64 comparison and the scope of the tests. -/
namespace Volume

def sites : Nat := 73^3
def frameSize : Nat := 48 * sites
def origin : Nat := sites/2

def demand (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

/- Coefficient for closed walks on the cubic graph. Split 2r steps into
   positive and negative moves and require equal multiplicities per axis. -/
def loops : Array Int := Id.run do
  let mut binom : Array (Array Int) := #[#[1]]
  for n in [1:37] do
    let mut row : Array Int := #[1]
    for j in [1:n] do
      row := row.push (binom[n-1]![j-1]!+binom[n-1]![j]!)
    binom := binom.push (row.push 1)
  let mut counts : Array Int := #[]
  for r in [0:19] do
    let mut multiplicities := 0
    for j in [0:r+1] do
      multiplicities := multiplicities + binom[r]![j]!^2 * binom[2*j]![j]!
    counts := (counts.push (binom[2*r]![r]! * multiplicities)).push 0
  return counts

/-- Compute the centre via univariate polynomials in the adjacency
    operator. This does not visit any sites or use the archived data. -/
def centre : Array Int := Id.run do
  let mut f : Array Int := #[6]
  let mut g : Array Int := #[0,3]
  let mut vals : Array Int := #[6,0]
  for n in [2:37] do
    let mut h : Array Int := #[]
    let mut q : Int := 0
    for i in [0:n+1] do
      let a := (if i == 0 then 0 else g[i-1]!) -
               (if i+2 > n then 0 else 9*f[i]!)
      h := h.push a
      q := q + a*loops[i]!
    f := g
    g := h
    vals := vals.push q
  return vals

def shifts : Array Nat := Id.run do
  let mut out := #[1]
  for i in [1:1075] do out := out.push (2*out[i-1]!)
  return out

structure Residual where
  upper : Nat
  relative : Nat
  dust : Bool
  deriving Inhabited

def up (a b : Nat) := (a+b-1)/b

/-- Exact integer inequalities on a finite binary64 number and a rational
    reference. Report absolute error in 10^-20 and relative in 10^-18,
    both rounded upwards. Error thresholds use the unrounded fractions. -/
def compareWord (bits : UInt64) (p : Int) (den : Nat) : Except String Residual := do
  let e := ((bits >>> 52) &&& 2047).toNat
  if e > 1024 then throw "impossible exponent"
  let f := (bits &&& 0xfffffffffffff).toNat
  let m := if e == 0 then f else f+4503599627370496
  if p != 0 && (m == 0 || ((bits >>> 63) == 1) != (p < 0)) then throw "sign"
  if m == 0 then return ⟨0,0,false⟩
  let shift := shifts[1075 - max 1 e]!
  let lhs := m * den
  let rhs := p.natAbs * shift
  let delta := max lhs rhs - min lhs rhs
  let divisor := den * shift
  if delta * 10^12 > divisor then throw "absolute tolerance"
  return ⟨up (delta*10^20) divisor,
    if rhs == 0 then 0 else up (delta*10^18) rhs, p == 0⟩

@[inline] def word (raw : ByteArray) (i : Nat) : UInt64 :=
  (raw.extract i (i+8)).toUInt64LE!

/-- Outside the active parity octahedron every signless bit must vanish.
    A negative zero has exactly the same mathematical value as zero. -/
def silence (raw : ByteArray) (lo hi : Nat) : Bool := Id.run do
  for i in [lo:hi:8] do
    let a := raw[i]! ||| raw[i+1]! ||| raw[i+2]! ||| raw[i+3]!
    let b := raw[i+4]! ||| raw[i+5]! ||| raw[i+6]! ||| (raw[i+7]! &&& 127)
    if (a ||| b) != 0 then return false
  return true

@[inline] def donor (trace : Array Int) (site x y z d : Nat) : Int :=
  match d with
  | 0 => if x == 0 then 0 else trace[site-1]!
  | 1 => if y == 0 then 0 else trace[site-73]!
  | 2 => if z == 0 then 0 else trace[site-5329]!
  | 3 => if x == 72 then 0 else trace[site+1]!
  | 4 => if y == 72 then 0 else trace[site+73]!
  | _ => if z == 72 then 0 else trace[site+5329]!

def dist (k : Nat) := max 36 k - min 36 k

def probes (bits : UInt64) (scale : Nat) : IO Unit := do
  demand ((compareWord (bits ^^^ 0x8000000000000000) 3 scale).toOption.isNone)
    "accepted sign flip on the final positive z tip"
  demand ((compareWord 0 3 scale).toOption.isNone) "accepted erased tip"
  demand ((compareWord 0x7ff8000000000000 0 1).toOption.isNone) "accepted NaN"
  demand ((compareWord 0x3fe0000000000000 1 1).toOption.isNone) "accepted half launch"
  let leak : ByteArray := ⟨#[1,0,0,0,0,0,0,0]⟩
  demand (!silence leak 0 8) "accepted a subnormal outside support"

def sampleMonitor (raw : ByteArray) : FloatArray := Id.run do
  let mut layer := FloatArray.empty
  for i in #[origin,origin+1,origin+73,origin+5329,origin-1,origin-73,origin-5329] do
    let mut value := 0.0
    for d in [0:6] do
      value := value + Float.ofBits (word raw (48*i+8*d))
    layer := layer.push value
  return layer

/-- The trace recursion at the central site and cubic symmetry determine
    the six nearest sites through the next even return. -/
def probeTrace (n i : Nat) : Int :=
  if i == 0 then centre[n]! else if n%2 == 0 then 0 else
  (centre[n+1]!+9*centre[n-1]!)/6

def rounded (p : Int) (d : Nat) : Int :=
  let mag : Int := (2000*p.natAbs+d)/(2*d)
  if p < 0 then -mag else mag

def fl (n : Nat) := n.toUInt32.toFloat

def telemetry (layers : Array FloatArray) : IO Unit := do
  let weights ← IO.FS.readBinFile "emperor/ease.bin"
  demand (layers.size == 37 && weights.size == 131072) "monitor extent"
  let mut last := 0
  for k in [0:721] do
    let n := k/20
    let m := min 36 (n+1)
    let i := (65535*(k%20)+10)/20
    let lookup := (65535*(fl (k%20)/20)+0.5).toUInt32.toNat
    demand (i == lookup) s!"lookup {k}"
    let w := weights[2*i]!.toNat + 256*weights[2*i+1]!.toNat
    demand (w == (2*i^2*(3*65535-2*i)+65535^2)/(2*65535^2)) s!"weight {k}"
    let t := fl w / 65535
    for j in [0:7] do
      let p := probeTrace n j * (3 : Int)^(m-n) * Int.ofNat (65535-w) +
               probeTrace m j * Int.ofNat w
      let d := 65535*3^m
      let expected := rounded p d
      let q := layers[n]![j]!*(1-t) + layers[m]![j]!*t
      let mag : Int := (q.abs*1000+0.5).toUInt32.toNat
      let signed := if q < 0 then -mag else mag
      demand (q.isFinite && signed == expected) s!"monitor k={k}, site={j}"
      if j == 0 && (k == 0 || k == 20 || k == 40 || k == 720) then
        IO.eprintln s!"monitor k={k} centre in thousandths {signed}"
    let clock := (k*k*2000000+259200)/518400
    let den := 5*720^2
    let shown := clock*den
    let target := k^2*10^7
    demand (2*(max shown target-min shown target) ≤ den &&
      (if k == 0 then clock == 0 else clock > last)) s!"clock {k}"
    last := clock
  demand (last == 2000000) "end clock"
  IO.eprintln "721 clock samples, 721 centre samples and 4326 neighbour probes passed"

/-- Camera-space columns of the three world axes. The endpoints of their
    positive and negative multiples are the six vertices of an octahedron. -/
def camera : IO Unit := do
  let weights ← IO.FS.readBinFile "emperor/ease.bin"
  demand (weights.size == 131072) "camera interpolation table"
  let mut left := 7680.0
  let mut right := 0.0
  let mut top := 4320.0
  let mut bottom := 0.0
  let mut old : Array (Float × Float) := Array.replicate 6 (3744,2160)
  let mut peak := 0.0
  let mut peakK := 0
  let mut launch := 0.0
  let mut first := 0.0
  for k in [0:721] do
    let n := fl k/20
    let u := fl k/720
    let h := 3*u*u-2*u*u*u
    let a := 0.37+0.92*h
    let e := 0.58-0.26*h
    let columns := #[(a.cos,e.sin*a.sin,e.cos*a.sin),
                     (-a.sin,e.sin*a.cos,e.cos*a.cos),
                     (0.0,-e.cos,e.sin)]
    let pitch := 218/(1+0.087*n)
    let pad : Float := if k < 140 then 266 else 39
    let idx := (65535*(k%20)+10)/20
    let delta := fl (weights[2*idx]!.toNat+256*weights[2*idx+1]!.toNat)/65535
    let shell := if k < 20 then delta else n
    -- The blend may already use the next integer shell. Enclose both.
    let bound := if k < 20 then delta else fl ((k+19)/20)
    for j in [0:6] do
      let (x,y,z) := columns[j%3]!
      let length := if j < 3 then pitch else -pitch
      let depth := 10200-bound*length*z
      demand (depth > 0) s!"projection singularity {k}"
      let t := 10200*length*bound/depth
      left := min left (3744+x*t-pad)
      right := max right (3744+x*t+pad)
      top := min top (2160+y*t-pad)
      bottom := max bottom (2160+y*t+pad)
      let scale := 10200*length*shell/(10200-shell*length*z)
      let p := 3744+x*scale
      let q := 2160+y*scale
      let (px,py) := old[j]!
      let motion := ((p-px)*(p-px)+(q-py)*(q-py)).sqrt
      if motion > peak then
        peak := motion
        peakK := k
      if k ≤ 20 then launch := max launch motion
      if k == 1 then first := max first motion
      old := old.set! j (p,q)
  IO.eprintln s!"padded x={left}..{right}, y={top}..{bottom}"
  IO.eprintln s!"projected steps max {peak} at k={peakK}, first hop max {launch}, first interval {first}"
  demand (left > 0 && right < 6350 && top > 0 && bottom < 4320) "scene extent"
  demand (first ≤ 2) "first-interval displacement"

def check (input : IO.FS.Handle) : IO Unit := do
  let mut trace : Array Int := Array.replicate sites 0
  let mut values : Array Int := Array.replicate (6*sites) 0
  let mut checked := 0
  let mut positive := 0
  let mut negative := 0
  let mut dust := 0
  let mut worst := 0
  let mut relative := 0
  let mut scale : Nat := 1
  let mut tiny := 0
  let mut layers := #[]
  let mut invisible := 0
  let mut zeroSum := 0
  IO.println "hop,parity_sites,active_sites,nonzero_traces,nonzero_ports,scaled_centre,denominator,charge,square_sum"
  for n in [0:37] do
    let raw ← input.read frameSize.toUSize
    demand (raw.size == frameSize) s!"truncated frame {n}"
    layers := layers.push (sampleMonitor raw)
    let mut charge : Int := 0
    let mut energy : Int := 0
    let mut previous := 0
    let mut live := 0
    let mut traces := 0
    let mut volume := 0
    let before := positive + negative
    /- Even and odd sites interleave. A donor has opposite parity and
       still holds the preceding trace. The receiver holds hop n−2. -/
    for z in [36-n:37+n] do
      let ry := n-dist z
      for y in [36-ry:37+ry] do
        let rx := ry-dist y
        for x in [36-rx:37+rx:2] do
          let i := (z*73+y)*73+x
          if previous > 48*i || !silence raw previous (48*i) then
            throw (IO.userError s!"support gap {n} bytes {previous}..{48*i}")
          previous := 48*(i+1)
          let old := trace[i]!
          let mut q : Int := if n == 0 then 6 else if n == 1 then 3 else -9*old
          let mut sum : Int := 0
          let mut norm : Int := 0
          let mut measured := 0.0
          for d in [0:6] do
            let j := i*6+d
            let fromSite := donor trace i x y z d
            let p := if n == 0 then 1 else if n == 1 then
                (if fromSite == 6 then 3 else 0)
              else fromSite - 3*old + 9*values[j]!
            if n ≥ 2 then q := q + fromSite
            values := values.set! j p
            sum := sum + p
            norm := norm + p*p
            let bits := word raw (8*j)
            measured := measured+Float.ofBits bits
            match compareWord bits p scale with
            | .error reason =>
              throw (IO.userError s!"{reason} at n={n} xyz={x},{y},{z} d={d} p={p}/{scale}")
            | .ok r =>
              worst := max worst r.upper
              relative := max relative r.relative
              if r.dust then dust := dust+1
            if p > 0 then positive := positive + 1
            if p < 0 then negative := negative + 1
            if p != 0 && p.natAbs*10^12 ≤ scale then tiny := tiny+1
          if q != sum then throw (IO.userError s!"trace recursion {n} {i}")
          if q != 0 then
            traces := traces+1
            if measured == 0 || decide (measured < 0) != decide (q < 0) then
              throw (IO.userError s!"trace sign {n} {i}")
          else if norm > 0 then zeroSum := zeroSum+1
          else
            invisible := invisible+1
            IO.eprintln s!"empty n={n} xyz={(x:Int)-36},{(y:Int)-36},{(z:Int)-36}"
          trace := trace.set! i q
          charge := charge + q
          energy := energy + norm
          if norm > 0 then live := live+1
          volume := volume+1
    demand (silence raw previous frameSize) s!"support tail {n}"
    demand (3*volume == (n+1)*(2*n^2+4*n+3)) s!"parity volume {n}"
    demand (charge == 6*(scale : Int) && energy == 6*(scale : Int)^2) s!"conservation {n}"
    let c := if n%2 == 0 then trace[origin]! else 0
    demand (c == centre[n]!) s!"closed walk count {n}"
    if n > 0 then
      let apex := (origin+5329*n)*6+2
      demand (values[apex]! == 3) s!"apex {n}"
      if n == 36 then probes (word raw (8*apex)) scale
    checked := checked + 6*volume
    IO.println s!"{n},{volume},{live},{traces},{positive+negative-before},{c},{scale},{charge},{energy}"
    scale := 3*scale
  demand ((← input.read 1).size == 0) "extra data"
  let total := 37*6*sites
  IO.eprintln s!"words {total}, compared {checked}, checked silent {total-checked}"
  IO.eprintln s!"positive {positive}, negative {negative}, exact nonzero {positive+negative}"
  IO.eprintln s!"nonzero at or below 1e-12 {tiny}, nonzero residuals on exact zeros {dust}"
  IO.eprintln s!"upper absolute error {worst}e-20, upper relative error on nonzeros {relative}e-18"
  IO.eprintln s!"empty in parity support {invisible}, nonempty with zero trace {zeroSum}"
  IO.eprintln "37 centre checks and five negative controls passed"
  telemetry layers

end Volume

def main (args : List String) : IO Unit := do
  Volume.demand (args.length ≤ 1) "usage: Volume [frames.bin|camera]"
  Volume.camera
  if args == ["camera"] then return
  IO.FS.withFile (args.headD "cube/frames.bin") .read Volume.check
