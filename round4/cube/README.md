# ECHO IV · Cubic field

This folder holds the three-dimensional signal used for the film. The earlier planar experiment lives in [model](../model/README.md). Its archive has a different shape and direction convention and cannot be substituted.

## What is given

The fiction chooses the graph of integer triples, six directed arrival channels, a signed real update, the impulse and the assignment of 36 hops to 0.2 displayed seconds. Three dimensions enter through the graph. A point is an initial condition of this graph. The simulation does not derive spatial dimension, expansion of a metric, physical time, a quantum interpretation or an empirical history.

An arrival on port `d` has just traveled in direction `e[d]`. The table in order is `+x, +y, +z, −x, −y, −z`. At step zero the origin contains six unit amplitudes. All other amplitudes are zero. No photograph, prescribed radius curve, particle trajectory or illumination enters the solver.

Write `m(v)` for the arithmetic mean of the six arrivals at `v`. The next value on port `d` at `v+e[d]` is `2m(v) − A(v,(d+3) mod 6)`. At step one there is one unit arrival on each of the six adjacent sites. At step two each value returning to the origin is −2/3. Each of the other five outgoing values at each occupied source is +1/3. These self-consistency checks include the depth axis.

For exact scalars, let `P` project onto the equal-port subspace and `J` exchange opposite ports. Then `P²=P`, `J²=I`, `PJ=JP=P`. The symmetric local map `2P−J` squares to the identity and fixes the constant vector. Hence it preserves squared norm and signed sum. Translation of each tagged port permutes addresses on the infinite graph. The inverse first pulls arrivals to their sources, then applies the same local map. This argument concerns the exact stencil. Binary64 roundoff is measured separately.

At hop `k` a site with a nonzero value satisfies `|x|+|y|+|z| ≤ k` in centered coordinates and has the parity of `k`. Every directed move changes the distance by one. Up through hop 35 all possible sources lie strictly inside the radius-36 storage cube. At hop 36 no further evolution is requested, so a zero-filled archive and a one-site guard suffice. There are no wraparound or reflection rules. The [compact kernel](cube.rows) traverses the full interior and the [expanded implementation](expanded/README.md) visits only the radius-35 octahedron.

## Archive and replay

`frames.bin` consists of 37 states, each 73³ sites with six little-endian binary64 words per site. The absolute array origin is (36,36,36). The word index is `((((k*73+z)*73+y)*73+x)*6+d)`, zero based. One state is 18,672,816 bytes. The complete archive is 86,361,774 values and 690,894,192 bytes. Its SHA-256 is `0ade3309f901f9c54867504adc2e88f5ff6d9320e11047ee3fb641959d49646d`.

Use a writable local copy on x86-64 Windows with LF line endings. The tested stock Canary compiler accepts text rows with `make` and supports `humboldt`. Humboldt 0.6.0 handles file access, allocation and dispatch. [Receipts](receipts.txt) identify both tools. Run in this folder with both on PATH. The emitter overwrites `frames.bin` in the current folder. The inspectors need only read access to that file. Humboldt's command-line input size limit makes the explicit folder read necessary on this build.

```powershell
$hb = (Get-Command humboldt.exe).Source
canary make cube.rows -o cube.canary
canary check cube.canary
canary show cube.canary
canary humboldt cube.canary $hb -o emit.exe
.\emit.exe run emit.hn --allow functions --write . --memory 730000000 --steps 6000000000
Get-FileHash frames.bin
canary make inspect.rows -o inspect.canary
canary check inspect.canary
canary humboldt inspect.canary $hb -o inspect.exe
.\inspect.exe run inspect.hn --read . --allow functions --memory 725000000 --steps 60000000000 --output replay.csv
.\inspect.exe run controls.hn --read . --allow functions --memory 740000000 --steps 6000000000 --output negatives.csv
fc.exe /B inspect.csv replay.csv
fc.exe /B controls.csv negatives.csv
```

## What the audit can detect

[inspect.rows](inspect.rows) tests the impulse and, for every subsequent nonzero arrival, whether subtracting the tagged direction produces an admissible predecessor in the previous ball with the correct parity. It computes compensated sums of amplitudes and squares. At every interior source it reads the six next arrivals in reverse accumulation order, then compares the current input plus the opposite outgoing value with one third of the outgoing sum. This bounds the observed **one-step** inverse residual only. Chaining 36 rounded inverse operations is a different test.

[The 37 recorded states](inspect.csv) all have status 0. The three absolute error columns are multiplied by 10¹⁵ and truncated. Their observed maxima are 12 for signed sum, 4 for squared norm and 0 for local reconstruction. A zero reading is below reporting precision. These floating-point diagnostics give no rigorous numerical enclosure. The screening thresholds of 16, 16 and 4 come from the earlier planar experiment. Counts use exact comparisons against floating zero, so floating remnants count as active.

The status mask adds 1 for a shape, impulse or reachability failure, 2 for signed sum, 4 for squared norm and 8 for local inverse inconsistency. [Mutation trials](controls.csv) each use a private reload and test the affected transition.

| Trial | Alteration | Mask |
|---|---|---:|
| 1 | Negate the first +z arrival | 10 |
| 2 | Move it to the −z port of the same site | 9 |
| 3 | Move it another step along +z | 9 |
| 4 | Remove one trailing binary64 word | 15 |
| 5 | Exchange +x and +z at (1,0,0), step 3 | 8 |

Trial 5 leaves the site's entire power and signed sum invariant. Both arrivals pass the geometric test. Only the signed local reconstruction rejects the exchange. The checker reports memory access acceptance and termination for these Canary functions, including the 457-byte `evolve` kernel. This does not certify conformance of the compiled instructions to a Lean theorem.
