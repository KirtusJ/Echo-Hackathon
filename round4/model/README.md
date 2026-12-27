# One site to a triangular field

The cell update and the audit are written as Canary rows. Humboldt allocates buffers and moves bytes between the checked functions and disk. No pixel, clock or camera enters the update.

## State and givens

A cell stores six real amplitudes. Direction order in axial coordinates is (1,0), (0,1), (−1,1), (−1,0), (0,−1), (1,−1). An entry records the direction of the preceding travel. Launch is the one lattice site at array coordinate (72,72) with all six ports equal to 1. Both squared norm and signed sum are 6. This is a chosen impulse. The incidence graph, port count, opposite pairing, collision rule, numerical representation and mapping to displayed time are assumptions. No initial geometry is inferred from the scalar numeral 1.

For each old site, form the sum of its six incoming amplitudes in the given order. Divide by three and subtract the opposite incoming port for each outgoing direction. Transport the result by one unit in that direction. Each destination port receives at most one write. The site matrix is twice the mean projector minus the opposite permutation. Both operators preserve the constant subspace, and their products equal the projector. The matrix is therefore a symmetric involution and preserves the signed sum. Translation on the infinite array is a permutation.

The reachable radius after step k in axial coordinates centered at the launch is at most k in the norm max(|x|, |y|, |x+y|). The radius-72 hexagon lies inside the 145 by 145 square. Before the final step the reachable radius is at most 71, leaving a one-cell guard. [The compact kernel](signal.rows) sweeps the square interior. [The generated expansion](../expanded/README.md) sweeps the smaller hexagon of possible source sites. Both begin with cleared destination storage. There is no periodic wrap, reflected edge or damping. No evolution past step 72 is specified.

`frames.bin` is headerless little-endian binary64. The index of a value is `(((step * 145 + y) * 145 + x) * 6 + direction)`, measured in eight-byte words. It contains 73 states, 9,208,950 values, 73,671,600 bytes. The original data have SHA-256 `fa7a83fedc95ba6c5d13b836756cbb851ad82eacf1d725277cc649f45a282e5a`. The Git checkout regenerates the file from the protocol below. The checked x86-64 evolution function uses 430 machine-code bytes.

## Replay

Use the Canary compiler with `make` and `page` commands and Humboldt 0.6.0 on x86-64 Windows. [Compiler identity and expanded replay](../expanded/README.md) specify the tested binaries. Keep LF line endings. Put both tools on PATH. Run from this folder. Commands that produce binaries need writable space.

```powershell
$hb = (Get-Command humboldt.exe).Source
canary make signal.rows -o signal.canary
canary check signal.canary
canary show signal.canary
canary humboldt signal.canary $hb -o emit.exe
.\emit.exe run emit.hn --allow functions --memory 500000000 --output frames.bin
Get-FileHash frames.bin
canary make inspect.rows -o inspect.canary
canary check inspect.canary
canary humboldt inspect.canary $hb -o inspect.exe
.\inspect.exe run inspect.hn frames.bin --allow functions --memory 400000000 --steps 6000000000 --output replay.csv
.\inspect.exe run controls.hn frames.bin --allow functions --memory 800000000 --steps 4000000000 --output negative.csv
fc.exe /B inspect.csv replay.csv
fc.exe /B controls.csv negative.csv
```

The two `canary humboldt` commands use the full path of the host executable as an input file.

## Checks and known limits

[inspect.rows](inspect.rows) scans every signed amplitude for support and tests the impulse at zero. It uses compensated sums of amplitudes and their squares. For each earlier interior node it pulls the six destination readings from the next state and tests the local inverse, accumulating its six inputs in reverse order. Its residual is the magnitude of each old incoming value plus the opposite later reading minus one third of the sum of all six later readings. This is a local check on the realized archive. It does not certify the total round-trip error of 72 successively rounded inverse updates.

The CSV columns give step, number of nonzero port values, absolute deviations from signed sum 6 and squared norm 6, and maximum inverse residual. Deviations are multiplied by 10¹⁵ and truncated toward zero. Zero in the error column means below the reporting resolution. The recorded maxima are 7, 3 and 0, respectively. These bounds describe the observed floating calculations. They give no verified numerical enclosure. Counts refer to exact floating nonzero tests, including tiny residuals. The screening cutoffs of 16, 16 and 4 were set after looking at the run.

A nonzero status combines bits 1 for a shape, launch or support failure, 2 for the signed sum, 4 for squared norm, and 8 for inverse consistency. The [negative trials](controls.csv) each use a private copy. At step 1 the first eastward arrival is negated (10), moved to a different port at the same cell (8), or advanced one site beyond the front (9). Removing a single trailing word gives 15. Every altered archive failed aggregate acceptance. In particular, the wrong port passes both global conservation measures.

Canary checks memory access and reports termination for the accepted functions. It does not establish implementation agreement with a mathematical theorem. Geometry and dynamics are explicit choices of this fictional system.
