# The spatial expansion

**370,061 lines of generated Canary across four checked source files.** This is a second executable implementation of the [compact recurrence](../model/README.md). Every one of the 15,337 possible source sites in the radius-71 hexagon has its own straight-line transfer. These are generated specializations of the same rule. The count measures emitted code volume, not independent mathematical content or human implementation effort.

[Generate.lean](Generate.lean) picks each source by its integer coordinates, computes six destination indices, and checks all 92,022 destination slots for collision and range. This is an executable enumeration run under Lean 4.19.0. Its runtime checks are distinct from kernel proof. It groups at most 48 sites per function. No coefficients or output fields are read or emitted by the generator.

One site uses six loads, five additions, one division, six subtractions and six stores. Each of the 368,088 transfer rows is used once per step, for 26,502,336 executions across 72 steps. Sites outside the current front carry zeros, so many instructions transfer zero early in the run. The count of physical source lines also includes guards, calls, declarations, labels and blank separators. The 322 block functions, four drivers and one initializer require no graphics or numerical library.

| Source | Inclusive y | Source cells | Transfer rows | Physical lines | Checked module bytes |
|---|---:|---:|---:|---:|---:|
| [band0.rows](band0.rows) | 1–41 | 3,772 | 90,528 | 91,028 | 897,745 |
| [band1.rows](band1.rows) | 42–72 | 3,968 | 95,232 | 95,735 | 944,050 |
| [band2.rows](band2.rows) | 73–103 | 3,937 | 94,488 | 94,991 | 936,754 |
| [band3.rows](band3.rows) | 104–143 | 3,660 | 87,840 | 88,307 | 870,832 |

## How it runs

[seed.hn](seed.hn) requests the checked point initializer. [pipe.hn](pipe.hn) pairs the previous slice with zeroed destination storage. Each of four fixed Windows workers invokes [shift.hn](shift.hn) to dispatch a checked sweep over that same pair. The next worker sees the preceding worker's writes. All source addresses are in the old half and all writes in the new half. After four workers, the destination is emitted as the new slice. Humboldt carries bytes and dispatches workers. It computes no model amplitudes, indices, transfer coefficients or approximations. The final file includes the point and 72 later slices.

## Reproduce on x86-64 Windows

Use the text-rows Canary compiler with the `make`, `check`, `humboldt` and `page` subcommands. The older object-only release with `adopt` cannot parse this language. The local binary does not advertise an independent semantic version. The compiler is from the Canary compiled tools family. A [Canary source tree](https://github.com/KirtusJ/Canary/tree/compiled) and [Humboldt](https://github.com/KirtusJ/Humboldt) provide context. The hashes below identify the actual binaries tested rather than a moving branch.

| Tool | SHA-256 |
|---|---|
| Canary | `81d773005b8f7eb72d7db0a27aa603079e61eef8f84b85c097353261db3aa646` |
| Humboldt 0.6.0 | `05aeed9d3b72d90c73aeddfd677cf3e65db0643dcdb33613cab6ffabb36ac270` |

Run in a disposable copy of this folder. The driver calls only the four locally named executables. Humboldt's `--allow commands` permits subprocesses, so inspect the scripts and generate those workers before running. The sequence assumes the tools are on PATH and the compact file has already been made. Use LF in every row file. The generation step overwrites the four derived row files and can be omitted when using the committed ones.

```powershell
lean --run Generate.lean
$hb = (Get-Command humboldt.exe).Source
foreach ($b in 0,1,2,3) {
    canary make "band$b.rows" -o "band$b.canary" --steps 1000000000000
    if ($LASTEXITCODE -ne 0) { throw "build $b" }
    canary check "band$b.canary" --steps 1000000000000
    if ($LASTEXITCODE -ne 0) { throw "check $b" }
    canary humboldt "band$b.canary" $hb -o "band$b.exe" --steps 1000000000000
    if ($LASTEXITCODE -ne 0) { throw "worker $b" }
}
humboldt run pipe.hn --allow commands --steps 3000000000 --memory 1600000000 --output stock.bin
if ($LASTEXITCODE -ne 0) { throw "pipeline" }
Get-FileHash stock.bin
fc.exe /B ..\model\frames.bin stock.bin
```

## What happened during the build

A single-module trial using the standard front end stopped with reason 33 at 7979. The corresponding rows emitter stages machine code in a 1 MiB buffer. For diagnosis, a **private copy** of this emitter with just that buffer widened to 8 MiB produced a single module. The original checker accepted it, and the original Humboldt binder ran it. It produced the same bytes. This exploratory trial is excluded from the shipped build path. No installed tool was changed.

The four-band build uses the unmodified tools throughout. In one loaded-host trial, generation took about 3.24 s. Compilation of the four modules took about 11.23 s in aggregate, the four explicit checks about 0.61 s and a complete file-producing pipeline replay about 11.17 s. Durations are indicative wall times for one machine. They do not include all packaging and setup. The 73,671,600 output bytes matched the compact archive using both SHA-256 and a byte comparison. The two programs share the arithmetic order, machine, choices and toolchain, so the comparison chiefly tests addressing and layout. [Inverse and mutation checks](../model/README.md) address other risks.

The output digest and checked module receipts are in [receipts.txt](receipts.txt).
