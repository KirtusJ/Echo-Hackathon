# ECHO III · The first second

**A fictional ontology.** One internal oscillator drives a bank of modes. Given a radiation law, a choice of clock, a periodic space and a curvature spectrum, what does a detector see? Do the readings identify an origin?

[Watch the 4K film](https://raw.githubusercontent.com/KirtusJ/Echo-Hackathon/main/round3/release/ECHO-III.mp4) · [Read the illustrated report](release/ECHO-III.pdf) · [Examine the decision](review/decision.md) · [Check the files](release/SHA256SUMS)

The film is one continuous 40-second shot with no sound. The first five seconds mark the singular boundary. At positive time the camera follows a *signed comoving density contrast* in an expanding periodic box. Gold marks overdensity. Blue marks underdensity. The lower scale gives proper time, the physical box size, sound horizon and rms contrast. The first positive exposure is deliberately kept even though its central image is dark. The last three seconds hold the endpoint.

**The central failure matters.** The homogeneous mass density diverges as proper time tends to zero. The contrast tends to zero at each location. The absolute excess can diverge at the same location. No process creates the initial signal in this construction. A pilot at one abstract address is also physically distinct from a point source in the geometry it encodes. Even two Fourier magnitudes exclude a single constant-weight atom. A very small cluster of signed weights can interpolate the band, at an extreme cost.

We supply the equations and input spectrum. There is no derivation of spatial dimensionality, quantum measurement, a thermal history, a regular birth or a bounce. The image is a false-colour volume rendering of the model's matter field. It gives no physical prediction of what an eye could see through primordial plasma. ECHO III is a separate experiment in fiction. The [return experiment](../README.md) has its own signal, proofs and film.

## Where to look

| Question | Evidence |
|---|---|
| What was at risk before construction? | [Opening motion](review/opening.md), [independent QA](review/quality.md) |
| Which hypotheses force the background and the waves? | [Background](review/background.md), [waves](review/waves.md), [potential](review/potential.md), [Lean entry point](First.lean) |
| How do we know the clock is ambiguous without direction? | [Pilot](review/pilot.md), [channel](First/Channel.lean) |
| What is actually identifiable? | [Dimension](review/geometry.md), [fronts and weights](review/origin.md), [interpolation](review/local.md) |
| Could we have the wrong sign or transfer? | [Sphere control](review/shell.md), [grid comparison](review/field.json), [all 768 positive times](review/trajectory.json), [exact inputs](First/Readings.lean) |
| What failed in the camera? | [Depth sensitivity](review/optics.md), [temporal test](review/transition.md), [delivery check](review/vermilion.json) |
| Does the identity change the measurements? | [Run](proof/edition/run.json), [exposure records](proof/edition/steps.jsonl), [comparison](review/edition.json) |

## Replay

Run commands from **round3** in a clean checkout. Keep Python assertions enabled. The file-only check uses Python 3.11+ and the standard library. The optional CPU checks need the Python packages below and FFmpeg for video.

```sh
python review/verify.py
python review/screen.py
python review/labels.py
python review/readings.py
```

The first command cross-checks stored receipts, sources, film and PDF hashes, time law and schedule. It trusts the selected revision. The second decodes all 960 frames and separates the 840 timed stamps using full-resolution pixel masks. Its colour conversion may depend on the decoder version. The [four-column test](review/labels.json) uses limited-range luma for all 3,360 readings. The last command regenerates the rounded seed and checks exact fractions against the proof and two recorded pairs of grid readings. Add `--run path/to/final` to compare with locally regenerated raw grids. Only a hardware replay regenerates full fields.

### Shared-log challenge

The step logs share a source. [Issue 18](https://github.com/KirtusJ/Echo-Hackathon/issues/18) identified coherent edits that a comparison between them could miss. Run `python review/mutations.py` to exercise the four reported cases and a reversal of the six coordinate labels in memory. The verifier also compares all six signed probes with a separate transform. To regenerate the independent reference with NumPy and SciPy, run `python review/probes.py`. It uses the same packet parameters and random streams. Only absolute differences below 0.00004 ppm are accepted. The sign test applies above 0.01 ppm in absolute reference value.

### Mathematics first

Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` are specified in the toolchain and Lake files. The script places new objects in an empty directory first in `LEAN_PATH`, checks dependency order and matches each printed axiom closure against a short allowlist. A locally installed matching Mathlib can be provided on `LEAN_PATH`. The default clean route uses Lake and Node.

```sh
lake update
lake exe cache get
lake env node review/recheck.mjs
node claims/check.mjs
```

Set `SPLENDIDA` to the Splendida Order executable for the last command. [Statement and evidence pairs](claims/README.md) cover polynomial implications, three deliberately false statements and altered inputs. A receiver rejection and a mathematical counterexample have different meanings. Lean is primary. The [kernel report](review/kernel.json) is a record of selected dependencies, with no certification of GPU or physical assumptions.

### Numerical and optical replay

We used Windows, Python 3.14.7, NumPy 2.5.5, SciPy 1.18.1, ModernGL 5.13.0, Pillow 13.0.0, PyAV 19.1.0, FFmpeg 9.0.2, Typst 0.15.1, an Intel UHD OpenGL 4.3 context and Intel Quick Sync H.264. The displayed colour conversions and rendered hashes refer to this build. Set `FFMPEG` to a suitable executable if needed. Set `OPENBLAS_NUM_THREADS=1` for the grid tests. Use fresh output directories on a volume with free space. The replay scripts write reports. Preserve a clean copy for comparison.

```sh
python review/isolation.py
python review/binding.py
python review/alignment.py
python src/shellcheck.py
python review/trajectory.py
typst compile --root .. --font-path ../brand/vermilion/fonts --ppi 144 paper/film.typ "build/card-{p}.png"
python review/archive.py
python build/archive/src/edition.py build/edition proof
python review/decode.py build/edition
```

[Issue 17](https://github.com/KirtusJ/Echo-Hackathon/issues/17) exposed a shared-context bug in the original device control. The first three commands compare two solvers against isolated runs, replay the patched solver against every film grid, and perturb the stored phase at the launch-series switch. The film used one solver. The patch reproduced its full grid sequence. See [isolation](review/isolation.json) and [binding receipts](review/binding.json).

The shell control removes the rough component and uses angular quadrature. The trajectory command runs **without a camera**. It checks every saved grid digest against the run, compares positive grids to a double-precision construction and changes the pilot step in both directions. The archive command stages the exact historical **single-solver** renderer. The edition entry point rejects mismatched source hashes and driver identity. For a new run of the patched implementation, produce a fresh master and optical correction as below, then use `python src/edition.py build/new-edition build/final`. A device discrepancy is a reason to compare numerical errors on a fresh run. Identical results on arbitrary GPUs are untested.

To repeat the optical failure and correction before comparing the final presentation, use these additional commands. These commands use the corrected source and create new run metadata. The historical baseline and repaired cut are experiments on the same trajectory. Only one film is distributed at this revision.

```sh
python src/film.py build/master --codec qsv
python src/refine.py build/master build/prefix320 144
python src/polish.py build/master build/prefix320 build/final
python review/field.py build/final
python review/optics.py build/master --prefix build/prefix320 --final build/final
python src/edition.py build/new-edition build/final
python review/transition.py build/new-edition --master build/master
python review/edition.py build/final build/new-edition
```

The [original nine-time sphere run](proof/shell.json) uses the archived code. The [ten-time challenge](proof/shell2.json) uses the fix. It includes step 2 and a per-time rejection test. Both include the zero contrast by continuation. The separate [261-moment comparison](review/independent-moments.md) runs with `python review/independent_moments.py`.

The original [first pass](proof/original.json) used 160 samples everywhere. The [accepted trajectory](proof/run.json) had a corrected opening. [The Vermilion pass](src/edition.py) reruns the whole field with 320 samples for steps 2–144 and 160 from 146 onward. The six plates are JPEGs from the live renderer before video compression, cropped in the report. The cover illustration and signature come from the [Vermilion studio collection](../brand/vermilion/).

```sh
python paper/figures.py proof/edition
typst compile --root .. --font-path ../art/fonts --font-path ../brand/vermilion/fonts paper/first.typ build/first.pdf
```

Raw grids and pre-encode RGB references are generated in working folders. Git carries reconstruction code, input parameters, signed detector readings and hash commitments. Exact playback agreement alone cannot validate the ontology.
