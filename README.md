[![ECHO — A fictional ontology. When has a signal really returned?](brand/vermilion/print/ECHO-Preview.png)](brand/vermilion/ECHO-Return.pdf)

# The geometry of a returning signal

**ECHO is a fictional ontology.** It starts with one spatial point, an ordered pair of samples and a switchable delay. At the widest point of the filmed run, 256 arrivals share a single address. Reverse every fork and the signed input returns. Shift half the arrivals by half a cycle and the same power comes back through the wrong port.

[Illustrated introduction](brand/vermilion/ECHO-Return.pdf) · [42-page paper](release/ECHO.pdf) · [Download the 4K film](https://raw.githubusercontent.com/KirtusJ/Echo-Hackathon/main/release/ECHO.mp4) · [Adversarial review](review/responses.md)

**[ECHO III · The first second](round3/)** asks whether a reversible signal can carry a fictional radiation universe from its singular boundary to one second. [Watch the 40-second GPU film](https://raw.githubusercontent.com/KirtusJ/Echo-Hackathon/main/round3/release/ECHO-III.mp4) · [Read the illustrated report](round3/release/ECHO-III.pdf) · [Inspect the findings and failures](round3/review/decision.md)

The film is silent, 143 seconds, 3840 × 2160, 30 fps with twelve chapters. This repository contains the smaller UHD screening encode. The research master has its own [frame report](review/encoded.json) and [motion report](review/reversal.json). Individual clocks occasionally overlap in the moving projection. The flat panels at 43 and 103 seconds expose the full signed train and phase comparisons. Neither film is used as proof.

Explore the [vermilion edition](brand/vermilion/) for the artwork, [nine-second overture](brand/vermilion/motion/ECHO-Overture.mp4) and [design review](brand/vermilion/ECHO-Design.pdf). To try all three return tests, download [ECHO-Lab.html](brand/vermilion/ECHO-Lab.html), open it in a browser and select **Notes**.

## What survived

A point alone forces none of the machinery. Time, a restricted carrier law, a shared phase standard, addressable memory, a control schedule, real-linear mixers and ideal response tests each do work. Remove one and a different problem remains.

| Question | Result | Evidence |
|---|---|---|
| Where does phase enter? | A bounded bilateral departure in the chosen recurrence family selects an elliptic clock. The film specializes to period four. | [Clock](Echo/Oscillator.lean) · [Samples](Echo/Carrier.lean) |
| Where do addresses come from? | Stage-wise delay packing forces binary delays. Scheduled arrival and the available probes are separate resources. | [Delays](Echo/Delays.lean) · [Event replay](review/stream.md) · [Overlapping origins](review/launch.md) |
| Does the reading have to be a square? | Yes under the stated balanced-input, silence, order, symmetry, calibration and positivity assumptions. Equal splitting against a blank alone is insufficient. | [One mixer](review/one-gate.md) · [Single occupied port](Echo/FiniteMenu.lean) |
| Which geometry? | Bit disagreements give a cube. Coherent filters give pure-state distance. They disagree even on the same basis. | [History](Echo/History.lean) · [Supremum](Echo/Supremum.lean) · [Hidden wiring](review/geometry-response.md) |
| How quantum is this? | The finite apparatus realizes interference and correlations incompatible with a common table of signs. Classical co-located waves reproduce these powers. No exclusive click or separated laboratory is derived. | [Bell](review/bell.md) · [Exact peak](Echo/Peak.lean) · [Precision](review/probe.md) · [Clicks](review/clicks.md) |
| What returns? | The signed source and every blank in the clean network. An observer using only invariant queries can miss a common tick. An independent pilot detects it. | [Integer tree](Echo/Exact.lean) · [Bridge](Echo/Link.lean) · [Observer](review/reference.md) · [Memory](review/recorder.md) |

The 4/5, 3/5 analyser is an ideal comparison. It has no raw fixed-gate realization on the unit basis and blank inputs under the stated restrictions. It becomes exact on a selected 25/27 of the power with a bypass. A different circuit reaches the score $2\sqrt{2}$ with a reusable blank and a balanced phase loop. Both improvements came from [outside challenges](https://github.com/KirtusJ/Echo-Hackathon/issues/3).

## Check a downloaded copy

Run `python review/verify.py` from a checkout with Python 3.10 or newer. It needs only the standard library. It checks the published MP4 and PDF hashes, source and certificate digests, root imports, signed figure data and recorded counts. Use `--master /path/to/ECHO.mp4` to include the separately supplied master. A repository copy and its receipts share a trust boundary. For an actual proof replay or a fresh simulation, use the commands below.

## Run a universe without drawing it

Use Node 26 and [Humboldt 0.6.0](https://github.com/KirtusJ/Humboldt/tree/32e42db79d6a222f8ee434e8cf417022855d6b6c). Put the executable on PATH as `humboldt` or set `HUMBOLDT` to its absolute path. From this repository's root run

```sh
node signals/run.mjs 18
node signals/run.mjs 18 --fault
node signals/run.mjs 8 --trace
node signals/test-run.mjs
```

This compiles and executes [the signed Humboldt program](signals/echo.txt). The depth-18 run visits 262,143 forks in each direction. The expected root and last detail are (3,4) and (0,0). The fault swaps their roles. Depth zero is the identity. Summary runs support depths 0–18, full traces 0–12. The duration includes process startup and excludes compilation. The simulator is bounded, while the stated Lean identities quantify over natural depths.

Each trace lists outward rows O, intervened leaves A, returning sums R and differences D, followed by one END receipt. Two integers are amplitude numerators. At outward depth k divide by $(\sqrt{2})^k$. After j return steps divide by $(\sqrt{2})^{n+j}$. A full trace has $5\cdot2^n-3$ data rows before END. The [clean](art/data/clean.txt) and [fault](art/data/fault.txt) traces drive the film.

## Reproduce the evidence

Use a working copy for replay. Some scripts regenerate receipts and figure data. The [tool and source register](review/sources.md) pins the compiler, library and language revisions.

### 1. Formal library and integer oracle

Use Lean 4.19.0, the Mathlib revision in [lakefile.toml](lakefile.toml) and Node. On an installation with Lake and dependency access, prepare the pinned dependencies and run

```sh
lake update
lake exe cache get
lake env node review/recheck.mjs
```

The release run used the same pinned Mathlib from a local cache via `LEAN_PATH`, with `ECHO_LEAN` pointing to the matching compiler, and executed `node review/recheck.mjs`. A cold network installation was not tested. The runner compiles 31 local modules and the root in a new directory, checks source digests, import coverage and 316 printed dependencies, then runs [the separate oracle](signals/Oracle.lean). It accepts only the recorded standard logical axioms. Inspect the [kernel receipt](review/kernel.json) and the statements themselves. This does not prove the correctness of every implementation or the physical interpretation.

### 2. Arithmetic and executable checks

Put the pinned `splendida-order`, `humboldt` and `canary` binaries on PATH, or set `SPLENDIDA`, `HUMBOLDT` and `CANARY`. The first command stands alone. The second needs the 25 oracle streams in `build/oracle`. The Python scripts below use the standard library.

```sh
node claims/check.mjs
node signals/replay.mjs
python review/stream.py --oracle-dir build/oracle
python review/launch.py
python review/menus.py
python review/probe.py
```

[Splendida](claims/README.md) verifies 49 polynomial proofs and 11 counterexamples. It rejects 120 alterations. One extra bounded search stays inconclusive. [Humboldt and Canary](review/replay.json) check 81,830 signed rows, 37 endpoint runs and 4,352 distances on independently specified labels. The latter cannot certify physical wiring. The Python probes exercise the scalar clock, launch overlap, hidden permutations and finite reporting resolution.

### 3. Inspect or regenerate the final files

Use FFmpeg with H.264 support on PATH or set `FFMPEG`. These read the published movie. The last command also creates a temporary remux to test the one-second timing fault.

```sh
node art/check-film.mjs release/ECHO.mp4
node art/reversal.mjs release/ECHO.mp4
node art/test-timing.mjs
```

The [screening frame report](review/screen.json) examines three native frames. The [alignment report](review/screen-reversal.json) decodes all 4,290, compares 631 reversed pairs and checks rational presentation times. Encoder and decoder versions can affect luma scores. The checks have a specific crop, timing and mark geometry.

The typesetting source includes high-resolution plates. Use Typst 0.15.1. PyMuPDF is needed only for the optional PDF preflight. To regenerate the plates or silent master install the pinned Canvas dependency. The default working output directory is `build`. Set `ECHO_DRIVE` to an absolute scratch directory to move the media work elsewhere. Leave `ECHO_SCALE` unset for UHD.

```sh
npm ci --prefix art
node art/print.mjs
typst compile --root . --font-path art/fonts paper/echo.typ build/ECHO.pdf
python paper/preflight.py build/ECHO.pdf --expect 42
node art/render.mjs film
```

The optional `node art/screen.mjs` transcodes the master into `release/ECHO.mp4`. Use a disposable checkout for that step. The repository contains the source artwork and font licences. No external media, music, model credentials or Lattice database are needed for replay.

## Review and scope

[Opening commission](review/commission.md) · [Grounding and version checks](review/sources.md) · [Challenge responses](review/responses.md) · [Independent internal QA](review/quality.md)

The review used Lattice to track versions, dependencies, opposing cases and decisions during the hackathon. The public artifacts are the research paper, film and reproducible evidence. The complete physical-program gate map on pages 37–38 retains all thirteen open obligations. ECHO is a conditional mathematical construction. No empirical physics claim is made.
