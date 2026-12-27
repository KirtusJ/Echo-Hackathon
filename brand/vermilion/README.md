# ECHO · A study of return

![ECHO in vermilion on warm paper. When has a signal really returned?](print/ECHO-Preview.png)

**Kirtus Justus approved the vermilion identity for ECHO on 27 December 2026.** This edition introduces the fictional ontology through the signed return experiment. The [research paper](../../release/ECHO.pdf) and [original film](../../release/ECHO.mp4) remain separate.

[Read the illustrated introduction](ECHO-Return.pdf) · [Read the design review](ECHO-Design.pdf) · [Open the gallery file](ECHO-Lab.html) · [Watch the overture](motion/ECHO-Overture.mp4)

## For Codex

Use [the full signature](identity/signature.svg) at first contact, [the seal](identity/seal.svg) at small sizes and [the preview](print/ECHO-Preview.png) for a wide cover. Pair the wordmark with “A fictional ontology.” The four blades of the seal refer to quarter-turns of the ordered pair. The changing surface is cover art. Use [the signed mixer figure](figures/ports.svg) for the actual result.

The reviewer used Kirtus Justus’s Adversarial Claim Review method. Approval covers the visual direction. The model still assumes a clock, a phase reference and a receiver. See the [reference analysis](../../review/reference.md) and [record requirements](../../review/recorder.md) for those limits.

## Start here

- **ECHO-Return.pdf** is the six-page public-facing reader. Page 4 shows the final mixer. Page 5 shows how a reference changes the test.
- **ECHO-Design.pdf** is the six-page audit, with the original designs, visual decisions, linked external precedents and proposed reader test.
- **ECHO-Lab.html** is a self-contained gallery. Open the file locally in a current browser. Select a plate, scrub the cycle or play it. Notes has three final-mixer calculations. The surface is artwork and stays independent of the calculations.
- **motion/ECHO-Overture.mp4** is a silent 9-second title film. The PNG is a still. For a 2∶1 social preview use print/ECHO-Preview.png. A double-density version and portrait cover are alongside.
- **identity** contains the seal, name and signature as outlined SVGs. Alternate cuts are black ink and white. **art** holds four 2800-pixel plate masters, with JPEG compression. The live HTML exports a 4096-pixel PNG with WebGL 2 or a 1100-pixel fallback.
- **figures** contains the numerical plate, source values and checks. The denominator of each coordinate in arrivals.csv is 16. The dots in directions.svg show directions at a uniform drawing scale.

## Decision record

The old blue field has a real advantage in a theatre. The gold point carries attention through a change of scale. The challenge was whether the same imagery could distinguish outputs in a small paper reproduction. In the original page 6 the two webs describe arrivals. Their four bright centres persist through the half-turn. A caption naming the answer could mask a failure of the graphic. This edition gives the receiver its own comparison. Global sign reversal then defeats even a complete chart of port powers, which is why the signs remain printed beside the bars.

The new seal might resemble a camera aperture. Keep the name at first contact. Visual preference, recall, colour-managed printing, trademark clearance, physical GPU behaviour and human comprehension remain untested. The old cover and page 6 reproduced in the audit were rendered from the supplied ECHO-Identity.pdf, SHA-256 dc505ad0b5fbc5b80cc3887fb56601aa46ef84b8105e9873c9657d401ff25b14. The old pages remain unchanged. The new reader makes ECHO searchable on the cover and preserves the case of the model path.

The study uses [Echo/Exact.lean](https://github.com/KirtusJ/Echo-Hackathon/blob/50ee6d9ba82a83df9e08894820fd476537bc87b6/Echo/Exact.lean). See figures/README.md for the normalization and controls. The squared norm is the model's power. A global sign reversal distinguishes signed states only given a fixed reference. These constructed checks establish neither physical comparability nor spontaneous record formation.

## Export the edition

From the repository root, export this directory as a standalone package and verify its files with the included SHA256SUMS manifest.

```sh
git archive --format=zip --prefix=ECHO/ --output=ECHO-Edition.zip HEAD:brand/vermilion
(cd brand/vermilion && sha256sum -c SHA256SUMS)
```

## Reproduction

Run in a working copy from this directory. Rebuilding replaces generated exports. Keep checks/baseline for the design review. Node 22+, Playwright with Chromium, sharp, Python 3 with PyMuPDF, fontTools and ReportLab, plus FFmpeg/FFprobe with libx264 are used. Set CHROME to the browser executable if needed. No tools or network access are needed to read the finished PDFs.

    npm install
    npx playwright install chromium
    python -m pip install pymupdf fonttools reportlab
    python src/identity.py
    python figures/draw.py
    REQUIRE_GPU=1 npm run render
    REQUIRE_GPU=1 npm run film
    npm run verify

The commands use POSIX shell syntax. The hardware guard rejects known software drivers and unavailable names. Inspect the reported renderer on the target machine. A driver string cannot attest to physical hardware. Here no GPU device was exposed. The stills and film used WebGL 2 on Chromium ANGLE [SwiftShader](https://swiftshader.googlesource.com/SwiftShader/), a CPU implementation. Both hardware guards were separately exercised and rejected that driver. For a deliberate software rebuild use SOFTWARE_GL=1 without REQUIRE_GPU. The shader recomputes the surface, normals and ink lines in each frame. The four curves, fold counts and lighting are artistic choices.

## Checks

Run node figures/check-ports.mjs for exact integer checks without any packages. Run python checks/edition.py for PDF boundaries, links and all 256 drawn directions against the recursion. See motion/qa.json for decoded time stamps and motion sampling, web/check.log for browser tests, checks/driver-rejection.log for the two expected refusals and checks/edition.log for actual PDF results. Web and render scripts run local files in automated Chromium. Use only with trusted local inputs. Font licences accompany the fonts. No endorsement by the linked institutions is implied.
