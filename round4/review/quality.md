# ECHO IV · Non-author quality review

## G1 · What is under test

The owner commissioned a fictional point launch through 0.2 model seconds. The project lead assigned this review. It covers the [opening questions](opening.md), the working sources below, a local Windows x64 replay and the final encoded film. The reviewer did not author the model or its tests. Authors and reviewer share a model provider, host, tools, working tree and design information. This is internal, unblinded quality assurance.

The review used the ACR Core 1.0 gate map with the Mathematics, Science and Quality Assurance 1.0 guidance via the local PCP package 1.0.18. Source and executable checks were tool-assisted. The compilers and interpreters were treated as black boxes. There was no observational sample, study of viewers or attempt to validate a physical theory. The [coined walk reference](https://arxiv.org/pdf/1207.7283#page=37) supplies background on direction conventions. No novelty, publication-status or correction search was performed for this review.

### The review changed with the target

The planar walk is a **failed presentation control**. The replacement [cubic model](../proof/Cubic.md) occupies a supplied three-dimensional lattice and projects its signed site sums. The release test is a traceable launch from one visible point, a distinguishable change of sign and a clear upper-right key across the requested interval. The earlier fixed camera, inset, numerical labels and two-pixel displacement target have been dropped. The model clock is now off screen. The [earlier physical limitation](../../round3/review/decision.md) still stands.

## G2 · Cubic case

The new six directions are the positive x, y, z axes followed by their negatives. A unit on each port at a single site gives a trace of six. The first hop has six positive neighbours and an empty centre. At hop two each return contributes −2/3. This predicts one blue centre with trace −4, six positive tips with trace 1/3 and twelve other positive sites with trace 2/3. All three coordinates are required for these exact sites. The camera alone could not establish that claim.

The [proof](../proof/Cubic.lean) uses exact arithmetic. Its single occupied launch site, paired directions, finite cutoff, inverse and rational clock have different obligations from the [binary64 implementation](../cube/README.md). The clock maps sample k to (k/720)²/5 model seconds. Integer hops occur every 20 samples. The visible markers illustrate the first six links, then blend neighbouring layers. The threshold, changing scale, lighting, depth order, guide and varying camera angle are [display choices](../Light.lean).

## G3 · What could invalidate that reading

* A local six-port identity can survive a change in graph even when the interpretation of a direction does not. In the [planar rival](../claims/Rival.lean) the input (1,0,0,0,0,0) maps to (2,1,−1,1,−1,1)/3. Its cubic axial moments are (1,2,−2)/3 instead of (1,0,0). The two planar moment certificates cannot establish three cubic moment laws.
* Preserving charge and power can conceal port exchanges. A binary64 nonzero can also be the residue of exact cancellation. A visible region counts neither channels nor exact nonzeros.
* Occlusion, depth scaling and the stack of six coincident launch halos can distort the apparent front. A numerical camera test cannot by itself establish what the encoded frames show.

## G4 · Examination

**Source and records.** I inspected the cubic proof statements, [replay checker](Volume.lean), [camera](../Space.lean), [frame sequence](../Flight.lean) and [key](../Guide.lean). The [build receipts](../cube/receipts.txt) and [expanded run](../cube/expanded/README.md) report identical 690,894,192-byte archives. The [signed replay](volume.md) reports checks of 86,361,774 words, including signs on every exact nonzero. The [five mutation masks](../cube/controls.csv) are 10, 9, 9, 15 and 8. Only inversion exposes the valid-position exchange in the fifth trial. These cubic build and full-run checks are the authors' results. I did not repeat the large runs or recompile the cubic proof.

**Independent countercheck.** I ran [QA.lean](QA.lean) with Lean 4.19.0 against the [floating inspector](../cube/inspect.csv) and [integer counts](volume.csv). All 37 hop indices aligned. **Twenty hops** have different nonzero port counts. The excess totals 1,943. At hops 21, 23, 27, 28 and 36 even the parity is wrong. Inversion pairs every active (site,port) with a distinct (negative site,opposite port), so an odd count alone rules out an exact match. At 36 the two counts are 186,693 and 186,648. The checker reports no wrong sign at any of the 1,770,882 exact nonzeros. These findings are compatible. Comparing the tables alone cannot locate the residuals or establish a numerical error bound.

**Source volume.** I counted 90,038 lines in cubic band 0 and 90,041 in each other band, or 1,440,653 physical source lines. Of these, 59,711 sites × 24 transfer rows account for 1,433,064. They are generated expansions of the same update, separate from the planar count. Canary computes the states, Humboldt moves data and dispatches workers, Emperor emits the easing table, Lean supplies proofs, checks and drawing, and Splendida checks algebraic statements. Native compilation and FFmpeg remain external tooling.

## G5 · Decoded opening

I first inspected the two opening segments. The lead then replaced the first segment to regularize timestamps. I repeated the visual inspection and the checks below on the delivered MP4, including the adverse file-order test. The first RGB crop sequence changed, while the second retained its hash. The three anchor counts and polarities survived. The key reads **Positive signal**, **Negative signal** and **Reach limit**. There is no second panel. At k = 8 the opening point has become a tight cluster. By k = 20 the six neighbours are distinct. A blue return appears amid gold arrivals at k = 40. A further decoded view at k = 240 shows both signs and the projected octahedral guide within the frame.

| Frame in the cut, zero based | Sample | Gold regions | Blue regions | Centre |
|---:|---:|---:|---:|---|
| 0 and 48 | 0 | 1 | 0 | Gold |
| 68 | 20 | 6 | 0 | Dark |
| 88 | 40 | 18 | 1 | Blue |

For this diagnostic I inspected the opening, then selected the mask. [QA.lean](QA.lean) reads independent 832-pixel square RGB crops centred on (3744,2160). Every fourth pixel is sampled along both axes. Red exceeding blue by more than 65 counts as gold, and the reverse as blue. Four-connected regions of at least 20 samples are retained. The sampled span uses all selected pixels before area filtering. Reversing the two input files caused a nonzero exit at the first anchor. The test distinguishes the three configurations. It cannot validate every gesture, reconstruct signed magnitudes, or replace a viewer study.

**A limit survives.** In the final MP4, the sampled colour span contracts from 192 pixels to 168 by k = 5 before growing to 428 at k = 20. The superseded segment measured 164 at k = 5. Stacked light and shrinking glyphs affect that footprint. Six regions resolve by k = 14. The launch is traceable in the inspected views. Strictly increasing visible width is refuted for this threshold. The [camera calculation](volume.md) also exceeds two pixels per step on some intervals. Neither measurement supports the discarded planar continuity test.

### Reproduce from the joined film

Use fresh scratch filenames, replace the movie path and run from `round4`. Each crop samples the original 8K grid without resizing.

```powershell
lean -j1 --run review/QA.lean counts
$movie = "path/to/movie.mp4"
ffmpeg -v error -xerror -threads 1 -filter_threads 1 -i $movie -vf "select='eq(n,0)+between(n,48,68)',crop=832:832:3328:1744,scale=in_color_matrix=bt709" -frames:v 22 -fps_mode passthrough -threads 1 -pix_fmt rgb24 -f rawvideo first.rgb
ffmpeg -v error -xerror -threads 1 -filter_threads 1 -i $movie -vf "select='eq(n,88)',crop=832:832:3328:1744,scale=in_color_matrix=bt709" -frames:v 1 -fps_mode passthrough -threads 1 -pix_fmt rgb24 -f rawvideo second.rgb
lean -j1 --run review/QA.lean first.rgb second.rgb
```

## G6 · Release scope

**Supported for this fictional presentation.** I checked `ECHO-IV.mp4`, 483,394,374 bytes, SHA-256 `d0f17ab455f952b90008c7519e0dce8670c6292cfdbe2bb9b48e4f3e2486de9c`. The delivered file contains one silent progressive H.264 video stream at 7680 × 4320, 24 fps, 34 seconds. Its metadata identifies the experiment as fictional. FFmpeg 9.0.2 reports limited-range 4:2:0 with a BT.709 matrix. It reports the primaries and transfer as unknown.

I inspected the stream-copy packet table and separately decoded the entire file with FFmpeg error checking enabled. A small Lean check verified all 816 packet rows. For zero-based frame j, presentation and decoding times both equal 1,000j ticks, duration 1,000 ticks, time base 1/24,000 second. The decoded table independently contained 816 consecutive one-frame intervals at 24 Hz. The assigned sample is min(720, max(0, j−48)). The cut has 48 opening copies before the 721 samples, then 47 more copies of the last sample. Frame 768 lands on 0.2 model seconds at playback time 32 seconds. Frames 768–815 hold the final view for two seconds.

I examined views downsampled to 1536 × 864 as well as the opening crops at native pitch. At frames 768 and 815 the dense gold and blue pattern, octahedral outline and upper-right key remain on screen. Comparing adjacent downsampled pictures with FFmpeg `scale=1536:864:flags=area,signalstats`, the maximum mean absolute luma change was 0.000797 code units or less in the opening hold, 1.19419 in the moving interval, and 0.036722 or less between pictures in the closing hold. The holds are visually steady. Lossy coding leaves small pixel differences. The complete decode establishes readable frames and timing. I judged appearance only at selected frames.

**How to read the guide.** The wire guide fades in after hop one. At integer hops where it is visible, its projected outline bounds the convex hull of reachable site centres. Between hops the guide follows k/20, while the next integer layer can already contribute light. In frame 620, k = 572, marks along the lower-right edge extend just beyond the line. The guide is at 28.6 hops and the next layer at 29. Marker radii also cross the line. The outline is therefore an interpolated reference. A pixel outside it does not demonstrate a violation of discrete propagation. The film gives no measurement of physical elapsed time, no derivation of the graph and no evidence of a cosmological singularity.

---

## Retained control · Earlier planar review

The results below concern a different graph and camera. They preserve the original challenge, failed checks and corrections.

Given six labelled incoming ports, a prescribed triangular graph and uniform launch, the opposite permutation followed by twice-mean reflection gives the proposed coefficient and a reversible step. The exact theory operates on an infinite graph. The [compact](../model/README.md) and [expanded](../expanded/README.md) programs evolve a finite slice whose last donors have radius at most 71. Site (72,0) in centred coordinates is reachable on the final step. Another step would need a new boundary analysis.

The [identification claim](../claims/Return.lean) concerns a shared rule preserving signed sum and squared norm for all inputs. The squared discrepancy on the six basis inputs is twice the second centre reading plus eight. Attaining −4 therefore fixes these six responses. Identifying the entire rule requires superposition. The switched rule agrees throughout this orbit yet can differ elsewhere. The graph, input and clock remain assumptions.

### First challenge map

A port permutation preserves charge and power. A tiny sign error can escape an absolute tolerance. Two programs using the same compiler and addition order can agree on the wrong mapping. A bright outline can suggest intensity where nearly every visible pixel comes from a guide. A fixed-width movie can obscure its first displacement behind the origin marker, or crop its last front. These alternatives require separate checks.

### Checked control

* In a disposable directory, I regenerated all four bands with Lean 4.19.0 and compared each to its repository source with binary file comparison. I rebuilt and checked the compact and expanded modules with the stock tools identified in their replay notes. The Humboldt pipelines produced identical 73,671,600-byte archives, SHA-256 `fa7a83fedc95ba6c5d13b836756cbb851ad82eacf1d725277cc649f45a282e5a`. The regenerated inspection and mutation CSVs match the supplied digests by direct file hashing. Mutants yielded 10, 8, 9 and 15. Misrouting alone produced 8.
* A separate Lean calculation tested every outer port from n = 1 through 72 without stepping the wave equation. On side i, take site (n−h)eᵢ + h eᵢ₊₁ for 0 ≤ h < n. Minimal paths use these two directions alone. After the first departure each contributes a factor 1/3. Grouping by final direction gives binomial(n−1,h) and binomial(n−1,h−1), each divided by 3^(n−1), with invalid indices zero. Of 94,608 ports, 31,104 were positive as predicted, the rest zero. The largest observed relative difference on positive entries was about 8.89 × 10⁻¹⁶. The largest final frontier port was only 2.947 × 10⁻¹⁴ or less. These are floating comparisons, without certified error intervals.
* I reversed the sign bit of port zero at step 2, centre. Canary rejected the aggregate and the exact reference rejected word 63072 within the step. Then I flipped the high bit at **zero-based byte 73,170,439** in a clean copy, changing the positive step-72 east tip 3⁻⁷¹ to negative. The Canary inspection still produced the identical CSV. The initial [Exact](../Exact.lean) revision with digest prefix `8601b016` reported one tiny sign failure and exited successfully. This disproved the sufficiency of its exit code. The lead added an explicit rejection for any lost sign. I inspected the lead's replay diagnostics. The altered file now reports one tiny error and throws `tiny sign`. The clean file reports zero and both peak errors were unchanged. The lead reported exit statuses 1 and 0 respectively.
* Emperor regenerated the reference table with 934,912 instructions in 1,024 turns. The SHA-256 matched and [Coverage](../emperor/Coverage.lean) checked every word. The interpreter is used for the unsigned table. Lean selects the subframe weights. The table confers no physical meaning on the interpolation.
* Splendida Order checked 17 statement and evidence pairs, returning 13 proofs and four refutations. Pairing the power statement with the charge certificate instead returned a binding rejection, distinct from a counterexample. These checks concern explicit algebraic obligations only.
* The clean [Scatter](../proof/Scatter.lean) replay produced 36 axiom reports under Lean 4.19.0. The separately replayed Return proof produced 22. Both reported only standard Lean axioms or none. A mid-edit [Horizon](../proof/Horizon.lean) snapshot with digest prefix `b3f0d0ae` failed rewrite tactics at lines 423 and 473. Source changed during review. Only a successful replay of the replacement can support those obligations. The interpretation of exact integer recurrences, native floating arithmetic and projected pixels remains separate.

### Scope of the discarded view

The two executable implementations agree on the supplied run. Physical counts of generated Canary lines are 91,028, 95,735, 94,991 and 88,307. Of 370,061 lines, 368,088 perform transfers. This volume comes from spatial specialization of one rule. Humboldt handles transport and process dispatch. The compiled Lean film uses additional declared presentation conventions. FFmpeg handles the media. A claim that the entire toolchain consists of five languages would exceed this evidence.

The reach limit is a geometric annotation. Positive and negative colours refer to the signed sum. A fixed origin marker can cover the value beneath it. The inset and signed centre number offer a separate reading. Intermediate pictures mix observables from adjacent states and do not certify a continuous-time conservation law. The revised lens changes the initial pitch to 14/0.46 pixels per hop. Its radial derivative decreases outwards, bounding each fixed-ray outline displacement by 14/(16 × 0.46) < 1.903 pixels before rasterization. This bound excludes inset symbols, text and the clock.
