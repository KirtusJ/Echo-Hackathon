# ECHO | Independent quality review

**Review of the 27 December 2026 release, 20:09 UTC.** The stated finite signal construction survives the checks below. A point alone does not select it. The moving view obscures some individual phases, so use the flat displays or raw data to inspect every sign.

The relayed commission asks whether the whole ECHO release supports its advertised result. I joined after construction as a separate Codex reviewer with no authorship of the model, proofs, paper, film or original tests. I saw the authors' claims and challenges. The team shares a provider, workspace, tools and deadline. This is exposed internal checking with a separate Lattice record `quality`. It confers no external certification or release authority.

## G1 · Scope and evidence

I kept both questions from the [opening commission](commission.md). Does a spatial point force physical quantum mechanics and geometry? Which consequences follow if the specified clock, storage and operations are supplied? The user owns that distinction. A wrong signed return, an admitted proof used as a theorem, a missing dependency or a misleading release artifact would change my finding.

I inspected the [public Core and sources](sources.md), local paired Core and selected Mathematics, Science and Quality Assurance 1.0. The following SHA-256 values identify the specifications I read. The paired packet is the specialist basis. I compared the public gate definitions separately.

| Text | Digest |
|---|---|
| Public Core | `649211ff2d765e06b5d5eb31dc80af6f97aedea242f2dcb5b77b3fa270ef34d6` |
| Paired Core | `39efd83b4122545455124f20420f212590a06064f391b259e93ea968449e6b7f` |
| Mathematics | `8c5009a8b6a610fb03ae4fe1e25d4674e0d256c9593885fb03b8159e580463f1` |
| Science | `162e664eeedd605250c5edfaa4f1eb1550020b1bd21f5e6ce384a47c1a9783e9` |
| Quality Assurance | `a039818b002cc014dff23e297211692296c7f534f5503f319fdd293af9864f8c` |

The review used retrieval and tool-assisted inspection. Executed checks and reasoned comparisons are distinguished below. Code and outputs were inspectable. The reviewer is a model with unobservable internal processing. There were no new subjects, field measurements, statistical sample or experimental intervention. The data are deterministic constructions. Statistical generalization, replicated measurements, clinical or safety approval and system deployment fall outside this study.

## G2 · Strongest case

On one spatial site, an assumed clock with two sampled quadratures supplies phase. Real operations commuting with the common tick respect the chosen complex structure. A coherent divider tree with blank inputs and lossless routing gives an exact inverse on the prepared input. Retaining all the extra ports is essential. This supports the construction on its stated domain. A constant scalar on that same singleton defeats necessity. Nothing about the spatial premise selects a controller or an event rule.

The [literature record](sources.md) supplies external challenges. On 27 December I inspected the 18 linked arXiv records and looked for version and correction notices. [Bang et al.](https://arxiv.org/abs/2607.05865) critique a different proposal from [Hoffreumon and Woods](https://arxiv.org/abs/2504.02808v3), whose third version notes substantial changes and acceptance. [Goyal et al.](https://arxiv.org/abs/0907.0909) and [Bouland and Aaronson](https://arxiv.org/abs/1310.6718v4) report revisions leaving their results unchanged. I treated the arXiv sources as manuscripts at the linked versions, including the experimental report by [Hensen et al.](https://arxiv.org/abs/1508.05949). I checked Crossref journal metadata and visible update relations for Englert, Horodecki et al., Jordan and von Neumann, and Hensen et al. Those returned records showed no linked notices. This is a limited index check. A systematic correction and retraction search, full-text verification of all references and independent adjudication of the debate remain outside the evidence. None of the external experiments supplies ECHO data.

## G3 · First adverse tests

My initial concern was a false acceptance of the wrong trajectory. Equal power can hide a half-turn. Blank details can survive a clock shift. Correct distances calculated on labels can coexist with a wiring fault. A second concern was that a valid certificate or convenient example could be answering a weaker mathematical question. I tested the scope of claims at these interfaces.

## G4 · Counterchecks

| Target | Observation and consequence |
|---|---|
| Detector | [Kit](../Echo/Kit.lean) assumes balance on a continuum. [OneGate](../Echo/OneGate.lean) additionally requires silence when the one-third divider is removed. The constant reader survives without silence. A one-input equal split is insufficient. This is a response theorem, with no exclusive outcome law. |
| Clock and storage | [Delays](../Echo/Delays.lean) uses stage-uniform waits and full coverage for binary packing. Prefix-dependent waits break that inference. The stream reader ignores two redundant ticks of each frame. A cyclic frame rotation returns (4, −3) with every detail blank. [Reference](../Echo/Reference.lean) needs an unshifted reference to detect the common phase. |
| Geometry | The [menu test](geometry-response.md) leaves 4,032 swaps invisible after both signed runs. In particular, exchanging 1 and 2 preserves both payloads but changes the distance of 1 to 5 from one to three. Seven binary masks beyond clean suffice only for a fixed permutation with trusted masks and labels. The ray metric instead gives distance one on all distinct basis pairs. |
| Controls and tables | Exact preparation with ideal dials and density of finite words have different quantifiers. [FiniteList](../Echo/FiniteList.lean) allows a separate table per dial. The fixed threshold is not universal. [Resolution](resolution.md) proves a nearest-even threshold on scaled magnitudes. Translation to intensities, angle coverage and finite-word interpretation are separate arguments. A common device using classical waves remains a rival. |
| Recovery and observation | [Recorder](../Echo/Recorder.lean) restricts the tag conclusion to the stated real isometry and product outputs. A controlled orthogonal code is an exception. [Clicks](../Echo/Clicks.lean) depends on an added supply of fair bits. The finite-bit obstruction at one third does not exclude all stochastic models. |
| Circuit scope | The [second-launch obstruction](launch.md) concerns a fixed passive linear response. The switched single-launch claim survives. Conditioning on retained ports changes the 2.48 comparison. Omitting bypass outputs would misstate the full score. |

## G5 · Reproduction

### Proof scope and replay

I read back the fresh sequential replay through completion. It ran Lean 4.19.0, built 31 local modules and the import root from source against cached Mathlib, then wrote 25 oracle files. The [dependency pin](../lakefile.toml) is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. This was the team's replay. I inspected its [runner](recheck.mjs), progress log and [completed receipt](kernel.json) rather than building a second copy of Mathlib. The receipt SHA-256 was `7f5f027e1ada9ab0942dff49dedaef6a4197b109506376a87de108b4dcd733fa`.

I independently compared all 32 line-ending-normalized source digests, imports and 316 distinct requested names to the receipt. The root imports exactly the library files. Each local dependency precedes its importer. The only reported axioms were `propext` in 312 reports, `Quot.sound` in 309 and `Classical.choice` in 301. Totals overlap. A source search found no code admission or native decision shortcut. These are selected dependency reports. I checked the 88 names printed by the paper's source labels against the linked declarations. Name resolution alone does not prove prose equivalence.

For example, [Oscillator.identify](../Echo/Oscillator.lean) requires a global bilateral bound, the recurrence and departure. Four measured samples alone are insufficient. [Projection.filter](../Echo/Projection.lean) quantifies over a unit template and an ideal plan. Its `no_swap` concerns a single tree at depth at least two. [Supremum.formula](../Echo/Supremum.lean) gives a supremum on normalized states. Page 22's extension across passing dials is a separate hand argument. For each column, the absolute-sum bound keeps the threshold in [0,1]. The conditional mean is the stated linear combination of the two independent fair signs. Multiplying by either sign and averaging gives the requested coefficient.

### Simulation and arithmetic

I directly ran the built Humboldt program and compared every trace to a separate formula, the Lean oracle files and the [stored hashes](replay.json). For slot i the phase is J raised to the population count of i acting on (3, 4). At level k of the return multiply by 2 raised to n−k. The fault negates the high half above the root, then puts the full numerator in the root detail instead. Every other detail vanishes. This checks signs, order and multiplicities. The [Lean link](../Echo/Link.lean) supplies the scaling by the inverse square root of two per traversal.

* All 25 streams at depths 0 through 12 matched, totaling 81,830 signed data rows excluding END lines. I checked the freshly regenerated oracle files again after Lean completed. Both depth-eight art files agreed. All 37 untraced runs through depth 18 matched the predicted endpoints. Invalid inputs included a zero-depth fault, depth 19, traced depth 13, fault or trace 2, text 1x, negative depth and 01. All eight were rejected. The separate `node signals/test-run.mjs` command recompiled the program, confirmed both depth-eight traces, validated four summaries and rejected six invalid commands.
* I independently generated cube edges by toggling each bit. Canary distances agreed with XOR population counts for all 64 origins at depth six and origin zero at depth eight, 4,352 entries. This tests a supplied graph, with the wiring limitation above.
* I reran `python -B review/stream.py --oracle-dir build/oracle` plus `launch.py`, `menus.py` and `probe.py` in the same directory. They agreed with the receipts. The launch sweep covers 8,178 overlapping lags. The rounding sweep checks 1,928 tables. These are same-input reproductions.
* I replayed each of the 60 distinct [statement and evidence pairs](receiver.json) with Splendida Order, checking both hashes, exit and verdict. There were 49 proofs and 11 refutations. Pairing each evidence file with another statement in its sector gave 60 rejections. I evaluated every supplied witness by separate integer postfix arithmetic, checking all premises. For example `signal/wrong-hand` at (1,0,0,1) leaves 8 instead of zero. The `limit/half.spo1` search returned INCONCLUSIVE, exit 3. The real premise has no integer witness. No search failure bears on the Lean theorem. Transcription and receiver implementation remain trust boundaries.
* I independently expanded every positive certificate in Python using integer coefficients indexed by sorted tuples of variable names. Multiply the goal polynomial by its positive scale and subtract the indicated equality multiples, nonnegative products, squares and weighted squares. All 43 equalities, four weak inequalities and two strict inequalities left the zero polynomial. Each strict case included a positive product of strict premises. The project's 120 substitutions include 49 zero-scale rejections at syntax level. The second calculation checks the substantive identities beyond those syntax tests.

## G6 · Release

### Changes checked

* I checked the [actual PDF](../release/ECHO.pdf) and its matching delivery copy, SHA-256 `887cc483d998ab1fc1ec9a80ef4acdada3a38dd83f964e69b6a247b8e4e38142`. I rendered all 42 pages for visual overview and inspected selected pages at larger scale. `python paper/preflight.py release/ECHO.pdf --expect 42` returned zero issues, 64 distinct links. The 38 repository file URLs had local targets. Remote delivery, future changes on the main branch and cold dependency installation were outside this check.
* The draft of page 33 used “backward quarter-turn” for the inverse. Page 5 defines the backward tick as multiplication by i. That sends (1+i)/√2 to (−1+i)/√2. The corrected printed page uses J³, giving (1−i)/√2 as in [Peak.back](../Echo/Peak.lean). I verified it with a Poppler render.
* Page 34 now states the two signs explicitly. Choosing −1 first gives the row (4,3) in the retained block and matches page 19 after normalization. The other choice reverses the off-diagonal signs. The retained score is 62/25 and the complete first-round score is 22/9.
* The earlier geometry notes used section numbers as page references. The latency and storage passages now point to pages 11 and 8. The revised source list includes Wang and Zhang et al. from the literature pages.
* I matched the two Z29 pages to the source register. Every P0–P12 identifier appears once with the correct name. All 15 direct dependencies agree. All states remain open. The paper's compressed OPEN labels group the register's restricted and conditional states. The phase argument explicitly bypasses the physical P3 to P4 dependency.

### Film inspection

| Copy | SHA-256 | Aligned / one second away, gray levels |
|---|---|---|
| UHD master | `0fd14add15d220824cdf88f9a79090dc558bcc9267f140e876b8308f84b78a3a` | 0.09625 / 5.80042 |
| [Repository film](../release/ECHO.mp4) | `2f2e4ee2b6ad51fb67db840791beb3d1f51274b68f63313d1013a2dbd12bd9ea` | 0.18392 / 5.83684 |

I ran [the reversal comparison](../art/reversal.mjs) on both encodes. Both decoded 4,290 frames and 631 mirrored pairs over 108.5–129.5 seconds. The table gives the original crop comparison using outward time 146 s minus inward time. It uses an area-reduced 260 × 218 grayscale field, excluding captions. I separately parsed the MP4 sample tables. Both files have one video and one chapter track, no audio and 12 chapter entries. For each sample I summed the decoding time and composition offset and subtracted the edit origin of 1,024. Sorted times equal 512 times the frame index, each duration 512 in a 15,360 Hz clock. The end is exactly 143 seconds. This independently checks timing beyond the original order-only comparison.

I inspected 12 decoded master frames across the film and reran [the revised pixel test](../art/check-film.mjs) on both 3840 × 2160 copies. At 43 s all 1,024 signed strokes agreed. At 103 s all 512 phase marks agreed. At 106 s both return panels showed the expected active and blank ports. Reversing a stroke or needle caused one failure each. Replacing the changed half with clean shafts caused 128. All 14 separate return-port edits per copy failed at the affected port. The old four-ray blank test could miss an off-axis mark. The new check scans the interior disk of radius 130 pixels and samples the rim. These checks do not validate every pixel, label or frame. A projected curve cannot establish physical trajectories.

I separately decoded the two comparison windows with FFmpeg and recomputed the centered test in NumPy. At lags ±1, ±2, ±3 and ±30 frames, zero lag was strictly best against every alternative for 623/631 master pairs and 611/631 repository pairs. Centered mean absolute errors were 0.11094 and 0.21824. The thresholds were selected after seeing the data. Uniform fields lose all structure after centering, exposing the earlier brightness ambiguity.

**Projection limit.** I also sampled the nine stable depths in the master at 18, 22.8, 26.1, 28.8, 30.9, 32.6, 34, 35.3 and 37 seconds and the mirror frames at 146 s minus those times. I reconstructed the [display positions](../art/sky.mjs) and compared mean grayscale at 16 equally spaced points from 32% to 79% of each clock radius on each of the four possible rays. The predicted ray was brightest on 508 of 511 clocks per direction. At 34, 35.3 and 37 s the projected marks for indices 50, 14 and 157 overlap neighbours 32, 45 and 146. Native crops confirmed the obstruction. This limits legibility of individual clocks. The flat panels and signed files remain readable independently of the projection.

### Disposition

* **SUPPORTED_IN_SCOPE** for the stated finite mathematical construction and the tested release behavior, with the visual limitation above. No unresolved blocker for that scope was found.
* **REFUTED_IN_SCOPE** for the claim that a singleton alone forces the machinery. The constant-signal countermodel preserves the spatial premise.
* **NOT_IDENTIFIED_IN_SCOPE** for a unique geometry from these signal data. Changing the probe family changes the distances on the same histories.
* **UNRESOLVED** for physical identification, independent experimental evidence and an observer or exclusive click law derived from the primitive. None of the thirteen physical obligations closes here.
