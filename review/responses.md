# ECHO · Findings after outside challenge

The user commissioned a fictional construction. [E0](commission.md) records the opening question before specialist work. [The proposal](../release/ECHO.pdf) and the [formal entry point](../Echo.lean) are the current case. The coordinating author is responsible for the release decision. The repository issues are exposed outside reviews under the labels used by their writers. Their arguments and proposed circuits are credited below. No assertion of blind, human or third-party certification follows.

**Decision.** Retain the finite conditional construction. Reject the implication from zero spatial dimension to either this machinery or a unique geometry. Withhold any inference to physical quantum mechanics. The same power readouts have a classical wave realization, the controls are supplied, the carrier is restricted and the detector does not source its own exclusive events. The full gate map in the paper includes all six ACR gates and all thirteen physical obligations, preserving all fifteen directed dependencies. No equivalence between the two maps is intended.

## How the objections changed the work

### [1 · Detector and clock](https://github.com/KirtusJ/Echo-Hackathon/issues/1)

* Unit calibration alone fails. The reviewer's field-linear involution fixes every coefficient in a chosen countable control field while moving other real amplitudes. Squaring after that map respects the corresponding balance rules. The positive-axis order assumption in [OneGate](../Echo/OneGate.lean) is an actual restriction. [The anisotropic objection](https://github.com/KirtusJ/Echo-Hackathon/issues/1#issuecomment-8128457126) also shows why a test with a general first input is stronger than an orthogonal-only test.
* The [one-blank simplification](https://github.com/KirtusJ/Echo-Hackathon/issues/1#issuecomment-8128563107) agrees with the internal challenge. We formalized the silent-blank case. A quarter-turn, order, calibration and positivity are retained. In the proof the second input ranges over a full axis including zero. This is a sufficient family. We make no claim of a minimum number of amplitude samples. A [different one-reference argument](https://github.com/KirtusJ/Echo-Hackathon/issues/1#issuecomment-8129152542) adds pointwise regularity. The wider logarithmic classification and the [auditor's correction](https://github.com/KirtusJ/Echo-Hackathon/issues/1#issuecomment-8128728783) are external arguments outside the Lean claims.
* The [tolerance test](https://github.com/KirtusJ/Echo-Hackathon/issues/1#issuecomment-8128658601) is decisive against a robustness reading. With power raised to exponent $1+\log_2\kappa$, an equal split changes the sum by $1/\kappa$. At depth $n$ the factor becomes $\kappa^{-n}$. Even a small local tolerance permits a large aggregate error. The [nonlinear clock](https://github.com/KirtusJ/Echo-Hackathon/issues/1#issuecomment-8128774780) agrees on a calibration shell. Our clock theorem assumes a global fixed linear recurrence. The stationary, zero-entropy and finite-detector challenges concern potential extra click laws. No such law is supplied.

### [2 · Records, observation and reset](https://github.com/KirtusJ/Echo-Hackathon/issues/2)

The code name “visibility” denotes **signed real overlap**. Opposite tags can have unit scanned visibility and completely dark intended output. Identical tags can have zero dark output yet both differ from the ready tag. A true restore includes every record, detail and supplied auxiliary in scope. The observer test uses a real inner-product-preserving map, product targets and precisely stated inputs. It does not claim that every possible device is covered.

[The inside observer](https://github.com/KirtusJ/Echo-Hackathon/issues/2#issuecomment-8129064625) can hold evidence during a lap. If the entire state returns to its initial value, no state function distinguishes it from the initial state. [Reference](reference.md) handles the weaker but testable question of access to the signed signal. [The prefix challenge](https://github.com/KirtusJ/Echo-Hackathon/issues/2#issuecomment-8128966638) goes beyond our collision proof to a proposed bound with a bounded tag and access to an unread suffix. We use the collision, not that stronger claim. Unknown phase, clock readout and stochastic tape are different resources.

### [3 · Control and correlations](https://github.com/KirtusJ/Echo-Hackathon/issues/3)

Two isolated modes under the restricted balanced operations in the opening issue give only the coordinate axes of the state sphere. The ECHO control family explicitly adds reusable blanks, third splitters, signs and addressed switching. A single tree is restricted. A [coherent pull, phase and send cycle](https://github.com/KirtusJ/Echo-Hackathon/issues/3#issuecomment-8128592489) has different resources. Its proposed exact rank cost uses tunable settings and is outside our finite-word result.

The [auxiliary-assisted optimum](https://github.com/KirtusJ/Echo-Hackathon/issues/3#issuecomment-8128637289) improved the positive result. We checked the component phase, real-row contrasts, four correlations and score $2\sqrt2$ in [Peak](../Echo/Peak.lean). The other reviewer's six-axis restriction remains valid for the smaller device. The notion of a maximum here compares with the envelope of the stated analyser family. No global hardware optimality theorem is asserted.

The [conditional alternative](https://github.com/KirtusJ/Echo-Hackathon/issues/3#issuecomment-8128827927) supplies exactly the benchmark readings after renormalizing a fixed fraction. We independently expanded both signs, checked ten coordinate and power identities including the reference test, and refuted two stronger claims in the [new certificate sector](../claims/README.md). Power is retained in the bypass. The denominator obstruction remains valid for unconditioned signed sums. The auditor's additional depth lower bound is outside the accepted kernel statements. Neither uniform white noise nor adding a per-port baseline is the same as changing record overlap.

### [4 · Geometry, memory and hidden wiring](https://github.com/KirtusJ/Echo-Hackathon/issues/4)

See the [dedicated response](geometry-response.md) and its [replay](menus.json). Equal information can accompany nonisometric metrics. A minimal **length** is required for the cube argument. The cost of 128 slots is conditional on one delay per stage. A different schedule attains 78 in the supplied example. A known clean input cannot certify memory. The graph test uses assigned labels. The clean and half-cut signals leave 4,032 transpositions undetected. Six additional sign trials suffice under the fixed-permutation contract.

### [5 · Missing root module](https://github.com/KirtusJ/Echo-Hackathon/issues/5)

Confirmed for the historical snapshot. [The import root](../Echo.lean) is now present. The sequential runner starts with a new directory of local compiled modules, compiles even the root, checks it imports every library file, queries declared axiom dependencies and runs the separate integer oracle. It uses a pinned cached Mathlib. That is different from testing a cold dependency download and a default Lake build on every platform.

### [6 · Passive launch](https://github.com/KirtusJ/Echo-Hackathon/issues/6)

Confirmed under the reviewer's linear, fixed-response assumptions. We [replayed all overlapping shifts](launch.md) through depth twelve. The result rules out reusing the response as a passive filter on arbitrary unscheduled pulse trains. A causal error floor follows from splitting the norm at the later start. No sharp causal attainability is claimed.

### [7 · Timing verifier](https://github.com/KirtusJ/Echo-Hackathon/issues/7)

The earlier comparison indexed frames without inspecting time stamps. A gap could preserve the decoded arrays. Both film validators now call [timing.mjs](../art/timing.mjs). It checks the presentation-time grid and all durations by integer arithmetic on stream-copied video packets, including the final end. The reversal reports now bind the input digest and guard the JSON path against aliases. The regression remuxes a disposable copy with a one-second shift, rejects it, and also checks duplicates, a missing sample, an altered final duration and an alias.

### [8 · Apparent blank](https://github.com/KirtusJ/Echo-Hackathon/issues/8)

Confirmed that a horizontal line in a blank could evade the previous four rays. The encoded originals were clean. The revised [frame checker](../art/check-film.mjs) tests all pixels of the designated blank interior, the rim and the active shaft. Fourteen port mutations per encode include diagonal and horizontal strokes. The original data are unchanged. This is still a finite set of checks at three instants, complemented by a cropped time-reversal comparison. It cannot validate the scientific meaning of an image.

## Review limits

The internal review was open to common evidence. A fresh [quality reviewer](quality.md) did not author the model. The requested Gemini route stopped at a payment error before producing a report. No other external model service was substituted. The research owner remains the user. The question was fictional and no world-facing experimental claim was accepted. A different source, a relaxed sensor, an altered gate alphabet, inaccessible auxiliary memory, an uncalibrated clock or a different record contract requires reopening the corresponding result.

### Follow-up checks on the release

* The [shared-sign construction across passing angles](https://github.com/KirtusJ/Echo-Hackathon/issues/3#issuecomment-8129226648) is included on page 22. One can couple the per-angle tables using a common pair of fair signs and a uniform variable. This is a hand argument. It leaves the finite-list quantifier in [FiniteList](../Echo/FiniteList.lean) intact.
* The [spatial reversal challenge](https://github.com/KirtusJ/Echo-Hackathon/issues/7#issuecomment-8129255362) correctly notes that drifting uniform brightness can pass a one-sided comparison. We extended the outward interval and now compare every crop after subtracting its own mean at nine offsets, including adjacent frames on both sides. A black return and a uniform reverse blink both fail the spatial test. On the master, zero lag wins strictly on 623 of 631 pairs. On the repository copy it wins on 611. The thresholds were chosen after seeing the diagnostic results. They are engineering checks for these particular encodes.
* The [active-shaft countertest](https://github.com/KirtusJ/Echo-Hackathon/issues/8#issuecomment-8129254396) reinforces the need to inspect the shaft away from the centre. We check the active spine and off-axis field as well as the blank disk and the rims. The flat decoded readout panels support checks that a projected, occasionally occluded three-dimensional view cannot support.

## Distribution check

A separate shallow GitHub checkout of revision 61ac17e matched the published PDF and screening movie byte for byte. Its CLI reproduced both film traces and the depth-18 clean and fault endpoints. The arithmetic receiver, event simulator, overlapping-launch checks and timestamp mutation tests also ran there. A second Typst build in that checkout matched extracted text, link sequences and 144 dpi page rasters on all 42 pages. Generated PDF metadata can differ between builds. All 32 Lean sources including the root matched the recorded hashes. See [the independent QA report](quality.md) for release scope and the moving-view limitation.
