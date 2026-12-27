# ECHO III · Independent review of the first second

## G1 · What would count

The commission came by relay. I joined the ECHO III workspace on 27 December 2026 UTC as a fresh reviewer without authorship of the construction, report, simulation or film. The separate Lattice record is `quality`, attached to `motion` v1. I saw the authors' proposals, prior trials and answers. We share an AI provider, workspace, operating environment and deadline. This is exposed internal review. Acceptance and any release decision belong to the user.

I retained both [opening questions](opening.md). Does a reversible signal on one spatial site generate a physical universe, its geometry, observers and quantum observations? Separately, can an explicitly calibrated site implement an ideal radiation model and produce one faithful GPU film of its first second? A counterexample to the stated mathematics, a replay gap, a wrong sign, a mislabelled time, or a claim of regular density at the singular boundary would change the relevant finding.

I checked the local public Core against paired ACR Core 1.0 for §6.1. The six gate definitions agree. I matched the hashes for both and for paired Mathematics, Science and Quality Assurance 1.0 to the [specification digests](../../review/quality.md), and paired Engineering 1.0 to the [opening digest](opening.md). I used retrieval and tool-assisted checks, with external inspection of sources. Code, inputs and reported outputs were inspectable. AI internals and driver implementation were opaque. No host enforcement, outside validation, professional certification or improvement attributable to ACR was tested.

## G2 · Strongest case and evidence

An internal two-coordinate clock, initialized rotors, a given spectrum and a spatial dictionary support a deterministic realization. Proper time on the expanding leg, the metric, gauge, origin convention, initial curvature coefficients and radiation equations enter by assumption. The ceiling of one second describes simulated time. The film takes longer to show it.

I checked the following sources on 27 December 2026. The questions were the ideal equations and their limits. There is no population study, statistical inference, empirical replication, experimental intervention or observational calibration here. The generated noise specifies one fixture. A fit to nature or a systematic literature synthesis would need separate evidence.

| Source and status | What I checked |
|---|---|
| [Olive & Peacock, PDG 2025](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-bbang-cosmology.pdf), secondary review | Equations 22.18–19 distinguish radiation from dust. Equations 22.43–44 neglect changes in the effective species count. The [2025 errata](https://pdg.lbl.gov/2025/html/errata.html) listed no cosmology change. |
| [Young, Musco & Byrnes v2](https://arxiv.org/pdf/1904.00984v2#page=17), JCAP, and [De Luca, Franciolini & Riotto v2](https://arxiv.org/pdf/2009.08268v2#page=2), PRL | Equations 20–22 and 7–8 separate the density smoothing window from the linear transfer. Squared power alone cannot settle sign. |
| [Abe, Tada & Ueda v1](https://arxiv.org/pdf/2010.06193v1#page=4), JCAP | Equation 9 has friction 3ℋ(1+cₛ²) and a term 3ℋ²(cₛ²−w) in the potential equation. The ideal case takes w = cₛ² = 1/3 and ℋ = 1/η. This gives the coefficient four after rescaling. |
| [Musco & Riotto v1](https://arxiv.org/pdf/2612.11403v1), December preprint | Equations 12, 17, 43 and A1–A2 give the surface average, derivative sign, extra averaging factor and ideal potential equation. The first-order adiabatic, zero-anisotropic-stress assumptions matter. Overlapping authors and shared theory preclude counting these papers as three independent observations. |
| [Saikawa & Shirai v2](https://arxiv.org/pdf/1803.01038v2#page=30) and [Escudero v2](https://arxiv.org/abs/2001.04466v2), JCAP | Equation 3.82 in the first and neutrino decoupling in the second challenge fixed thermodynamics. Neither supplies a correction curve for this run. |
| [NIST CODATA 2022](https://physics.nist.gov/cuu/pdf/wall_2022.pdf), constants table | The code uses exact vacuum light speed converted to km/s and the central value of measured G in SI. Numerical digits in a synthetic trajectory carry no such measurement precision. |

I checked arXiv revision notes and searched by title for correction, withdrawal or concern notices. Saikawa and Shirai report minor corrections in v2. Escudero reports revised interaction modelling and unchanged conclusions. I found no notice changing the selected equations. Coverage is limited to visible records and search results. I did not audit publisher histories, funding, or notices for the constants table. For [Max's 1995 visualization article](https://ieeexplore.ieee.org/document/468400/) I could verify indexed IEEE metadata and an abstract only. The optical design is assessed from the shaders.

## G3 · Failure modes

* **Loss of direction.** On the same launch orbit, phases π/4 and 3π/4 agree on the sine coordinate and every modal rotor. One further π/4 gives squared readings 1 and 0. My first objection in Lattice concerned false acceptance from power or a single signed field.
* **Wrong origin or clock.** Test an offset background, a singular perturbation branch assigned zero at one point, and a radius proportional to time. A finite relative contrast need not mean a finite absolute perturbation.
* **Unjustified selection.** Test alternative dimensions and translated origins under the actual observation rule. Ask which extra input would discriminate.
* **False confidence in delivery.** Check the exact proof inputs, certificate bindings, direction, grid axes, leg timing and decoded result separately. A successful encoder, an aggregate norm or a self-reported verdict cannot test all these properties.

## G4 · Examination

### Premises and proof scope

| Challenge | Assessment of the actual mathematical statements |
|---|---|
| [Pilot](../First/Pilot.lean) | The step is an exact group action on the full state. Untwisting by the pilot's sine coordinate conjugates the dynamics to a rotating pilot and fixed data. Even an empty bank admits this action. For a nonzero pilot the return requires a multiple of 2π. The reflected witness concerns a domain including the return leg. It does not contradict uniqueness of phase on the first quadrant. |
| [Background](../First/Background.lean) | The normalized flat equations, positivity and continuity imply conservation of ρa⁴ and fix the squared secant slope of a². The endpoint normalization and sign fix a² = t in units of a second. H is forced only in the open interval. Positive G and the zero-scale boundary rule out finite limiting density. The offset family abandons that boundary. A dust readout can reuse the clock if the fluid changes. |
| [Waves](../First/Waves.lean) and [Potential](../First/Potential.lean) | The positive-axis ODE has a singular independent solution. Its density pole has residue one. A finite limit removes that branch, and the prescribed quadratic coefficient selects the regular one. The potential calculation requires k > 0, the supplied separated equation, primordial normalization and the comoving constraint. It cannot derive those premises from the oscillators. A right limit alone leaves an isolated point value free. |
| [Channel](../First/Channel.lean) | The finite sensor is registered on a prepared launch orbit. Its initial contrast is zero. If its leading coefficient is A, the excess density has leading term 3A/(32πGt) in the one-second units. The formal cancellation test is necessary for a finite limit and sufficient for boundedness. Boundedness alone does not prove convergence. |
| [Acoustic](../First/Acoustic.lean) | For a finite sum at a fixed phase vector, the second sound-radius derivative minus the sum of second derivatives along the specified axes is 2/r² times the signal. The dispersion relation, nonzero wavenumbers and positive radius are premises. This is a field equation for the chosen linear model. It supplies no dynamics for a material observer. |
| [Geometry](../First/Geometry.lean) | Zero padding gives equal observations in distinct ambient dimensions. The four-axis routing can change the metric on the probe slice. Such routing cannot survive independent calibration of those distances. Counting a guaranteed complete signed unit shell would distinguish three dimensions from four. Also, replacing x by x−b and every phase φ by φ+2πk·b leaves the entire field invariant. This last argument is a simultaneous relabelling and assumes no external fiducial. |

The [rotor shader](../src/modes.comp) stores cosine then sine, the reverse of Lean's pair. Its x′ = cx−sy and y′ = sx+cy match after swapping coordinates. The launch series branch for |q| < 1/4 reads from q directly. The exact series bound concerns the kernel before multiplication by 4ζ. FP32 rescaling loses information about the incoming radius. Exact invertibility of the shader or a floating-point return would therefore need separate evidence. The GPU is used for phase updates, synthesis and viewing. Pilot advance, initialization, RMS and text use the host.

### Executed adverse checks

**Splendida Order.** I ran the receiver separately on all eight [pairs](../claims/), checked both file digests, expected exit and full verdict against [the receipt](receiver.json), and paired each statement with the next evidence in sorted order, wrapping at the end. All eight swaps failed binding. The local executable SHA-256 was `1982d45c7655fd2924d29fe2164db9b9dd827eef68de2ff58d420ad85fcde7fe`.

I separately expanded integer polynomials from the postfix expressions, using sorted tuples of variables as monomials and checking every supplied point. Subtracting the equality multiples and nonnegative products from each scaled goal left zero in all five proofs. Increasing each nonempty certificate's scale by one, or adding one to both copies of the bare signed-rotation goal, yielded five identity rejections. All three all-zero substitute counterexamples also failed. The actual witnesses were as follows.

| False claim | Witness in statement order | Goal value |
|---|---|---:|
| Replace friction coefficient four by three | (1, 0, 1, −3) | −2 |
| Extend the launch lower polynomial bound to every nonnegative x | (1) | −21,832 |
| Recover signed numerator from equal unit norms and q | (1, 0, −1, 0, 1) | −2 |

These are polynomial facts. The friction witness tests a local derivative assignment. The norm example does not require calibrated phases. The launch bounds use x = q² in [0, 1/16] and the factor 45,360 on the eighth-order approximation. This receiver supplies no proof about trigonometric remainders or executed machine arithmetic.

**Packet control.** I matched the five source hashes in [the shell record](../proof/shell.json) and recomputed discrepancies from its signed entries. Across 9 times × 12 voxels, pooled relative L2 was 3.15753 × 10⁻⁷. The largest discrepancy was 2.62047 × 10⁻⁵ ppm at step 192, XYZ (90,79,78). All 82 entries above 0.02 ppm in absolute reference magnitude had matching signs. Reversal and the wrong clock raised the pooled discrepancy to 2.00000 and 1.30266. This uses the recorded GPU and quadrature values. I did not rerun the hardware or numerical integration. The control excludes the extra random spectrum.

**Timing defect in a proposed check.** In the production stream, compare 192 × 108 RGB reference records 1–109 to records 2–110, taking the mean absolute byte difference per pair. Eighty of 109 deliberately shifted pairs pass the colour limit of 5. Steps 216 and 218 differ by just 1.90919 levels. The original criterion alone cannot verify frame alignment. I reported this during production. Lattice `decode` v1 added a separate full-size clock comparison after this observation.

**A second failure of the checker.** A blank clock crop beats both immediate neighbours for 251 of the 768 distinct positive-time labels when judged by the proposed nearest-neighbour rule, using the sole neighbour at a boundary. For example, the three expected masks at steps 2, 4 and 6 occupy 11,009, 10,501 and 10,570 pixels. Blanking the image in that region would favour step 4. This is a synthetic control. It is not evidence that the produced movie has a missing clock.

For a stronger test I generated the 768 masks with [the decoder's template routine](decode.py), using its 94-pixel font. For digit positions k = 0, 2, …, 8, retain all rows of each stamp in columns [10+56k, 62+56k). I verified that within each position these strips are identical for every occurrence of the same digit. Sum the pixel disagreements over the disjoint strips for each of the 294,528 unordered stamp pairs. The smallest sum is 873, at steps 512 and 1,024. Thus any decoded binary mask with at most 436 pixel errors against its intended template is closer to that template than to **every** other scheduled positive time. A blank mask would make at least 8,896 errors. This criterion came after the design tests.

**Viewing risks.** The [view](../src/view.py) divides by the larger of RMS and 0.1 ppm. Cubic midpoint interpolation, illumination, a changing field of view and [ray integration](../src/volume.frag) near an absolute normalized contrast of 2.02 can obscure, enlarge or mix features. A sign legend describes local colours before blending. Individual voxel signs, a calibrated density amplitude and an observer's view cannot be recovered from the film. The numeric trace is essential. Exposure to the design, shared code and time pressure create common risks for both approval and rejection. A failed check limits its dependent claim, even if an unrelated test passes.

### Separate production checks

I enumerated all integer triples in [−44,44]³ of squared radius 1 through 1,936. There are 356,636 signed vectors, 1,615 distinct squared radii and six unit vectors. The largest first-step angle is about 0.1019483 radians, within the shader's polynomial path. The [field comparator](field.py) evaluates continuous Gaussian transforms. That neglects finite sampling aliases and the difference between an infinite periodic sum and the three images per axis used during initialization.

I therefore made a second CPU comparison. For each of the 96 packet definitions, evaluate the three one-dimensional sampled transforms directly at integer frequencies −44 through 44, using the same three images and negative exponent. Multiply the three sums and amplitude, dividing by 128³. Add the 707-stream PCG64 noise transformed by SciPy `rfftn` divided by 128^1.5 with the [specified spectral weight](../src/physics.py). Keep nonnegative x frequencies and count positive x twice by conjugacy. At each of the [six voxel labels](../src/film.py), sum the real part of each coefficient times the positive spatial phase exponential within each squared radius. The time weights are 4q times spherical Bessel j₁(q), with u = sin(πj/3072). This avoids the production phase recurrence and inverse transform. It shares packet parameters, random generator and the comparison's Bessel implementation. The first 239 records, through step 476, had zero sign discrepancies in 1,421 entries above 0.01 ppm absolute reference magnitude. This was an interim check.

To test projection, I chose steps 96, 768 and 1,536. On a 192 × 108 reference, take x = 20,23,…,170 and y = 12,15,…,81, with the origin at top left. Each of these 1,224 central rays uses the [camera geometry](../src/volume.frag) and 320 midpoint samples at step 96 or 160 at the other two steps, following the repaired cut. I used direct periodic trilinear interpolation on the saved 128³ grid, the same gain, depth taper and optical thickness τ as in the shader. Sum the sign of each sample times the decrease in transmittance, where each step multiplies transmittance by exp(−τ). This simpler proxy omits jitter, cubic enlargement, lighting, glow and tone mapping. Compare its sign to red minus blue for absolute proxy at least 0.1, and repeat after horizontally mirroring the image. The counts describe these particular rays. Mixed layers, resampling and approximate optics can disagree without a sign error in the data.

## G5 · Recheck after production

### Data and projection

I checked all 769 records at even steps from zero through 1,536, including the boundary convention. Against sin(πj/3072), cos(πj/3072) and the squared sine, the largest clock deviations were 5.36 × 10⁻¹⁴, 1.98 × 10⁻¹⁴ and 1.08 × 10⁻¹³ seconds or less, with the first two coordinates dimensionless. The recorded endpoint time is 1.000000000000107 s. One second is the nominal target.

The direct sampled transform described in G4 gave 4,614 probe comparisons. All 4,600 above 0.01 ppm in absolute reference agreed in sign. The peak discrepancy was 0.000039195 ppm at step 150, XYZ (59,68,52). Pooled relative L2 was 3.215 × 10⁻⁷. Negation, substituting u² for u and shifting the reference one record forward with the last repeated gave 2.00000, 1.39892 and 0.021969. RMS discrepancies stayed below 1.55 × 10⁻¹³ ppm. These are floating comparisons on a single fixture.

I matched the source hashes, unchanged step telemetry across the repair, all 26 grid files including shapes, extrema and probe entries, and the [field receipt](field.json). Its comparisons cover 54,525,952 values with no sign disagreements among 52,051,511 resolved entries. Worst grid relative L2 was 1.710 × 10⁻⁶ or less. I did not independently run the full grid comparator or reproduce GPU execution. The device record attributes the OpenGL work to Intel UHD graphics. This leaves implementation and driver trust.

I reviewed the [optical failure and repair](optics.md). At 160 samples the 99th percentile on active pixels reached 17 against the 15-level criterion. The opening now uses 320 through step 144. I recomputed summaries from the reported reduced-resolution trials against 640 samples. The maximum active 99th percentile fell to 11 and worst active RGB RMSE was 2.631 levels. Still, 322 of 2,853,578 active pixels exceeded 15, peaking at 25. Step 2 had no active pixels. This compares selected 768 × 432 trials on shared code after seeing the failures. It gives no uniform error bound for a 4K image.

For the separate projection check, I area-reduced the decoded images to 960 × 540, then averaged 5 × 5 blocks. Frame numbers start at zero.

| Step | Frame | Eligible | Agree before encoding | Agree in MP4 | Opposite | Neutral | Agree if mirrored |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 96 | 167 | 400 | 391 | 391 | 9 | 0 | 240 |
| 768 | 503 | 692 | 681 | 682 | 9 | 1 | 334 |
| 1,536 | 887 | 587 | 576 | 576 | 11 | 0 | 298 |

Of 1,679 eligible rays, 1,649 agree. The 29 opposite and one neutral result block any exact sign reading from this display proxy.

### First repaired encode, before the Vermilion edition

I matched the 56,811,534-byte production and then-staged MP4s by SHA-256 `06a1a099a9bd814a92987250f45203fe94add0f973f52b5a0f2a522c1fdaf1ab`. My parser of the MP4 sample and edit tables found one video track. Sorted presentation timestamps after the edit are 512n at 12,288 ticks/s, n = 0,…,959. This gives 40 seconds at 24 frames/s. I compared individual H.264 payloads via the sample sizes and chunk offsets. Exactly 192 come from the repaired prefix and 768 from the original tail, with an IDR picture at the join. There are 120 boundary frames, 768 positive times and 72 additional endpoint frames.

I checked the sequence and extrema in the production folder's 960 individual decode records against the [published summary](decoded.json). Worst mean absolute RGB byte error was 2.693 or less at frame 729. Worst clock error was 135 pixels at frame 292. Twice this is below the G4 lower bound of 873. The revised positive-time test therefore separates every scheduled time label. The adjacent-image colour challenge alone still passes on 809 timed frames. A correct stamp cannot prove that the right field was drawn behind it.

I inspected separate software decodes at frames 0, 120, 121, 167, 191, 192, 292, 503, 887 and 959. The first positive-time field is visually dark. At 121, 191, 192 and 292 I recomputed the stamp errors using BT.709 luminance above 127 in the 720 × 120 crop beginning at (144,1910). The counts 73, 60, 60 and 135 reproduce the report including the join and worst case. This uses the project's expected font masks.

### Late challenges after exposure

In [Front](../First/Front.lean), separate integer windings to each site still require r² ≥ 3/16 in box units for a common centre to cover the origin and antipode. The quarter-coordinate midpoint attains equality. Half the separation is about 415,692 comoving km. Light at ¼ second and sound at one second reach only about 299,792 and 346,171 comoving km respectively. I checked the two points (0,0,0) and (64,64,64) at steps 512 and 1,536 by the G4 transform. I obtained (−9.521600, 0.907558) and (8.744673, −1.387259) ppm, each within 0.0000085 ppm of the saved value. Even allowing 0.01 ppm absolute error on the stored points, neither can vanish. The theorem assumes nonzero point values and strict retarded support. It does not verify the stored numbers or derive support from gravity. This excludes that specific rival for those targets. Spatially distributed initial data, point storage, and nonlocal spectral projection are different hypotheses.

In [Local](../First/Local.lean), interpolation with distinct nodes and conjugate pairing is an exact existence argument for real signed weights on a finite band. I checked the integer code x + 89y + 89²z on all 356,636 labels, finding no collisions and maximum absolute code 348,524. A 10⁻¹³ spacing keeps phases within the injective interval. This construction can reproduce the retained coefficients with unrestricted weights. Its omitted frequencies and source amplitude are unconstrained.

For [Cost](../First/Cost.lean), my sampled transform gave maximal coefficient magnitude 0.3564354 ppm and x-axis second difference magnitude 0.5529330 ppm. Conversion to fractions supports the two numerical hypotheses on this fixture. The general theorems take those lower bounds as hypotheses. The bounded function estimate needs normalized support volume ≤ 8 × 10⁻⁹. The large sum of absolute weights requires the specified small x offsets. Neither conclusion rules out all alternative sources.

### Expanded proof scope and all displayed grids

I checked the [Readings](../First/Readings.lean) specialization in two ways. The [transcription check](readings.py) with the archived grids matched all eight declarations, including a single raw FP32 conjugate pair with a discrepancy of about 1.42 × 10⁻¹⁴ ppm. Separately I rounded the G4 transform coefficients to binary32 component by component at (1,0,0), (2,0,0), (3,0,0) and (−1,0,1), using the conjugate partner for the last. I converted each float to a rational, divided by a million, and compared against the declarations. All matched. Squaring and summing rational components verifies the 0.55 and 0.35 ppm magnitude thresholds. I checked the four field values directly against the two grid files. Each interval of radius 0.01 ppm lies inside its corresponding interval of radius 0.011 around the printed value. Lean now proves the inequalities for these transcribed constants. It does not audit the input files or their extraction.

In [Price](../First/Price.lean), perturbing three complex coefficients by at most 0.01 ppm each can change the second difference by at most 0.04 ppm. Dividing 0.51 × 10⁻⁶ by (2.25 × 10⁻⁷)² gives about 10,074,074. This is a lower bound on the sum of absolute weights on the stated line. Translation preserves the existence argument after phase adjustment. It can change the second difference. The exact Hermitian projection preserves real synthesis for all paired multipliers. The raw asymmetry and subsequent finite precision prevent inferring bitwise equivalence from the theorem.

I checked the [Batenkov et al. v2](https://arxiv.org/abs/1809.00658v2) and [Diab & Batenkov v1](https://arxiv.org/abs/2610.24670v1) abstracts for relevance to clustering, and the statements of [Candès & Fernandez-Granda, Theorem 1.2](https://arxiv.org/pdf/1203.5871#page=5) and [Moitra, Theorem 3.1](https://arxiv.org/pdf/1408.1681#page=11). The one-dimensional recovery theorem assumes separation and total-variation minimization. The related conditioning theorem concerns specific measurement counts and node placement. These results give context. The bounds above use the elementary moment and support estimates directly.

I checked the [expanded headless test](trajectory.py), the hash schedule for all 769 even-step grid records, and all 768 positive rows in its [receipt](trajectory.json). The script checks the zero grid separately. I matched the original step records, input and movie digests, and recomputed totals and extrema. The 26 common times agree with the earlier comparator on sign counts and errors, within 10⁻¹³ on relative L2 and 10⁻¹¹ ppm on peak discrepancy. Across 768 positive grids the reported worst relative error was 1.709565 × 10⁻⁶ at step 4, the largest absolute discrepancy was 0.000051323 ppm at step 122 and all 1,606,260,637 resolved signs agreed. My independent sampled transform covers six probes at each time. The other values rely on the team's replay. Intermediate odd steps have no emitted grid.

**Sensitivity failure.** For the 26 saved positive times, the half-step trial peaked at relative L2 of 2.455 × 10⁻⁶ or less. The doubled step exceeded 5 × 10⁻⁵ at steps 4, 6, 8 and 12, reaching 4.3013 × 10⁻⁴ at step 4. Neither variant showed resolved sign errors. A sign-only test would have missed the failure. The doubled step can also enter the shader's native trigonometry branch. The comparison does not isolate a cause or imply convergence at arbitrary step sizes.

### Proof and document checks

The initial replay covered seven modules plus their root, with 96 distinct selected axiom queries. I checked source hashes, direct import order, object timestamps, query names and reported dependencies against the replay. It preceded the late challenges. The initial 13-page PDF was rendered and inspected page by page. I checked its six plate files against the film output and both sets of 769 plotted coordinates against step telemetry. I flagged the cosine-crest sign qualification, coefficient wording, display-failure caption and rounding of the maximum grid error. The 16-page Vermilion candidate addressed all four. I inspected every page, checked the geometry examples and threshold arithmetic against the expanded proofs, and requested disclosure of the doubled-step failure.
