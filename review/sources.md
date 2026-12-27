# ECHO · External bearings

The following comparisons set tests for a fictional construction. This targeted reading uses the primary records and abstracts for scope. It is not a systematic review. No new experimental evidence or precedence claim is offered. Recent manuscripts are identified by version or arXiv number. A preprint is evidence of an argument being made, not a settled consensus.

| Source | What to check here |
|---|---|
| Goyal, Knuth and Skilling, [Origin of Complex Quantum Amplitudes and Feynman's Rules](https://arxiv.org/abs/0907.0909), 2010 revision | Their reconstruction starts from number pairs and symmetry principles. Identify exactly where a real pair and a rule for composing processes enter ECHO. |
| Hoffreumon and Woods, [The Locality of Quantum Theory Does Not Require Complex Numbers](https://arxiv.org/abs/2504.02808v3), Nov 2026 | Real representations can retain operational features by changing other structure. Coordinates alone cannot settle the physical choice of scalar field. |
| Bang, Cho and Baek, [Hidden Complex Structure in Quotient-Space Real Quantum Mechanics](https://arxiv.org/abs/2607.05865), 2026 | A recent critique of a particular quotient construction isolates a distinguished J and restrictions on effects and composition. Test what supplies J here and who preserves it. This paper and the preceding one address different proposals. |
| Müller and Masanes, [Three-dimensionality of space and the quantum bit](https://arxiv.org/abs/1206.0630), v4 | Their direction-information assumptions matter. Distinguish a sphere of states from a spatial sphere. |
| Clements et al., [An Optimal Design for Universal Multiport Interferometers](https://arxiv.org/abs/1603.08788), 2017 revision | An interferometer can implement linear transformations in classical as well as quantum optics. Use this as a rival explanation. |
| Ghose, [Bell-like States in Classical Optics](https://arxiv.org/abs/2602.14508), 2026 | A recent analysis treats Bell-like correlations in optical modes. Check whether the output is a normalized intensity or a pair of detection events. |
| Hensen et al., [Experimental loophole-free violation of a Bell inequality](https://arxiv.org/abs/1508.05949), 2015 | Physical comparison. The roles of spatial separation, settings and actual trials are absent at a single site. No transfer of experimental data. |
| Arrighi and Martiel, [Quantum Causal Graph Dynamics](https://arxiv.org/abs/1607.06700), v2 | Graph distance can constrain dynamics. Ask whether ECHO's derived distance actually constrains allowed operations. |
| Brambilla, Tosini and Perinotti, [Local Measurement Theory for Quantum Cellular Automata](https://arxiv.org/abs/2610.26587), 2026 | A local measurement needs an implementation and a domain of support. Identify every global intervention used to recover a distance. |

The detector question deserves particular care. Caves, Fuchs, Manne and Renes obtain [a Gleason-type theorem](https://arxiv.org/abs/quant-ph/0306179) for a richer measurement family that covers dimension two. Hall gives [a counterexample](https://arxiv.org/abs/1611.00613) to a claimed shortcut for projective qubit measurements. ECHO must disclose its own response assumptions instead of importing an unavailable conclusion.

### New questions before design lock

* Rytter and Andersen, [Characterization and Compilation of Optical Loop-Based Time-Bin Interferometers](https://arxiv.org/abs/2612.35526), 21 Dec 2026 preprint. Their specific divisible sequential architectures have implementability restrictions. A useful challenge for ECHO is to disprove the jump from state preparation to a universal one-pass device. Our wiring and proof differ from theirs.
* Motes et al., [Scalable boson-sampling with time-bin encoding using a loop-based architecture](https://arxiv.org/abs/1403.4007), 2014. Concrete time-bin optics require switches and storage. ECHO's delay arithmetic cannot supply these as free resources.
* D'Ariano, Perinotti and Tosini, [Information and disturbance in operational probabilistic theories](https://arxiv.org/abs/1907.07043v3), 2020 revision. Test the state of a retained register separately from restoration of a source. Their framework is more general than our finite isometric test.
* Nakahira, [Two Operational Principles Single Out Quantum Theory](https://arxiv.org/abs/2605.23217v2), 2026 preprint. The reconstruction assumes a causal operational probabilistic framework. ECHO has no general instrument or stochastic postulate at its starting point. An overlap experiment supplies less.
* Englert, [Fringe Visibility and Which-Way Information](https://doi.org/10.1103/PhysRevLett.77.2154), 1996. Keep the signed overlap of real records distinct from nonnegative fringe visibility or optimal distinguishability.
* Horodecki, Horodecki and Horodecki, [Violating Bell inequality by mixed spin-½ states](https://doi.org/10.1016/0375-9601%2895%2900214-N), 1995. Optimizing settings for a mixed state is an established question. ECHO's result is a derivation within an explicit restricted analyser family. No priority claim.
* Jordan and von Neumann, [On Inner Products in Linear, Metric Spaces](https://doi.org/10.2307/1968653), 1935. The parallelogram identity is the classical comparison for the two-input argument. The ECHO proof imposes a balance test along one input axis and supplies its own periodicity argument.

## Review basis

User-directed ECHO review. [ACR public Core 1.0](https://github.com/KirtusJ/acr-protocol/blob/532032da7f9b6182f3da14076672cb0a590ec90f/method/MODULES/01_Core/SOURCE/Specification.md), 13 Nov 2026. The locally paired personal packet 1.0.18 has Core dated 12 Nov, Mathematics and Science 1.0. The [earlier instrument record](https://github.com/KirtusJ/Ontology-Hackathon/blob/0e6042fe7328d3e5073c464b90a510e9bd950464/GROUNDING.md) gives the exact digests. Apply the paired specialist checks and the common six gates. The Core editions differ on instruments and calibration. No cross-edition compliance claim.

Compare every transition to the physical program separately using the [Z29 register](https://github.com/KirtusJ/From-Prephysical-Hypotheses-to-Physical-Models/blob/c4a3b314c081640463c177d93b62db3d65b98f4a/edition/PROGRAM/registers/ONTOLOGY_GATE_MAP.json). The source's thirteen open obligations cannot be closed by adopting definitions in a fictional domain.

## Tools selected in the grounding period

* Lean 4.19.0 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Kernel-checked statements take precedence. Inspect theorem declarations and axiom dependencies. Classify any unresolved bridge separately.
* [Splendida](https://github.com/KirtusJ/Splendida/tree/229b72d5b2b566f139eb50a7de7455df45afa2bc), offline release build of splendida-order. Check the receiver's independent SPO1 file against SPE1. Inspect the verdict as well as the exit status. A counterexample can itself be accepted evidence. The implementation is a separate trust base.
* [Humboldt](https://github.com/KirtusJ/Humboldt/tree/32e42db79d6a222f8ee434e8cf417022855d6b6c) 0.6.0 for bounded integer replay. [Canary](https://github.com/KirtusJ/Canary/tree/c4fff4b2cd0ab9afb8341ff56eb597610a6aa665) for checked graph traversal. A calling contract does not establish a numerical or scientific conclusion. No cross-language speed ranking is assumed.

## Release checks on comparisons

* Qisheng Wang, [Optimal Trace Distance and Fidelity Estimations for Pure Quantum States](https://arxiv.org/abs/2408.16655v1). The formula in the manuscript is a pure-state comparison. ECHO supplies a filter supremum argument. It does not implement the estimation algorithms or establish their query costs.
* Yanbao Zhang, Scott Glancy and Emanuel Knill, [Asymptotically optimal data analysis for rejecting local realism](https://arxiv.org/abs/1108.2468v2). The question of statistical evidence from real trials is separate from the deterministic rounding calculation in ECHO.
* Adam Bouland and Scott Aaronson, [Generation of universal linear optics by any beam splitter](https://arxiv.org/abs/1310.6718v4). Gate count, access to auxiliary modes and reuse of the device matter. Use the exact ECHO assumptions in [the control record](control.md).
* [Outside reports and disposition](responses.md) give the provenance of the blank-assisted optimum, conditional comparator, detector reduction, launch and verifier objections. The comments present proposed arguments at specific commits. They have a different status from peer-reviewed work and from a kernel replay.

The release review revisited the primary records for the papers used on pages 39–40 on 27 December 2026, including version notes. Goyal and colleagues report minor corrections without changing their result. Hoffreumon and Woods describe substantial changes in v3. Hall's v3 retains the counterexample. The two papers on real formulations discuss different constructions. No priority, exhaustive search, formal retraction survey or replication of an external experiment is claimed. The source comparisons inform what to test. They are not premises of the Lean results.
