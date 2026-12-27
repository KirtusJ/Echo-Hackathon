# Evidence and replay  /  ECHO IV post-mortem

Run from `round4`. The tested compiler was Lean 4.19.0, with Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Use a built Mathlib checkout. Include the absolute path of round4, Mathlib's .lake/build/lib/lean and the equivalent library directories for its dependencies in LEAN_PATH. Create the build directory if absent. Stop on any nonzero exit. Keep generated binaries local.

## Proof modules

```sh
lean -j2 -o proof/Cubic.olean proof/Cubic.lean
lean -j2 -o postmortem/Fold.olean postmortem/Fold.lean
lean -j2 -o postmortem/History.olean postmortem/History.lean
lean -j2 -o postmortem/Channel.olean postmortem/Channel.lean
lean -j2 -o postmortem/Control.olean postmortem/Control.lean
lean -j2 -o postmortem/Translation.olean postmortem/Translation.lean
```

| Module | Axiom reports | Checked scope |
|---|---:|---|
| [Fold](Fold.lean) | 41 | Reversible integer walk, fibre sums and finite readout, global obstruction |
| [History](History.lean) | 8 | Reachable rows and exact layer size |
| [Channel](Channel.lean) | 25 | Observational equivalence, realizability, group identities, total count |
| [Control](Control.lean) | 4 | Reversal sum, context criterion, separation, count |
| [Translation](Translation.lean) | 3 | Every additive readout erases the commutator and the whole area coordinate |
| [Probe](Probe.lean) | 2 | Induced adjacency and collision witness |

These count explicit axiom reports, not independent experiments. Reports use at most propext, Classical.choice and Quot.sound. The scaling limit, fraction argument, physical interpretation, numerical execution and all claims about movie encoding are outside this proof inventory. [Independent analytical review](Challenge.md).

## Exact experiments

Each program imports only Std. The C intermediates are Lean compiler output. Use a shell preserving plain UTF-8 stdout, such as PowerShell 7.4 or later. Diagnostic output from Probe goes to stderr.

```sh
lean -j1 -c build/ProbeAgain.c postmortem/Probe.lean
leanc -O1 -o build/ProbeAgain.exe build/ProbeAgain.c
./build/ProbeAgain.exe > build/Probe.csv
lean -j1 -c build/Growth.c postmortem/Growth.lean
leanc -O1 -o build/Growth.exe build/Growth.c
./build/Growth.exe > build/Growth.csv
```

The compiled runs returned zero and their redirected outputs matched both checked-in CSV files byte for byte on Windows. Compare the bytes or normalize line endings when changing platforms. Recorded SHA-256 values follow.

```text
d39bcf6d1b2d2c56f7e5b6875fe47145601f4283dd6ff4e9d23dc34f7168ec71  Probe.csv
011af629208ab82762d285726ee12ee16b3c275191c7bdca47e744a300a368ed  Growth.csv
```

* [Probe](Probe.csv) has 39 observations. The doubled return is a derived check at twice the row's hop. See the [derivation and direct cross-check](Probe.md).
* [Growth](Growth.csv) has 33 radii per rule. The ball includes the root. The height column measures the largest absolute area above the horizontal origin. Divide each nonblank return by two raised to the row radius. Blanks after 12 mean unmeasured. The program checks inverse steps, the symmetric ball formula, total signed sum and port power. The [four-port source](Growth.lean) is an independent implementation using integer tuples. Its agreement with the abstract action was checked by inspection and selected analytic predictions, without a formal refinement proof.

The comparison concerns exact model states. No video frames were changed or used as data in these tests. The [post-mortem](README.md) distinguishes the released six-port model from the experimental four-port pair.
