# ECHO IV · The first fifth

**A fictional universe, from one occupied site to 0.2 model seconds.** Six signals leave together. At the first hop their starting site is empty. At the second, six reflections arrive there with the opposite sign.

[Download the 8K film](https://media.githubusercontent.com/media/KirtusJ/Echo-Hackathon/c3b7664934acc73dd060c2b09cab6cd402f8ff8b/round4/release/ECHO-IV.mp4) · [Verify the shot](review/release.md) · [Read the mathematics](proof/Cubic.md) · [Replay the build](review/reproduce.md) · [Review the claims](review/decision.md) · [Can dimension emerge from the signal?](postmortem/README.md)

[![A frame from the cubic walk showing positive and negative traces inside an octahedral limit](release/frame.png)](release/ECHO-IV.mp4)

This is a silent, continuous **34-second** shot at **7680 × 4320, 24 fps**. The [MP4 on GitHub](release/ECHO-IV.mp4) lives in Git LFS. Select **Download raw file** on its file page to obtain the 483 MB master. A software player with 8K AVC decoding may be needed.

The [lossless 8K endpoint](release/frame.png) retains the fine colours that video compression can alter. On the final frame, 1.62% of strongly coloured samples exchanged red and blue dominance in the default RGB conversion. A full-chroma Lanczos conversion reduced that to 0.23%. [Both results are recorded.](review/release.md)

## Where to look

| Playback | What happens | Model time |
|---|---|---|
| 0–2 s | One gold point. Six unit channels occupy the same site. | 0 |
| 2.833 s | Six neighbours surround an empty centre. | 0.000154321 s |
| 3.667 s | A blue return reaches the centre. The signed sum there is −4. | 0.000617284 s |
| 17 s | Eighteen hops. The camera has turned halfway through its arc. | 0.05 s |
| 32–34 s | The last state holds. Exactly 33,781 sites carry a nonzero trace. | 0.2 s |

The three marks in the key are the only on-screen text and symbols outside the scene. Gold and blue encode the sign of the sum of arrivals at a site. The twelve pale edges mark the **limit of possible travel**. Where the signals are faint, that guide can extend well past the visible points. A site can hold opposing arrivals whose sum is zero. Two different sites can also coincide in the projection.

## Does the source persist?

![One gold point, six arrivals with an empty centre, then a blue return surrounded by eighteen positive sites](review/opening.png)

*The same 832 × 832 region of the decoded film at frames 48, 68 and 88, from left to right. The camera is already moving. The centre coordinate stays fixed on screen.*

The old [planar study](review/opening.md) painted a white registration point over the answer. In the new shot there is **no fixed marker and no repeated injection**. The launch coordinate remains part of the graph. Its six values all vanish on every odd hop. Even hops can bring waves back to it. The [first three decoded observations](review/quality.md) separate these cases.

The graph itself is assumed. It has six neighbours per site along three independent axes. The support at every positive hop spans three dimensions in the exact model. This changes the former planar dynamics. A camera turn alone would leave the mathematics planar.

## The whole rule

At every site, double the mean of the six incoming values. For each outgoing direction subtract the input arriving from the opposite direction of travel, then move the result one edge. Store all six ports separately. This makes signed cancellation visible without discarding the underlying state.

Lean verifies conservation, reversal, parity and a first-arrival formula. For a concrete test compare two sites on shell 36. The corner at $(0,0,36)$ has trace about $2.00\times10^{-17}$. The diagonal site $(12,12,12)$ has trace about $0.06765$. The latter can be reached along many shortest paths.

The graph, initial values, rule and clock are givens of this fiction. The model describes transport on a prescribed lattice. It supplies no physical Big Bang, emergent spatial dimension, measurement rule or empirical prediction.

## Evidence map

| Evidence | What it tests |
|---|---|
| [Cubic.lean](proof/Cubic.lean) and [proof notes](proof/Cubic.md) | 119 theorem checks over the exact construction and indexing |
| [Compact Canary](cube/README.md) and [16 generated modules](cube/expanded/README.md) | Two executable implementations. The 1,440,653 generated lines specialize 59,711 spatial addresses. |
| [Integer replay](review/volume.md) and [37 states](review/volume.csv) | All 86,361,774 stored values. All 1,770,882 exact nonzero signs agree. The replay found 1,943 floating residuals at exact zeros. |
| [Emperor table](emperor/README.md) | 65,536 transition weights tested independently in Lean |
| [Challenges and competing rules](claims/README.md) | Splendida and Lean checks on the planar control, plus the scope of each argument after changing geometry |
| [Quality review](review/quality.md) and [release checks](review/release.md) | Independent challenge, first departures, actual compressed frames and known limits |

The prior `model/`, `expanded/`, `Movie.lean`, `Exact.lean`, `Plate.lean`, `proof/Scatter.lean` and `proof/Horizon.lean` preserve the planar control. The cubic shot enters through [Flight.lean](Flight.lean). All round-four changes live on `echo-iv/first-fifth`.
