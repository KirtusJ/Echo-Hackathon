# Cubic release · A signed replay

[Volume.lean](Volume.lean) checks the complete 37-state [Canary trajectory](../cube/cube.rows). It imports only Lean Std and uses a two-step recurrence, integer arithmetic and an independent count of closed walks. It never invokes a rendering function.

## Replay

Use Lean 4.19.0 with `lean` and `leanc` on the path. Regenerate `cube/frames.bin` from the cubic pipeline. From `round4` with an existing `build` directory, run

```text
lean -j1 -c build/Volume.c review/Volume.lean
leanc -O1 -o build/Volume.exe build/Volume.c
./build/Volume.exe
```

The intermediate C file comes from the Lean compiler. The executable accepts an optional input path, reads one 18,672,816-byte frame per hop, rejects truncated or trailing data, and reads [the interpolation weights](../emperor/README.md). Standard output contains 37 data rows and a CSV header. Summary tests go to standard error. The exit status is essential because late checks follow the last row.

The tested archive contains 690,894,192 bytes with SHA-256 `0ade3309f901f9c54867504adc2e88f5ff6d9320e11047ee3fb641959d49646d`. Its axes are hop, z, y, x, port. The centre has stored coordinates (36,36,36). The port order is +x, +y, +z, −x, −y, −z.

## Independent recurrence

Let $P_n(v,d)$ be the incoming signed amplitude multiplied by $3^n$ and let $Q_n(v)$ be its six-port sum. At zero the origin carries six ones. At hop 1 each unit neighbour has one port equal to 3 after scaling. With $u=v-e_d$, substituting the reverse port from the preceding update gives

$$
P_n(v,d)=Q_{n-1}(u)-3Q_{n-2}(v)+9P_{n-2}(v,d).
$$

Summing over ports gives $Q_n=AQ_{n-1}-9Q_{n-2}$ with $A$ the sum of the six axial translations. The executable computes these recurrences separately and checks equality at every visited site. The matching mathematical definitions and proof statements are in [Cubic.lean](../proof/Cubic.lean) under `port_scaled`, `exact_scaled` and `trace_wave`. That connection is a comparison of algorithms. The executable and its file reader have no compiler-level refinement proof.

Each step flips $x+y+z$ parity. The sweep visits exactly the sites of parity $n$ with Manhattan distance at most $n$. At a receiver the stored values still belong to hop $n-2$, while adjacent donors carry hop $n-1$. Unvisited cells have zero initial state. The test also scans every gap and the remainder of each frame for nonzero values, accepting either sign of binary zero there. The integer sums must be $6·3^n$ and $6·9^n$ for signed charge and squared norm respectively.

## What was checked

| Test | Result |
|---|---:|
| Binary64 words | 86,361,774 |
| Compared inside the parity octahedra | 1,978,242 |
| Required silent outside | 84,383,532 |
| Exact positive and negative ports | 1,101,270 and 669,612 |
| Exact nonzeros at or below 10⁻¹² in magnitude | 3,714 |
| Sign errors among all 1,770,882 exact nonzeros | 0 |
| Exact zeros with a nonzero floating residual | 1,943 |
| Maximum absolute error, rounded up | 2.9606 × 10⁻¹⁶ |
| Maximum relative error on exact nonzeros, rounded up | 3.53124 × 10⁻¹¹ |

The checker extracts the sign, exponent and significand from each little-endian word. A finite admissible magnitude is $M/2^b$. For an exact port $P/3^n$, the integer numerator of the absolute error after checking the sign is the distance between $3^n M$ and $2^b|P|$, with denominator $3^n 2^b$. The gate requires error at most 10⁻¹² and correct polarity for **every** exact nonzero, including the smallest arrivals. For an exact zero the sign carries no information. The reported relative bound uses denominator $2^b|P|$. This avoids rounding the reference into a second binary64 number.

Five in-memory negative controls challenge the comparator. They flip and erase the final +z apex, substitute NaN, halve a launch value and place a smallest subnormal in silent storage. They exercise the local comparison functions. They do not rerun an encoder or mutate the saved archive.

## Missing sites and cancellation

At hop 19, parity and distance allow 5,340 sites. Exactly 5,332 carry positive squared norm. The eight omissions are $(\pm3,\pm3,\pm3)$ with independent sign choices. Each of their six exact ports vanishes. Of the 5,332 occupied sites, only 5,284 have a nonzero signed sum. At the other 48 locations the ports cancel while the sum of their squares stays positive.

Across all 37 states there are eight such empty locations and 348 instances of occupied sites with zero sum. Every nonzero exact site sum has the same sign as the sum of the six stored ports accumulated in display order. The viewer further suppresses dim marks and allows nearer points to occlude others. Space in the picture cannot identify which of these mechanisms is responsible.

## Clock and probes off screen

To compute the centre independently of the spatial sweep, count closed cubic walks. Odd lengths cannot return. A return after $2r$ steps requires $r$ positive steps, $r$ negative steps and equal multiplicities per axis. Splitting out one axis and applying the binomial convolution on the other two gives

$$
C_{2r}={2r\choose r}\sum_{j=0}^r{r\choose j}^2{2j\choose j}.
$$

Starting with polynomials $6$ and $3A$, apply the scaled trace recurrence and replace each $A^k$ with $C_k$. These 37 centre numerators agree with the spatial sweep. The six nearest neighbours are equivalent by cubic symmetry. Their scaled sum per site at odd hop $n$ is $(Q_{n+1}(0)+9Q_{n-1}(0))/6$. At even hops they vanish.

The checker forms exact rational combinations of consecutive values using the integer weights. All 721 centre values and 4,326 nearest-neighbour probes agree with the floating computation when rounded to thousandths. The centre reads +6.000, 0.000, −4.000 and +0.021 at sample indices 0, 20, 40 and 720. The 721 model-clock samples from $t=(k/720)^2/5$ seconds strictly increase at seven-decimal precision. These numbers are audit data. The 8K image omits the numerical panel. Fractional samples are presentation choices between integer hops. The specified edit adds 48 opening and 47 closing duplicates, giving 816 frames at 24 fps or 34 seconds.

## Framing the volume

For the camera test alone run `lean -j1 --run review/Volume.lean camera`. The test uses the 7680 × 4320 design in [Space](../Space.lean) and [Light](../Light.lean). It independently evaluates the camera columns at each of 721 sample indices with optical centre (3744,2160), focal distance 10200 and pitch $218/(1+0.087n)$ where $n=k/20$.

For $n<1$ the six spokes use the quantized eased displacement. They start at one common point and their drawn radii shrink from 50 pixels. After that the test encloses both blended layers in the octahedron of radius $\lceil n\rceil$. Each of the six projected vertices has a positive perspective denominator. Throughout their convex hull each image coordinate is then a weighted average of its vertex values with nonnegative weights, so the extrema suffice. Before hop seven the test pads each side by 266 pixels to cover a launch radius of 50 with 5.3 radii of halo. Ordinary radii are bounded by $13.97\cdot1.17\cdot218/(80(1+0.087n))$. This is below 45 pixels for all hops and below 28 from hop seven onward, where the padding is 39 pixels and the halo is absent.

The padded envelope spans x from about 1745.26 to 5555.03 and y from 164.49 to 3934.48. It clears the reserved key region beginning at x=6350. The first interval moves a projected vertex by at most 1.500 pixels. The maximum over all intervals is 14.611 pixels, rounded up, at sample 10. The planar control’s two-pixel bound fails for the new camera. A shrinking disc, blending and occlusion can change apparent motion independently of these coordinates.

This tests the camera specification numerically. No decoded frame is read. In particular the gate cannot certify legibility, timing of a container, continuity at a pixel or the appearance of depth. Three independent coordinate axes are supplied by the cubic graph. The simulation gives no derivation of spatial dimensions, physical units or a cosmological singularity.
