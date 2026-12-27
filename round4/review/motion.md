# Planar control · What the eye can actually see

**The reach guide moves smoothly. The central marker still hides the launch.** This control covers the original triangular sheet and its fixed lens. It does not test a volumetric replacement.

The opaque part of the white disc extends to at least 10.40 UHD pixels for sample indices 1 through 5. The ideal front stays inside 9.52 pixels throughout those five samples. Its centreline is therefore covered. A halo or a moving inset cannot establish that a viewer saw the actual front depart. At hop 2 the central sum has reached −4 and the disc still paints its middle white. The separate inset gives access to that value. An open marker that leaves the signed site itself visible would address this defect.

The sheet assumes two independent spatial coordinates, six directions and a viewing map. A third coordinate used purely for height or brightness would still show a two-dimensional walk. Neither the launch nor the time assignment explains how spatial dimensions arise.

## Replay

With Lean 4.19.0, regenerate [the planar data](../model/README.md) and run from `round4`.

```text
lean -j1 --run review/Motion.lean full
```

[Motion.lean](Motion.lean) imports only Std. Omitting `full` skips the dihedral checks. The complete run passed the following numerical tests.

| Control | Result |
|---|---|
| End radius along the horizontal and vertical axes | 1008 and 939.533905… px |
| Largest corresponding axial steps, conservative | 1.902166 and 1.647326 px |
| Vertical envelope with haze | y from 36 through 1932, clear of the timeline at 1974 |
| Seven-place time values | All 1,153 increase, from 0 to 0.2000000 s |
| Exact centre sums against six-place [CSV](exact.csv) | All 73 agree at the recorded precision |
| Interpolated signed centre readout before typesetting | All 1,153 agree at three decimals, 1,110 changes |
| Signed port comparisons under one rotation and one mirror | 4,668,204, maximum absolute difference about 2.22 × 10⁻¹⁶ |

Sample indices 0, 16, 32 and 1152 give +6.000, 0.000, −4.000 and +0.087. These are model samples before any editorial holds. The departure dots on the inset travel 198/16 pixels per interval. The two-pixel target applies to the main reach contour alone.

## Why the bound holds

Let $p$ be radial distance in pixels. The inverse lens maps it to $D(p) = p(23+27(p/1008)^2)/700$. Along a fixed ray the hexagonal gauge multiplies $D$ by a factor from 1 to $2/\sqrt{3}$. This follows by taking a maximum of the absolute axial coordinates and their sum on a Euclidean unit circle. Consecutive reach radii differ by $1/16$. Since $D'(p)\geq23/700$, the continuous step along any ray is at most $175/92$ pixels. The Lean theorem `spacing` covers the integer version of this lower-growth argument. The passage to arbitrary real directions is the analytic argument here.

The executable brackets both axial roots by rational bisection to one millionth of a pixel. For a fixed vertical offset, a nonzero horizontal offset can only increase the radial scale and the gauge is at least its vertical component. The maximum ordinate therefore occurs on the vertical axis. The eight-pixel haze margin bounds the extra distance since the radial scale increases outward.

## An independent centre calculation

Write $A$ for the six-shift Laurent polynomial. Then $A+3=(1+X+Y)(1+X^{-1}+Y^{-1})$. Taking the constant coefficient of its $r$th power gives $\sum_j {r\choose j}^2{2j\choose j}$ by expanding both factors and summing squared binomial coefficients. The binomial transform with −3 recovers the constant coefficients of $A^m$. Those coefficients count closed walks.

The scaled trace polynomial obeys $P_0=6$, $P_1=3A$, $P_n=AP_{n-1}-9P_{n-2}$. Its constant coefficient divided by $3^n$ gives the centre without any spatial sweep. The test combines consecutive exact values using the quantized cubic weights, rounds the rational result and compares it with binary64 sums from the six stored centre ports. The dihedral check separately rotates $(x,y,d)$ to $(-y,x+y,d+1)$ and reflects it to $(x+y,-y,-d)$, modulo six for the port.

These checks concern the specified geometry, stored values and expected numbers. They do not inspect glyphs, decoded pixels, perception or codec artefacts. The calculation independently implements the display specification, so the gate must be revisited when it changes.
