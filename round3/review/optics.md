# G4 · How much does the picture depend on depth sampling?

**The original 160-sample display failed its tail test.** Replaying the launch at 320 samples brought every scored checkpoint inside the three numerical limits. Local differences remain.

Lattice `sampling` v2 fixed the test before I measured steps 32, 320, 512 and the endpoint. At step 32, 2,762 of 216,814 active pixels changed by more than 15 levels in at least one channel against 640 samples. The 99th percentile was 17. Pixel (654, 307), measured from the top left starting at zero, changed from RGB (85, 96, 116) to (121, 139, 165). The average alone would have missed this failure.

## Controlled comparison

I reloaded the signed 128³ grids after matching their SHA-256 values to the trajectory. I checked the original source hashes and initial spectrum, replayed the [pilot](../src/physics.py), verified its time, coordinates and RMS, and wrote each grid directly into the production texture. I used the same Intel UHD OpenGL context type and [view](../src/view.py) as the film. At each step I held the camera, field, gain, pixel dimensions and subinterval jitter rule fixed and varied depth count alone. All 768 × 432 pixels were evaluated without text or video compression.

Raw error is the RGB L2 distance divided by the 640-sample RGB norm over the full image before glow. Finished error is the RGB root mean square difference in byte levels over pixels reaching at least 32 in any channel at any of the three counts. The tail statistic is the nearest-rank 99th percentile of the largest absolute channel difference per active pixel. The 160-sample limits were 10%, 5 and 15 respectively, with smaller raw and finished RMS differences required at 320. These are engineering tolerances. The 640-sample result is a comparison point and may still contain error.

| Step | Raw % | Finished RMS | Tail | Peak |
|---:|---:|---:|---:|---:|
| 32 | 6.34 / 1.92 | 4.06 / 1.26 | **17** / 5 | 49 / 17 |
| 320 | 3.94 / 1.30 | 2.58 / 0.93 | 11 / 4 | 25 / 7 |
| 512 | 4.37 / 1.43 | 2.46 / 0.89 | 10 / 3 | 18 / 7 |
| 1536 | 4.39 / 1.41 | 2.21 / 0.80 | 8 / 3 | 18 / 5 |

Pairs compare 160 / 320 against 640. [Measurements](optics.json) retain the maximum-difference pixel and its colours separately for each comparison.

## Follow-up after the failure

Lattice `sampling` v3 added fourteen checkpoints to locate the problem. At steps 4, 6, 8, 12, 16, 22, 48, 64, 96, 128, 192, 256 and 384, the 160-sample tails were 4, 12, 14, 15, **17**, **17**, 13, 10, 8, 8, 8, 9 and 10 levels. Step 2 had no active pixels. Its raw differences were 2.24% and 1.57%. Step 22 was the strongest early failure with 3,370 of 225,349 active pixels above 15 and one difference of 54. Switching to 320 brought the tail down to 5 at all three failing steps. Peaks of 20, 18 and 17 remained at steps 16, 22 and 32. These observations helped select the correction and cannot independently validate that choice.

For a separate colour diagnostic I compared raw red minus blue where both views had R+B ≥ 0.05 and |R−B| ≥ 0.10(R+B). Negating the entire grid at 160 samples reversed the sign for all 2,737,088 eligible pixel pairs across the 18 checkpoints. Changing only the sample count from 160 to 640 reversed one of 2,731,136 eligible pairs. That step-8 pixel (37, 292) had raw differences +0.01157, −0.00110 and −0.01166 at 160, 320 and 640. The [finish](../src/finish.frag) yielded RGB (55,49,45), (57,53,52) and (57,55,57). The almost neutral middle estimate falls outside this diagnostic.

## Replay of the launch

I checked all 72 candidate 320-sample frames against the original step, time and grid digest, checked each RGBA digest against its receipt and regenerated each thumbnail. At step 2 (about 4.18 μs), the nonzero density contrast produced an entirely black image between the labels. All RGB bytes in UHD rows 308 through 1759 were zero. At step 4, 1,730,238 bytes in that region were nonzero.

For every candidate first unchanged frame 152–192, I compared the adjacent-frame RGB change using both versions of the preceding frame. I used 192 × 108 pre-encode thumbnails, rows 16–87 to exclude labels. The 320-sample replacement shifted the same image by 0.839–1.134 RMS levels. Across the transition, the adjacent-frame RMS difference increased by 0.016–0.224 levels (at most 1.65%). This diagnostic cannot exclude a local artefact or a codec discontinuity.

## Selected cut

The final schedule uses 320 samples through step 144 and returns to 160 at step 146 (frame 192, counting from zero). At that transition the adjacent-frame RMS change rose from 8.743 to 8.782 levels. All 769 distinct-state trace entries and thumbnail records matched the expected combination of inputs. All 18 checked final grids matched the original hashes. In-memory controls changing step 144's count to 160 or flipping one bit in the step 146 thumbnail each triggered rejection.

Selecting the scheduled count from the reduced comparisons gives a worst raw relative error of 4.39%. Across 17 checkpoints with active pixels the worst finished RMS was 2.631 and the highest 99th percentile was 11. Of 2,853,578 active pixel pairs, 322 still differed by more than 15 in at least one channel. The largest difference was 25. The original 160-sample result remains recorded as a failure. The separate MP4 review must address encoding.

## Interpretation

The [material](../src/material.comp) divides contrast by the larger of RMS and 0.1 ppm. It uses gradient lighting and a shadow probe. [Cubic midpoints](../src/zoom.comp) can overshoot, then the texture is linearly filtered. The [ray shader](../src/volume.frag) emphasizes a thin layer near absolute normalized contrast 2.02. Positive contributions start warm and negative ones cool. Occlusion, whitening and accumulation mix them. Glow draws on mip levels 3 and 6 before tone mapping. An individual displayed pixel cannot determine a voxel sign or physical density.

Proper-time increments, gain, camera angle, focal length and depth range change along the film. The reduced raster has different per-pixel jitter and spatial glow coverage from UHD. Untested frames, temporal convergence and human perception remain open. These display checks supply no evidence for photon transport, a physical observer or the accuracy of the fluid equations.

To replay from the round-three directory, use the original render, its [refinement](../src/refine.py) through step 144 and the [selected output](../src/polish.py). The [check](optics.py) prints JSON on standard output. The recorded results combine separate runs on the same driver. Omit both options to reproduce the depth study directly from the saved fields, original run metadata and trajectory.

```text
python -B review/optics.py ORIGINAL_RUN --prefix REFINED_LAUNCH --final SELECTED_RUN
```
