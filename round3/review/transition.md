# G4 · Does the sample change cause a visible jump?

**There is a small measurable dip.** In the vermilion edition the ray count changes from 320 to 160 between steps 144 and 146, frames 191 and 192 counting from zero. The mean RGB code fell by 0.157 levels. Every one of the 16 neighboring changes was positive, from +0.146 to +0.353. I saw no abrupt displacement, blank or colour swap when inspecting the eight 192 × 108 thumbnails from steps 138 through 152 in order. The central gold feature and lower-left group move gradually. These stills cannot settle whether a viewer would notice the dip at UHD or during playback.

## Neighboring controls

I used pre-encode RGB bytes from rows 16–87 inclusive, excluding both labels. Lattice `transition` v1 fixed four checks before this test, after the [earlier comparison](optics.md) had exposed the expected RMS. The controls cover eight consecutive intervals on each side. Second differences use three images, with eight same-depth triples per side. Each check flags a value outside its observed control range.

| Change in byte levels | Switch | Control range | Uniform 160 at the same times |
|---|---:|---:|---:|
| RMS over all channels | 8.782 | 7.684–9.604 | 8.743 |
| 99th percentile of largest absolute channel change per pixel | 53 | 46–59 | 53 |
| Highest RMS among 96 nonoverlapping 12 × 12 tiles | 21.498 | 19.604–26.764 | 21.436 |
| RMS of second differences centred on steps 144, 146 | 6.740, 6.471 | 5.397–8.157 | 6.634, 6.460 |

All four checks stayed in range. With the control ranges fixed, replacing step 146 in memory by either neighbor tripped all four checks. Duplicating step 144 gave zero RMS change. Substituting step 148 gave 15.912.

## What those checks missed

The signed mean and tile comparisons were exploratory. At uniform 160 the mean rose by 0.16469 levels. The change to −0.15676 in the edition comes from step 144 alone. Its two renders differ by 0.906 RMS and at most 7 in any channel. All compared times and grid hashes matched. The cropped thumbnails match exactly from step 146 through 164.

Seven tiles exceeded their own control maxima and four fell below their minima. The greatest excess was in the tile starting at (144, 76) in the full thumbnail, counting from zero. Its RMS was 1.774 against a maximum of 1.344 in neighboring intervals and 1.156 at uniform 160.

A synthetic white flash at the otherwise black pixel (40, 58) in step 146 evaded all four checks. The largest absolute second differences exposed it at 255 and 510, compared with 92 and 98 in the actual sequence and 83–118 in controls. The checks support only a limited continuity claim at thumbnail scale.

## Replay

Run the [CPU check](transition.py) from the round-three directory. Supply the original uniform run to compare the two sampling schedules. It reads only through step 164 and prints JSON. The SHA-256 of the 20 cropped thumbnails starting at step 126 was `cceefd341e3e27db8f1286d484023dbb60ea2d2146a2e7b93ac46df28175782f`.

```text
python -B review/transition.py EDITION --master ORIGINAL_UNIFORM_RUN
```
