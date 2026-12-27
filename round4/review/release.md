# Release check · The first fifth

The release consists of a single [8K movie](../release/ECHO-IV.mp4). The [lossless PNG](../release/frame.png) preserves the terminal render before video conversion. Both are drawn by the same program from the same cubic trajectory.

| File | SHA-256 |
|---|---|
| ECHO-IV.mp4 | `d0f17ab455f952b90008c7519e0dce8670c6292cfdbe2bb9b48e4f3e2486de9c` |
| frame.png | `831a033956af5c0677fcf3fa42f6347cb26136c5116ca7d21b93dd139f3895f6` |
| Regenerated cube/frames.bin | `0ade3309f901f9c54867504adc2e88f5ff6d9320e11047ee3fb641959d49646d` |

The [release checksums](../release/SHA256SUMS) refer to the media after Git LFS checkout. Extracting RGB24 from the PNG reproduced all 99,532,800 bytes of the original terminal RGB plane. Its raw SHA-256 is `8aa66d5752698695cf2b3e658849557a374fbc4e2da82ac9bf9f653c9bfa9db4`.

The MP4 is **483,394,374 bytes**. A fresh Git LFS fetch of the media commit `c3b7664934acc73dd060c2b09cab6cd402f8ff8b` into a second local object store returned the same SHA-256. The repository branch is `echo-iv/first-fifth`.

## Which time is which?

The model has 37 computed states. For the 721 presentation samples let $k=0,\ldots,720$, $u=k/720$ and $n=k/20$. The assigned time in seconds is $u^2/5$. The first two seconds of playback hold the initial point. Motion occupies 30 seconds of playback, followed by the terminal hold. For zero-based movie frame $j$, use $k=\min(720,\max(0,j-48))$. The endpoint first appears at frame 768.

The encoded video is silent progressive H.264, 7680 by 4320, 24 frames per second. Every one of the 816 packets has PTS and DTS equal to $1000j$ and duration 1000 in a 24,000-tick time base. An [independent reviewer](quality.md) decoded the full 34 seconds again with error checking. FFmpeg reports limited-range YUV 4:2:0 with a BT.709 matrix. The decoded metadata leaves primaries and transfer unspecified.

## What the camera adds

The camera yaw is $0.37+0.92w$ radians and elevation $0.58-0.26w$ for $w=u^2(3-2u)$. The lens uses a focal distance of 10,200 pixels, principal point (3744,2160) and scale $218/(1+0.087n)$. This enlarges the departure and pulls back during growth. The projection of each of the six tips defines the twelve edges of the guide. The guide fades up between hops one and six.

The first hop is drawn as six overlapping gold spheres moving out along the six transport links. Subsequently the two adjacent states are composited as separate layers. A [quantized cubic curve](../emperor/README.md) controls the interpolation. The [camera](../Space.lean) sorts no physical particles. [Light.lean](../Light.lean) orders projected sphere centres by depth, shades and blends them. The edge guide is drawn underneath. The 3D positions refer to sites of the graph. Sphere radii, lighting, orientation and the rate of playback are conventions.

For the ordinary layers a site of signed sum $q$ has exposure $m=|q|(1.4+0.50n\sqrt n)$. If $m<0.012$ its mark is suppressed. Otherwise $m/(1+m)$ drives the marker size and opacity along with depth and transition weight. The sign comes from the site sum. This rule suppresses weak genuine returns along with numerical dust. It does not estimate density, energy or the apparent size of a physical object.

## Decoded checks

* [QA.lean](QA.lean) on native-pitch crops finds one gold region at launch, six gold around a vacant centre after one hop, then eighteen gold and one blue after two. The glow contracts briefly before distinct marks resolve. This refutes a monotone-width interpretation at the tested threshold.
* [Reel.lean](Reel.lean) checked all 816 area-reduced 960 × 540 images. Every frame had positive signal, no bright field samples in the tested margins and the expected two sign colours in the key. The maximum mean absolute key difference from frame zero was below 0.103 code values on the 0–255 scale. The [screen table](screen.csv) uses every second pixel per axis for field checks. Its colour counts are sample counts, not numbers of lattice sites. The `change_per_mille` column normalizes absolute channel differences on the bright union of consecutive frames by the current channel sum there.
* The five native comparisons use every second pixel per axis in $1680\le x<5600$, $120\le y<4000$. Mean error uses direct-render pixels with maximum component above 40. The sign test selects those with $|R-B|>65$ in that reference and counts strict reversals of channel order. The criteria are mean absolute error below 30 codes, more than ten strongly coloured reference samples and fewer than 1% reversals at each anchor.

| Sample | Strong reference samples | Default RGB reversals | Full-chroma Lanczos reversals |
|---|---:|---:|---:|
| 0 | 6,833 | 0 | 0 |
| 20 | 3,947 | 0 | 0 |
| 40 | 10,113 | 0 | 0 |
| 360 | 303,025 | 1,479 | 100 |
| 720 | 650,951 | 10,551 | 1,467 |

**The default conversion failed at the endpoint.** The [initial test](anchors.csv) returned status 1 because 1.62% of strong pixels changed order. The [second test](lanczos.csv) changed only the decoder's chroma reconstruction and passed all five anchors under the same thresholds. The final reversal rate was 0.225%. This follow-up was chosen after seeing the failure. The MP4 bytes are identical in both tests. The initial failure remains part of the record.

[Chroma.lean](Chroma.lean) also measured uncompressed terminal RGB round trips. A BT.709 4:2:0 round trip alone produced 10,330 reversals. The equivalent 4:4:4 test produced zero. This [diagnostic](chroma.csv) implicates colour subsampling and reconstruction. It cannot establish the result on every display, or account for every difference in the compressed movie. Inspect the lossless terminal frame for the original colours. Read the [numerical record](volume.md) for the underlying amplitudes.

## Replay the follow-up

Follow the [build and default verification](reproduce.md). The default comparison is expected to report the endpoint failure. Then explicitly specify the conversion on the same encoded bytes and keep the same five direct reference pictures.

```text
ffmpeg -threads 3 -i build/ECHO-IV.mp4 -filter_threads 2 -vf "select='eq(n,48)+eq(n,68)+eq(n,88)+eq(n,408)+eq(n,768)',scale=flags=lanczos+accurate_rnd+full_chroma_int:in_color_matrix=bt709,format=rgb24" -frames:v 5 -fps_mode passthrough -threads 1 -c:v rawvideo -f rawvideo build/precise.rgb
build/Reel.exe compare build/check.rgb build/precise.rgb
```

For the round-trip controls, use the last raw image at byte offset 398,131,200 of `check.rgb`. The following example tests 4:2:0. Change both instances of `420` to `444` for its counterpart.

```text
ffmpeg -f rawvideo -pixel_format rgb24 -video_size 7680x4320 -skip_initial_bytes 398131200 -i build/check.rgb -frames:v 1 -c:v copy -f rawvideo build/last.rgb
ffmpeg -f rawvideo -pixel_format rgb24 -video_size 7680x4320 -i build/last.rgb -vf "scale=out_color_matrix=bt709:out_range=tv,format=yuv420p,scale=in_color_matrix=bt709:in_range=tv,format=rgb24" -frames:v 1 -f rawvideo build/end-yuv420p.rgb
lean -c build/Chroma.c review/Chroma.lean
leanc -O1 -o build/Chroma.exe build/Chroma.c
build/Chroma.exe build/last.rgb build/end-yuv420p.rgb build/end-yuv444p.rgb
```

The additional decoder probes in the diagnostic table use frame 768 and the same full-chroma options as the follow-up, varying the interpolation kernel between Lanczos, bilinear and bicubic.
