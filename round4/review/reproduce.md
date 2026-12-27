# Rebuilding the cubic film

The source for this shot lives in `round4`. The data, renderer and verifier are separate. The historical planar studies are unnecessary for the cubic replay. The mathematical proof and the numerical check can run without a display.

## Inputs and tools

* Use a clean checkout of this branch including [the Inter font and licence](../../brand/vermilion/fonts/). Save the source with the line endings specified by the repository. Keep a build directory and temporary render files outside your source changes.
* [Cubic build instructions](../cube/README.md) and [receipts](../cube/receipts.txt) identify the x86-64 Windows Canary and Humboldt binaries used here. Run the compact solver first, then check the hash of `cube/frames.bin`. The [expanded pipeline](../cube/expanded/README.md) uses the same layout. It is an independent address specialization with the same arithmetic order.
* Replay the [Emperor profile-1 program](../emperor/README.md) or verify the supplied 131,072-byte `emperor/ease.bin` against its digest. Retain all 65,536 words, including the last one.
* For [the mathematical module](../proof/Cubic.md), use Lean 4.19.0 and Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Run [the complete numerical check](volume.md) separately. The film and its numerical checker require only the standard Lean library. The [adversarial planar studies](../claims/README.md) record the Splendida dependency and checker invocation.
* FFmpeg 9.0.2 with libx264 packaged the silent film. It does not evolve the field, draw text, build a particle layer or generate an intermediate state. The host shell launches the compiler and media tools. Each compiler-generated C file below comes from Lean. No C implementation of the walk or renderer is supplied.

## Compile the camera

From `round4`, put `lean`, `leanc` and `ffmpeg` on the executable search path. The following are build commands in PowerShell. The current directory and `build` need to be on `LEAN_PATH`.

```powershell
New-Item -ItemType Directory -Force build | Out-Null
$env:LEAN_PATH = "$PWD;$PWD/build"
foreach ($module in @("Type4","Field","Space","Guide","Light","Flight")) {
    lean -o "build/$module.olean" -c "build/$module.c" "$module.lean"
    if ($LASTEXITCODE) { throw $module }
    leanc -O3 -c "build/$module.c" -o "build/$module.o"
    if ($LASTEXITCODE) { throw $module }
}
leanc -O3 -o build/UHD8.exe build/Type4.o build/Field.o build/Space.o build/Guide.o build/Light.o build/Flight.o
./build/UHD8.exe build/check.rgb 0 20 40 360 720
```

This writes five 99,532,800-byte top-down RGB24 frames in the requested order. To inspect just the first frame, run

```text
ffmpeg -f rawvideo -pixel_format rgb24 -video_size 7680x4320 -i build/check.rgb -frames:v 1 build/first.png
```

## Package the samples

Use 30 consecutive ranges. For range number $j$ from 0 to 29 the first sample is $24j$. The last is $24j+23$ except for range 29, which ends at 720. Use `UHD8.exe - range FIRST LAST` to stream to a binary-safe pipe. Alternatively, substitute an RGB filename for the dash and read that file through FFmpeg. This allows replay with no raw pipeline support.

An ordinary range is 24 frames. The first range gets 48 **additional** copies of its first frame. The last gets 47 additional copies of its last frame. The first and last encoded ranges therefore have 72 frames each. Each range starts with a fresh encoder. Here is an interior example for samples 24 to 47, using a raw temporary file.

```text
build/UHD8.exe build/part.rgb range 24 47
ffmpeg -f rawvideo -pixel_format rgb24 -video_size 7680x4320 -framerate 24 -i build/part.rgb -filter_threads 3 -vf "scale=out_color_matrix=bt709:out_range=tv,format=yuv420p" -c:v libx264 -preset veryfast -threads 4 -tune zerolatency -rc-lookahead 0 -bf 0 -crf 15 -g 48 -color_primaries bt709 -colorspace bt709 -color_trc bt709 -color_range tv -an -video_track_timescale 24000 build/part01.mp4
```

In the first range append `,tpad=start=48:start_mode=clone` inside the filter string. In the final range append `,tpad=stop=47:stop_mode=clone`. Leave the frame dimensions unchanged throughout. The scale filter converts RGB to the BT.709 video colour space at native dimensions.

The [concatenation list](ranges.ffconcat) expects `part00.mp4` through `part29.mp4` in the same directory as the list. Copy the list to the scratch build directory. Use stream copy for the join.

```text
ffmpeg -f concat -safe 1 -i build/ranges.ffconcat -map 0:v:0 -c copy -an -video_track_timescale 24000 -metadata title="ECHO IV | The First Fifth" -metadata comment="Fictional cubic signal experiment. Model time 0 to 0.2 s. No claim of cosmological equivalence." -movflags +faststart build/ECHO-IV.mp4
```

The media encoder, platform and threading can affect the compressed bytes. Verify the delivered file by digest. Check a reconstruction using the numerical signs and the decoded observations instead of assuming bit-for-bit AVC reproducibility.

## Verify the decoded picture

Run the [opening checks](quality.md) on the joined file. For the all-frame and native reference checks, use the following commands with a fresh `build` output path or the corresponding release path. `build/check.rgb` is the five-frame direct render above.

```text
lean -j1 -c build/Reel.c review/Reel.lean
leanc -O2 -o build/Reel.exe build/Reel.c
ffmpeg -threads 3 -i build/ECHO-IV.mp4 -filter_complex_threads 2 -filter_complex "[0:v]split=2[small][big];[small]scale=960:540:flags=area,format=rgb24[card];[big]select='eq(n,48)+eq(n,68)+eq(n,88)+eq(n,408)+eq(n,768)',format=rgb24[proof]" -map "[card]" -fps_mode passthrough -threads 1 -c:v rawvideo -f rawvideo build/decoded.rgb -map "[proof]" -fps_mode passthrough -threads 1 -c:v rawvideo -f rawvideo build/proof.rgb
build/Reel.exe compare build/check.rgb build/proof.rgb
build/Reel.exe build/decoded.rgb
ffmpeg -i build/ECHO-IV.mp4 -c:v copy -map 0:v:0 -f framehash -hash sha256 build/packets.txt
```

All 816 video packets should span 1,000 ticks each on a 24,000-tick time base. The packet hashes describe compressed packets. The frame checks describe decoded pixels. Neither verifies a mathematical law. See the [release record](release.md) for scope and results.

## Recheck timestamps and hold stability

The [independent timing check](Packet.lean) reads packet timestamps, decoded timestamps at 24 Hz and adjacent-plane signal statistics. Run in `round4` with fresh scratch names for these three text outputs. The decoded frame digest format is used for its timing columns.

```text
ffmpeg -v error -i release/ECHO-IV.mp4 -map 0:v:0 -c copy -f framecrc joined-crc.txt
ffmpeg -v error -xerror -threads 2 -i release/ECHO-IV.mp4 -vf "scale=1536:864:flags=area,signalstats,metadata=print:file=all-signal.txt" -fps_mode passthrough -f framemd5 all.md5
lean -j1 --run review/Packet.lean full
```

The [opening strip](opening.png) takes matching 832 × 832 crops from frames 48, 68 and 88. It is a diagnostic of the final MP4. The key lies outside this crop.

```text
ffmpeg -i release/ECHO-IV.mp4 -vf "select='eq(n,48)+eq(n,68)+eq(n,88)',crop=832:832:3328:1744,scale=in_color_matrix=bt709,format=rgb24,tile=3x1:nb_frames=3:padding=12:color=0x20232a" -frames:v 1 build/opening.png
```
