# The edge coverage table

[ease.emps](ease.emps) is the original Emperor profile 1 program, in binary. The 31 cells make an unsigned 16-bit coverage table. This is a display convention. It gives no speed, length or physical opacity to the model.

From this folder use a fresh output filename.

```text
empstream ease.emps ease.emps - replay.bin
lean --run Coverage.lean replay.bin
```

The runner requires an input path. The program ignores the supplied file content. The tested Windows x64 empstream.exe comes from the Emperor acr-lang tree, out/empstream.exe, SHA-256 d18635f577286b37302df881bbbaf8a2c952cc58d85fd0ccd1c13e1ac112a739. Its command contract is in cmd/empstream.md and the instruction tables in spec/0.md and spec/1.md. This uses the bounded binary interpreter.

With N = 65535 and 0 ≤ i ≤ N, scale the cubic 3t² − 2t³ at t = i/N by N and round to nearest. The result is the unsigned little-endian word at byte offset 2i. Divide it by N for a weight in [0,1]. One encodes full coverage at 65535.

* Cells 0–12 read the byte count F14, divide by two and set the output length O14 to 128 bytes. Registers 5, 6, 7 hold 3N, N² and floor(N²/2).
* Cells 13–27 loop over 64 samples. Compute floor((i²(3N−2i)+floor(N²/2))/N²), store its low and high bytes, then advance.
* Cells 28–30 return image number 1 until i reaches 65536 and zero thereafter. The observed totals were 1,024 turns and 934,912 instructions, writing 131,072 bytes. Two runs matched.

[Coverage.lean](Coverage.lean) uses Lean 4.19.0 with Std. The eleven printed closures cover arithmetic, addresses and rounding. The executable separately checks every emitted word by a strict half-unit test with the equivalent numerator i²(i+3(N−i)), complement symmetry and consecutive differences. This does not prove the interpreter or I/O correct.

There are 12,612 flat steps and 12,612 double steps. The first positive word is at index 105. Maximum absolute rounding error is 2147372107 / 4294836225 word units. As a negative control, setting the immediate in zero-based cell 9 to zero in a scratch copy gave a structurally valid floor table with identical execution counts. The checker rejected it at the complement check for i = 1.

| File | SHA-256 |
|---|---|
| ease.emps | bf63d2fe6042219af640432661d198f98d664b72679a4224cfc70363cde4e8e2 |
| ease.bin | 64a0b61fb33aeb7c040e1c5c56bff4ba1c3ee99c2bc703fae81a84a0e6aa6dad |
