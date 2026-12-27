# ECHO · What the graph test can miss

Response to [issue 4](https://github.com/KirtusJ/Echo-Hackathon/issues/4) and its ten comments through [the phase-marker test](https://github.com/KirtusJ/Echo-Hackathon/issues/4#issuecomment-8129077423). This is an exposed response by the contributor who wrote the [history](../Echo/History.lean) and [delay](../Echo/Delays.lean) modules. The objections sharpen the interpretation of the paper. I found a real verification gap and no counterexample to the conditional metric or timing theorems.

## The surviving gap is the wiring

**The graph replay can pass on a wrongly connected device.** The distance routine in [signals/replay.mjs](../signals/replay.mjs) evaluates signs from the two supplied indices. Canary traverses the resulting graph. This checks the predicted query geometry. It cannot establish that a request reaches the intended recorded leaf. The query assumptions in the metric ledger remain essential.

I reproduced the [hidden swap](https://github.com/KirtusJ/Echo-Hackathon/issues/4#issuecomment-8128355481) with the committed signed data. Exchange leaves 1 and 2 after the apex and before the first merge. In both runs their pairs coincide. Every signed return and detail therefore survives. Yet the distance for input labels 1 and 5 changes from one to three. Pulling the graph back by the swap changes 48 directed arcs by symmetric difference and preserves all distances from zero. This is a deliberately injected fault. There is no evidence here of such a swap in the implementation.

**Six extra sign trials are necessary and sufficient** under the following narrow contract. The possible fault is a fixed permutation of 256 leaves. The prearranged trials impose one binary sign on each leaf **upstream** of the permutation. The receiver reads the signed root and all signed details. The clean and half-cut trials are already available.

* Inverting the integer return gates recovers the received pairs. Grouping leaves by the ordered list of their received pairs gives exactly the transpositions that remain invisible.
* The largest clean fibre has 72 equal pairs. With $r$ further binary sign trials, each such pair can acquire at most $2^r$ signatures. This requires at least seven trials beyond clean. The existing half-cut is one of them.
* Number bits from zero at the least significant end. Use the existing sign on bit 7, then add one sign trial on each bit 0 through 5. If two leaves retain identical signatures they agree in those seven bits. Differing only in bit 6 would rotate the clean pair by a quarter turn, contradicting equality. This proves sufficiency for every fixed permutation.

| Sign trial appended | Invisible transpositions |
|---|---:|
| Clean baseline | 8,128 |
| Existing half-cut, bit 7 | 4,032 |
| Bit 0 | 1,984 |
| Bit 1 | 960 |
| Bit 2 | 448 |
| Bit 3 | 192 |
| Bit 4 | 64 |
| Bit 5 | 0 |

Bit 0 alone exposes the example swap. At depth 6, position 0, the expected detail is $(0,0)$ and the swapped detail is $(12,16)$ in integer coordinates. These new trials are an exact model exercise. They have not been performed on a physical routing device. Simultaneously permuting the control apparatus and its reference labels would evade this contract.

**At every positive depth the sharp cost is $n-1$ sign trials beyond a clean run.** For a fixed nonzero source let $C_j$ count the paths with $j$ delayed choices modulo four. By the binomial theorem,

$$
C_0-C_2+\mathrm{i}(C_1-C_3)=(1+\mathrm{i})^n\ne0 .
$$

Thus the four counts cannot all be equal. Some equal-endpoint class has more than $2^{n-2}$ members. Separating that class requires $2^r>2^{n-2}$, hence $r\ge n-1$. For sufficiency test any $n-1$ distinct coordinate signs. The possible untested bit changes the clean pair by a quarter turn. With the existing half-cut this leaves $n-2$ new trials for $n\ge2$. The replay checks the class sizes and separating signatures at depths 1 through 14. This bound prices binary sign trials with the baseline retained. It does not price unrestricted state preparations.

## Even matched query budgets need a convention

Pages 5–10 distinguish the carrier, framed addresses, binary queries and a separate locality rule. The [opening example](https://github.com/KirtusJ/Echo-Hackathon/issues/4) goes beyond a shear. For three-bit inputs, answer each mask by the parity of its selected bits and count unequal replies. Exhausting all 35 four-element subsets of the seven nonzero masks gives two distance profiles. Every menu separates all eight histories.

| Representative masks | Menus of this profile | Pairs at distances 1, 2, 3, 4 |
|---|---:|---|
| 2, 4, 5, 6 | 28 | 4, 12, 12, 0 |
| 2, 3, 4, 5 | 7 | 0, 24, 0, 4 |

Both representatives use two single bits and two two-input XORs. Even matching those input counts leaves different metrics under every relabelling. This does not price routing. The minimal-menu result concerns exactly three binary queries in this example. Querying all seven makes every distinct pair distance four.

The [snapshot objection](https://github.com/KirtusJ/Echo-Hackathon/issues/4#issuecomment-8128463837) also survives. I reconstructed every transition from linked signed outbound rows by checking whether the child equals the parent or its quarter turn. This recovers every word and the 2,048 directed cube arcs. The parent links and depth indexing are supplied. A terminal value alone gives only four classes with sizes 56, 64, 64 and 72. Over all depth subsets of sizes zero through eight the best numbers of distinct transcripts are 1, 4, 16, 48, 81, 108, 144, 192 and 256.

On the same records, counting unequal transitions gives 1,024 unit pairs. Counting unequal signed prefixes gives 576, with degrees from one to eight. Weight transition differences by their binary place values and there are 128 minimum pairs. Compare only the accumulated integer addresses and there are 255. Reusing the linked observations therefore leaves a choice of cost. Recording every intermediate level at full power simultaneously would require an additional resource.

## A query edge, an active gate and a causal route

The [first-contact construction](https://github.com/KirtusJ/Echo-Hackathon/issues/4#issuecomment-8128367978) gives a useful fixed-register implementation. Connecting each nonzero address to the result of clearing its lowest set bit gives 255 edges. Vertices 127 and 255 have tree distance 15 and query distance one. The XOR translations by 0 through 127 cover all 1,024 cube edges. Making translated schedules available is an additional control assumption.

The 128-slot worst-case lag on page 11 applies to **stage-uniform binary delays and independent payloads**. In the [prefix-dependent construction](https://github.com/KirtusJ/Echo-Hackathon/issues/4#issuecomment-8128819432), sort by increasing bit count and then decreasing address. I replayed both schedules at depth eight, timing each fork by the earliest leaf of its subtree and each merge by the latest. Both recover integer root $(768,1024)$ at slot 255 with 255 blank details.

| Schedule | Largest edge span | Mean squared span | Distinct launch waits |
|---|---:|---:|---:|
| Binary | 128 | 2730.625 | 8 |
| Prefix-dependent | 78 | 2926.875 | 78 |

The second schedule changes the ordering of the train. This replay establishes the concrete improvement in maximum span without asserting a new global optimum.

The [memory test](https://github.com/KirtusJ/Echo-Hackathon/issues/4#issuecomment-8128922163) narrows page 8. Given only the promised preparation, a timed receiver with gain can infer the source from the final pair alone. That does not implement the arbitrary-input transform. Counting pending roots for the full signed transform yields peak 8 pairs and 1,024 pair-slots in ascending collection order, versus 128 and 21,845 in descending order. These are counts for this storage method. The paper's dedicated delay-line allocation is a different budget.

## Further proposals and their status

* [Delayed-choice control](https://github.com/KirtusJ/Echo-Hackathon/issues/4#issuecomment-8128374031) chooses an independent reversal word. The root tests equality by cancellation at any unmatched level. Detail depth measures the last unequal position on **control strings**. The existing trials do not establish the proposed linear memory lower bound.
* [Record leakage](https://github.com/KirtusJ/Echo-Hackathon/issues/4#issuecomment-8128611318) supplies a conditional way to select Hamming geometry. It requires compensated phases, address pairings, equal positive mean edge costs and saturation of an additional inequality. Small mean slack alone cannot certify every pair.
* [Finite filters](https://github.com/KirtusJ/Echo-Hackathon/issues/4#issuecomment-8128794551) distinguish exact identification from attainment. Page 17 uses a supremum, consistent with the proposed nonattainment example. A finite panel for separating all rays would still require repeated preparations, independent control and sufficiently accurate readings.
* [Autonomous scheduling](https://github.com/KirtusJ/Echo-Hackathon/issues/4#issuecomment-8128925108) stores the stage controller inside a larger system. Its dimension argument asks for the programmed gate on every input. [Phase recognition](https://github.com/KirtusJ/Echo-Hackathon/issues/4#issuecomment-8129077423) asks for discrimination within a cycle. Neither operation recovers an elapsed lap count from the bare four-tick carrier.

Run `python review/menus.py` from the repository root. The [program](menus.py) checks the finite instances in the first three sections. Its [results](menus.json) store exact integer counts and sums. The external general optimality, tomography, clock and stability proposals are not claimed as additional Lean results.
