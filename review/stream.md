# The reader sees only two samples

From the project root run `python -B review/stream.py` with Python 3.10 or newer. It recomputes [the receipt](stream.json) and fails on disagreement. With the outputs of [Oracle.lean](../signals/Oracle.lean) available, append `--oracle-dir build/oracle` to compare all 25 raw traces directly. Both modes were checked locally. The script uses only the standard library.

## Timing test

[stream.py](stream.py) independently implements [Delays.lean](../Echo/Delays.lean). A priority queue schedules the two children of each fork, applying $J(a,b)=(-b,a)$ to the delayed child. The reader takes one scalar per tick. In slot $s$ it unturns the first pair at tick $4s+1$ and combines due inputs immediately. A row of wait $w$ has $w$ pair positions indexed by $s\bmod w$. The test checks every stored arrival time, overwrite, firing, and drain. Logs, the queue, clock and serializer are separate from that allocation.

A second evaluator uses subset sums and the local clocks of `receive` and `collect`. It checks every sum and detail event and every scalar of `serialReceiver` through two extra slots. After $k$ mixers the integer pair represents its value divided by $(\sqrt{2})^k$. The event reader removes the entire path rotation up front. To compare against [Exact.receive](../Echo/Exact.lean), which removes one turn per right branch, restore the surviving prefix rotation on each intermediate row.

* The 25 clean and sign-fault runs at depths 0–12 agree with [the archived digests](replay.json) over 65,749 scalar ticks including silence. Both depth-eight source files match directly after newline normalization.
* All named assignments and recovery orders through depth four and nine combinations at depth eight pass with both prepared and unequal payloads. Single impulses test every wire position at depths 0, 1 and 8, including a scrambled depth-eight order. At depth eight exactly 512 of 1,024 positions reach the root. Each visible impulse gives eight signed detail events.
* For $(3,4)$ at depth eight the only nonzero output ticks are 1021–1024, carrying $3,4,-3,-4$. Stopping at the last input tick loses the last sign. At depth one two valid inputs identical through tick 4 give $3$ and $7/2$ at tick 5.

## Failure controls

`readSlot` ignores the last two samples. Altering both in all 256 frames leaves the entire reader trace unchanged. Starting one tick late gives $(4,-3)$ with blank details and 188 malformed frames. Cyclically shifting each frame left separately gives the same result with every frame valid. Starting a full frame early gives 240 nonzero details despite valid framing. Frame checks are external to Lean's reader. Recovery assumes a trusted origin and the prepared signal. These finite checks exercise the specified ideal timing without measuring hardware latency.
