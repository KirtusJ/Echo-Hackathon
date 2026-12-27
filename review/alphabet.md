# Which dials can the finite kit set exactly?

**The $4/5$ reference setting lies outside the finite kit.** The [Lean proof](../Echo/Alphabet.lean) allows any finite width and length. It even admits nonorthogonal layers. The distinction matters when using the [fixed CHSH calculation](bell.md) as a benchmark.

## Assumptions

Represent every quadrature by a real coordinate. Start with zeros and ones. A layer is a matrix whose entries are zero, $\pm1$, or signed square roots of $1/2$, $1/3$ and $2/3$. This includes signed routing, a quarter-turn on a pair of samples, the balanced mixer and the one-third reflection. Pad a finite layout with blank coordinates as needed. Feeding a single one into a basis port tests a matrix coefficient.

## Denominator argument

For any primitive entry $x$, $(6x)^2$ belongs to $\{0,36,18,12,24\}$. Therefore $6x$ is an algebraic integer. These are closed under addition and multiplication. After $L$ layers, $6^L$ times every output coordinate is an algebraic integer by induction on the actual matrix-vector products. See `primitive`, `mixers`, `depth_bound` and `output_bound`.

If an output equals $a/b$ with integers $a,b$ and $b\ne0$, the rational number $6^La/b$ is integral over the integers and hence an integer. Thus $b$ divides $6^La$. An uncancelled factor of five is impossible. The formal step uses Mathlib's rational root theorem through integral closedness of the integers. See `denominator` and `no_fifth`.

Two attempted escapes fail.

* A change of common phase could move the desired coefficient between quadratures. But the sum of their squares would have to equal $16/25$. The same argument with exponent $2L$ excludes this. See `impossible` and `impossible_power`.
* Extra finite arithmetic using sums and products cannot introduce that denominator. The separate expression grammar `Built` includes negation by multiplication with $-1$. It covers every finite expansion of a matrix product and sums of signed powers. Even the raw statistic $62/25$ is excluded in that grammar. See `scalar_bound`, `no_scalar` and `no_raw_score`.

## Boundary

This is a necessary condition. Passing the denominator test does not construct a circuit. Approximating a setting by a sequence of longer circuits is compatible with the exclusion. An independently supplied real amplitude, a new mixer, postselection followed by renormalization, division by measured totals or a limiting operation would require a different argument. The continuum of amplitudes used in detector calibration is a separate hypothesis.

The reviewer who wrote the earlier four-mode test also checked this obstruction. Lean 4.19.0 accepted the module and its ten printed dependency checks listed only `propext`, `Classical.choice` and `Quot.sound`.
