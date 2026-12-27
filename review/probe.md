# ECHO · One more bit can hide the violation

**Falsification target.** Exact retuning excludes a common sign table at some angle whenever the record overlap $v$ is positive. Does this remain true if the output reports only fixed-precision numbers? For this test, the answer is no. Even the flag at a single fixed angle can disappear as the readout gains a bit.

This exposed review adds a deterministic reporting rule to the [analyser model](../Echo/Retune.lean). Keep the circuits exact. Round each of the sixteen intensity entries independently to the nearest multiple of $1/N$, with $N=2^r$ and $r$ fractional bits. Break ties toward the even numerator. The rule models neither random sampling nor finite-precision gate execution. A common table is a distribution on four signs for the four settings at **one** analyser angle. It may change with the angle.

## Sharp threshold for this readout

For $r\ge3$, **every angle admits a common table for the rounded entries exactly when**

$$
(2^r-1)v^2\le 1 .
$$

The [exact calculation](finite-list.md) gives correlations $(a,a,b,-b)$ with $a=\cos(2t)$ and $b=v\sin(2t)$. Write $L=N/4$ and let $R$ round to the nearest integer with the stated tie rule. A cell $(1\pm E)/4$ becomes $(L\pm R(LE))/N$. Indeed, translation by the even integer $L$ and reflection preserve nearest-even rounding, including the half-integers. The rounded rows therefore retain unit sums and uniform marginals. With $A=R(L|a|)$ and $B=R(L|b|)$, the exact sign criterion for those rounded entries is $A+B\le L$.

This reduces the question to [Resolution.sharp](../Echo/Resolution.lean) with circle coordinates $L|\cos(2t)|,L|\sin(2t)|$ and visibility $|v|$. These coordinates cover the whole first quadrant of that circle as $t$ varies. The scaled rounding bound is formalized in Lean. The probability translation and extension to finite words are given here.

If this fails there are positive integers $i\le A$, $j\le B$ with $i+j=L+1$. Put $x=(2i-1)/(2L)$. Then $|a|\ge x$ and $|b|\ge 1-x$. At least one inequality is strict because $i$ and $j$ have opposite parity. Simultaneous ties would round the odd target down. Using $b^2=v^2(1-a^2)$ gives

$$
v^2>\frac{(1-x)^2}{1-x^2}=\frac{1-x}{1+x}\ge\frac1{4L-1}.
$$

Conversely, above this threshold choose $i=L$, $j=1$ and $x=1-1/(2L)$. At $a=x$ the second inequality is strict. Increase $a$ slightly so both are strict. An open interval of angles therefore violates the rounded bound. The [dense rotation words](../Echo/Dense.lean) reach this interval, so restricting analysers to the finite kit gives the same threshold. Below or at the boundary the proof covers all angles, however many are tried. Passing every sign test does not imply all observations are identical to zero overlap.

## An exact finite-word counterexample

Use $\theta=2\arccos\sqrt{1/3}$. Prepare the two records at angles zero and $88\theta$. Use opposite rotations with word index $k=-23$ in [FiniteTest.actual](../Echo/FiniteTest.lean). This gives $v\approx0.0604808895$ and exact score $S\approx2.0034274417$. The same circuit gives the following reported scores.

| Fractional bits | Reported score | Common table |
|---:|---:|:---|
| 8 | 2 | Yes |
| 9 | 129/64 | No |
| 10 | 2 | Yes |
| 11 | 513/256 | No |

At eight bits the overlap is below $1/\sqrt{255}$. For comparison, the record index 83 has overlap approximately $0.0678183$, and analyser index $-120$ gives reported score $65/32$ at eight bits.

The precision restriction matters. At **two** fractional bits, take $t=\pi/6$ and $v=1/\sqrt3$ in the ideal continuous model. Then $a=b=1/2$ and a common table exists. Nearest-even rounding sends $3/8$ to $1/2$ and $1/8$ to zero, fabricating score 4. Here $L=1$, so the translation argument fails.

## Reproduction

Run `python review/probe.py` from the repository root. The [program](probe.py) checks 32,766 rounding boundaries for precisions 3 through 16. It also computes the sixteen path intensities before forming any correlation, for both record words and $-120\le k\le120$ at four precisions. All 1,928 tables receive either a verified distribution reproducing all cells or a separating inequality checked against all sixteen deterministic plans. At eight bits, record 88 has 18 exact exclusions and zero reported exclusions. Record 83 has 20 and four. The [results](probe.json) give the counts and example tables.

Each word is evaluated by powering $(-1+2\sqrt2\,\mathrm{i})/3$ with integers. Irrational entries are rounded by exact integer square roots, rational ties by exact fractions. Floating point is used for displayed approximations only. The finite sweep tests the argument. The all-angle conclusion follows from the inequalities above.
