# ECHO · One clock, two samples, three detector tests

27 December 2026 · E-01 · Source review. I received the candidate and review questions in advance. This is an exposed AI contribution. The [commission](commission.md) defines the target and the [source record](sources.md) frames the comparison to reconstructions and measurement theorems. The exact statements appear in [Echo.Carrier](../Echo/Carrier.lean) and [Echo.FiniteMenu](../Echo/FiniteMenu.lean).

## What the clock buys

A point of the spatial set carries a two-sided real sequence. Integer time, exact samples and the rule $s(t+2)=-s(t)$ are supplied. Every $(a,b)$ gives a trace by repeating $(a,b,-a,-b)$, including negative times. Conversely, two adjacent values propagate uniquely in both directions. The traces from $(0,0)$ and $(0,1)$ coincide at time zero and are distinct. The second real degree of freedom matters.

The backward shift gives $J(a,b)=(-b,a)$, $J^2=-I$ and $J^4=I$. In the coordinates $a+ib$ this shift multiplies by $i$. A real-linear map commuting with $J$ is determined on a single mode by its value $u$ at $(1,0)$. It multiplies the complex coordinate by $u$. On a bank of modes, commuting with the simultaneous tick is equivalent to preserving every common scalar $c_1 I+c_2 J$. The result makes no assumption of independent phases on different arms. Time orientation is a choice. Flipping the second sample preserves power but fails the commuting test.

The trace and processor proofs are `sampleEquiv`, `tick_samples`, `J_sq`, `four_ticks`, `one_sample_insufficient`, `coordinateEquiv`, `readC_J`, `readC_act`, `processor_iff`, `common_tick_iff` and `mirror_breaks_tick`.

## Where a squared norm first appears

Write $P(a,b)=a^2+b^2$. If an isolated budget is postulated to be a homogeneous quadratic form, unit calibration and invariance under $J$ leave precisely $P$. Substituting $(1,0)$ fixes both diagonal coefficients and $(1,1)$ kills the cross coefficient. Quadraticity is an extra premise here.

Two ports introduce a separate choice. The quadratic budget

$$
B(z,w)=\tfrac12[P(z)+P(w)+P(z+w)]
$$

is nonnegative, invariant under the simultaneous tick and correct on either isolated port. It gives $3$ on two copies of $(1,0)$ instead of the additive $2$. With an additive budget, $z\mapsto(cz,sz)$ preserves the total for every input exactly if $c^2+s^2=1$. This divider condition already encodes a Euclidean amplitude convention. The uniqueness result below asks whether a *different detector response* can survive that convention.

The relevant checks are `calibrated_quadratic`, `cross_example` and `divider_iff`. A one-mode real-linear processor preserving the clock and $P$ multiplies by a unit scalar. Detector invariance under every such processor is exactly full phase invariance, by `lossless_iff` and `phase_iff`.

## Test 1 · One occupied input, arbitrary divider

Let one context-independent function $R:\mathbb R^2\to\mathbb R$ apply to every port. Assume $R\ge0$, $R(1,0)=1$ and $R(z)=R(cz)+R(sz)$ for **every** signed real $c,s$ with $c^2+s^2=1$. The zero and negative endpoint choices force $R(0)=0$ and evenness. Fix $z$ and define $w(x)=R(\sqrt{x}\,z)$ for $x\ge0$. For $x+y>0$, use coefficients $\sqrt{x}/\sqrt{x+y}$ and $\sqrt y/\sqrt{x+y}$ to get $w(x+y)=w(x)+w(y)$. Zero is handled separately.

Nonnegativity gives monotonicity by subtracting inputs. Integer scaling follows by induction. For $m=\lfloor nx\rfloor$, the two numbers $nw(x)$ and $nxw(1)$ lie in $[mw(1),(m+1)w(1)]$. Thus

$$
n\,|w(x)-xw(1)|\le w(1)
$$

for every positive integer $n$. A positive gap contradicts the Archimedean property. This proves $R(az)=a^2R(z)$ on every ray and $R(a,0)=a^2$ for all real $a$. No regularity premise enters the squeeze. With full phase invariance, rotate the nonnegative real representative to $z$ and obtain $R=P$. Conversely $P$ passes every test.

The argument uses `split_zero`, `split_even`, `ray_add`, `positive_additive`, `ray_square`, `axis_square`, `radial` and `square_iff`. The separate coherent-pair test in [Echo.Device](../Echo/Device.lean) offers a way to replace full phase invariance while retaining this divider family.

**First objection retained.** $R(a,b)=\max(a^2,b^2)$ obeys calibration, nonnegativity, every signed scalar split and every tick. At $(1,1)$ it gives $1$ where $P$ gives $2$. It fails full phase invariance. This is the initial Lattice objection, now checked as `tick_insufficient`.

## Test 2 · Restrict the scalar divider menu

An equal-power divider is too weak even for a strictly increasing Lipschitz response in intensity. For real $x\ge0$, define

$$
T(x)=\sup_{n\in\mathbb Z}\min(2^n,2x-2^n),\qquad H(x)=\frac{x+T(x)}2.
$$

The terms are bounded above by $x$. Shifting the index proves $H(2x)=2H(x)$, so $R(z)=H(P(z))$ passes every equal-power split. The envelope is nondecreasing and its increments are at most twice the input increment. Hence each secant slope of $H$ lies between $1/2$ and $3/2$. This gives continuity and strict increase. Yet $H(0)=0$, $H(1)=1$ and $H(3/2)=5/4$. At $3/2$, indices $n\le0$ give the first term of the minimum at most $1$, and indices $n\ge1$ give the second term at most $1$. The index $0$ attains it.

Even **all rational squared fractions** leave a gap when no regularity is assumed. Set $K(x)=x$ for rational $x$ and $K(x)=x/2$ otherwise. Then $K(qx)=qK(x)$ for rational $q$. The phase-invariant response $K(P(z))$ lies between zero and $P(z)$ and passes this entire family. It fails at $P(z)=\sqrt2$. This discontinuous countermodel uses exact rationality as a predicate. Finite instruments are outside the claim.

The counterexamples are checked in `dyadic_double`, `dyadic_bounds`, `dyadic_gap`, `equal_insufficient`, `skew_scale`, `skew_rat_split` and `rational_insufficient`.

**One fixed unequal divider succeeds if order is added.** Retain full phase invariance and unit calibration. Supply $R(a,0)\le R(b,0)$ for $0\le a\le b$. Test the single squared fraction $1/3$ on **every nonnegative real input amplitude**, so that one input $a$ produces amplitudes $a/\sqrt3$ and $a\sqrt{2/3}$. This sets a finite menu of device settings. The input family is still infinite.

Put $w(x)=R(\sqrt{x},0)$ on $x\ge0$. The test gives $w(3x)=w(x)+w(2x)$, hence $w(0)=0$. Order now gives nonnegativity. The following steps explain why this one test succeeds where halving fails.

1. **Bound the ratio.** Any function satisfying the same recursion and nonnegative on $[a,3a]$, $a>0$, remains nonnegative for all $t\ge a$. Extend the upper limit by factors $3/2$ using the two children $t/3,2t/3$. For large inputs apply this to $w(3)t-w(t)$ on $[1,3]$. For $0<x\le1$, apply it to $3xw(t)-tw(x)$ on $[x,3x]$ and evaluate at $1$. Thus $g(x)=w(x)/x$ is bounded on the entire positive axis.
2. **Recover doubling.** Both $g$ and its increment $D(x)=g(2x)-g(x)$ satisfy $3f(3x)=f(x)+2f(2x)$. If $M=\sup D>0$, a parent within $\varepsilon/3$ of $M$ forces both children within $\varepsilon$. Iterating through $n$ levels gives some $u>0$ with $D(2^ju)>M/2$ for all $0\le j\le n$. The first $n$ increments sum to $g(2^nu)-g(u)>nM/2$, contradicting boundedness for sufficiently large $n$. Apply the same argument to $-g$. This gives $w(2x)=2w(x)$ and then $w(3x)=3w(x)$.
3. **Use both scales.** Call $r>0$ a scale if $w(rx)=rw(x)$ for every $x\ge0$. Scales are closed under products and inverses. If there were a gap $(1,b)$ without scales, let $L$ be the infimum of scales greater than $1$. Choose a scale $u$ with $1<u<bL$. Any smaller scale $v>1$ would put $u/v$ in the gap. Thus $u$ is least. Bracketing any scale $s>1$ by successive powers of $u$ shows $s$ must itself be a power of $u$. This would imply $2^n=3^m$ for positive integers, impossible by parity.
4. **Recover the response.** Scales approach $1$ from above. Integer powers of scales sufficiently close to $1$ reach inside every open positive interval. Each scale is calibrated since $w(1)=1$. If $w(x)\ne x$, a scale strictly between them contradicts monotonicity. Full phase invariance extends the result to all modes.

The dyadic detector has order and passes the half test, but fails the third test. The rationality detector passes the third test and lacks order. The argument establishes sufficiency for this specific unequal divider. A general classification of all fractions lies outside this result.

[Echo.FiniteMenu](../Echo/FiniteMenu.lean) checks this argument in `third_forces_half`, `small_scale`, `scale_between`, `forced`, `one_setting` and `one_iff`. The earlier `two_settings` uses both a half and a third. The final argument removes the half hypothesis. The controls `wrong_setting` and `no_order` verify both failures against the stated tests.

## Test 3 · One coupler, two occupied inputs

Retain full phase invariance, nonnegativity and calibration at $(1,0)$. Supply only an equal-gain sum and difference coupler tested on $(a,0)$ and $(0,b)$ for every real $a,b$. Its single fixed gain $k$ is initially unknown. Ask for

$$
R(k(a,b))+R(k(a,-b))=R(a,0)+R(0,b).
$$

A first attempt to use the blank input to infer halving missed a background term. A constant unit detector passes for **every** gain. Put $w(x)=R(\sqrt{x},0)$, $x,y\ge0$. The equation gives $2w(k^2(x+y))=w(x)+w(y)$. Comparing $(x,y)$ with $(x+y,0)$ makes $g(x)=w(x)-w(0)$ additive. If $g(x)<0$, a large enough integer $n$ gives $w(nx)=w(0)+ng(x)<0$. The squeeze from Test 1 now applies to $g$.

Thus the **entire solution family** is

$$
R(z)=d+(1-d)P(z),\qquad 0\le d\le1,\qquad d=1\ \text{or}\ k^2=1/2.
$$

The constraint on the gain follows by testing $(a,b)=(1,0)$, and substitution proves sufficiency. A separately silent blank forces $d=0$ and determines both $P$ and the gain magnitude. The sign remains free. This replaces a continuum of divider ratios with a continuum of coherent preparations plus full phase symmetry. No absolute minimality claim follows.

See `quadrature_iff` for the classification and `quadrature_square` for the zero-background case.

## What a detector reading leaves open

The calibrated raw response at $(2,0)$ is $4$ by `axis_square`. It cannot be a probability on all unnormalised inputs (`no_raw_probability`). On a unit-total preparation one may stipulate an exclusive random draw with probabilities equal to the output weights. The deterministic response equations contain no such draw, sampling independence, observed frequencies or record update. The construction also has a direct real-wave interpretation. It supplies no physical identification.

## Checks and boundaries

Use the repository's pinned Lean 4.19.0 and Mathlib environment to check `Echo/Carrier.lean` and then `Echo/FiniteMenu.lean`. The printed axiom lists for the headline theorems contain only `propext`, `Classical.choice` and `Quot.sound`. The supremum and rationality tests define mathematical countermodels. Both files prove exact equalities over real numbers. No stability under approximate balance, finite calibration scheme, noise model or inference from finitely many observed tests is asserted.
