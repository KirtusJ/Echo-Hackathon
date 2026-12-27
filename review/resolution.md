# A sharp bound for rounded correlations

The [finite precision challenge](probe.md) changes what the detector reports. The [Lean check](../Echo/Resolution.lean) starts at the scaled correlation magnitudes. It includes the discrete nearest-integer rule and both sides of its threshold.

## Checked statement

Take a positive even integer $L$ and $0\le v\le1$. Let $x,y\ge0$ satisfy $x^2+y^2=L^2$. Round $x$ to $A$ and $vy$ to $B$, in each case to the nearest integer with half-integers going to the even neighbor. Then

$$
\bigl(\text{every such pair gives }A+B\le L\bigr)
\quad\Longleftrightarrow\quad
(4L-1)v^2\le1.
$$

The definition `Nearest` uses the closed half-unit interval around the candidate and requires its index to be even at either endpoint. `exists_nearest` constructs a candidate. `Safe` quantifies over all candidates.

## Why the endpoint matters

Assume the right-hand inequality but suppose $A+B\ge L+1$. Both indices are at most $L$, so $1\le A\le L$. Put $j=A-1/2$. Then $x\ge j$ and $vy\ge L-j$. The key estimate in `rigid` is

$$
L^2-j^2\le(4L-1)(L-j)^2\le(4L-1)(vy)^2\le y^2=L^2-x^2.
$$

The first gap is $2L(L-j)(2(L-j)-1)\ge0$. Since $x\ge j>0$, equality holds throughout. Both readings are now exact lower ties and $A+B=L+1$. Both rounded indices must be even, contradicting the odd sum. See `below`.

Above the cutoff take $x=L-1/2$ and $y=\sqrt{L-1/4}$. The first reading ties upward to $L$ and the second strictly exceeds $1/2$. Hence $A+B>L$. See `above` and `sharp`.

## Translation and limits

For probability grid spacing $1/N$ with $N=4L$, use $x=L|c^2-s^2|$ and $y=2L|cs|$ for a unit dial. Every first-quadrant circle point arises by varying the doubled angle. Even integer translation and reflection preserve nearest-even rounding, so the probability cells scaled by $N$ become $L\pm A$ or $L\pm B$. The [sign-table criterion](finite-list.md) then gives the cutoff $(N-1)v^2\le1$. The formula concerns separate tables per angle.

The translation of cell probabilities, coverage by angles and extension to a dense finite-word family are mathematical steps in [the challenge report](probe.md). They are outside `Resolution.lean`. So are the numerical examples, finite gate errors and stochastic sampling. Lean 4.19.0 accepted all five printed dependency checks with only `propext`, `Classical.choice` and `Quot.sound`.
