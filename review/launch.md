# Two launches on one passive line

**[Issue 6](https://github.com/KirtusJ/Echo-Hackathon/issues/6) holds under its added assumptions.** A fixed, zero-excitation linear contraction must act on the span of the permitted input pulses. At each allowed frame origin it must reproduce the same shifted response on one output line for arbitrary signed input pairs. Energy is the sum of pair norms squared over all frames. An extra port cannot subtract excess energy. [Delays.codedLaunch](../Echo/Delays.lean) specifies a single scheduled launch and survives this challenge.

Put $N=2^n$ and $u_j=i^{\operatorname{popcount}(j)}$ on the window, zero elsewhere. The response to a unit pulse is $u/\sqrt N$. For $0<k<N$ let

$$
R(k)=\sum_{j=0}^{N-k-1}\overline{u_{j+k}}u_j.
$$

For odd $k$ the real and imaginary coordinates sum to an odd number. For even $k=2m$, grouping the even and odd indices using $u_{2j}=u_j$ and $u_{2j+1}=iu_j$ doubles the depth-$n-1$ correlation at $m$. Thus $|R(k)|\ge 2^{\nu_2(k)}$. Launching $1$ and $p$ gives energy $2+2\operatorname{Re}(pR(k))/N$. One of $p=\pm1,\pm i$ always exceeds energy two. The two-column squared singular values are $1\pm |R(k)|/N$. Separation by at least $N$ is necessary and sufficient for an isometry on the allowed pulse subspace, since disjoint supports preserve orthogonality. This imposes no general rate limit on switched or differently coded systems.

## Error floor

For $n>0$ and $k=N/2$, $R(k)=-ik$. The later pulse $+i$ gives energy three and $-i$ gives one. Denote the two ideal constructive columns by $h,g$ and actual columns by $x,y$. If each column error in signed waveform norm is at most $\epsilon$, then $\sqrt3\le\|x+y\|+2\epsilon\le\sqrt2+2\epsilon$. Hence $\epsilon\ge(\sqrt3-\sqrt2)/2$.

**Causal refinement.** If $y$ vanishes before $k$, the early part of $h+y$ has energy $1/2$. Its late part differs by at most $\epsilon$ from the corresponding part of $h+g$, whose norm is $\sqrt{5/2}$. Therefore

$$
1/2+\max(0,\sqrt{5/2}-\epsilon)^2\le\|h+y\|^2\le(\sqrt2+\epsilon)^2 .
$$

Squaring out the positive branch gives $\epsilon\ge\sqrt{5/2}-\sqrt2\approx0.16692527$. The other branch already exceeds this floor. Sharpness is open here.

Run `python -B review/launch.py` with Python 3.10+. [The regression](launch.py) counts phase pairs by integer bit masks at all 8,178 overlapping positive lags through depth 12. It checks the real Gram blocks, direct four-phase superpositions through depth seven, both half-window timelines at every positive depth tested, and rational brackets for both error floors. [Receipt](launch.json). The general argument above is by hand.
