# Can the first 36 hops identify three dimensions?

**The entire ordered signal record admits a line model.** A single launch and the six port labels agree through hop 37 after a fixed relabelling of locations. An observer given the underlying coordinates, a global distance oracle or the ability to relaunch elsewhere has other ways to distinguish the models.

## Two graphs and one observation rule

On the cubic graph take the steps $+x,+y,+z,-x,-y,-z$. On the integers take the corresponding jumps $1,75,5625,-1,-75,-5625$. Each jump costs one tick. Start with six incoming ones at zero and silence elsewhere. Each outgoing port receives one third of the incoming sum minus the opposite input, then travels in its labelled direction. The observer reads all six signed arrivals at every location reached by a walk of the given length. The proposed coordinate dictionary is

$$
\pi(x,y,z)=x+75y+5625z.
$$

This rival has deliberately long jumps. It is a graph on a line, with no requirement of nearest-neighbour transport in the ordinary integer coordinate. Its graph ball of radius $r$ contains at least $2r+1$ integers and at most $11250r+1$. Its growth is linear while the cubic graph has cubic growth. Treating the labels as known orthogonal physical axes would assume away the rival.

## Where the observations first differ

| Observation | First difference | Reason |
|---|---|---|
| Ambient graph distances among sites in the sampled ball | Radius 20 | The pair $(20,0,0),(-20,0,0)$ is 40 steps apart in the cube. On the line a 75 jump followed by 35 unit steps backwards covers 40 in 36 ticks. This shorter path can leave the sampled ball. |
| Distinct sites and induced labelled adjacency | Radius 38 | The quotient first identifies different endpoints. There are four double images at addresses $38,-38,2850,-2850$. |
| Overall signed sum or squared port norm | Never in exact arithmetic | Each graph preserves both. |
| Signed sum at the launch site | Hop 76 | The line value exceeds the cubic value by $912/3^{76}$. |

The shortest nonzero relation has Manhattan length 76. A bounded enumeration finds exactly the two signed pairs $\pm(75,-1,0)$ and $\pm(0,75,-1)$ at this length. Any two possible displacements with the same address and combined length below 76 must be identical. Consequently, a displacement of length at most 38 cannot be shortened. This gives ambient distance agreement for every pair in the radius-19 ball. For the pair at radius 20, any alternative to the 40-step displacement costs at least $76-40=36$.

Within radius 37, even testing an extra directed edge between two candidate sites costs at most $37+1+37=75$, so the induced graph still agrees. The Lean theorem `Probe.induced` checks this for an arbitrary zero or unit displacement. Its axiom report contains only propext, Classical.choice and Quot.sound. `Probe.collision` checks the witness $(38,0,0),(-37,1,0)$ without axioms.

## What the executable compared

The [Lean probe](Probe.lean) imports only Std and uses integers with common denominator $3^n$ at hop $n$. It evolves the line directly from its six strides, keeping every possible endpoint even under cancellation. The cube uses the independent two-step port recurrence from the [cubic audit](../review/volume.md). The line evolution never calls the coordinate dictionary.

At each hop the comparison sums the cube fans componentwise over equal addresses. This operation commutes with the update because scattering is linear and each translation intertwines with $\pi$. Before any collision it simply renames locations. The test checks all 438,751 addresses from −219375 to 219375, including absence of stored fans outside the reachable set. Farther locations are silent by the maximum jump and the 38-hop limit. The cube sweep uses Manhattan distance and parity, which exclude all other sites by finite propagation. The code also checks the cardinality of each parity domain and both exact invariants. A local negative control relabels a small positive z arrival as negative z at hop 36, keeping both its signed sum and power. Componentwise comparison detects the change.

Through hop 36 the test compared 1,978,242 signed port entries inside the parity domains, including their exact zeros. At hop 38 the cubic domain has 39,559 candidate sites against 39,555 on the line. Each double image combines scaled traces 3 and 114 into 117. The comparison after summation still passes. A one-to-one matching of locations has failed.

## Recovering the first return discrepancy

Let $A$ denote either symmetric adjacency operator. The scaled trace from the launch is $P_n(A)\delta_0$, where $P_0=6$, $P_1=3X$ and $P_{n+2}=XP_{n+1}-9P_n$. The executable checks the following polynomial identity coefficient by coefficient for every $0\le n\le38$.

$$
3P_{2n}(X)=P_n(X)^2-18\cdot9^n.
$$

By symmetry, the origin entry of $P_n(A)^2$ equals the squared norm of the trace field. This gives every even origin return through hop 76 from 38 steps of propagation. The executable cross-checks against direct returns through hop 38. All odd returns vanish since every step reverses parity. At hop 38 the merged traces change the squared trace sum by $4\cdot2\cdot3\cdot114=2736$, producing a difference of 912 in the scaled return at 76. The squared trace sum differs from the conserved sum of squared individual ports.

## Replay

Use Lean 4.19.0 from the round4 directory with an existing build folder.

```text
lean -j1 -c build/ProbeFinal.c postmortem/Probe.lean
leanc -O1 -o build/ProbeFinal.exe build/ProbeFinal.c
./build/ProbeFinal.exe > build/replay.csv
```

The intermediate C comes from Lean. Check the executable exit status before comparing [Probe.csv](Probe.csv) with the replay. Each row lists the direct hop and, separately, its doubled return hop. The return columns have denominator $3^{2n}$. The integer sweep, coefficient checks and mutation test are executable evidence. Only the stated geometric lemmas are kernel-checked theorems here. This experiment compares two exact mathematical models. It does not inspect the encoded movie or turn a camera projection into evidence of spatial dimension.
