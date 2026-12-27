# Can a perfect return leave a record?

**A record of the input cannot survive universal exact return under the stated product rule.** A flag that the operation happened can survive. My opening challenge was to test an orthogonal alphabet, a single known preparation and a third coherent input. The [Lean proof](../Echo/Recorder.lean) keeps these cases separate.

## What is required

Use finite real signal and register vectors. One fixed inner-product-preserving device $U$ starts with a unit ready vector $b$. Exact return with a retained tag means

$$
U(x\otimes b)=x\otimes p_x,\qquad (x\otimes p)_{ij}=x_i p_j.
$$

This demands signed restoration, a product output, and the same preparation of the register for every input. Correlated outputs with correct signal intensities alone do not satisfy this test. The register includes the systems claimed to retain the record.

For unit inputs the returned tags have unit norm. Taking the real inner product of two outputs gives $\langle x,y\rangle(1-\langle p_x,p_y\rangle)=0$. Whenever the input overlap is nonzero, the tags coincide. For orthogonal inputs the balanced sum $z=(x+y)/\sqrt2$ has nonzero overlap with each. Restoring all three forces the same tag. Thus all unit signals share one record if the device works universally. See `overlapping` and `universal`.

Real signal coordinates may pack both quadratures. A real inner product then sees only the real part of the Hermitian overlap. For example, a unit signal and its quarter-turn have zero real overlap. If the device commutes with a lifted quarter-turn acting on the signal alone, `shifted_overlap` also tests the missing component. The register here is real. A general complex tensor composition or a rule restoring only an equivalence class of phases would require a separate argument.

## A quantitative test

For desired unit tags $p,q$ with overlap $v$, let $\epsilon_x$ be the Euclidean distance of the entire actual output from $x\otimes p$, and similarly for $y$. By expanding the difference of two inner products, `tradeoff` gives

$$
\epsilon_x+\epsilon_y\ \ge\ |\langle x,y\rangle|(1-v).
$$

Suppose $x,y$ are orthogonal and restored exactly with these tags. Inner product preservation fixes the output on $z$. For any unit $t$ its squared distance from $z\otimes t$ is $2-\langle p+q,t\rangle$. Hence

$$
\min_{\lVert t\rVert=1}\lVert U(z\otimes b)-z\otimes t\rVert^2=2-\sqrt{2+2v}.
$$

Normalize $p+q$ to attain this bound. If the sum vanishes choose $p$ itself. Orthogonal tags give $2-\sqrt2$. See `superposition_bound`, `attained` and `sharp_orthogonal`. The error is a joint amplitude distance. It is neither a click probability nor the dark-port energy $(1-v)/2$.

Combining `cutoff` with the [fixed-setting analysis](bell.md), for the same $v\ge0$ the common sign distribution exists exactly when this minimum squared error is at least $2-\sqrt{7/2}$. That threshold depends on the selected analysers.

## Counterexamples to stronger readings

* `code_exception` marks two distinct orthogonal address modes by a controlled exchange. Both inputs return with different tags. `unmark` reverses that exchange on every signal using access to the register. The tag returns to its ready state.
* `constant_tag` changes the initial flag for every signal. A successful echo of one known seed cannot establish universality or show that the flag carries input information.
* [Path-only recombination](../Echo/Records.lean) leaves the tags alone. Its dark port vanishes exactly for equal tags. An inverse controlling the register can instead erase the correlation.

The eleven printed axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. No individual event was sampled. Assigning a stochastic outcome or a persistent observer remains an additional rule.
