# What is in the device?

ECHO is a fictional one-site register model. A finite experiment has $N=2^n$ temporal modes. One mode has two real quadratures. A tree has one source and $N-1$ additional input ports. Time slots, synchronization, storage and port controls are resources. No assertion identifies them with space. The normalized filters below use the mathematical unit $(1,0)$. The film uses $(3,4)$ to expose both signs. The restrictions on realizable coefficients do not allow an arbitrary real to enter as a hidden instruction.

## The fixed repertoire

* On a selected arm apply $J(a,b)=(-b,a)$. Two ticks give a sign. An addressed switch can permute or select slots.
* At a selected fork apply $M(c,s)(x,y)=(cx+sy,sx-cy)$ with $c^2+s^2=1$. The fixed repertoire installs exactly $H=M(1/\sqrt2,1/\sqrt2)$ and $B=M(1/\sqrt3,\sqrt{2/3})$. Independent repetition, switching and blank storage are supplied. A clock that forces only an algebraic complex structure does not itself supply a selectable quarter turn. We specialize to the period-four carrier here.
* Tests of a common nonnegative response range over real prepared amplitudes. This is an ideal law on the signal domain. It cannot be established from a finite list of preparations. Read the exact [test specification](../Echo/Kit.lean). Individual random clicks have no rule in this dynamics.

Two layers of claims need separate names. **Finite** refers to an actual word of fixed controls in this ideal signal machine. **Closure** refers to limits of finite words. The intermediate continuum of tunable real reflections is a tool for proving claims about the closure. No physical noise guarantee, practical convergence rate or finite precision theorem is supplied.

## How a tunable preparation works

[Device](../Echo/Device.lean) checks $H$, a right tick, $M(c,s)$, another right tick and $H$ on $(z,0)$. The output is $((c+is)z,0)$ in complex notation. An unoccupied branch can be reused. [Control](../Echo/Control.lean) recursively chooses power radii of two target subtrees. When both vanish choose the identity direction. Otherwise divide each radius by their joint radius. At the leaves choose phase loops. These $N-1$ real forks and $N$ phase dials prepare any unit vector on the $N$ leaves. This is a construction with arbitrary dial values. A single tree cannot realize all transformations on its full input. A left-subtree detail input can never excite any right-subtree leaf. Exchanging the two subtrees beforehand violates that wiring zero.

[Projection](../Echo/Projection.lean) proves that reversing a preparation of $x$ with test input $y$ routes exactly $\sum_j\overline{x_j}y_j$ to the root, and all other outputs carry the residual power. For unit states the return weight reaches one exactly when the inputs differ by one common phase. Product and sum are defined on real pairs.

## Where the continuum enters

Write $\phi=\arccos(1/\sqrt3)$. Precomposing $B$ with a sign gives a real rotation by $\phi$. For $\alpha=2\phi$ one has $\cos\alpha=-1/3$. Put $A_n=3^n\cos(n\alpha)$. Then $A_0=1$, $A_1=-1$, and $A_{n+2}=-2A_{n+1}-9A_n$. Hence $A_n\equiv-1\pmod3$ for $n>0$, excluding a full period. The standard additive subgroup density theorem gives integer multiples approaching every direction, simultaneously in cosine and sine. [Dense](../Echo/Dense.lean) and [Dials](../Echo/Dials.lean) construct both signs of the rotation, as well as a reflection by precomposing the rotation with a sign. A negative integer here is implemented by conjugation, not a request to move backwards through time.

[Closure](../Echo/Closure.lean) lifts convergence through the entire finite preparation tree. For a fixed ideal template the same sequence of finite controls works for every probe input, with pointwise convergence of the root weights. The preparable family in a fixed finite dimension is countable when all instructions come from a finite menu. A continuum of exact finite outputs would contradict this simple cardinality bound.

## A falsified shortcut

The $(4,3)/5$ proposal is an **ideal comparator**. It does not belong to the exact fixed repertoire. For an exact test take four copies of $B$ interleaved with signs. The two analyser directions have $c=-7/9$, $s=\mp 4\sqrt2/9$. Matching the setting signs as in [FiniteTest](../Echo/FiniteTest.lean), unit overlap gives

$$
S=(34+112\sqrt2)/81>2.
$$

For every positive real record overlap there exists a finite pair of opposite rotations giving a strict violation. The proof takes a neighborhood of a strict inequality and uses density. The record is supplied with the preparation. This does not prove that an arbitrary prescribed record overlap can itself be made exactly by those gates. If the overlap is zero, every fixed choice in this rotation family has a common table. The table can depend on the chosen angles.

Compare [Bouland and Aaronson](https://arxiv.org/abs/1310.6718v4) on generation with a fixed beam splitter and [Rytter and Andersen](https://arxiv.org/abs/2612.35526) on architectural restrictions. These are scope checks. Neither is invoked to certify ECHO's finite tree or to turn global intensities into physical detection events.
