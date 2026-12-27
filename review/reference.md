# What certifies a signed echo?

The [timing attack](stream.md) returns $(4,-3)$ for a $(3,4)$ launch, with every detail port dark. Starting one sample late inside the cycle gives $L(a,b)=(b,-a)=J^{-1}(a,b)$ because $J$ shifts backwards. Translating the whole stream can also expose broken frame boundaries. Rotating each frame separately leaves even that check silent.

## Limits of a test

[Reference.lean](../Echo/Reference.lean) models deterministic, terminating decision trees. A query returns an answer and a residual state. For a common transformation $T$, require

$$q(x)=(a,y)\quad\Longrightarrow\quad q(Tx)=(a,Ty).$$

A commuting processor, invariant reading and commuting update for each answer suffice. Power and the ordinary real mixers have these symmetries for common $J$. Each branch then sees the same answer and faces a transformed residual input. Induction gives identical transcripts, stopping point and verdict. This covers arbitrary registers, common $L$, and by repetition the common sign flip. No such protocol on a mode recognizes equality to a specified nonzero target for every input. Raw clocked samples and unsynchronized envelope boundaries can supply extra observations outside this class.

## Cost of an operational check

Supply a known second signal $z$ aligned to the launch and held clear of the suspected fault. A single balanced mixer gives difference power $\|x-z\|^2/2$. This vanishes exactly at signed equality. With $x=Lz$ the power is $\|z\|^2$, hence 25 in the example. All detail ports still require their own zero checks.

For full recovery split the unknown $x=(a,b)$ and an independently prepared reference $p=(c,d)$ against two blanks. Compare the first arms in a balanced mixer. Turn the second reference arm by $J$ before the second comparison. The four output powers give two signed differences

$$y=(ac+bd,bc-ad).$$

Thus a clocked unit input $(1,0)$ reads both coordinates directly. For any known nonzero $p$, decode by multiplying $y$ by $p$ in the carrier algebra and dividing by its power. A shared tick of both inputs leaves $y$ unchanged.

This terminal test consumes the return in four power readings. It uses exact intensities, four balanced mixers and a supplied phase standard. It assumes no copies of an unknown input and promises no intact output after detection. The inverse theorem concerns the signal before this additional test.
