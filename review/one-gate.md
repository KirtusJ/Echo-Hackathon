# One balanced mixer with a silent blank

The final reader challenge asked whether the one-third setting was essential to the detector proof. The two readings of “equal splitting” use different input families. A single occupied input cannot fix the response, even with order. Allowing the second input to range over a full quadrature axis changes the conclusion.

## Exact test

The [Lean module](../Echo/OneGate.lean) uses one common real-valued port response $F$. Assume nonnegativity, $F(1,0)=1$, $F(0,0)=0$, weak order on the nonnegative real axis, and $F(-b,a)=F(a,b)$. Let $r=1/\sqrt2$. Require the balance

$$
F(r(z+v))+F(r(z-v))=F(z)+F(v)
$$

for every $z=(a,b)$ and $v=(0,c)$, including zero. These conditions hold exactly for $F(a,b)=a^2+b^2$. The gain and the ability to prepare the specified continuum of coherent inputs are assumptions.

## Why it works

1. A blank second input gives $2F(rz)=F(z)$. Eliminate the gain in the general test. For $a=0$, the tick transports the resulting equation to the real axis. Write $f(x)=F(x,0)$. Then

   $$f(b+c)+f(b-c)=2f(b)+2f(c).$$

2. The case $b=0$ gives evenness. Taking $b=nx$ and $c=x$ gives a second-order recurrence whose solution is $f(nx)=n^2f(x)$. Calibration fixes integer inputs. Clearing the denominator of a rational then gives $f(q)=q^2$.
3. On the nonnegative axis, $\sqrt{f(x)}$ is nondecreasing and fixes every rational. A strict gap between it and $x$ would contain a rational, contradicting order. Evenness handles negative inputs.
4. [The mixed-term argument](../Echo/Coherence.lean) now applies unchanged. Conversely, expanding the two squares verifies balance. The decisive statements are `ports`, `nat_scale`, `rational`, `ordered_square`, `axis` and `one_gate`.

## Negative controls

* `constant_control` shows that $F=1$ passes every remaining condition if silence is removed. A separate blank-input conservation test at amplitude zero forces silence because it says $F(0)=2F(0)$. Even the half setting supplies this condition in `half_and_mix`.
* `dyadic_control` shows the [ordered equal-split counterexample](carrier.md) fails the two-input test. For example, take $z=(0,1)$ and $v=(0,1/2)$. The input readings sum to $5/4$. The output intensities are $9/8$ and $1/8$, whose readings sum to $19/16$.

The [one-third theorem](../Echo/FiniteMenu.lean) still fixes the ordered axis response without two occupied inputs. The result here changes the resources needed for calibration. It says nothing about removing the one-third gate from the control and approximation arguments. No finite calibration schedule, exclusive event or physical identification follows.

Lean 4.19.0 accepted the module. All nine printed dependency reports list only `propext`, `Classical.choice` and `Quot.sound`. The numerical dyadic example is a hand substitution. The formal control proves failure of the balance identity by contradiction.
