# ECHO · A third of the power, one exclusive click?

E-01 · Limits review. This exposed AI check addresses one proposed bridge in the [commission](commission.md). [Echo.Clicks](../Echo/Clicks.lean) imports the actual divider used in [Echo.Dials](../Echo/Dials.lean). Only the power calculation follows from the instrument. All sampling statements below introduce an external stream of independent fair bits.

## A finite budget fails

On input $((1,0),0)$, `play .third` has output powers $1/3$ and $2/3$ by `powers`. Both ports carry a signal. The deterministic equations have not chosen an exclusive event.

Assume a deterministic selector reads exactly $k$ independent fair bits. If it assigns $a$ strings to the first port, the probability is $a/2^k$. Exact agreement would give $3a=2^k$, impossible since the prime $3$ does not divide $2$. A strategy that stops after at most $k$ queries can be padded by ignoring the remaining suffix at an early leaf. Its output is still a function on the uniformly weighted $k$-bit strings. The definition `padded` makes this reduction explicit. The proofs are `not_dyadic`, `no_fixed` and `no_bounded`. They concern this randomness source and exact equality. They allow approximation and do not exclude other randomness sources.

## Conditional rejection sampler

Read consecutive pairs. Choose the first port on `00`, the other on `01` or `10`, and continue on `11`. A cutoff after $m$ pairs allows an unresolved result. `agrees_on_prefix` verifies that the suffix cannot affect the decision. The checked code averages the actual selector over all length-$m$ pair prefixes, with weight $1/4$ at each branch. For $r_m=(1/4)^m$, `accounting` and `masses` give

| First | Other | Unresolved |
|---|---|---|
| $(1-r_m)/3$ | $2(1-r_m)/3$ | $r_m$ |

The residual is positive at every finite cutoff, including $1$ at $m=0$. It tends to zero. For any real payoff on these three results, the limiting average is one third of the first payoff plus two thirds of the other. The only stream unresolved at every cutoff is all ones. The checks are `pending_positive`, `residual_limit`, `limiting_payoff`, `unresolved` and `unique_exception`. These are finite-prefix identities and limits. Under the additional infinite fair-bit model, termination has probability one. It has no finite worst-case bit bound.

## What a return must preserve

The prefixes `01` and `10` with identical tails already select the same port. The click alone has no left inverse recovering both inputs. A reversible implementation on unknown inputs must preserve their distinction somewhere in its complete output. This follows from `click_alone_loses_input`, `no_click_inverse` and `no_merge`. A stored copy can be uncomputed if the distinguishing input is retained. Resetting a known blank is compatible with these statements. Recovering the initial wave alone does not demonstrate recovery of the external stream, sampler state and records.

No click postulate, supply of fair bits or reversible implementation of the unbounded sampler is derived. No physical measurement claim follows.
