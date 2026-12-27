# G3–G4 · Pilot return and the hidden direction

**Author check.** [First/Pilot.lean](../First/Pilot.lean) uses exact real pairs in sine, cosine order. The pilot, modal data, index type, frequencies and angular step are supplied. The launch direction is $(0,1)$. No frequency commensurability is assumed.

**Autonomy.** `step_add`, `reversible` and `iterate_step` prove the group law, inverse and fixed-step iteration. In the auxiliary variable $s$, `autonomous_ode` gives $u'=v$, $v'=-u$ and angular velocity $\omega_i v$ for each mode. The strongest challenge was a hidden external schedule. The component equations need only the current state. But `conjugate` shows that rotating each mode back by $-\omega_i u$ leaves constant data. The evolution supplies neither the initial spectrum nor its spatial interpretation.

**Return test.** A nonzero pilot returns with all modes after $n$ steps exactly when $nh=2\pi k$ for an integer $k$ (`discrete_return_iff`). At $s=\pi$ the launch modes and $u$ agree with their initial values, while $v=-1$. Dropping $v$ permits a deterministic transition on the entire projected launch orbit exactly for $h\in\pi\mathbb Z$ (`projected_step_iff`). At $s=\pi/4$ and $3\pi/4$ the same $u$ and all the same modes give next squared readings 1 and 0 after $h=\pi/4$ (`no_visible_predictor`). History or a different encoding may preserve direction.

**Clock limit.** On $[0,\pi/2]$ each reading $u^2\in[0,1]$ occurs exactly once (`unique_phase`). Its derivative $2\sin s\cos s$ vanishes at both endpoints. Assigning one second to the unit reading is a premise. The later return establishes no physical bounce, regular density at zero, persistent observer, or floating-point trajectory fidelity.

**Replay.** From `round3`, run `lake env lean First/Pilot.lean` with the pinned dependencies. The local Lean 4.19.0 build passed at 20:44:34 UTC. Each of the 17 declarations checked by `#print axioms` uses only `propext`, `Classical.choice` and `Quot.sound`.
