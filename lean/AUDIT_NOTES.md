# Notes on scope

## Results of others

None is assumed. The theorems have no hypothesis that stands for a published result, and the library declares no axiom. The Shapiro–Loginov formula and the white-noise limit are proved in the form in which they are used.

## The conditions of the theorems

1. **The class of solutions.** Three fields of `Stationary` fix it: `finite_energy`, `flux_summable` and `regular`. The energy balance of Section 2 of the paper needs them. Every potential with finitely many modes that is bounded uniformly in time and realization satisfies the last one.
2. **Theorem 3.2 (3).** `flute_linear` and `flute_no_echo` are for $\nu > 0$, $\mu_\perp = 0$, $k_\parallel \ne 0$ and a finite total free energy at the given $k_\parallel$. The last condition holds as soon as the force acts on finitely many shells and no flux escapes upwards (`summable_slice`).
3. **Theorem 3.2 (3), the equation of the column sums.** `flute_column` is the stationary form, with perpendicular loss. `column_evolution` is the equation in time at $\mu_\perp = 0$, integrated over $[0, T]$, for solutions that need not be stationary.
4. **Theorem 3.2 (3), the pull-back.** `pullback_landau` is for a differentiable solution, a potential that is differentiable in space, a force that is a function, and the trajectories of the drift velocity in the plane. `pullback_unitary` is for an invertible measure-preserving map. That the flow at each time is such a map is an assumption, as in the paper, and no theorem derives it from `IsFlow`. White noise is treated directly, without the pull-back.
5. **Theorem 3.4.** The sum $\sum_p |p_\perp|^2|\varphi_p|$ is finite in the mean, alone on $[0,1]$ and times the energy of each shell on bounded time intervals. The function part of the force is in each mode square integrable over the time interval $[0,1]$ and the realizations, and on each forced shell the sum of the injected power converges. With a field response ($\tau_{\rm eff} > 0$) the average of $(\sum_p |p_\perp|^2|\varphi_p|)^2(1 + \sum_k|g_{0,k}|^2)$ is finite. Then the sum of $\varphi_k^* N_k[\varphi, g_0]$ converges absolutely, and it is zero.
6. **Theorem 3.3.** `Admissible` means $\omega_0 > 0$, $\gamma_\perp \ge 0$, $\nu \ge 0$, $\gamma_\perp + \nu > 0$, $p \ge 1$, $Q_0 > 0$, $M \ge 1$, and $M \ge 2$ if $\gamma_\perp = 0$. `TwoMode` is a solution with stationary second moments and finite energy. That such solutions exist is an assumption in the paper, too. The uniqueness of the two branch covariances $C_+$ and $C_-$ and of the weighted cross-covariance $K$ is proved, not assumed (`second_moments_unique`). Nothing is said about the other second moments: the two branches without $\xi$, one branch with $\xi$, and products without a conjugate.

## Conventions

- A wavevector is a triple of integers `(n_x, n_y, n_z)`. `kpar` is zero exactly when `n_z = 0`.
- The potential is prescribed (`tau = 0`) or fixed by quasineutrality (`tau k > 0` for all `k`), as in the paper.
- White noise enters through its time integral `W`. Only its increments are used: independent of the past, mean zero, covariance $2(u-t)Q$. Gaussian noise is a special case.
- Covariances are entrywise functions `ℕ → ℕ → ℂ`. Only the entries of $Q$ that are diagonal in $k$ enter, because the other ones do not contribute to the statements.
- `injection` is the power of the force: $\mathrm{Re}\,Q_{nn}$ from the noise and $\mathrm{Re}\,\langle g^* f\rangle$ from the function, averaged over one unit of time, with the weight $1+\tau_{\rm eff}$ on shell 0. It is not defined by the dissipation. That both agree is the theorem `power_balance`.
- `mMin` is 0 without a field response and 1 with it.
- The channels `channel` are sums in $[0, \infty]$ over $k_\parallel \ne 0$. The reflection ratio is a quotient of real numbers, and the theorems with the form $\Gamma^+(1-R)$ assume finite channels and $\Gamma^+ > 0$. In `reflection_limit` the channels are finite numbers, and no sign is assumed. In `flute_no_echo` the channels are finite by the finite energy, and the ratios are compared where the forward channel is positive.
- "Whenever the limits exist" is written as an equivalence: one side converges to a number exactly when the other side does.
- `Ladder.M` is the number of shells of a truncation, `⊤` for all shells. The rate `r` is $1/\tau_c$, and `r = 0` is the frozen eddy, that is $\tau_c = \infty$.
- `KineticEquation` is the equation in the sense of distributions, tested with smooth functions of compact support.
- `InResolvent` says that $H - z$ is a bijection from its maximal domain in $\ell^2$ onto $\ell^2$ with a bounded inverse.

## The hypotheses can hold together

`example_tail` is an explicit steady solution, forced on shell 0 only, with positive flux, collisional heating and perpendicular loss. `example_onsager` is a family for all $\nu > 0$ that satisfies the roughness bound. `example_partition` satisfies all hypotheses of the identity of Theorem 3.4 at finite $\nu$ without a field response, and its bracket is not zero. These examples have a function force. A solution with noise is named in the comment of `Stationary.Forcing`, it is not formalized.

## Lean's default values

- An integral of a function that is not integrable is `0`, and so is a sum that does not converge. The convergence of the sums that carry the claims is part of the conclusions (`tail_balance`, `anomalous_dissipation`, `onsager_criterion`, `flute_column`, `power_balance`, `heating_law`). The averages of products exist because of `finite_energy`.
- `ENNReal.toReal` of infinity is `0`. It is applied to channels that are finite by hypothesis or by `flux_eq_channel_sub`.
- A quotient with denominator `0` is `0`. The fractions in `partition_identity` and `partition_limit` are for $P_{\rm inj} > 0$, as in the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
