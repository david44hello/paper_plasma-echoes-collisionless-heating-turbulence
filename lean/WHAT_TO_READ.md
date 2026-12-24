# What to read

This guide explains what the Lean files prove about *Plasma Echoes Suppress Collisionless Heating in Magnetized Turbulence* and where to look.

## The short version

1. All definitions that the main statements use are in one file, `PlasmaEchoes/Defs.lean`. Part I is the drift-kinetic Fourier–Hermite hierarchy, Part II the projected two-mode model.
2. The main statements are repeated in `PlasmaEchoesChallenge.lean`, after the definitions, with open proofs. The library proves them under the same names. To trust the compared statements, read this one file. Lean checks the rest. The rows of `CLAIM_MAP.tsv` with `no` in the last column are proved in the library only.
3. All parts of Theorems 3.1 to 3.4 are proved, except for three side remarks listed under "What is not here", and the equality in law in Theorem 3.3 (1) through its consequences for the covariances $C_+$, $C_-$ and $K$, and the statement on $f_{\rm coll}$ in Theorem 3.2 (3) for forcing on finitely many Hermite shells without upper flux. All these proved parts are compared: 50 statements. No result of others is assumed, and there is no custom axiom.
4. The theorems about the hierarchy are for solutions with three properties, and some theorems assume more. The next section lists this.

## The class of solutions

`Stationary` is a solution of the forced hierarchy whose second moments of each wavevector, at one time, are the same for all times $t \ge 0$. No other stationarity is asked. The hierarchy itself is the field `equation`, integrated in time, for almost every realization. Three fields fix the class of solutions, which the energy balance of Section 2 needs:

- `finite_energy`: the energy $\sum_k \langle |g_{m,k}|^2\rangle$ is finite on every Hermite shell. Here and in the bounds on the low-order energy, shell 0 does not carry the weight $1+\tau_{\rm eff}$ of a field response. The injected power and the perpendicular loss carry it;
- `flux_summable`: the sums over all modes that give the fluxes converge absolutely;
- `regular`: $\sum_p |p_\perp|^2 |\varphi_p|$ times the energy of each shell is finite in the mean, on bounded time intervals.

With them the E×B advection conserves this unweighted energy of each shell. This is proved (`tendsto_work`), not assumed. For rough potentials it can fail, so a condition of this kind is needed.

`Stationary.Forcing` describes the force where it matters (Theorems 3.2 (3) and 3.4): a function, in each mode square integrable over the time interval $[0,1]$ and the realizations, plus noise that is white in time, with the covariance $2Q\,\delta(t-t')$. The increments of the noise are independent of the past of the potential, the field and the force together, and $\sum_p |p_\perp|^2 |\varphi_p|$ is finite in the mean over $[0,1]$ also alone. A special case is a noise with independent increments that is independent of the whole flow, the initial state and the function together, with a solution that at each time depends only on these data and on the noise up to that time.

Some theorems assume more. For $\tau_{\rm eff} \ne 0$ the power balance and what follows from it (`power_balance`, `collisional_fraction`, `partition_identity`, `partition_limit` and `partition_limit_of_bounded`) also assume that $(\sum_p |p_\perp|^2 |\varphi_p|)^2\,(1 + \sum_k |g_{0,k}|^2)$ is finite in the mean over the time interval $[0,1]$. The comparison with the linear problem (`flute_linear` and `flute_no_echo`) also assumes that the total free energy at the chosen $k_\parallel$, the sum over all shells, is finite. `CLAIM_MAP.tsv` lists the conditions of each theorem.

`PassiveEvolution` is the class of the time-dependent theorem `column_evolution`: a passive solution, stationary or not, with the energy of each shell bounded on bounded time intervals.

## The main theorems

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 3.1 (1): polarization flux identities | `channel_add_channel`, `flux_eq_channel_sub` | `Polarization` |
| Theorem 3.1 (2): tail balance, reflection ratio, anomalous dissipation | `tail_balance`, `tail_balance_reflection`, `anomalous_dissipation` | `Tail` |
| Theorem 3.1 (3): velocity-space Onsager criterion | `onsager_criterion`, `anomaly_needs_roughness` | `Tail` |
| Theorem 3.2 (1), (2), (4): parity, triads, bandwidth barrier | `chiral_anticommutation`, `triad_split`, `triad_sectors`, `bandwidth_barrier` | `Triads` |
| Theorem 3.2 (3): a passive flute flow makes no echoes | `flute_no_conversion`, `flute_column`, `flute_linear`, `landau_unique`, `flute_no_echo`, `column_evolution`, `collisional_fraction` | `Flute`, `Landau`, `Evolution`, `Partition` |
| Theorem 3.2 (3): the pull-back in physical space | `pullback_landau`, `pullback_unitary`, `covariance_conjugate` | `Pullback` |
| Theorem 3.3 (1): closed equations at finite correlation time, unique $C_+$, $C_-$ and $K$ | `shapiroLoginov_closure`, `second_moments_unique` | `Closure` |
| Theorem 3.3 (2): white-noise limit and reduced operator | `kraichnan_finite`, `shapiroLoginov_finite`, `kraichnan_limit`, `echo_entries`, `kraichnan_iff_reduced`, `reduced_symmetric_posDef` | `KraichnanFinite` |
| Theorem 3.3 (3): closed form, kinetic equation, reflection, spectrum | `closedForm_solves`, `kineticDensity_unique`, `reflection_limit`, `spectrum_asymptotics` | `ClosedForm`, `Kinetic`, `Spectrum` |
| Theorem 3.3 (3c): solutions on all shells, uniform tails | `kraichnan_all_shells`, `tail_contraction`, `tail_envelope` | `Extras` |
| Theorem 3.3 (3c): heating law and suppression ratio | `heating_law`, `suppression_ratio`, `suppression_strong_echo`, `suppression_window`, `collisionalFraction_eq_one` | `Heating`, `Suppression`, `AllShells` |
| Theorem 3.3 (4): square identity, gap, frozen eddy, resolvent | `generator_sq`, `spectral_gap`, `frozen_covariance`, `resolvent`, `cross_eq_resolvent` | `Gap`, `Dirac`, `Resolvent` |
| Theorem 3.4: the free-energy partition | `power_balance`, `partition_identity`, `partition_limit`, `partition_limit_of_bounded` | `Partition` |

`CLAIM_MAP.tsv` lists every claim with its Lean name and its conditions.

## How the proof is organized

| Step | Main result | Files |
| --- | --- | --- |
| The perpendicular cut-off $\chi_\varepsilon(k) = \max(0, 1 - \varepsilon\lvert k_\perp\rvert)$ | the energy sum of the bracket with the cut-off is bounded uniformly in $\varepsilon$ and tends to zero | `Cutoff` |
| The budget of a shell | `shell_balance` | `Balance`, `Primitive` |
| The covariance of one mode with white noise | `mode_covariance` | `Noise` |
| Sums over the perpendicular modes of one column | `flute_column` | `Flute` |
| Uniqueness of the linear 1D covariance | `landau_unique` | `Landau` |
| The field response does no work | `tsum_response_eq_zero` | `Response` |
| Second moments of the two-mode system | `weighted_moment` | `Moments` |
| Energy method on square-summable matrices | `rotated_zero`, `triple_zero` | `Skew`, `Triple`, `Dirac` |
| Solutions on all shells and uniform tails | `kraichnan_all_shells`, `tail_contraction`, `tail_envelope` | `AllShells`, `Extras` |
| Half-line integrals and Laplace's method | `spectrum_asymptotics` | `HalfLine`, `Spectrum` |

## Where the Lean proof differs from the paper

1. **White noise without stochastic integrals.** Each process is shifted by the noise that is still to come, $X(t) = g(t) + W(1) - W(t)$. The shifted process is an integral in time, so the ordinary product rule holds, and the future noise is independent of the past. This gives the Itô term $2Q$.
2. **Theorem 3.2 (3).** The paper pulls the equation back along the flow. The Lean proof stays in Fourier space: a flute potential does not change $k_\parallel$, and the bracket does no work on the sum over $k_\perp$. No flow has to be constructed, and a flow that depends on the past of the noise is allowed. The pull-back is there as three separate theorems. `pullback_landau` assumes a differentiable solution, a potential that is differentiable in space, a force that is a function, and the trajectories of the drift velocity. `pullback_unitary` assumes an invertible measure-preserving map: the pull-back by it is unitary and keeps the trace. `covariance_conjugate` holds for every unitary. That the flow at each time is an invertible area-preserving map is an assumption, as in the paper.
3. **Theorem 3.3 (1).** The Shapiro–Loginov formula is not used as an input. The telegraph process enters through its values $+1$ and $-1$, its Markov property, and the independence of the noise from the past and the whole switching process. The stationary second moments, also those weighted with $\xi$, are part of `TwoMode`. The closed equations are derived from this random system.
4. **Theorem 3.3 (2).** The convergence is proved with an energy estimate and the invertibility of the limit operator, without an expansion in the correlation time.
5. **Theorem 3.3 (3).** The uniqueness of the integrable solution uses convolution with test functions.

6. **Theorem 3.3 (3c).** The heating law uses polynomial moment bounds that are uniform in $\nu$, and an estimate of the difference from the collisionless solution. The stretched-exponential envelope of the paper is proved, too (`tail_envelope`), but this proof does not need it.

The statements themselves differ from the print in the conditions that [AUDIT_NOTES.md](AUDIT_NOTES.md) lists, and in the points under "What is not here".

## What is not here

- That stationary solutions exist for a given force is not claimed in the paper and not proved here. `example_tail`, `example_onsager` and `example_partition` are explicit solutions. They show only that the hypotheses of Theorem 3.1, and those of the identity of Theorem 3.4 at finite $\nu$, can hold together.
- The equality in law of $(\hat g_+, \hat g_-, \xi)$ and its conjugate exchange in Theorem 3.3 (1) is not formalized. Its consequences for the covariances $C_+$, $C_-$ and $K$ are part of `shapiroLoginov_closure`. Nothing is said about the other second moments: the two branches without $\xi$, one branch with $\xi$, and products without a conjugate.
- The statement on $f_{\rm coll}$ in Theorem 3.2 (3) (`collisional_fraction`) is proved for forcing on finitely many Hermite shells and without flux at $m\to\infty$, not for every white-in-time force.
- That $U Q U^\dagger$ differs from $Q$ in general (Theorem 3.2 (3)), and the side remarks on indirect echoes in Theorem 3.2 (2) and (4), are not formalized. No theorem uses them.
- The simulations of the paper and its remarks are not formalized.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
