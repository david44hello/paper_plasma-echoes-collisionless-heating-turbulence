# Plasma Echoes Suppress Collisionless Heating in Magnetized Turbulence

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/MEBNE.LQHTI  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25567464  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25456573

## Abstract

How weakly collisional magnetized plasmas dissipate turbulent free energy into ion versus electron heat as collisionality nu -> 0+ is governed by the competition between linear Landau phase mixing and nonlinear stochastic plasma echoes (anti-phase-mixing). Starting from the forced three-dimensional magnetized drift-kinetic E x B Fourier-Hermite hierarchy, we establish a unified analytical and numerical framework for echo-induced fluidization and the collisionless dissipation anomaly. First, building on the finite-order Hermite polarization decomposition of Schekochihin et al. (2016), we prove an explicit velocity-space Onsager roughness criterion: under bounded low-order free energy (including k_parallel = 0 modes) and vanishing upper-Hermite boundary flux, any uniform bound sum_k |k_parallel| <|g_{m,k}|^2> <= C m^{-alpha} with alpha > 1/2 as nu -> 0+ forbids anomalous velocity-space dissipation. Second, expressing parallel-sign-dependent E x B coupling via the Hermite parity operator P = (-1)^m (PS + SP = 0), we isolate the q_parallel = 0 flute-to-kinetic channel, prove via L^2-trace invariance a passive two-dimensional flute no-echo theorem for perpendicular-integrated Hermite covariances under flow-independent white-in-time forcing -- separating perpendicular cascade drainage from genuine echo reflection -- and establish a single-hop parallel-bandwidth barrier for |k_parallel| > K_{parallel,phi}. Third, for an explicitly projected two-mode (+/- k_0) sign-flipping stochastic reduction with arbitrary correlation time tau_c and wave-sweeping frequency omega_p, we derive and solve the closed finite-tau_c Shapiro-Loginov covariance equations alongside their Kraichnan (tau_c -> 0) and frozen-eddy (tau_c -> infinity) limits. At nu = 0 and positive uniform drainage gamma_perp > 0, we obtain the exact closed-form velocity-space Kraichnan covariance solution, proving a constant asymptotic reflection ratio R_infinity = D_flip / [gamma_perp + D_flip + sqrt(gamma_perp (gamma_perp + 2 D_flip))], a stretched-exponential spectrum E_m^(0) ~ (Q_0 / (2 omega_0)) sqrt(1 + 2 D_flip / gamma_perp) exp(lambda^2 / 8) m^{-1/2} exp(-lambda sqrt(m)) with lambda = 2 sqrt(gamma_perp (gamma_perp + 2 D_flip)) / omega_0, and -- via uniform-in-nu stretched-exponential tail contraction -- a Touchard-polynomial O(nu) collisional heating law for every positive integer p, with suppression ratio (1 + 2 D_flip / gamma_perp)^{-1} for Lenard-Bernstein collisions (p = 1) and an exact finite-sum ratio scaling as a^{-1} as a := 1 + 2 D_flip / gamma_perp -> infinity (and a^{-p} in the intermediate weak-drainage window gamma_perp << D_flip << omega_0^2 / gamma_perp). In the frozen limit, PS + SP = 0 yields (S + i gamma_1 P)^2 = S^2 - gamma_1^2 I; numerically, in the weak-drainage regime gamma_perp << gamma_1, omega_0, the reduced model exhibits a pronounced non-monotonic tau_c echo-resonance dip and operator-resolvent wave-sweeping detuning. Finally, we state a conditional free-energy partition identity linking echo reflection to ion-electron heating and confront the theory with 185 master-equation covariance records (183 distinct parameter tuples), 113 primary three-dimensional Fourier-Hermite simulations, and 30 independent Strang-splitting Crank-Nicolson CPU/GPU cross-checks.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence/tree/main/lean (50 theorems, checked with lake comparator using nanoda 0.4.32). All parts of Theorems 3.1, 3.2, 3.3, and 3.4 are proved under their stated hypotheses, using only Lean's three standard axioms and no result from the literature, with these exceptions: the equality in law in Theorem 3.3(1) is formalized for the covariances C and K only, and three side remarks in Theorem 3.2 are not formalized (that U(t) Q_mn U(t)^† differs from Q_mn in general, and the indirect echoes in parts (2) and (4)). In Theorem 3.2(3) the pullback is formalized for differentiable solutions and a force that is a function, and white-in-time forcing is treated directly in Fourier space. The statement on f_coll there is proved for forcing on finitely many Hermite shells and without flux at m → ∞. The existence of a stationary solution for a given force is a hypothesis, as in the text. Remark 3.5 and the numerical results are not formalized. The file lean/CLAIM_MAP.tsv lists every compared theorem with its conditions.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000219&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_plasma-echoes-collisionless-heating-turbulence/

## Contents

- `paper/plasma_echoes_collisionless_heating_turbulence_v2.pdf`: the paper (v2, 23 pages).
- `paper/plasma_echoes_collisionless_heating_turbulence_v2.tex`: its LaTeX source.
- `paper/fig1_exact_theory.pdf, paper/fig2_gpu_physics.pdf, paper/fig3_selfcons_twospecies.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- The replay archive (data and analysis programs) stays with version 1 on Zenodo: https://doi.org/10.5281/zenodo.25456574 .
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence/blob/main/timestamps/v1/SHA256SUMS.txt) (7 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 16:07:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:42:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981402** (`2026-12-24 06:27:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
