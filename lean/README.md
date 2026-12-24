<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000219](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000219&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_plasma-echoes-collisionless-heating-turbulence/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Plasma Echoes Suppress Collisionless Heating in Magnetized Turbulence

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence).

This folder proves all parts of the four theorems of the paper, the equality in law in Theorem 3.3 (1) through its consequences for the covariances $C_+$, $C_-$ and $K$, the statement on $f_{\rm coll}$ in Theorem 3.2 (3) for forcing on finitely many Hermite shells without upper flux, and without three side remarks that [WHAT_TO_READ.md](WHAT_TO_READ.md) lists at its end. The subject is the forced drift-kinetic hierarchy for Fourier–Hermite coefficients $g_{m,k}$ in a strong magnetic field, and a projected two-mode model with telegraph noise.

- **Theorem 3.1.** The solutions here are statistically stationary, $\nu \ge 0$, and no shell above $M_F$ is forced. Where the parallel-weighted energies of adjacent shells are finite, the Hermite flux splits into a forward and a backward channel. If no flux escapes at $m \to \infty$ and the channels are finite with $\Gamma^+ > 0$, the collisional heating and the perpendicular dissipation above a shell $m$ add up to $\Gamma^+(1-R)$, for every $m$ that is not below a forced shell, with $m \ge 1$ unless $\tau = 0$. If no flux escapes, the low-order energy stays bounded and the free energy is too smooth in velocity space ($\sum_k|k_\parallel|\langle|g_{m,k}|^2\rangle\le Cm^{-\alpha}$ with $\alpha>1/2$, uniformly in $\nu$), the collisional heating vanishes as $\nu \to 0^+$.
- **Theorem 3.2.** The parity operator anticommutes with phase mixing. For absolutely convergent brackets, triads whose $k_\parallel$ changes sign exchange the two channels. For $\tau=0$, $\mu_\perp=0$, $\nu>0$, $k_\parallel\ne0$, a white-in-time force with finite perpendicular trace and finite free energy at $k_\parallel$, a passive flute flow of any strength produces no echoes. Above the parallel bandwidth of the potential there is no direct echo.
- **Theorem 3.3.** The covariances $C_\pm$ of the two branches and the weighted cross-covariance $K$ of the two-mode model satisfy closed equations at every correlation time, for solutions of finite energy with stationary second moments, also those weighted with the telegraph noise, for white noises that are uncorrelated between the two branches, and for the constants $\omega_0,Q_0>0$, $\gamma_\perp,\nu\ge0$, $\gamma_\perp+\nu>0$, $p\ge1$, $M\ge1$, and $M\ge2$ if $\gamma_\perp=0$. In the white-noise limit, for $\gamma_\perp>0$, $D_{\rm flip}\ge0$ and on all shells, the collisionless solution has a closed form, with a constant reflection ratio at large $m$, a stretched-exponential spectrum, and a collisional heating of first order in $\nu$ as $\nu \to 0^+$ at fixed $\gamma_\perp > 0$, with an explicit coefficient. Echoes lower this coefficient by an exact ratio. A frozen eddy with $\gamma_1>0$ opens a spectral gap.
- **Theorem 3.4.** If no shell above $M_F$ is forced and no flux escapes, if the force is a function plus white noise with convergent injection sums, and for $\tau \ne 0$ if one more moment of the potential is finite (see "What is assumed"), then the injected power is the sum of the collisional heating and the perpendicular dissipation. If it is positive and the channels are finite with $\Gamma^+>0$, the resulting formula for the ratio holds at finite $\nu$, and in the limit $\nu \to 0^+$ if the heating of the low shells is a vanishing part of the injected power.

**What is assumed.** No result of others and no custom axiom. The theorems about the hierarchy are for solutions with three properties: finite energy $\sum_k\langle|g_{m,k}|^2\rangle$ on every Hermite shell, absolutely convergent flux sums, and $\sum_p |p_\perp|^2|\varphi_p|$ times the energy of each shell finite in the mean on bounded time intervals. Where noise acts, $\sum_p |p_\perp|^2|\varphi_p|$ is also finite in the mean alone. For $\tau \ne 0$ the power balance and what follows from it (Theorem 3.4 and the collisional fraction in Theorem 3.2 (3)) also assume that $(\sum_p |p_\perp|^2|\varphi_p|)^2\,(1+\sum_k|g_{0,k}|^2)$ is finite in the mean over the time interval $[0,1]$. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the conditions of each theorem, and [AUDIT_NOTES.md](AUDIT_NOTES.md) explains them.

All proofs use only Lean's three standard axioms. The one file with open proofs is `PlasmaEchoesChallenge.lean`. It states the compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line must be `PASS Build, source scan and mapped declaration audit.` The script scans the sources, builds the library and `PlasmaEchoesSolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `PlasmaEchoesChallenge`. The comparator checks that file separately.

The library depends on Mathlib only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
