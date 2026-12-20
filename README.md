# Plasma Echoes Suppress Collisionless Heating in Magnetized Turbulence

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (December 20, 2026 UTC)  
**Preprint:** [Zenodo (`v1`): 10.5281/zenodo.25456574](https://doi.org/10.5281/zenodo.25456574) · [Latest version (Zenodo): 10.5281/zenodo.25456573](https://doi.org/10.5281/zenodo.25456573)  
**GitHub release tag:** [`v1`](https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence/tree/v1) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence/tree/main/timestamps)

[Read the v1 paper](paper/plasma_echoes_collisionless_heating_turbulence_v1.pdf) · [v1 LaTeX source](paper/plasma_echoes_collisionless_heating_turbulence_v1.tex)

## Summary

Starting from the forced three-dimensional magnetized drift-kinetic `E × B` Fourier–Hermite hierarchy, this paper proves an explicit velocity-space Onsager roughness criterion forbidding anomalous collisionless dissipation for parallel-wavenumber-weighted Hermite decay steeper than `m⁻¹/²`, establishes a chiral parity anti-commutation identity (`PS + SP = 0`), a passive two-dimensional flute no-echo theorem separating perpendicular cascade drainage from genuine echo reflection, and a single-hop parallel-bandwidth barrier, and derives exact closed finite-correlation-time Shapiro–Loginov covariance equations alongside the exact `ν = 0` continuum Kraichnan solution, asymptotic reflection ratio `R_∞`, and Touchard-polynomial `O(ν)` heating suppression law. The theory is confronted with 185 master-equation covariance records, 113 primary three-dimensional Fourier–Hermite simulations, and 30 independent Strang-splitting Crank–Nicolson CPU/GPU cross-checks.

## Companion Code and Data Archive

The companion simulation and verification archive (`plasma_echoes_collisionless_heating_turbulence_v1_archive.tar.gz`) is hosted separately alongside the preprint on Zenodo.

## Contents

- `paper/plasma_echoes_collisionless_heating_turbulence_v1.pdf` — Preprint PDF (`v1`, 23 pages; MD5 `13214e0aecf6f1083255534716b83d13`)
- `paper/plasma_echoes_collisionless_heating_turbulence_v1.tex` — Standalone LaTeX source (MD5 `2afb858ce12685f87634186e7d89d56a`)
- `paper/fig1_exact_theory.pdf`, `paper/fig2_gpu_physics.pdf`, `paper/fig3_selfcons_twospecies.pdf` — Figure PDFs for standalone compilation
- `CITATION.cff` — Citation metadata
- `SHA256SUMS` — SHA-256 checksums for the `v1` release files

## Copyright

Copyright © 2026 Dave Goel. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (7 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 16:07:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
