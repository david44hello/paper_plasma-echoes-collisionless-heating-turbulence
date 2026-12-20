# Cryptographic Timestamp Proof — paper_plasma-echoes-collisionless-heating-turbulence (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_plasma-echoes-collisionless-heating-turbulence (v1)`
- **Proof Package Generated:** `2026-12-20 16:07:29 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `de3e1abe33ebe964ec254d1283f1856b05e27908c55c726d101350bdf0179681`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 16:07:27 UTC** (signed by DigiCert, serial `0xA518333450335156AD1AD085FFA374EF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 16:07 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `plasma_echoes_collisionless_heating_turbulence_v1.pdf` | 965,511 | `bc31a654da26739bdece8af7073efef28fcfd2ff8c13d16769f32aedff7da772` |
| `plasma_echoes_collisionless_heating_turbulence_v1.tex` | 111,044 | `91ba23a5452f36b6d5a5d03440df74b82203431ca79f04f82bbdf870376df6f9` |
| `fig1_exact_theory.pdf` | 62,272 | `43dec4e3932c2881a5418e28232a0812fe18e34aa86639c31f83a4e099190fa1` |
| `fig2_gpu_physics.pdf` | 62,995 | `3037388bd795511a46efcfb475d4b9b8cbe4e0680dbf7ec2e90ed0a4bbc2c35c` |
| `fig3_selfcons_twospecies.pdf` | 59,275 | `9785706660b3d96fead15e0bea2eacfe848e943fad31029574f79d4892648729` |
| `plasma_echoes_collisionless_heating_turbulence_v1_source.zip` | 155,625 | `51338ba9a8e80db66d23f767c03bd88c1db7d42268d8e2b0c7f2bac12c282ec3` |
| `companion_archive.tar.gz` | 1,119,701 | `5921806da50068dea50389f86554d0f6ade1ab6fa843339886baff5cf3955a50` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `de3e1abe33ebe964ec254d1283f1856b05e27908c55c726d101350bdf0179681`) at **`2026-12-20 16:07:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `plasma_echoes_collisionless_heating_turbulence_v1.pdf.tsr` certifies `plasma_echoes_collisionless_heating_turbulence_v1.pdf` (SHA-256 `bc31a654da26739bdece8af7073efef28fcfd2ff8c13d16769f32aedff7da772`) at **`2026-12-20 16:07:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `de3e1abe33ebe964ec254d1283f1856b05e27908c55c726d101350bdf0179681`) — **Pending Bitcoin confirmation — submitted 2026-12-20 16:07 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `plasma_echoes_collisionless_heating_turbulence_v1.pdf.ots` certifies `plasma_echoes_collisionless_heating_turbulence_v1.pdf` (SHA-256 `bc31a654da26739bdece8af7073efef28fcfd2ff8c13d16769f32aedff7da772`) — **Pending Bitcoin confirmation — submitted 2026-12-20 16:07 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25456574
- **GitHub:** https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25456574`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence/tree/v1`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `plasma_echoes_collisionless_heating_turbulence_v1.pdf` and `plasma_echoes_collisionless_heating_turbulence_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
