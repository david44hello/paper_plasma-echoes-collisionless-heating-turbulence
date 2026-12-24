# Cryptographic Timestamp Proof — paper_plasma-echoes-collisionless-heating-turbulence (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_plasma-echoes-collisionless-heating-turbulence (v2)`
- **Proof Package Generated:** `2026-12-24 05:42:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `9f45301aae97d0bc456f01d3d99b2218aeec1142f7cf6cda6352f90a0b8ed1c3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 05:42:17 UTC** (signed by DigiCert, serial `0x9C289BF112F27C340A0CA955E9313366`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 05:42 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `plasma_echoes_collisionless_heating_turbulence_v2.pdf` | 1,003,797 | `5a9d52aa81427dc428e08141e0783319c60e8bfffe287be96354c57c477a36c4` |
| `plasma_echoes_collisionless_heating_turbulence_v2.tex` | 113,965 | `81b01f6265243d85a4164b09cecfd0df152abf574eca45e80c295b02fc9cbd37` |
| `plasma_echoes_collisionless_heating_turbulence_v2_source.zip` | 156,535 | `31574db630fddceb74f0cba1469afd9e64c491a34172300501984e0e325a4a3a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `9f45301aae97d0bc456f01d3d99b2218aeec1142f7cf6cda6352f90a0b8ed1c3`) at **`2026-12-24 05:42:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `plasma_echoes_collisionless_heating_turbulence_v2.pdf.tsr` certifies `plasma_echoes_collisionless_heating_turbulence_v2.pdf` (SHA-256 `5a9d52aa81427dc428e08141e0783319c60e8bfffe287be96354c57c477a36c4`) at **`2026-12-24 05:42:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `9f45301aae97d0bc456f01d3d99b2218aeec1142f7cf6cda6352f90a0b8ed1c3`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `plasma_echoes_collisionless_heating_turbulence_v2.pdf.ots` certifies `plasma_echoes_collisionless_heating_turbulence_v2.pdf` (SHA-256 `5a9d52aa81427dc428e08141e0783319c60e8bfffe287be96354c57c477a36c4`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25567464
- **GitHub:** https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25567464`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_plasma-echoes-collisionless-heating-turbulence`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `plasma_echoes_collisionless_heating_turbulence_v2.pdf` and `plasma_echoes_collisionless_heating_turbulence_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
