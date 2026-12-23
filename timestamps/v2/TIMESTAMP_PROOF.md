# Cryptographic Timestamp Proof — paper_zhang-dense-orbit-conjecture (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_zhang-dense-orbit-conjecture (v2)`
- **Proof Package Generated:** `2026-12-23 09:10:49 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `97a4067ea39788a0468f177d95de66ee88d4a853813cbb83d33a6397a35c6b6b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 09:10:47 UTC** (signed by DigiCert, serial `0xAC20DC480F8FB82F926955B9FBB1CF1C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 09:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `zhang_dense_orbit_conjecture_v2_frozen.pdf` | 741,346 | `f7eae521fcf4df26724c7a6d6408b0785249a7e87ff73fefcde4758eaeab00d5` |
| `zhang_dense_orbit_conjecture_v2.tex` | 74,919 | `f1ae9830fbd7736a7ba28f803ca82a3e11c7dc976d5e89f7ae79c37a4a9fcd82` |
| `zhang_dense_orbit_conjecture_v2_source.zip` | 130,309 | `e3c65f12aeb3ca9e2f377fdf2d4329a5d27fc6fd010fa776c989196c23836760` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `97a4067ea39788a0468f177d95de66ee88d4a853813cbb83d33a6397a35c6b6b`) at **`2026-12-23 09:10:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `zhang_dense_orbit_conjecture_v2_frozen.pdf.tsr` certifies `zhang_dense_orbit_conjecture_v2_frozen.pdf` (SHA-256 `f7eae521fcf4df26724c7a6d6408b0785249a7e87ff73fefcde4758eaeab00d5`) at **`2026-12-23 09:10:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `97a4067ea39788a0468f177d95de66ee88d4a853813cbb83d33a6397a35c6b6b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `zhang_dense_orbit_conjecture_v2_frozen.pdf.ots` certifies `zhang_dense_orbit_conjecture_v2_frozen.pdf` (SHA-256 `f7eae521fcf4df26724c7a6d6408b0785249a7e87ff73fefcde4758eaeab00d5`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25558851
- **GitHub:** https://github.com/david44hello/paper_zhang-dense-orbit-conjecture/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25558851`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_zhang-dense-orbit-conjecture/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_zhang-dense-orbit-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_zhang-dense-orbit-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `zhang_dense_orbit_conjecture_v2_frozen.pdf` and `zhang_dense_orbit_conjecture_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
