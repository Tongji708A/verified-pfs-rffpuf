# Verified PFS-RFFPUF: Cryptanalysis of RFF-PUF Allied Cross-Domain Drone AKE (arXiv:2512.21827v1), Ephemeral X25519 Dual-Slot Ratchet Repair & Lean 4 Formalization [Preliminary Work]

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


[![Lean CI](https://github.com/Tongji708A/verified-pfs-rffpuf/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-pfs-rffpuf/actions/workflows/lean_action_ci.yml)

> [!WARNING]
> **Preliminary Work Status Notice**: This repository hosts **preliminary academic research work** (December 2026), including an **unrefereed preliminary working manuscript** ([`paper/PFS-RFFPUF-Preliminary-Draft.pdf`](paper/PFS-RFFPUF-Preliminary-Draft.pdf)), reproducible native C11 256-bit Curve25519/Ed25519 + `BCH(15,5,7)` PUF cryptanalysis and benchmark code ([`experiments/pfs_rffpuf_eval.c`](experiments/pfs_rffpuf_eval.c)), and mechanized Lean 4.31.0 formal proofs ([`VerifiedPFSRFFPUF/`](VerifiedPFSRFFPUF)). All theoretical analyses, protocol specifications, and empirical measurements represent ongoing preliminary research that has **not yet undergone peer review** and may be revised in subsequent versions.

> [!NOTE]
> **Mandatory Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, protocol designs, any applicable patent rights, and academic credit for external baseline constructions analyzed in this repository—specifically *Securing Cross-Domain Internet of Drones: An RFF-PUF Allied Authenticated Key Exchange Protocol With Over-the-Air Enrollment* ([arXiv:2512.21827v1](https://arxiv.org/abs/2512.21827)) by Xuanyu Chen, Yue Zheng, Junqing Zhang, Guanxiong Shen, and Chip-Hong Chang—belong **exclusively to their respective original authors and rightsholders**. This repository is an independent, non-commercial academic effort provided strictly **"AS IS"**, without warranty of any kind, express or implied, for academic research and educational verification only; it claims no ownership, endorsement, affiliation, or license over any external work, and is not intended for production unmanned-aerial deployment without independent safety and security review.

---

## Preliminary Working Paper & Reproducible Artifacts

- **Preliminary Manuscript PDF**: [**`paper/PFS-RFFPUF-Preliminary-Draft.pdf`**](paper/PFS-RFFPUF-Preliminary-Draft.pdf) — *Ephemeral ECDHE and Dual-Slot Ratcheted Drone Authentication via Hash-OTP Chain and Preamble-Overshadowing Cryptanalysis* by Hao Xu (College of Electronic and Information Engineering, Tongji University, December 2026, Preliminary Working Draft).
- **LaTeX Source & Vector Figures**: [`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib), [`paper/figures/fig_pfs_rffpuf_eval.pdf`](paper/figures/fig_pfs_rffpuf_eval.pdf).
- **Self-Contained Native C11 `RFFPUF-IoD` Cryptanalysis & `PFS-RFFPUF` X25519 + Ed25519 + `BCH(15,5,7)` Suite**: [`experiments/pfs_rffpuf_eval.c`](experiments/pfs_rffpuf_eval.c) and [`experiments/benchmark_results.json`](experiments/benchmark_results.json) (compiled via `clang 22.1.4 -O3 -std=c11`).
- **Zero-`sorry` Lean 4.31.0 Formalization**: [`VerifiedPFSRFFPUF/`](VerifiedPFSRFFPUF) (`28` machine-checked declarations pinned to `Lean 4.31.0` + `mathlib v4.31.0`, audited in [`VerifiedPFSRFFPUF/Audit/Axioms.lean`](VerifiedPFSRFFPUF/Audit/Axioms.lean)).

---

## What Problems Were Identified in `arXiv:2512.21827v1` (`RFFPUF-IoD`) & How We Improved Them in `PFS-RFFPUF`

While mechanizing the OTA Enrollment (`Fig. 5`), `D2D MAKE` (`Fig. 6a/b`), `D2G MAKE` (`Fig. 7a/b`), and ProVerif RFFI verification claims of `RFFPUF-IoD` ([arXiv:2512.21827v1](https://arxiv.org/abs/2512.21827)), we identified **four structural protocol and physical-layer breakdowns**, and constructed **`PFS-RFFPUF`** (*Ephemeral X25519, `BCH(15,5,7)` RAM-Only PUF & Dual-Slot Self-Healing Drone AKE*) to fix all four:

1. **`ATK-1` — Complete Perfect Forward Secrecy (PFS) & Post-Compromise Security (PCS) Collapse Across All Historical and Future Sessions (Refutes Section III-B Req. 3, Section VI-B5, Table I `PFS = ✓` & ProVerif Claim `11-12`)**:
   - **Problem in `RFFPUF-IoD`**: During OTA Enrollment (`Fig. 5`), initial secrets `s_BG^(0)` are encrypted under the `GSS`'s **static long-term public key `pk_G`**. In every subsequent `D2D` or `D2G` MAKE round `t`, although fresh PUF challenges `C*_BA^(t)` are evaluated, the fresh PUF-derived root `s*_BA^(t)` is transmitted over the air OTP-masked solely by `H(s_BA^(t-1), 2)` (`X*_B = s*_BA XOR H(s_BA, 2)` and `X*_A = C*_AB XOR H(s_BA, 1)`, zero ephemeral Diffie–Hellman!). Compromising `sk_G` decrypts `E_BG^(0)`, derives `s_BA^(0) = H(s_BG^(0), ID_A)`, and inductively unrolls **`10,000/10,000` (`100.0%`, `1000/1000` 10-session chains, `Adv^PFS = 1.000`)** historical session keys in `3T` hashes and `2T` XORs without touching any PUF. Capturing one intermediate state `s_BA^(t_0)` likewise compromises **`1000/1000` (`100.0%`)** of all future sessions forever.
   - **Improvement in `PFS-RFFPUF`**: Establishes **ephemeral X25519 ECDHE** (`g^(a b)`) in both OTA Enrollment and every 2-pass `D2D`/`D2G` MAKE session with immediate scalar zeroization, protecting **`100.0%` (`0/1000` leak)** of past sessions under full `(sk_G, sk_CS, drone)` compromise and healing leaked ratchet keys in `1` round.

2. **`ATK-2` — Single-Packet `M_2`-Drop Permanent Desynchronization DoS, Honest `D2G` + Late-Joiner Self-Bricking & Published `Fig. 7(b)` `X_AG` XOR Bug (Refutes Section VI-B3 & Table I `DoS Resistance = ✓`)**:
   - **Problem in `RFFPUF-IoD`**: (a) In `Figs. 6(a)/(b)` and `7(a)/(b)`, the responder overwrites its sole challenge `C_BA <- C*_BA` upon sending `M_2`; dropping `1` `M_2` packet leaves the initiator on `C_old` and responder on `C_new != C_old`, permanently bricking **`1000/1000` (`100.0%`)** of links. (b) Running one honest `D2G` session rotates `s_BG` at `GSS`; when a late-joining Drone `C` subsequently enrolls (`2`-message `C <-> GSS`, never notifying `B`), **`1000/1000` (`100.0%`)** of honest `C <-> B` D2D handshakes fail. (c) Published `Fig. 7(b)` (`D2G_A_1205.pdf`, `GSS` box line 6) computes `s*_AG = X_AG XOR H(s'_AG, 1)` (XORing database `X_AG` instead of wire `X*_A`), yielding **`0/1000` (`0.0%`)** honest `D2G-A` completion.
   - **Improvement in `PFS-RFFPUF`**: Issues stateless `64`-byte `GSS` **Domain Tokens** `Tok_{i,G}` (`O(1)` storage vs. `O(N)` per-peer tables, **`1000/1000 = 100.0%` late-joiner multi-peer D2D success**) and maintains a **dual-slot `(K_prev, K_curr)` atomic ratchet** that automatically resynchronizes **`1,000/1,000` (`0/1000` DoS)** links after `M_2` loss in **`0.229 ms`** (`10.4×` faster than `2.38 ms`).

3. **`ATK-3` — Unsigned Enrollment Preamble-Overshadowing Takeover Stealing All Peer `s_BA` Secrets & ProVerif RFFI Destructor Unsoundness (Refutes Section V-B, Section VI-B1 & Section VI-C)**:
   - **Problem in `RFFPUF-IoD`**: Real open-set RFFI classifies only the synchronized RF preamble independently of the digital payload (Section II-B & Section V-A, `89%–97%` accuracy = `3%–11%` error), yet Enrollment `M_1 = <ID_A, n_A, E_AG>` carries zero cryptographic authenticator from `A`. Overshadowing the payload after `A`'s genuine preamble (or triggering one RFFI false accept) injects `(n_adv, Enc(s_adv, pk_G))`, causing `GSS` to return `X_BA = s_BA XOR H(s_adv XOR n_adv, ID_B)` and leaking **`s_BA` for every existing drone `B` in `1000/1000` (`100.0%`)** trials (allowing direct RFFI-free D2D impersonation!). ProVerif missed this because `RFFI(P(payload, Ex_A(nonce, ID_A))) = (payload, nonce, ID_A)` modeled preamble classification as an ideal payload-binding signature.
   - **Improvement in `PFS-RFFPUF`**: Pairs physical-layer RFFI with **PUF-reconstructed Ed25519 signatures** over `(ID_G, ID_A, n_A, epk_A)` verified under `CS`-issued `Cert_A`, blocking **`100.0%` (`0/1000` accepted)** of overshadowed payloads even when `RFFI = pass`.

4. **`ATK-4` — Uncorrected Raw-PUF SHA-256 Avalanche Under Realistic Flight Drift (Refutes Section VII-B Practicality)**:
   - **Problem in `RFFPUF-IoD`**: Feeding raw 256-bit PUF outputs directly into SHA-256 drops honest D2D success from `100.0%` (`0%` BER) to **`6.20%` at `0.5%` BER**, **`0.60%` at `1.0%` BER**, and **`0.00%` at `>= 1.5%` BER**.
   - **Improvement in `PFS-RFFPUF`**: Stabilizes `28 × 15`-bit internal PUF blocks via **`BCH(15, 5, 7)` (`d_min = 7`, correcting `t = 3` bit flips/block = `84` flips)** using `35 B` of public syndromes (zero raw secret in flash!), sustaining **`100.00%` at `0.5%` BER**, **`99.80%` at `1.0%` BER**, and **`99.80%` at `1.5%` BER**.

---

## What We Accomplished & Native C11 Benchmark Summary

| Metric / Configuration | Baseline `RFFPUF-IoD` (`arXiv:2512.21827v1`) | Proposed `PFS-RFFPUF` |
|---|---:|---:|
| `ATK-1a` `sk_G` Leak Past `10,000` Session Keys (PFS) | `10,000/10,000` (`100.0%` broken, `Adv=1`) | `0/1000` (`0.0%`, ephemeral X25519) |
| `ATK-1b` State Capture All Future Sessions (PCS) | `1000/1000` (`100.0%` broken) | `0/1000` (`0.0%`, fresh X25519 heal) |
| `ATK-2a` `1`-Packet `M_2` Drop Permanent DoS | `1000/1000` (`100.0%` permanent DoS) | `0/1000` (`0.0%`, `(K_prev, K_curr)` ratchet) |
| `ATK-2b` / `2c` Late-Joiner D2D & `Fig. 7(b)` `D2G-A` | `0/1000` & `0/1000` (`0.0%` honest success) | **`1000/1000` (`100.0%` order-independent)** |
| `ATK-3` Preamble-Overshadowing All-Peer `s_BA` Theft | `1000/1000` (`100.0%` stolen) | `0/1000` (`0.0%`, PUF Ed25519 + `Cert_A`) |
| `ATK-4` Honest D2D Success (`0.5%` / `1.0%` / `1.5%` BER) | `6.2%` / `0.6%` / `0.0%` | **`100.0%` / `99.8%` / `99.8%`** |
| Single-Core C11 Runtime (Enroll / Token D2D / Fast Ratchet) | `2.380 ms` (Table III MAKE sum) | **`0.909 ms` / `1.046 ms` / `0.229 ms` (`10.4×↑`)** |

### Lean 4.31.0 Mechanized Declaration Map (`28` Zero-`sorry` Theorems)

| Module Focus | Key Declarations | File |
|---|---|---|
| Inductive hash-OTP chain forward-secrecy collapse under `GSS` `sk_G` compromise (`10,000/10,000` past session keys, `Adv^PFS = 1`) and post-compromise future-session collapse after physical capture | `otp_mask_inversion_recovers_challenge_and_next_root`, `single_round_session_key_recovered_without_puf`, `enroll_static_pkc_compromise_exposes_initial_d2d_root`, `inductive_forward_unrolling_compromises_all_sessions`, `skG_compromise_recovers_every_historical_session_key`, `mid_chain_physical_capture_destroys_post_compromise_security`, `d2g_make_identical_otp_chain_pfs_collapse` | [`HashOTPChainPFSCollapse.lean`](VerifiedPFSRFFPUF/HashOTPChainPFSCollapse.lean) |
| `1`-packet `M_2` drop permanent desynchronization DoS, honest `D2G` + late-joiner multi-peer self-bricking, published `Fig. 7(b)` `X_AG` XOR bug (`0%` honest `D2G-A`), and `O(N^2)` swarm storage | `dropped_m2_leaves_split_brain_challenge_state`, `split_brain_root_divergence_causes_permanent_dos`, `two_generals_single_slot_update_impossibility`, `d2g_rotation_diverges_from_stale_peer_challenge`, `late_joiner_enrollment_after_d2g_self_bricks_d2d`, `published_fig7b_d2gA_xor_database_bug_always_fails`, `per_pair_d2d_storage_scales_quadratically_across_swarm` | [`SinglePacketDesyncAndMultiPeerBrick.lean`](VerifiedPFSRFFPUF/SinglePacketDesyncAndMultiPeerBrick.lean) |
| Preamble-only RFFI payload overshadowing stealing `s_BA` for every peer in domain, ProVerif symbolic RFFI destructor unsoundness, raw-PUF bit-flip avalanche, and `BCH(15,5,7)` `t = 3` unique decoding | `preamble_only_rffi_ignores_payload_substitution`, `overshadowed_enrollment_steals_every_existing_peer_secret`, `stolen_sBA_forges_full_d2d_make_without_rffi`, `proverif_rffi_destructor_unsoundly_binds_payload`, `rffi_nonzero_false_accept_compounds_over_k_attempts`, `single_puf_bit_flip_mutates_uncorrected_xor_input`, `bch_t3_bounded_distance_uniqueness` | [`EnrollmentOvershadowAndPUFAvalanche.lean`](VerifiedPFSRFFPUF/EnrollmentOvershadowAndPUFAvalanche.lean) |
| `PFS-RFFPUF` ephemeral X25519 forward & post-compromise secrecy, dual-slot `(K_prev, K_curr)` `100%` self-healing after `M_2` loss, signed OTA enrollment overshadow rejection, and `O(1)` domain tokens | `ephemeral_x25519_commutativity_and_key_agreement`, `ephemeral_ecdhe_preserves_pfs_under_skG_and_drone_compromise`, `fresh_ephemeral_dh_restores_post_compromise_security`, `dual_slot_atomic_ratchet_recovers_from_dropped_m2`, `dual_slot_atomic_ratchet_advances_on_delivered_m2`, `signed_enrollment_payload_blocks_preamble_overshadowing`, `stateless_domain_token_enables_order_independent_late_joiner_d2d` | [`EphemeralECDHEAndDualSlotRepair.lean`](VerifiedPFSRFFPUF/EphemeralECDHEAndDualSlotRepair.lean) |

---

## Open Problems Encountered During Verification & Our Solutions

1. **Achieving Two-Message (`1-RTT`) Symmetric Ratchet Speed Without `1`-Packet Desynchronization DoS ([`SinglePacketDesyncAndMultiPeerBrick.lean`](VerifiedPFSRFFPUF/SinglePacketDesyncAndMultiPeerBrick.lean) & [`EphemeralECDHEAndDualSlotRepair.lean`](VerifiedPFSRFFPUF/EphemeralECDHEAndDualSlotRepair.lean))**:
   - **Open Problem During Verification**: Any 2-message protocol storing only a single mutable key/challenge slot necessarily splits when `M_2` is lost after the responder commits (`two_generals_single_slot_update_impossibility`).
   - **Our Solution**: Retain a `64`-byte dual-slot window `(K_prev, K_curr)` where the responder shifts `K_prev <- K_act` upon transmitting `M_2`. We proved in `dual_slot_atomic_ratchet_recovers_from_dropped_m2` that when `M_2` drops, the initiator's next `M_1` matches `K_prev` and atomically resynchronizes both drones in `0.229 ms` (`1,000/1,000` C11 recovery).
2. **Soundly Combining Analog RFFI Screening With Cryptographic Payload Integrity ([`EnrollmentOvershadowAndPUFAvalanche.lean`](VerifiedPFSRFFPUF/EnrollmentOvershadowAndPUFAvalanche.lean))**:
   - **Open Problem During Verification**: `RFFPUF-IoD`'s ProVerif model treated preamble-only RF classification as a payload-binding constructor `P(payload, RFF_A)`, hiding wireless overshadowing attacks (`proverif_rffi_destructor_unsoundly_binds_payload`).
   - **Our Solution**: Model RFFI strictly on `frame.preamble` (`realPreambleRFFI`) as a physical-layer DoS/rogue filter while binding `(ID_G, ID_A, n_A, epk_A)` under a RAM-reconstructed `BCH(15,5,7)` PUF Ed25519 signature (`signed_enrollment_payload_blocks_preamble_overshadowing`).

---

## Verification Guarantees & Build Instructions

- **Zero `sorry` / `admit` / custom `axiom` / `unsafe` / `native_decide`**: Audited by [`VerifiedPFSRFFPUF/Audit/Axioms.lean`](VerifiedPFSRFFPUF/Audit/Axioms.lean).
- **Build & Audit**:
  ```bash
  lake build
  lake env lean VerifiedPFSRFFPUF/Audit/Axioms.lean
  ```
