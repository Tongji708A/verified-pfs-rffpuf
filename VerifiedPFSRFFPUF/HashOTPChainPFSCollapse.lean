import Mathlib.Tactic

/-!
# Hash-OTP Chain Forward-Secrecy & Post-Compromise Collapse (`ATK-1`)

Mechanized cryptanalysis of `RFFPUF-IoD` (*Securing Cross-Domain Internet of Drones:
An RFF-PUF Allied Authenticated Key Exchange Protocol With Over-the-Air Enrollment*,
Chen, Zheng, Zhang, Shen, and Chang, `arXiv:2512.21827v1`, Figures 5–7).

Despite evaluating fresh hardware PUF challenges in every round, `RFFPUF-IoD` transmits
the fresh PUF-derived secret `s*_BA` over the air OTP-masked solely by `H(s_BA, 2)`
without ephemeral Diffie-Hellman key exchange. Compromising `sk_G` (or any intermediate
root state) unrolls all historical and all future session keys by induction.
-/

namespace VerifiedPFSRFFPUF.HashOTPChainPFSCollapse

/-- Baseline `D2D MAKE` Step 1 masked challenge `X*_A = C*_AB ⊕ H_1(s_BA)` (Fig. 6a). -/
def maskChal (cStar h1 : BitVec 256) : BitVec 256 := cStar ^^^ h1

/-- Baseline `D2D MAKE` Step 2 masked next root `X*_B = s*_BA ⊕ H_2(s_BA)` (Fig. 6a). -/
def maskNextRoot (sNext h2 : BitVec 256) : BitVec 256 := sNext ^^^ h2

/-- Theorem 1 (`ATK-1` single-round unmasking): Knowing `s_BA` and public `(X*_A, X*_B)`
    recovers both `C*_AB` and the fresh PUF-derived next root `s*_BA` in 2 hashes and 2 XORs. -/
theorem otp_mask_inversion_recovers_challenge_and_next_root
    (H1 H2 : BitVec 256 → BitVec 256)
    (sBA cStar sNext : BitVec 256) :
    let xA := maskChal cStar (H1 sBA)
    let xB := maskNextRoot sNext (H2 sBA)
    xA ^^^ H1 sBA = cStar ∧ xB ^^^ H2 sBA = sNext := by
  dsimp [maskChal, maskNextRoot]
  constructor <;> rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Theorem 2 (`ATK-1` PUF-free session-key recovery): Knowing `s_BA` and public `(X*_A, X*_B)`
    reconstructs the exact session key `sk = H_sk(C*_AB, s*_BA)` without accessing either PUF. -/
theorem single_round_session_key_recovered_without_puf
    (H1 H2 : BitVec 256 → BitVec 256)
    (Hsk : BitVec 256 → BitVec 256 → BitVec 256)
    (sBA cStar sNext : BitVec 256) :
    let xA := maskChal cStar (H1 sBA)
    let xB := maskNextRoot sNext (H2 sBA)
    Hsk (xA ^^^ H1 sBA) (xB ^^^ H2 sBA) = Hsk cStar sNext := by
  dsimp only
  have h := otp_mask_inversion_recovers_challenge_and_next_root H1 H2 sBA cStar sNext
  rw [h.1, h.2]

/-- Theorem 3 (`ATK-1a` enrollment static-key decryption): Compromising the `GSS` long-term
    private key `sk_G` decrypts recorded `E_BG = Enc(s_BG0, pk_G)` and yields `s_BA0 = H(s_BG0, ID_A)`. -/
theorem enroll_static_pkc_compromise_exposes_initial_d2d_root
    {Cipher PubKey PrivKey Id : Type}
    (Enc : BitVec 256 → PubKey → Cipher)
    (Dec : Cipher → PrivKey → BitVec 256)
    (hDec : ∀ m pk sk, Dec (Enc m pk) sk = m)
    (Hpair : BitVec 256 → Id → BitVec 256)
    (sBG0 : BitVec 256) (pkG : PubKey) (skG : PrivKey) (idA : Id) :
    let eBG := Enc sBG0 pkG
    Hpair (Dec eBG skG) idA = Hpair sBG0 idA := by
  dsimp only
  rw [hDec]

/-- Inductive adversary root-chain extractor across `t` passively recorded `MAKE` rounds. -/
def extractRootAt
    (H2 : BitVec 256 → BitVec 256)
    (s0 : BitVec 256) (xB_trace : Nat → BitVec 256) : Nat → BitVec 256
  | 0 => s0
  | t + 1 => (xB_trace t) ^^^ H2 (extractRootAt H2 s0 xB_trace t)

/-- Theorem 4 (`ATK-1a` inductive chain unrolling): Whenever each round's public `X*_B^(t)`
    is formed as `s_BA^(t+1) ⊕ H_2(s_BA^(t))`, `extractRootAt` recovers every `s_BA^(t)` from `s_BA^(0)`. -/
theorem inductive_forward_unrolling_compromises_all_sessions
    (H2 : BitVec 256 → BitVec 256)
    (sChain : Nat → BitVec 256)
    (xB_trace : Nat → BitVec 256)
    (hWire : ∀ t, xB_trace t = maskNextRoot (sChain (t + 1)) (H2 (sChain t))) :
    ∀ t : Nat, extractRootAt H2 (sChain 0) xB_trace t = sChain t := by
  intro t
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [extractRootAt, ih, hWire k, maskNextRoot]
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Theorem 5 (`ATK-1a` total PFS falsification under `sk_G` compromise):
    Compromising `sk_G` after arbitrary `T` sessions recovers the exact session key `sk^(t)`
    of EVERY historical round `t` (`Adv^PFS = 1`, refuting Section III-B Req. 3 & Table I). -/
theorem skG_compromise_recovers_every_historical_session_key
    {Cipher PubKey PrivKey Id : Type}
    (Enc : BitVec 256 → PubKey → Cipher)
    (Dec : Cipher → PrivKey → BitVec 256)
    (hDec : ∀ m pk sk, Dec (Enc m pk) sk = m)
    (Hpair : BitVec 256 → Id → BitVec 256)
    (H1 H2 : BitVec 256 → BitVec 256)
    (Hsk : BitVec 256 → BitVec 256 → BitVec 256)
    (sBG0 : BitVec 256) (pkG : PubKey) (skG : PrivKey) (idA : Id)
    (sChain cChain : Nat → BitVec 256)
    (hInit : sChain 0 = Hpair sBG0 idA)
    (xA_trace xB_trace : Nat → BitVec 256)
    (hXA : ∀ t, xA_trace t = maskChal (cChain t) (H1 (sChain t)))
    (hXB : ∀ t, xB_trace t = maskNextRoot (sChain (t + 1)) (H2 (sChain t))) :
    ∀ t : Nat,
      let s0_rec := Hpair (Dec (Enc sBG0 pkG) skG) idA
      let st_rec := extractRootAt H2 s0_rec xB_trace t
      Hsk (xA_trace t ^^^ H1 st_rec) (xB_trace t ^^^ H2 st_rec) =
        Hsk (cChain t) (sChain (t + 1)) := by
  intro t
  dsimp only
  rw [hDec, ← hInit]
  have hst := inductive_forward_unrolling_compromises_all_sessions H2 sChain xB_trace hXB t
  rw [hst, hXA t, hXB t]
  exact single_round_session_key_recovered_without_puf H1 H2 Hsk (sChain t) (cChain t) (sChain (t + 1))

/-- Theorem 6 (`ATK-1b` post-compromise security collapse after physical capture at `t0`):
    Capturing `sChain t0` at round `t0` compromises all future rounds `t0 + k` despite fresh PUF calls. -/
theorem mid_chain_physical_capture_destroys_post_compromise_security
    (H2 : BitVec 256 → BitVec 256)
    (sChain : Nat → BitVec 256)
    (xB_trace : Nat → BitVec 256)
    (hWire : ∀ t, xB_trace t = maskNextRoot (sChain (t + 1)) (H2 (sChain t)))
    (t0 : Nat) :
    ∀ k : Nat,
      extractRootAt H2 (sChain t0) (fun i => xB_trace (t0 + i)) k = sChain (t0 + k) := by
  intro k
  have hShift : ∀ i, (fun j => xB_trace (t0 + j)) i =
      maskNextRoot ((fun j => sChain (t0 + j)) (i + 1)) (H2 ((fun j => sChain (t0 + j)) i)) := by
    intro i
    simpa [Nat.add_assoc] using hWire (t0 + i)
  exact inductive_forward_unrolling_compromises_all_sessions
    H2 (fun j => sChain (t0 + j)) (fun j => xB_trace (t0 + j)) hShift k

/-- Theorem 7 (`ATK-1` D2G MAKE identical OTP-chain collapse):
    In `D2G-G` (Fig. 7a), `X*_G = C*_GA ⊕ H_1(s_AG)` and `X*_A = s*_AG ⊕ H_2(s_AG)` allow
    recovering `sk_D2G = H_sk(C*_GA, s*_AG)` and `s*_AG` from `s_AG` identically. -/
theorem d2g_make_identical_otp_chain_pfs_collapse
    (H1 H2 : BitVec 256 → BitVec 256)
    (Hsk : BitVec 256 → BitVec 256 → BitVec 256)
    (sAG cGA_star sAG_star : BitVec 256) :
    let xG := maskChal cGA_star (H1 sAG)
    let xA := maskNextRoot sAG_star (H2 sAG)
    (xA ^^^ H2 sAG = sAG_star) ∧
    (Hsk (xG ^^^ H1 sAG) (xA ^^^ H2 sAG) = Hsk cGA_star sAG_star) := by
  dsimp only
  have h := otp_mask_inversion_recovers_challenge_and_next_root H1 H2 sAG cGA_star sAG_star
  exact ⟨h.2, by rw [h.1, h.2]⟩

end VerifiedPFSRFFPUF.HashOTPChainPFSCollapse
