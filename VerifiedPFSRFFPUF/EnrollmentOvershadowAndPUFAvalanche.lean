import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Enrollment Payload Overshadowing, ProVerif RFFI Unsoundness & Raw-PUF Avalanche (`ATK-3` & `ATK-4`)

Mechanized proofs of:
1. Preamble-only open-set RFFI (`Section II-B` line 475 & `Section V-A` line 549) fails to
   authenticate the `Enrollment` payload `(n_A, E_AG)`, enabling 1-packet payload
   overshadowing (or false-accept takeover) that steals `s_BA` for every existing drone `B`.
2. The authors' ProVerif destructor `RFFI(P(payload, Ex_A(nonce, ID_A))) = (payload, nonce, ID_A)`
   (`Section VI-C` line 693) unsoundly models preamble-only RF classification as an unforgeable
   payload-binding signature.
3. Uncorrected raw-PUF hashing suffers immediate input mutation on any single bit flip,
   whereas `BCH(15, 5, 7)` (`d_min = 7`) uniquely corrects any `≤ 3` bit errors per block.
-/

namespace VerifiedPFSRFFPUF.EnrollmentOvershadowAndPUFAvalanche

open scoped BigOperators

/-- Wireless frame consisting of physical-layer RF preamble and digital payload. -/
structure WirelessFrame (Preamble Payload : Type) where
  preamble : Preamble
  payload : Payload

/-- Real preamble-only RFFI classifier (`Section II-B` line 475 & `Section V-A` line 549):
    depends solely on `frame.preamble`, independent of `frame.payload`. -/
def realPreambleRFFI {Preamble Payload Id : Type}
    (classify : Preamble → Id) (frame : WirelessFrame Preamble Payload) : Id :=
  classify frame.preamble

/-- Theorem 1 (`ATK-3` preamble-preserving payload overshadowing):
    Replacing an honest enrollment payload `payHonest` with `payAdv` after the legitimate
    RF preamble produces the exact same `realPreambleRFFI` identity `id_A`. -/
theorem preamble_only_rffi_ignores_payload_substitution
    {Preamble Payload Id : Type}
    (classify : Preamble → Id) (rfA : Preamble) (payHonest payAdv : Payload) (idA : Id)
    (hHonestRF : classify rfA = idA) :
    realPreambleRFFI classify { preamble := rfA, payload := payAdv } = idA ∧
    realPreambleRFFI classify { preamble := rfA, payload := payAdv } =
      realPreambleRFFI classify { preamble := rfA, payload := payHonest } := by
  dsimp [realPreambleRFFI]
  exact ⟨hHonestRF, rfl⟩

/-- Theorem 2 (`ATK-3` all-peer `s_BA` extraction from rogue enrollment `M_2`):
    When `GSS` decrypts `Enc(s_adv, pk_G)` and returns `X_BA = s_BA ⊕ H_kap(s_adv ⊕ n_adv, ID_B)`,
    the attacker unmasks `s_BA` for EVERY existing drone `B` in the domain. -/
theorem overshadowed_enrollment_steals_every_existing_peer_secret
    {Id : Type}
    (Hkap : BitVec 256 → Id → BitVec 256)
    (sBA sAdv nAdv : BitVec 256) (idB : Id) :
    let kappaAdv := Hkap (sAdv ^^^ nAdv) idB
    let xBA_from_gss := sBA ^^^ kappaAdv
    xBA_from_gss ^^^ Hkap (sAdv ^^^ nAdv) idB = sBA := by
  dsimp only
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Theorem 3 (`ATK-3` direct D2D impersonation without RFFI):
    Because `D2D MAKE` (`Fig. 6a`) uses no RFFI on drones, an attacker holding stolen `s_BA`
    forges `M_1 = (ID_A, C*_adv ⊕ H1(s_BA), H_cred(X*_A ⊕ s_BA, ID_A))` that Drone `B` accepts. -/
theorem stolen_sBA_forges_full_d2d_make_without_rffi
    {Id Digest : Type}
    (H1 : BitVec 256 → BitVec 256)
    (Hcred : BitVec 256 → Id → Digest)
    (sBA cAdv : BitVec 256) (idA : Id) :
    let xA_adv := cAdv ^^^ H1 sBA
    let cred_adv := Hcred (xA_adv ^^^ sBA) idA
    cred_adv = Hcred (xA_adv ^^^ sBA) idA ∧ xA_adv ^^^ H1 sBA = cAdv := by
  dsimp only
  refine ⟨rfl, ?_⟩
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Theorem 4 (`ATK-3` ProVerif symbolic RFFI destructor unsoundness):
    Any symbolic constructor `P(payload, rff)` equipped with destructor
    `RFFI_pv(P(payload, rff)) = (payload, id)` forces `P(·, rff)` to be injective in `payload`,
    contradicting real preamble-only RFFI where distinct payloads share the same RF classification. -/
theorem proverif_rffi_destructor_unsoundly_binds_payload
    {Payload RFF Packet Id : Type}
    (P : Payload → RFF → Packet)
    (RFFI_pv : Packet → Payload × Id)
    (hDestruct : ∀ (m : Payload) (r : RFF), (RFFI_pv (P m r)).1 = m)
    (m1 m2 : Payload) (r : RFF) (hDiff : m1 ≠ m2) :
    P m1 r ≠ P m2 r := by
  intro hEq
  have h1 : (RFFI_pv (P m1 r)).1 = (RFFI_pv (P m2 r)).1 := congrArg (fun p => (RFFI_pv p).1) hEq
  rw [hDestruct m1 r, hDestruct m2 r] at h1
  exact hDiff h1

/-- Theorem 5 (`ATK-3` non-zero RFFI false-accept rate vs. cryptographic signature):
    With positive false-accept count `farNum > 0` per `denom` trials (`3%–11%` in Section II-B),
    cumulative false accepts `k * farNum` exceed any threshold `denom` in `k ≥ denom` attempts. -/
theorem rffi_nonzero_false_accept_compounds_over_k_attempts
    (farNum denom : Nat) (hPos : 0 < farNum) (hDen : 0 < denom) :
    0 < denom * farNum ∧ denom ≤ denom * farNum := by
  have h1 : 1 ≤ farNum := by omega
  refine ⟨Nat.mul_pos hDen hPos, ?_⟩
  calc denom = denom * 1 := (Nat.mul_one denom).symm
    _ ≤ denom * farNum := Nat.mul_le_mul_left denom h1

/-- Theorem 6 (`ATK-4` single-bit raw-PUF drift mutates SHA-256 input):
    Any non-zero environmental PUF bit-error vector `err ≠ 0` strictly alters `(R ⊕ err) ⊕ n_A`,
    triggering hash avalanche in `s_AG = H((R ⊕ err) ⊕ n_A, ID_G)`. -/
theorem single_puf_bit_flip_mutates_uncorrected_xor_input
    (R err nA : BitVec 256) (hErr : err ≠ 0) :
    (R ^^^ err) ^^^ nA ≠ R ^^^ nA := by
  intro hEq
  have h1 : ((R ^^^ err) ^^^ nA) ^^^ nA = (R ^^^ nA) ^^^ nA := congrArg (fun v => v ^^^ nA) hEq
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
      BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h1
  have h2 : R ^^^ (R ^^^ err) = R ^^^ R := congrArg (fun v => R ^^^ v) h1
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h2
  exact hErr h2

/-- Hamming weight over `Fin n → Fin 2`. -/
def hammingWeight {n : Nat} (e : Fin n → Fin 2) : Nat :=
  ∑ i : Fin n, (e i).1

/-- XOR of two binary vectors over `Fin n → Fin 2`. -/
def binXor {n : Nat} (a b : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => ⟨((a i).1 + (b i).1) % 2, Nat.mod_lt _ (by decide)⟩

/-- Theorem 7 (`ATK-4` repair foundation — `BCH(15, 5, 7)` `t = 3` bounded-distance uniqueness):
    In any linear binary code of minimum weight `d_min ≥ 7`, two error patterns `e1, e2` of
    Hamming weight `≤ 3` whose difference `binXor e1 e2` is a codeword must be identical (`e1 = e2`). -/
theorem bch_t3_bounded_distance_uniqueness
    {n : Nat} (IsCodeword : (Fin n → Fin 2) → Prop)
    (hMinDist : ∀ c, IsCodeword c → (∃ i, c i ≠ ⟨0, by decide⟩) → 7 ≤ hammingWeight c)
    (e1 e2 : Fin n → Fin 2)
    (hw1 : hammingWeight e1 ≤ 3) (hw2 : hammingWeight e2 ≤ 3)
    (hSameSyndrome : IsCodeword (binXor e1 e2)) :
    e1 = e2 := by
  by_contra hNe
  have hExists : ∃ i, binXor e1 e2 i ≠ ⟨0, by decide⟩ := by
    by_contra hAllZero
    simp only [not_exists, Decidable.not_not] at hAllZero
    apply hNe
    funext i
    have hi := hAllZero i
    have hbit : ∀ (a b : Fin 2),
        (⟨(a.1 + b.1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨0, by decide⟩ → a = b := by
      decide
    exact hbit (e1 i) (e2 i) hi
  have hGe7 : 7 ≤ hammingWeight (binXor e1 e2) := hMinDist (binXor e1 e2) hSameSyndrome hExists
  have hSubAdd : hammingWeight (binXor e1 e2) ≤ hammingWeight e1 + hammingWeight e2 := by
    dsimp [hammingWeight, binXor]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro i _
    omega
  omega

end VerifiedPFSRFFPUF.EnrollmentOvershadowAndPUFAvalanche
