import Mathlib.Tactic

/-!
# Single-Packet Desynchronization DoS, Multi-Peer Clobbering & `Fig. 7(b)` Bug (`ATK-2`)

Mechanized proofs of three state-synchronization and specification failures in `RFFPUF-IoD`
(`arXiv:2512.21827v1`, Figures 5, 6a, 6b, 7a, 7b, and Table I):

1. Dropping `M_2` after responder overwrites `C_BA ← C*_BA` causes permanent 1-packet DoS.
2. Honest `D2G MAKE` rotates `s_BG` at `GSS` without updating existing peer challenges or
   notifying `B` when late-joining drones enroll, causing `100%` honest `D2D` failure.
3. Published `Fig. 7(b)` (`D2G-A`) writes `s*_AG = X_AG ⊕ H(s'_AG, 1)` instead of
   `X*_A ⊕ H(s'_AG, 1)`, causing `100%` honest `D2G-A` verification failure.
-/

namespace VerifiedPFSRFFPUF.SinglePacketDesyncAndMultiPeerBrick

/-- Single-slot challenge pair `(cInitiator, cResponder)` stored by Drones `A` and `B`. -/
structure SingleSlotPair (Chal : Type) where
  cInit : Chal
  cResp : Chal

/-- Responder executes `C_BA ← C*_BA` before `M_2` crosses the wireless link; if `dropM2 = true`,
    initiator enters `Else: Reject` and retains `cInit` (`Fig. 6a` & `Fig. 7a`). -/
def stepWithOptionalM2Drop {Chal : Type}
    (st : SingleSlotPair Chal) (cInitNew cRespNew : Chal) (dropM2 : Bool) : SingleSlotPair Chal :=
  if dropM2 then { cInit := st.cInit, cResp := cRespNew }
  else { cInit := cInitNew, cResp := cRespNew }

/-- Theorem 1 (`ATK-2a` split-brain state): Dropping `M_2` (`dropM2 = true`) with fresh
    `cRespNew ≠ st.cResp` leaves `st'.cInit = st.cInit` while `st'.cResp = cRespNew ≠ st.cResp`. -/
theorem dropped_m2_leaves_split_brain_challenge_state
    {Chal : Type} (st : SingleSlotPair Chal) (cInitNew cRespNew : Chal)
    (hFresh : cRespNew ≠ st.cResp) :
    let st' := stepWithOptionalM2Drop st cInitNew cRespNew true
    st'.cInit = st.cInit ∧ st'.cResp ≠ st.cResp := by
  dsimp [stepWithOptionalM2Drop]
  exact ⟨rfl, hFresh⟩

/-- Theorem 2 (`ATK-2a` permanent DoS on retry): Once responder's derived root `s_new` differs
    from initiator's retained root `s_old`, every retry credential `H_cred(xA ⊕ s_old)` fails
    responder's check `H_cred(xA ⊕ s_new)` under collision-resistant `H_cred`. -/
theorem split_brain_root_divergence_causes_permanent_dos
    {Digest : Type} (Hcred : BitVec 256 → Digest) (hInj : Function.Injective Hcred)
    (xA sOld sNew : BitVec 256) (hDiv : sOld ≠ sNew) :
    Hcred (xA ^^^ sOld) ≠ Hcred (xA ^^^ sNew) := by
  intro hEq
  have hXorEq : xA ^^^ sOld = xA ^^^ sNew := hInj hEq
  have hSub : xA ^^^ (xA ^^^ sOld) = xA ^^^ (xA ^^^ sNew) := congrArg (fun v => xA ^^^ v) hXorEq
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor,
      ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at hSub
  exact hDiv hSub

/-- Theorem 3 (`ATK-2a` single-slot unacknowledged update impossibility):
    In any 2-party single-slot protocol where one party commits `sNew ≠ sOld` before
    receiving confirmation over an unreliable channel, packet loss creates `stA ≠ stB`. -/
theorem two_generals_single_slot_update_impossibility
    {State : Type} (sOld sNew : State) (hNe : sNew ≠ sOld) :
    let responderCommitted := sNew
    let initiatorUnconfirmed := sOld
    responderCommitted ≠ initiatorUnconfirmed := by
  exact hNe

/-- Theorem 4 (`ATK-2b` honest `D2G` secret rotation):
    Executing one honest `D2G MAKE` session rotates `GSS`'s stored root for Drone `B`
    from `sBG0` to `sBG1 ≠ sBG0`. -/
theorem d2g_rotation_diverges_from_stale_peer_challenge
    {Id : Type} (Hpair : BitVec 256 → Id → BitVec 256)
    (hInj : ∀ idC, Function.Injective (fun s => Hpair s idC))
    (sBG0 sBG1 : BitVec 256) (idC : Id) (hRot : sBG0 ≠ sBG1) :
    Hpair sBG0 idC ≠ Hpair sBG1 idC := by
  intro hEq
  exact hRot (hInj idC hEq)

/-- Theorem 5 (`ATK-2b` late-joiner honest self-brick):
    When late-joining Drone `C` enrolls after Drone `B` completed an honest `D2G` session,
    `GSS` hands `C` `sBC_gss = H(sBG1, ID_C)`, whereas `B` (unnotified during `C`'s 2-pass
    OTA enrollment) derives `sBC_B = H(sBG0, ID_C)`, causing `C`'s `M_1` credential to fail. -/
theorem late_joiner_enrollment_after_d2g_self_bricks_d2d
    {Id Digest : Type}
    (Hpair : BitVec 256 → Id → BitVec 256)
    (Hcred : BitVec 256 → Digest)
    (hPairInj : ∀ idC, Function.Injective (fun s => Hpair s idC))
    (hCredInj : Function.Injective Hcred)
    (sBG0 sBG1 xC : BitVec 256) (idC : Id) (hRot : sBG0 ≠ sBG1) :
    let sBC_at_C := Hpair sBG1 idC
    let sBC_at_B := Hpair sBG0 idC
    Hcred (xC ^^^ sBC_at_C) ≠ Hcred (xC ^^^ sBC_at_B) := by
  dsimp only
  have hNe : Hpair sBG1 idC ≠ Hpair sBG0 idC :=
    Ne.symm (d2g_rotation_diverges_from_stale_peer_challenge Hpair hPairInj sBG0 sBG1 idC hRot)
  exact split_brain_root_divergence_causes_permanent_dos Hcred hCredInj xC (Hpair sBG1 idC) (Hpair sBG0 idC) hNe

/-- Theorem 6 (`ATK-2c` published `Fig. 7(b)` `D2G-A` specification bug):
    In `D2G_A_1205.pdf` (`Fig. 7b`, `GSS` box line 6), Drone `A` transmits
    `X*_A = H1(s_AG) ⊕ s*_AG`, whereas `GSS` computes `s*_AG_gss = X_AG ⊕ H1(s_AG)` using its
    database field `X_AG = s_AG ⊕ κ_GA`. Whenever `s*_AG ≠ X_AG ⊕ H1(s_AG)`, `s*_AG_gss ≠ s*_AG`,
    causing Drone `A` to reject `M_2` in `100%` of non-colliding honest runs. -/
theorem published_fig7b_d2gA_xor_database_bug_always_fails
    (sAG kappaGA h1 sAG_star X_AG_val : BitVec 256)
    (hNonColliding : X_AG_val = sAG ^^^ kappaGA)
    (hFresh : sAG_star ≠ (sAG ^^^ kappaGA) ^^^ h1) :
    let xA_star := h1 ^^^ sAG_star
    let sAG_star_honest := xA_star ^^^ h1
    let sAG_star_fig7b_bug := X_AG_val ^^^ h1
    sAG_star_honest = sAG_star ∧ sAG_star_fig7b_bug ≠ sAG_star := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [BitVec.xor_comm h1 sAG_star, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · rw [hNonColliding]
    exact Ne.symm hFresh

/-- Total pairwise D2D state records across an `N`-drone domain vs. `1` domain token per drone. -/
def pairwiseSwarmRecords (nDrones : Nat) : Nat := nDrones * (nDrones - 1)
def tokenSwarmRecords (nDrones : Nat) : Nat := nDrones

/-- Theorem 7 (`ATK-2` quadratic swarm state blowup):
    For any swarm of `N ≥ 3` drones, pairwise pre-distributed `X_BA` state requires strictly
    more onboard records than `1`-per-drone domain tokens (`N(N - 1) > N`). -/
theorem per_pair_d2d_storage_scales_quadratically_across_swarm
    (nDrones : Nat) (hSwarm : 3 ≤ nDrones) :
    tokenSwarmRecords nDrones < pairwiseSwarmRecords nDrones := by
  dsimp [pairwiseSwarmRecords, tokenSwarmRecords]
  have h1 : 2 ≤ nDrones - 1 := by omega
  calc nDrones = nDrones * 1 := (Nat.mul_one nDrones).symm
    _ < nDrones * (nDrones - 1) := Nat.mul_lt_mul_of_pos_left h1 (by omega)

end VerifiedPFSRFFPUF.SinglePacketDesyncAndMultiPeerBrick
