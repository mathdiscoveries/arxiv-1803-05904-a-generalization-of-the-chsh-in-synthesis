/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Part5Swap

set_option autoImplicit false

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

universe uA uB


/-! ### 4. Section 7 Bamps–Pironio SOS, Equations (7), and Uniform Extraction -/

section Section7

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-- Explicit edge-level Section 7 constant `C_edge(u, zStar, k)` depending ONLY on `u, zStar, k`
(independent of strategy `S` and penalty `δ ≥ 1/2`). -/
def sec7EdgeConst {d : ℕ} (u zStar : Fin d → ℝ) (k : Fin d) : ℝ :=
  let e := cycleEdge k
  let a := optEdgeTilt (zStar e.1) (zStar e.2)
  let J := tiltJ a
  let b := J / 2
  let kv := Real.sqrt (b ^ 2 - a ^ 2)
  let h := J / tiltJ (u k)
  let C_mis := 1 / Real.sqrt sec6Kappa
  let C_R2 := J * (2 / h + 512 * C_mis ^ 2)
  let C_L := Real.sqrt (2 * J * C_R2)
  let C_R := Real.sqrt (10 * C_R2)
  let C_S := (4 / kv ^ 2) * (C_L + (|a| / 2) * C_R)
  let C_XD := C_R + C_S
  let C_swap_raw := (2 / b) * C_XD + (2 / b + 1) * C_S + 4 * C_S / kv
  let C_swap := C_swap_raw / (kv * Real.sqrt (zStar e.1))
  max (max C_S C_XD) (max C_swap (C_S / b)) + 1

set_option maxHeartbeats 2400000 in
/-- Edge-level Section 7 bounds: given `η = √(objW u zStar - scoreF hd u δ S)`, for every edge
`k : Fin d`, all Section 7 equations hold with the uniform constant `sec7EdgeConst u zStar k`. -/
lemma section7_edge_estimates {d : ℕ} (heven : Even d) (hd : 4 ≤ d)
    {u : Fin d → ℝ} (hu : ∀ k : Fin d, |u k| < 2)
    {zStar : Fin d → ℝ} (hzStar : IsProbSimplex zStar)
    (hmax : ∀ z : Fin d → ℝ, IsProbSimplex z → objW u z ≤ objW u zStar)
    {δ : ℝ} (hδ : (1 / 2 : ℝ) ≤ δ)
    (S : QuantumStrategy d 2 H_A H_B) (k : Fin d) :
    let e := cycleEdge k
    let l : Fin 2 := ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩
    let a := optEdgeTilt (zStar e.1) (zStar e.2)
    let J := tiltJ a
    let b := J / 2
    let Xhat := (1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A (layerAliceQ l 1) e.2
    let Uhat := (1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ l 0) e.2
    let Vhat := (1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ l 1) e.2
    let Sop := Uhat + Vhat
    let Dop := Uhat - Vhat
    let vi := tensorAct (S.A 0 e.1) (1 : H_B →L[ℂ] H_B) S.psi
    let vj := tensorAct (S.A 0 e.2) (1 : H_B →L[ℂ] H_B) S.psi
    let T0 := S.B (layerBobQ l 0) e.1 + S.B (layerBobQ l 0) e.2
    let T1 := S.B (layerBobQ l 1) e.1 + S.B (layerBobQ l 1) e.2
    let P1 := S.A (layerAliceQ l 1) e.1 + S.A (layerAliceQ l 1) e.2
    let η := Real.sqrt (objW u zStar - scoreF hd u δ S)
    let C := sec7EdgeConst u zStar k
    0 < C ∧
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) T0 S.psi - (vi + vj)) ≤ (1 / Real.sqrt sec6Kappa) * η ∧
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) T1 S.psi - (vi + vj)) ≤ (1 / Real.sqrt sec6Kappa) * η ∧
    hsNorm (tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi - (vi + vj)) ≤ (2 / Real.sqrt sec6Kappa) * η ∧
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) Sop vi - (b : ℂ) • vi) ≤ C * η ∧
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj) ≤ C * η ∧
    hsNorm (tensorAct Xhat Dop (vi + vj) - ((b : ℂ) • (vi + vj) - (a : ℂ) • (vi - vj))) ≤ C * η ∧
    hsNorm (tensorAct Xhat (signOp Dop) ((((Real.sqrt (zStar e.1))⁻¹ : ℝ) : ℂ) • vi) -
      ((((Real.sqrt (zStar e.2))⁻¹ : ℝ) : ℂ) • vj)) ≤ C * η ∧
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj Sop) vi) ≤ C * η ∧
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (posProj Sop) vj) ≤ C * η := by
  intro e l a J b Xhat Uhat Vhat Sop Dop vi vj T0 T1 P1 η C
  have hpStar : ∀ i : Fin d, 0 < zStar i := max_objW_strict_pos hd hu hzStar hmax
  have ha_lt2 : |a| < 2 := optEdgeTilt_abs_lt_two (hpStar e.1) (hpStar e.2)
  have hJpos : 0 < J := tiltJ_pos a
  have hJlt4 : J < 4 := tiltJ_lt_four ha_lt2
  have hJ2 : J ^ 2 = 8 + 2 * a ^ 2 := tiltJ_sq a
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hba_pos : 0 < b ^ 2 - a ^ 2 := by
    have ha2 : a ^ 2 < 4 := by nlinarith [abs_lt.mp ha_lt2]
    dsimp only [b]; nlinarith [hJ2]
  set kv := Real.sqrt (b ^ 2 - a ^ 2)
  have hkv_pos : 0 < kv := Real.sqrt_pos.mpr hba_pos
  have hkv2 : kv ^ 2 = b ^ 2 - a ^ 2 := Real.sq_sqrt (le_of_lt hba_pos)
  have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
  set C_mis := 1 / Real.sqrt sec6Kappa
  have hC_pos : 0 < C := by
    dsimp only [C, sec7EdgeConst]
    have h1 : 0 ≤ Real.sqrt (2 * J * (J * (2 / (J / tiltJ (u k)) + 512 * C_mis ^ 2))) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt (10 * (J * (2 / (J / tiltJ (u k)) + 512 * C_mis ^ 2))) := Real.sqrt_nonneg _
    have hCS : 0 ≤ (4 / kv ^ 2) * (Real.sqrt (2 * J * (J * (2 / (J / tiltJ (u k)) + 512 * C_mis ^ 2))) +
        (|a| / 2) * Real.sqrt (10 * (J * (2 / (J / tiltJ (u k)) + 512 * C_mis ^ 2)))) := by positivity
    exact add_pos_of_nonneg_of_pos
      (le_trans hCS (le_trans (le_max_left _ _) (le_max_left _ _))) zero_lt_one
  set v := vi + vj
  have hv_hs : IsHilbertSchmidt v :=
    isHilbertSchmidt_add (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
  have hXhat : ContinuousLinearMap.adjoint Xhat = Xhat ∧ Xhat * Xhat = 1 ∧ ‖Xhat‖ ≤ 1 :=
    one_sub_two_proj_props ((S.A_pvm (layerAliceQ l 1)).1 e.2) ((S.A_pvm (layerAliceQ l 1)).2.1 e.2)
  have hUhat : ContinuousLinearMap.adjoint Uhat = Uhat ∧ Uhat * Uhat = 1 ∧ ‖Uhat‖ ≤ 1 :=
    one_sub_two_proj_props ((S.B_pvm (layerBobQ l 0)).1 e.2) ((S.B_pvm (layerBobQ l 0)).2.1 e.2)
  have hVhat : ContinuousLinearMap.adjoint Vhat = Vhat ∧ Vhat * Vhat = 1 ∧ ‖Vhat‖ ≤ 1 :=
    one_sub_two_proj_props ((S.B_pvm (layerBobQ l 1)).1 e.2) ((S.B_pvm (layerBobQ l 1)).2.1 e.2)
  set C_R2 := J * (2 / (J / tiltJ (u k)) + 512 * C_mis ^ 2)
  set C_L := Real.sqrt (2 * J * C_R2)
  set C_R := Real.sqrt (10 * C_R2)
  set C_S := (4 / kv ^ 2) * (C_L + (|a| / 2) * C_R)
  set C_XD := C_R + C_S
  obtain ⟨hT0_dist, hT1_dist, hP1_raw, hS_vi, hS_vj, hEq7_XD⟩ :=
    section7_edge_equations heven hd hu hzStar hmax hδ S k
  have hP1_dist : hsNorm (tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi - (vi + vj)) ≤
      (2 / Real.sqrt sec6Kappa) * η := by
    simpa only [one_div, div_eq_mul_inv, mul_assoc, one_mul] using hP1_raw
  -- Step 5: Spectral `signOp Dop` bound and swap relation `(Xhat ⊗ signOp Dop)(vi / √z*_i) = vj / √z*_j + O(η)`!
  have hSsa : ContinuousLinearMap.adjoint Sop = Sop := by simp [Sop, map_add, hUhat.1, hVhat.1]
  have hDsa : ContinuousLinearMap.adjoint Dop = Dop := by simp [Dop, map_sub, hUhat.1, hVhat.1]
  have hSD_sq : Sop * Sop + Dop * Dop = (4 : ℂ) • (1 : H_B →L[ℂ] H_B) := by
    dsimp only [Sop, Dop]; simp only [add_mul, mul_add, sub_mul, mul_sub, hUhat.2.1, hVhat.2.1]
    ext y; simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]; module
  have hSD_anti : Sop * Dop + Dop * Sop = 0 := by
    dsimp only [Sop, Dop]; simp only [add_mul, mul_add, sub_mul, mul_sub, hUhat.2.1, hVhat.2.1]; abel
  have hvi_hs : IsHilbertSchmidt vi := isHilbertSchmidt_tensorAct _ _ S.psi_unit.1
  have hvj_hs : IsHilbertSchmidt vj := isHilbertSchmidt_tensorAct _ _ S.psi_unit.1
  have hSign_vi : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (Dop - (kv : ℂ) • signOp Dop) vi) ≤ (4 * C_S / kv) * η := by
    have h4k : 4 - kv ^ 2 = b ^ 2 := by
      rw [hkv2]; dsimp only [b]; nlinarith only [hJ2]
    have hSop_n : ‖Sop‖ ≤ 2 :=
      (norm_add_le _ _).trans (by linarith only [hUhat.2.2, hVhat.2.2])
    have hs := edge_sign_residual hDsa hSD_sq hSop_n hb_pos
      (by dsimp only [b]; linarith only [hJlt4]) hkv_pos h4k hvi_hs hS_vi
    rw [show 4 * C_S / kv * η = (4 * (C_S * η)) / kv by ring,
      le_div_iff₀ hkv_pos, mul_comm]
    exact hs
  -- Apply `Q_B := ((2 * b)⁻¹) • (b • 1 - Sop)` to `hEq7_XD`!
  set C_swap_raw := (2 / b) * C_XD + (2 / b + 1) * C_S + 4 * C_S / kv
  set C_swap := C_swap_raw / (kv * Real.sqrt (zStar e.1))
  have hroot := Real.sqrt_pos.mpr (hpStar e.1)
  have hSwap : hsNorm (tensorAct Xhat (signOp Dop) ((((Real.sqrt (zStar e.1))⁻¹ : ℝ) : ℂ) • vi) -
      ((((Real.sqrt (zStar e.2))⁻¹ : ℝ) : ℂ) • vj)) ≤ C_swap * η := by
    let Qm : H_B →L[ℂ] H_B := (((2 * b)⁻¹ : ℝ) : ℂ) • ((b : ℂ) • 1 - Sop)
    let Qp : H_B →L[ℂ] H_B := (((2 * b)⁻¹ : ℝ) : ℂ) • ((b : ℂ) • 1 + Sop)
    have hQm_norm : ‖Qm‖ ≤ 2 / b := by
      dsimp only [Qm]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 * b)⁻¹)]
      have h1 : ‖(b : ℂ) • (1 : H_B →L[ℂ] H_B) - Sop‖ ≤ 4 := by
        have hSop_n : ‖Sop‖ ≤ 2 := le_trans (norm_add_le _ _) (by linarith [hUhat.2.2, hVhat.2.2])
        have hb_n : ‖(b : ℂ) • (1 : H_B →L[ℂ] H_B)‖ ≤ 2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
          exact le_trans (mul_le_of_le_one_right (le_of_lt hb_pos) ContinuousLinearMap.norm_id_le) (by dsimp only [b]; linarith)
        linarith [norm_sub_le ((b : ℂ) • (1 : H_B →L[ℂ] H_B)) Sop]
      calc (2 * b)⁻¹ * ‖(b : ℂ) • (1 : H_B →L[ℂ] H_B) - Sop‖ ≤ (2 * b)⁻¹ * 4 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 / b := by field_simp [ne_of_gt hb_pos]; ring
    have hQmD : Qm * Dop = Dop * Qp := by
      dsimp only [Qm, Qp]
      rw [smul_mul_assoc, mul_smul_comm]; congr 1
      have hSD : Sop * Dop = -(Dop * Sop) := eq_neg_of_add_eq_zero_left hSD_anti
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hSD]; abel
    have hStep1 : hsNorm (tensorAct Xhat (Dop * Qp) v -
        ((b - a : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Qm vi - ((b + a : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Qm vj) ≤ (2 / b) * C_XD * η := by
      have hrew : tensorAct Xhat (Dop * Qp) v -
          ((b - a : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Qm vi - ((b + a : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Qm vj =
          tensorAct (1 : H_A →L[ℂ] H_A) Qm (tensorAct Xhat Dop v - ((b : ℂ) • v - (a : ℂ) • (vi - vj))) := by
        have h1 : tensorAct (1 : H_A →L[ℂ] H_A) Qm (tensorAct Xhat Dop v - ((b : ℂ) • v - (a : ℂ) • (vi - vj))) =
            tensorAct Xhat (Qm * Dop) v - (b : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Qm v + (a : ℂ) • (tensorAct (1 : H_A →L[ℂ] H_A) Qm vi - tensorAct (1 : H_A →L[ℂ] H_A) Qm vj) := by
          rw [tensorAct_sub_state, tensorAct_sub_state, tensorAct_smul_state,
            tensorAct_smul_state, tensorAct_sub_state, ← tensorAct_mul, one_mul]
          abel
        have h2 : tensorAct (1 : H_A →L[ℂ] H_A) Qm v = tensorAct (1 : H_A →L[ℂ] H_A) Qm vi + tensorAct (1 : H_A →L[ℂ] H_A) Qm vj := by
          dsimp only [v]; ext φ; simp [tensorAct]
        rw [h1, hQmD, h2]
        ext φ; simp only [add_apply, sub_apply, smul_apply, Complex.ofReal_sub, Complex.ofReal_add]
        module
      rw [hrew]
      calc _ ≤ ‖(1 : H_A →L[ℂ] H_A)‖ * ‖Qm‖ * hsNorm (tensorAct Xhat Dop v - ((b : ℂ) • v - (a : ℂ) • (vi - vj))) :=
            hsNorm_tensorAct_le _ _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ hv_hs)
              (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ hv_hs)
                (isHilbertSchmidt_smul _ (isHilbertSchmidt_sub hvi_hs hvj_hs))))
        _ ≤ 1 * (2 / b) * (C_XD * η) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le
              (norm_nonneg _) |>.trans (mul_le_mul_of_nonneg_left hQm_norm zero_le_one))
              hEq7_XD (hsNorm_nonneg _) (by positivity)
        _ = (2 / b) * C_XD * η := by ring
    -- `tensorAct (1 : H_A →L[ℂ] H_A) Qp v - vi = ((2b)⁻¹) • ((Sop vi - b vi) + (Sop vj + b vj))`!
    have hQp_v : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) Qp v - vi) ≤ (C_S / b) * η := by
      have hrew2 : tensorAct (1 : H_A →L[ℂ] H_A) Qp v - vi =
          (((2 * b)⁻¹ : ℝ) : ℂ) • ((tensorAct (1 : H_A →L[ℂ] H_A) Sop vi - (b : ℂ) • vi) + (tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj)) := by
        have h1 : tensorAct (1 : H_A →L[ℂ] H_A) Qp v = (((2 * b)⁻¹ : ℝ) : ℂ) • ((b : ℂ) • (vi + vj) + tensorAct (1 : H_A →L[ℂ] H_A) Sop vi + tensorAct (1 : H_A →L[ℂ] H_A) Sop vj) := by
          dsimp only [Qp, v]
          rw [tensorAct_smul_right, tensorAct_add_right, tensorAct_smul_right,
            tensorAct_one_one, tensorAct_add_state, add_assoc]
        rw [h1]
        have h2 : vi = (((2 * b)⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • ((b : ℂ) • vi)) := by
          rw [smul_smul, smul_smul]
          have : (((2 * b)⁻¹ : ℝ) : ℂ) * (2 : ℂ) * (b : ℂ) = 1 := by
            have h' : (2 * b)⁻¹ * 2 * b = 1 := by field_simp [ne_of_gt hb_pos]
            exact_mod_cast h'
          rw [this, one_smul]
        conv_lhs => rhs; rw [h2]
        ext φ; simp only [add_apply, sub_apply, smul_apply]; module
      rw [hrew2, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 * b)⁻¹)]
      have hle : hsNorm ((tensorAct (1 : H_A →L[ℂ] H_A) Sop vi - (b : ℂ) • vi) +
          (tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj)) ≤ 2 * C_S * η := by
        refine (hsNorm_add_le
          (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ hvi_hs) (isHilbertSchmidt_smul _ hvi_hs))
          (isHilbertSchmidt_add (isHilbertSchmidt_tensorAct _ _ hvj_hs) (isHilbertSchmidt_smul _ hvj_hs))).trans ?_
        exact (add_le_add hS_vi hS_vj).trans_eq (by ring)
      calc (2 * b)⁻¹ * _ ≤ (2 * b)⁻¹ * (2 * C_S * η) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (C_S / b) * η := by field_simp [ne_of_gt hb_pos]
    have hQm_vi : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) Qm vi) ≤ (C_S / (2 * b)) * η := by
      have hrew : tensorAct (1 : H_A →L[ℂ] H_A) Qm vi = -((((2 * b)⁻¹ : ℝ) : ℂ) • (tensorAct (1 : H_A →L[ℂ] H_A) Sop vi - (b : ℂ) • vi)) := by
        dsimp only [Qm]
        rw [tensorAct_smul_right, tensorAct_sub_right, tensorAct_smul_right,
          tensorAct_one_one]
        ext φ; simp only [sub_apply, neg_apply, smul_apply]; module
      rw [hrew, show -((((2 * b)⁻¹ : ℝ) : ℂ) • (tensorAct (1 : H_A →L[ℂ] H_A) Sop vi - (b : ℂ) • vi)) =
          ((-((2 * b)⁻¹) : ℝ) : ℂ) • (tensorAct (1 : H_A →L[ℂ] H_A) Sop vi - (b : ℂ) • vi) by
            ext φ; simp only [neg_apply, smul_apply, Complex.ofReal_neg, neg_smul],
          hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * b)⁻¹)]
      calc (2 * b)⁻¹ * hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) Sop vi - (b : ℂ) • vi) ≤ (2 * b)⁻¹ * (C_S * η) :=
            mul_le_mul_of_nonneg_left hS_vi (by positivity)
        _ = (C_S / (2 * b)) * η := by ring
    have hQm_vj : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) Qm vj - vj) ≤ (C_S / (2 * b)) * η := by
      have hrew : tensorAct (1 : H_A →L[ℂ] H_A) Qm vj - vj = -((((2 * b)⁻¹ : ℝ) : ℂ) • (tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj)) := by
        have h1 : tensorAct (1 : H_A →L[ℂ] H_A) Qm vj = (((2 * b)⁻¹ : ℝ) : ℂ) • ((b : ℂ) • vj - tensorAct (1 : H_A →L[ℂ] H_A) Sop vj) := by
          dsimp only [Qm]
          rw [tensorAct_smul_right, tensorAct_sub_right, tensorAct_smul_right, tensorAct_one_one]
        have h2 : vj = (((2 * b)⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • ((b : ℂ) • vj)) := by
          rw [smul_smul, smul_smul]
          have : (((2 * b)⁻¹ : ℝ) : ℂ) * (2 : ℂ) * (b : ℂ) = 1 := by
            have h' : (2 * b)⁻¹ * 2 * b = 1 := by field_simp [ne_of_gt hb_pos]
            exact_mod_cast h'
          rw [this, one_smul]
        rw [h1]; conv_lhs => rhs; rw [h2]
        ext φ; simp only [add_apply, sub_apply, neg_apply, smul_apply]; module
      rw [hrew, show -((((2 * b)⁻¹ : ℝ) : ℂ) • (tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj)) =
          ((-((2 * b)⁻¹) : ℝ) : ℂ) • (tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj) by
            ext φ; simp only [neg_apply, smul_apply, Complex.ofReal_neg, neg_smul],
          hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * b)⁻¹)]
      calc (2 * b)⁻¹ * hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj) ≤ (2 * b)⁻¹ * (C_S * η) :=
            mul_le_mul_of_nonneg_left hS_vj (by positivity)
        _ = (C_S / (2 * b)) * η := by ring
    -- Combine into `hsNorm (kv • (Xhat ⊗ signOp Dop) vi - (b + a) • vj) ≤ C_swap_raw * η`!
    have hRaw : hsNorm ((kv : ℂ) • tensorAct Xhat (signOp Dop) vi - ((b + a : ℝ) : ℂ) • vj) ≤ C_swap_raw * η := by
      have hsplit : (kv : ℂ) • tensorAct Xhat (signOp Dop) vi - ((b + a : ℝ) : ℂ) • vj =
          (tensorAct Xhat (Dop * Qp) v - ((b - a : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Qm vi - ((b + a : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Qm vj) -
          tensorAct Xhat Dop (tensorAct (1 : H_A →L[ℂ] H_A) Qp v - vi) -
          tensorAct Xhat (1 : H_B →L[ℂ] H_B) (tensorAct (1 : H_A →L[ℂ] H_A) (Dop - (kv : ℂ) • signOp Dop) vi) +
          ((b - a : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Qm vi +
          ((b + a : ℝ) : ℂ) • (tensorAct (1 : H_A →L[ℂ] H_A) Qm vj - vj) := by
        have h1 : tensorAct Xhat Dop (tensorAct (1 : H_A →L[ℂ] H_A) Qp v - vi) =
            tensorAct Xhat (Dop * Qp) v - tensorAct Xhat Dop vi := by
          have : tensorAct Xhat Dop (tensorAct (1 : H_A →L[ℂ] H_A) Qp v - vi) =
              tensorAct Xhat Dop (tensorAct (1 : H_A →L[ℂ] H_A) Qp v) - tensorAct Xhat Dop vi := by ext φ; simp [tensorAct]
          rw [this, ← tensorAct_mul, mul_one]
        have h2 : tensorAct Xhat (1 : H_B →L[ℂ] H_B) (tensorAct (1 : H_A →L[ℂ] H_A) (Dop - (kv : ℂ) • signOp Dop) vi) =
            tensorAct Xhat Dop vi - (kv : ℂ) • tensorAct Xhat (signOp Dop) vi := by
          rw [← tensorAct_mul, mul_one, one_mul, tensorAct_sub_right, tensorAct_smul_right]
        rw [h1, h2]; ext φ; simp only [add_apply, sub_apply, smul_apply, smul_sub]; abel
      rw [hsplit]
      have hA_le : hsNorm (tensorAct Xhat Dop (tensorAct (1 : H_A →L[ℂ] H_A) Qp v - vi)) ≤ (2 * C_S / b) * η := by
        have hDop_n : ‖Dop‖ ≤ 2 := le_trans (norm_sub_le _ _) (by linarith [hUhat.2.2, hVhat.2.2])
        calc _ ≤ ‖Xhat‖ * ‖Dop‖ * hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) Qp v - vi) :=
              hsNorm_tensorAct_le _ _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ hv_hs) hvi_hs)
          _ ≤ 1 * 2 * ((C_S / b) * η) := by
              exact mul_le_mul (mul_le_mul hXhat.2.2 hDop_n (norm_nonneg _) zero_le_one)
                hQp_v (hsNorm_nonneg _) (by norm_num)
          _ = (2 * C_S / b) * η := by ring
      have hB_le : hsNorm (tensorAct Xhat (1 : H_B →L[ℂ] H_B) (tensorAct (1 : H_A →L[ℂ] H_A) (Dop - (kv : ℂ) • signOp Dop) vi)) ≤ (4 * C_S / kv) * η := by
        rw [hsNorm_tensorAct_left_selfAdjoint_involution hXhat.1 hXhat.2.1 (isHilbertSchmidt_tensorAct _ _ hvi_hs)]
        exact hSign_vi
      have hba_nn1 : 0 ≤ b - a := by
        have : |a| < b := by
          have : |a| ^ 2 < b ^ 2 := by rw [sq_abs]; linarith
          nlinarith [abs_nonneg a]
        linarith [(abs_lt.mp this).2]
      have hba_nn2 : 0 ≤ b + a := by
        have : |a| < b := by
          have : |a| ^ 2 < b ^ 2 := by rw [sq_abs]; linarith
          nlinarith [abs_nonneg a]
        linarith [(abs_lt.mp this).1]
      have hC_le : hsNorm (((b - a : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Qm vi) ≤ (b - a) * (C_S / (2 * b)) * η := by
        rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hba_nn1]
        have := mul_le_mul_of_nonneg_left hQm_vi hba_nn1; linarith
      have hD_le : hsNorm (((b + a : ℝ) : ℂ) • (tensorAct (1 : H_A →L[ℂ] H_A) Qm vj - vj)) ≤ (b + a) * (C_S / (2 * b)) * η := by
        rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hba_nn2]
        have := mul_le_mul_of_nonneg_left hQm_vj hba_nn2; linarith
      have hhs1 : IsHilbertSchmidt (tensorAct Xhat (Dop * Qp) v - ((b - a : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Qm vi -
          ((b + a : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Qm vj) :=
        isHilbertSchmidt_sub (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ hv_hs)
          (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hvi_hs)))
          (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hvj_hs))
      have hhs2 : IsHilbertSchmidt (tensorAct Xhat Dop (tensorAct (1 : H_A →L[ℂ] H_A) Qp v - vi)) :=
        isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ hv_hs) hvi_hs)
      have hhs3 : IsHilbertSchmidt (tensorAct Xhat (1 : H_B →L[ℂ] H_B) (tensorAct (1 : H_A →L[ℂ] H_A) (Dop - (kv : ℂ) • signOp Dop) vi)) :=
        isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_tensorAct _ _ hvi_hs)
      have hhs4 : IsHilbertSchmidt (((b - a : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Qm vi) :=
        isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hvi_hs)
      have hhs5 : IsHilbertSchmidt (((b + a : ℝ) : ℂ) • (tensorAct (1 : H_A →L[ℂ] H_A) Qm vj - vj)) :=
        isHilbertSchmidt_smul _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ hvj_hs) hvj_hs)
      have ht1 := hsNorm_add_le (isHilbertSchmidt_add (isHilbertSchmidt_sub (isHilbertSchmidt_sub hhs1 hhs2) hhs3) hhs4) hhs5
      have ht2 := hsNorm_add_le (isHilbertSchmidt_sub (isHilbertSchmidt_sub hhs1 hhs2) hhs3) hhs4
      have ht3 := hsNorm_sub_le (isHilbertSchmidt_sub hhs1 hhs2) hhs3
      have ht4 := hsNorm_sub_le hhs1 hhs2
      change hsNorm _ ≤ hsNorm _ + hsNorm _ at ht1
      change hsNorm _ ≤ hsNorm _ + hsNorm _ at ht2
      have hsum_ba : (b - a) * (C_S / (2 * b)) * η + (b + a) * (C_S / (2 * b)) * η = C_S * η := by
        field_simp [ne_of_gt hb_pos]; ring
      dsimp only [C_swap_raw]
      refine ht1.trans ((add_le_add (ht2.trans (add_le_add
        (ht3.trans (add_le_add (ht4.trans (add_le_add hStep1 hA_le)) hB_le)) hC_le)) hD_le).trans ?_)
      rw [add_assoc, hsum_ba]
      exact le_of_eq (by ring)
    -- Divide `hRaw` by `kv * √(zStar e.1)` using `(b + a) / (kv * √(zStar e.1)) = 1 / √(zStar e.2)`!
    have hratio : (b + a) / (kv * Real.sqrt (zStar e.1)) = (Real.sqrt (zStar e.2))⁻¹ := by
      exact edge_swap_ratio (hpStar e.1) (hpStar e.2) hkv_pos hkv2
    have hscale : tensorAct Xhat (signOp Dop) ((((Real.sqrt (zStar e.1))⁻¹ : ℝ) : ℂ) • vi) -
        ((((Real.sqrt (zStar e.2))⁻¹ : ℝ) : ℂ) • vj) =
        ((((kv * Real.sqrt (zStar e.1))⁻¹ : ℝ) : ℂ) •
          ((kv : ℂ) • tensorAct Xhat (signOp Dop) vi - ((b + a : ℝ) : ℂ) • vj)) := by
      have h1 : tensorAct Xhat (signOp Dop) ((((Real.sqrt (zStar e.1))⁻¹ : ℝ) : ℂ) • vi) =
          ((((Real.sqrt (zStar e.1))⁻¹ : ℝ) : ℂ) • tensorAct Xhat (signOp Dop) vi) := by
        ext φ; simp [tensorAct]
      rw [h1]
      ext φ
      simp only [sub_apply, smul_apply, smul_sub, smul_smul, ← Complex.ofReal_mul]
      have hc1 : (kv * Real.sqrt (zStar e.1))⁻¹ * kv = (Real.sqrt (zStar e.1))⁻¹ := by
        field_simp [ne_of_gt hkv_pos, ne_of_gt (Real.sqrt_pos.mpr (hpStar e.1))]
      have hc2 : (kv * Real.sqrt (zStar e.1))⁻¹ * (b + a) = (Real.sqrt (zStar e.2))⁻¹ := by
        rw [inv_mul_eq_div, hratio]
      rw [hc1, hc2]
    rw [hscale, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (kv * Real.sqrt (zStar e.1))⁻¹)]
    calc _ ≤ (kv * Real.sqrt (zStar e.1))⁻¹ * (C_swap_raw * η) := mul_le_mul_of_nonneg_left hRaw (by positivity)
      _ = C_swap * η := by dsimp only [C_swap]; ring
  obtain ⟨hvi_proj, hvj_proj⟩ := edge_projection_residuals hSsa hb_pos hvi_hs hvj_hs hS_vi hS_vj
  have hPos_vi : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj Sop) vi) ≤ (C_S / b) * η := by
    rw [show C_S / b * η = (C_S * η) / b by ring, le_div_iff₀ hb_pos, mul_comm]
    exact hvi_proj
  have hPos_vj : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (posProj Sop) vj) ≤ (C_S / b) * η := by
    rw [show C_S / b * η = (C_S * η) / b by ring, le_div_iff₀ hb_pos, mul_comm]
    exact hvj_proj
  -- Bound each constant by `C = sec7EdgeConst u zStar k`!
  have hCS_le : C_S ≤ C := by
    change _ ≤ max (max C_S C_XD) (max C_swap (C_S / b)) + 1
    linarith only [le_max_left C_S C_XD, le_max_left (max C_S C_XD) (max C_swap (C_S / b))]
  have hCXD_le : C_XD ≤ C := by
    change _ ≤ max (max C_S C_XD) (max C_swap (C_S / b)) + 1
    linarith only [le_max_right C_S C_XD, le_max_left (max C_S C_XD) (max C_swap (C_S / b))]
  have hCswap_le : C_swap ≤ C := by
    change _ ≤ max (max C_S C_XD) (max C_swap (C_S / b)) + 1
    linarith only [le_max_left C_swap (C_S / b), le_max_right (max C_S C_XD) (max C_swap (C_S / b))]
  have hCSb_le : C_S / b ≤ C := by
    change _ ≤ max (max C_S C_XD) (max C_swap (C_S / b)) + 1
    linarith only [le_max_right C_swap (C_S / b), le_max_right (max C_S C_XD) (max C_swap (C_S / b))]
  refine ⟨hC_pos, hT0_dist, hT1_dist, hP1_dist,
    le_trans hS_vi (mul_le_mul_of_nonneg_right hCS_le hη_nn),
    le_trans hS_vj (mul_le_mul_of_nonneg_right hCS_le hη_nn),
    le_trans hEq7_XD (mul_le_mul_of_nonneg_right hCXD_le hη_nn),
    le_trans hSwap (mul_le_mul_of_nonneg_right hCswap_le hη_nn),
    le_trans hPos_vi (mul_le_mul_of_nonneg_right hCSb_le hη_nn),
    le_trans hPos_vj (mul_le_mul_of_nonneg_right hCSb_le hη_nn)⟩

end Section7

end ColadangeloCHSHNoCross
