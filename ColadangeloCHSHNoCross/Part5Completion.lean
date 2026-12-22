/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Part5SOS

set_option autoImplicit false

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

universe uA uB

section Section7

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-- An orthogonal projection is contractive, including on the zero space. -/
lemma projection_opNorm_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : H →L[ℂ] H) (hsa : ContinuousLinearMap.adjoint Q = Q)
    (hid : Q * Q = Q) : ‖Q‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x; rw [one_mul]
  have hsq : ‖Q x‖ ^ 2 ≤ ‖x‖ * ‖Q x‖ := by
    have h1 : ⟪Q x, Q x⟫_ℂ = ⟪x, Q x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hsa, ← mul_apply_eq_comp, hid]
    have hre : ‖Q x‖ ^ 2 = (⟪x, Q x⟫_ℂ).re := by
      simpa [inner_self_eq_norm_sq_to_K, sq] using congrArg Complex.re h1
    rw [hre]
    exact le_trans (Complex.re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) x (Q x))
  by_cases h0 : ‖Q x‖ = 0
  · rw [h0]; exact norm_nonneg x
  nlinarith [lt_of_le_of_ne (norm_nonneg (Q x)) (Ne.symm h0)]

/-- Helper: `1 - 2 • P` is a self-adjoint involution with norm `≤ 1` for any orthogonal projection `P`. -/
lemma one_sub_two_proj_props {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P : H →L[ℂ] H}
    (hPsa : ContinuousLinearMap.adjoint P = P) (hPid : P * P = P) :
    let R : H →L[ℂ] H := 1 - (2 : ℂ) • P
    ContinuousLinearMap.adjoint R = R ∧ R * R = 1 ∧ ‖R‖ ≤ 1 := by
  intro R
  have hsa : ContinuousLinearMap.adjoint R = R := by
    dsimp only [R]; rw [map_sub, adjoint_one_eq, map_smulₛₗ, map_ofNat, hPsa]
  have hsq : R * R = 1 := by
    dsimp only [R]
    have h4 : ((2 : ℂ) • P) * ((2 : ℂ) • P) = (4 : ℂ) • P := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hPid]; norm_num
    simp only [sub_mul, mul_sub, one_mul, mul_one, h4]
    ext x; simp only [sub_apply, smul_apply, one_apply_eq_self]; module
  have hnorm : ‖R‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x; rw [one_mul]
    have hsq_x : ‖R x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : ⟪R x, R x⟫_ℂ = ⟪x, x⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hsa, ← mul_apply_eq_comp, hsq]; simp
      simpa [inner_self_eq_norm_sq_to_K, sq] using congrArg Complex.re h1
    nlinarith [norm_nonneg (R x), norm_nonneg x]
  exact ⟨hsa, hsq, hnorm⟩

set_option maxHeartbeats 1200000 in
/-- Completing the two-outcome measurements on a single edge increases each
residual norm by at most eight times the mismatch bound. -/
lemma completed_edge_residual {d : ℕ} (S : QuantumStrategy d 2 H_A H_B)
    (e : Fin d × Fin d) (l : Fin 2) (hne : e.1 ≠ e.2)
    (a : ℝ) (ha_lt2 : |a| < 2) (C_mis η : ℝ) (hC_mis_pos : 0 < C_mis)
    (hη_nn : 0 ≤ η) (v : StrongDual ℂ H_B →L[ℂ] H_A) (hv_hs : IsHilbertSchmidt v) :
    let P0 := S.A 0 e.1 + S.A 0 e.2
    let P1 := S.A (layerAliceQ l 1) e.1 + S.A (layerAliceQ l 1) e.2
    let T0 := S.B (layerBobQ l 0) e.1 + S.B (layerBobQ l 0) e.2
    let T1 := S.B (layerBobQ l 1) e.1 + S.B (layerBobQ l 1) e.2
    let Zhat := (1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A 0 e.2
    let Xhat := (1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A (layerAliceQ l 1) e.2
    let Z := S.A 0 e.1 - S.A 0 e.2
    let X := S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2
    let Bhat : Fin 2 → Fin 2 → (H_B →L[ℂ] H_B) := fun s b =>
      if b.val = 0 then (1 : H_B →L[ℂ] H_B) - S.B (layerBobQ l s) e.2 else S.B (layerBobQ l s) e.2
    v = tensorAct P0 (1 : H_B →L[ℂ] H_B) S.psi →
    hsNorm (tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi - v) ≤ 2 * C_mis * η →
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) T0 S.psi - v) ≤ C_mis * η →
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) T1 S.psi - v) ≤ C_mis * η →
    (∀ s b : Fin 2, ContinuousLinearMap.adjoint (Bhat s b) = Bhat s b ∧
      Bhat s b * Bhat s b = Bhat s b ∧ ‖Bhat s b‖ ≤ 1) ∧
    ∀ s b : Fin 2,
      let Bsb := if b.val = 0 then S.B (layerBobQ l s) e.1 else S.B (layerBobQ l s) e.2
      hsNorm (tensorAct (sec6ResidualOp Zhat Xhat a s b) (Bhat s b) v) ≤
        hsNorm (tensorAct (sec6ResidualOp Z X a s b) Bsb S.psi) + 8 * C_mis * η := by
  intro P0 P1 T0 T1 Zhat Xhat Z X Bhat hv_eq hP1_dist hT0_dist hT1_dist
  set J := tiltJ a
  have hJpos : 0 < J := tiltJ_pos a
  have hZhat := one_sub_two_proj_props ((S.A_pvm 0).1 e.2) ((S.A_pvm 0).2.1 e.2)
  have hXhat := one_sub_two_proj_props ((S.A_pvm (layerAliceQ l 1)).1 e.2) ((S.A_pvm (layerAliceQ l 1)).2.1 e.2)
  -- Operator norm `≤ 1` for orthogonal projections `1 - P1`, `1 - T_s`, `B_{sb}`, `Bhat_{sb}`!
  have hP0_id : P0 * P0 = P0 := by
    dsimp only [P0]; rw [add_mul, mul_add, mul_add, (S.A_pvm 0).2.1 e.1, (S.A_pvm 0).2.1 e.2,
      (S.A_pvm 0).2.2.1 e.1 e.2 hne, (S.A_pvm 0).2.2.1 e.2 e.1 hne.symm]; abel
  have hP1_sa : ContinuousLinearMap.adjoint P1 = P1 := by simp [P1, map_add, (S.A_pvm _).1]
  have hP1_id : P1 * P1 = P1 := by
    dsimp only [P1]; rw [add_mul, mul_add, mul_add, (S.A_pvm _).2.1 e.1, (S.A_pvm _).2.1 e.2,
      (S.A_pvm _).2.2.1 e.1 e.2 hne, (S.A_pvm _).2.2.1 e.2 e.1 hne.symm]; abel
  have h1P1_norm : ‖(1 : H_A →L[ℂ] H_A) - P1‖ ≤ 1 :=
    projection_opNorm_le_one ((1 : H_A →L[ℂ] H_A) - P1) (by simp [map_sub, adjoint_one_eq, hP1_sa])
      (by simp only [sub_mul, mul_sub, one_mul, mul_one, hP1_id]; abel)
  have h1P1_v : hsNorm (tensorAct (1 - P1) (1 : H_B →L[ℂ] H_B) v) ≤ 2 * C_mis * η := by
    have hkill : tensorAct (1 - P1) (1 : H_B →L[ℂ] H_B) (tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi) = 0 := by
      rw [← tensorAct_mul, mul_one, sub_mul, one_mul, hP1_id, sub_self, tensorAct_zero_left]
    have hrew : tensorAct (1 - P1) (1 : H_B →L[ℂ] H_B) v = tensorAct (1 - P1) (1 : H_B →L[ℂ] H_B) (v - tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi) := by
      have hsub : tensorAct (1 - P1) (1 : H_B →L[ℂ] H_B) (v - tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi) =
          tensorAct (1 - P1) (1 : H_B →L[ℂ] H_B) v - tensorAct (1 - P1) (1 : H_B →L[ℂ] H_B) (tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi) := by ext φ; simp [tensorAct]
      rw [hsub, hkill]; ext φ; simp
    rw [hrew]
    calc hsNorm (tensorAct (1 - P1) (1 : H_B →L[ℂ] H_B) (v - tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi))
        ≤ ‖(1 : H_A →L[ℂ] H_A) - P1‖ * ‖(1 : H_B →L[ℂ] H_B)‖ * hsNorm (v - tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi) :=
            hsNorm_tensorAct_le _ _ (isHilbertSchmidt_sub hv_hs (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1))
      _ ≤ 1 * 1 * (2 * C_mis * η) := by
            gcongr; exact hsNorm_nonneg _; exact ContinuousLinearMap.norm_id_le; rw [hsNorm_sub_rev]; exact hP1_dist
      _ = 2 * C_mis * η := by ring
  have h1Ts_v : ∀ s : Fin 2,
      hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (1 - (S.B (layerBobQ l s) e.1 + S.B (layerBobQ l s) e.2)) v) ≤ C_mis * η := by
    intro s
    set Ts := S.B (layerBobQ l s) e.1 + S.B (layerBobQ l s) e.2
    have hTs_sa : ContinuousLinearMap.adjoint Ts = Ts := by simp [Ts, map_add, (S.B_pvm _).1]
    have hTs_id : Ts * Ts = Ts := by
      dsimp only [Ts]; rw [add_mul, mul_add, mul_add, (S.B_pvm _).2.1 e.1, (S.B_pvm _).2.1 e.2,
        (S.B_pvm _).2.2.1 e.1 e.2 hne, (S.B_pvm _).2.2.1 e.2 e.1 hne.symm]; abel
    have h1Ts_norm : ‖(1 : H_B →L[ℂ] H_B) - Ts‖ ≤ 1 :=
      projection_opNorm_le_one ((1 : H_B →L[ℂ] H_B) - Ts) (by simp [map_sub, adjoint_one_eq, hTs_sa])
        (by simp only [sub_mul, mul_sub, one_mul, mul_one, hTs_id]; abel)
    have hkill : tensorAct (1 : H_A →L[ℂ] H_A) (1 - Ts) (tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) = 0 := by
      rw [← tensorAct_mul, one_mul, sub_mul, one_mul, hTs_id, sub_self, tensorAct_zero_right]
    have hrew : tensorAct (1 : H_A →L[ℂ] H_A) (1 - Ts) v = tensorAct (1 : H_A →L[ℂ] H_A) (1 - Ts) (v - tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) := by
      have hsub : tensorAct (1 : H_A →L[ℂ] H_A) (1 - Ts) (v - tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) =
          tensorAct (1 : H_A →L[ℂ] H_A) (1 - Ts) v - tensorAct (1 : H_A →L[ℂ] H_A) (1 - Ts) (tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) := by ext φ; simp [tensorAct]; abel
      rw [hsub, hkill]; ext φ; simp
    rw [hrew]
    have hdist : hsNorm (v - tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) ≤ C_mis * η := by
      fin_cases s <;> [rw [hsNorm_sub_rev]; rw [hsNorm_sub_rev]] <;> [exact hT0_dist; exact hT1_dist]
    calc hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (1 - Ts) (v - tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi))
        ≤ ‖(1 : H_A →L[ℂ] H_A)‖ * ‖(1 : H_B →L[ℂ] H_B) - Ts‖ * hsNorm (v - tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) :=
            hsNorm_tensorAct_le _ _ (isHilbertSchmidt_sub hv_hs (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1))
      _ ≤ 1 * 1 * (C_mis * η) := by gcongr; exact hsNorm_nonneg _; exact ContinuousLinearMap.norm_id_le
      _ = C_mis * η := by ring
  -- Bound each completed residual `hsNorm (tensorAct Rhat_{sb} Bhat_{sb} v)`!
  have hBhat_props : ∀ s b : Fin 2,
      ContinuousLinearMap.adjoint (Bhat s b) = Bhat s b ∧ Bhat s b * Bhat s b = Bhat s b ∧
      ‖Bhat s b‖ ≤ 1 := by
    intro s b
    have hB := S.B_pvm (layerBobQ l s)
    dsimp only [Bhat]; split_ifs
    · have hsa : ContinuousLinearMap.adjoint ((1 : H_B →L[ℂ] H_B) - S.B (layerBobQ l s) e.2) =
          1 - S.B (layerBobQ l s) e.2 := by simp [map_sub, adjoint_one_eq, hB.1]
      have hid : ((1 : H_B →L[ℂ] H_B) - S.B (layerBobQ l s) e.2) * (1 - S.B (layerBobQ l s) e.2) =
          1 - S.B (layerBobQ l s) e.2 := by simp only [sub_mul, mul_sub, one_mul, mul_one, hB.2.1]; abel
      exact ⟨hsa, hid, projection_opNorm_le_one _ hsa hid⟩
    · exact ⟨hB.1 e.2, hB.2.1 e.2, projection_opNorm_le_one _ (hB.1 e.2) (hB.2.1 e.2)⟩
  have hR_norm : ∀ s b : Fin 2, ‖sec6ResidualOp Z X a s b‖ ≤ 3 := by
    intro s b; unfold sec6ResidualOp
    have hZ_le : ‖Z‖ ≤ 1 := by
      have h1 : Z = Zhat * P0 := by
        dsimp only [Z, Zhat, P0]
        rw [sub_mul, one_mul, smul_mul_assoc, mul_add,
          (S.A_pvm 0).2.2.1 e.2 e.1 hne.symm, (S.A_pvm 0).2.1 e.2, zero_add,
          show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
        abel
      rw [h1]
      exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
        (by simpa only [one_mul] using mul_le_mul hZhat.2.2 (projection_opNorm_le_one P0 (by simp [P0, map_add, (S.A_pvm 0).1]) hP0_id) (norm_nonneg _) zero_le_one)
    have hX_le : ‖X‖ ≤ 1 := by
      have h1 : X = Xhat * P1 := by
        dsimp only [X, Xhat, P1]
        rw [sub_mul, one_mul, smul_mul_assoc, mul_add,
          (S.A_pvm _).2.2.1 e.2 e.1 hne.symm, (S.A_pvm _).2.1 e.2, zero_add,
          show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
        abel
      rw [h1]
      exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
        (by simpa only [one_mul] using mul_le_mul hXhat.2.2 (projection_opNorm_le_one P1 hP1_sa hP1_id) (norm_nonneg _) zero_le_one)
    have hJge : (2 : ℝ) ≤ J := by
      have : Real.sqrt 4 ≤ J := le_trans (Real.sqrt_le_sqrt (by norm_num : (4 : ℝ) ≤ 8)) (sqrt_eight_le_tiltJ a)
      rwa [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
    have hw_le : 1 / J ≤ 1 / 2 := by rw [div_le_div_iff₀ hJpos (by norm_num)]; linarith
    have hlam_le : |a / (2 * J)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * J), div_le_iff₀ (by positivity)]
      linarith [abs_lt.mp ha_lt2]
    have hc1 : |a / (2 * J) + (if b.val = 0 then (1 : ℝ) else -1) * (1 / J)| ≤ 1 := by
      have h1 := abs_add_le (a / (2 * J)) ((if b.val = 0 then (1 : ℝ) else -1) * (1 / J))
      have h2 : |(if b.val = 0 then (1 : ℝ) else -1) * (1 / J)| = 1 / J := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / J)]; split_ifs <;> norm_num
      linarith
    have hc2 : |(if s.val = 0 then (1 : ℝ) else -1) * ((if b.val = 0 then (1 : ℝ) else -1) * (1 / J) - a / (2 * J))| ≤ 1 := by
      rw [abs_mul]; have hs1 : |(if s.val = 0 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
      rw [hs1, one_mul]
      have h1 := abs_sub ((if b.val = 0 then (1 : ℝ) else -1) * (1 / J)) (a / (2 * J))
      have h2 : |(if b.val = 0 then (1 : ℝ) else -1) * (1 / J)| = 1 / J := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / J)]; split_ifs <;> norm_num
      linarith
    have htri := norm_sub_le (((1 / 2 : ℝ) : ℂ) • (1 : H_A →L[ℂ] H_A) -
        ((a / (2 * J) + (if b.val = 0 then (1 : ℝ) else -1) * (1 / J) : ℝ) : ℂ) • Z)
      ((((if s.val = 0 then (1 : ℝ) else -1) * ((if b.val = 0 then (1 : ℝ) else -1) * (1 / J) - a / (2 * J)) : ℝ) : ℂ) • X)
    have htri2 := norm_sub_le (((1 / 2 : ℝ) : ℂ) • (1 : H_A →L[ℂ] H_A))
      (((a / (2 * J) + (if b.val = 0 then (1 : ℝ) else -1) * (1 / J) : ℝ) : ℂ) • Z)
    have hn1 : ‖((1 / 2 : ℝ) : ℂ) • (1 : H_A →L[ℂ] H_A)‖ ≤ 1 / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
    have hn2 : ‖((a / (2 * J) + (if b.val = 0 then (1 : ℝ) else -1) * (1 / J) : ℝ) : ℂ) • Z‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hc1 (norm_nonneg Z)).trans (by simpa using hZ_le)
    have hn3 : ‖(((if s.val = 0 then (1 : ℝ) else -1) * ((if b.val = 0 then (1 : ℝ) else -1) * (1 / J) - a / (2 * J)) : ℝ) : ℂ) • X‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hc2 (norm_nonneg X)).trans (by simpa using hX_le)
    linarith
  have hRhat_dist : ∀ s b : Fin 2,
      let Bsb := if b.val = 0 then S.B (layerBobQ l s) e.1 else S.B (layerBobQ l s) e.2
      hsNorm (tensorAct (sec6ResidualOp Zhat Xhat a s b) (Bhat s b) v) ≤
        hsNorm (tensorAct (sec6ResidualOp Z X a s b) Bsb S.psi) + 8 * C_mis * η := by
    intro s b Bsb
    set Rhat := sec6ResidualOp Zhat Xhat a s b
    set R0 := sec6ResidualOp Z X a s b
    set Ts := S.B (layerBobQ l s) e.1 + S.B (layerBobQ l s) e.2
    have hsplit : tensorAct Rhat (Bhat s b) v - tensorAct R0 Bsb S.psi =
        tensorAct (Rhat - R0) (Bhat s b) v + tensorAct R0 (Bhat s b - Bsb) v +
        tensorAct R0 Bsb (v - S.psi) := by
      ext φ; simp [tensorAct, sub_apply]
    have ht1 : hsNorm (tensorAct (Rhat - R0) (Bhat s b) v) ≤ 2 * C_mis * η := by
      have hdiff_op : Rhat - R0 =
          -(((a / (2 * J) + (if b.val = 0 then (1 : ℝ) else -1) * (1 / J)) : ℝ) : ℂ) • (1 - P0) -
          ((((if s.val = 0 then (1 : ℝ) else -1) * ((if b.val = 0 then (1 : ℝ) else -1) * (1 / J) - a / (2 * J))) : ℝ) : ℂ) • (1 - P1) := by
        have hZdiff : Zhat - Z = 1 - P0 := by
          dsimp only [Zhat, Z, P0]; ext x; simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self]; module
        have hXdiff : Xhat - X = 1 - P1 := by
          dsimp only [Xhat, X, P1]; ext x; simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self]; module
        dsimp only [Rhat, R0]; unfold sec6ResidualOp
        rw [← hZdiff, ← hXdiff]; ext x; simp only [sub_apply, smul_apply]; module
      have hkill0 : tensorAct (1 - P0) (Bhat s b) v = 0 := by
        rw [hv_eq, ← tensorAct_mul, mul_one, sub_mul, one_mul, hP0_id, sub_self, tensorAct_zero_left]
      have hact : tensorAct (Rhat - R0) (Bhat s b) v =
          -(((((if s.val = 0 then (1 : ℝ) else -1) * ((if b.val = 0 then (1 : ℝ) else -1) * (1 / J) - a / (2 * J))) : ℝ) : ℂ) •
            tensorAct (1 - P1) (Bhat s b) v) := by
        rw [hdiff_op]
        have hsub : ∀ (A₁ A₂ : H_A →L[ℂ] H_A), tensorAct (A₁ - A₂) (Bhat s b) v =
            tensorAct A₁ (Bhat s b) v - tensorAct A₂ (Bhat s b) v := fun A₁ A₂ => by ext φ; simp [tensorAct]
        rw [hsub, show -(((a / (2 * J) + (if b.val = 0 then (1 : ℝ) else -1) * (1 / J)) : ℝ) : ℂ) • (1 - P0) =
            ((-(a / (2 * J) + (if b.val = 0 then (1 : ℝ) else -1) * (1 / J)) : ℝ) : ℂ) • (1 - P0) by simp,
            tensorAct_smul_left, hkill0, smul_zero, tensorAct_smul_left]
        ext φ; simp only [sub_apply, neg_apply, zero_apply, zero_sub]
      have hcoef_le : |(if s.val = 0 then (1 : ℝ) else -1) *
          ((if b.val = 0 then (1 : ℝ) else -1) * (1 / J) - a / (2 * J))| ≤ 1 := by
        have hJge : (2 : ℝ) ≤ J := by
          have : Real.sqrt 4 ≤ J := le_trans (Real.sqrt_le_sqrt (by norm_num : (4 : ℝ) ≤ 8)) (sqrt_eight_le_tiltJ a)
          rwa [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
        have hw_le : 1 / J ≤ 1 / 2 := by rw [div_le_div_iff₀ hJpos (by norm_num)]; linarith
        have hlam_le : |a / (2 * J)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * J), div_le_iff₀ (by positivity)]
          linarith [abs_lt.mp ha_lt2]
        rw [abs_mul]; have hs1 : |(if s.val = 0 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
        rw [hs1, one_mul]
        have h1 := abs_sub ((if b.val = 0 then (1 : ℝ) else -1) * (1 / J)) (a / (2 * J))
        have h2 : |(if b.val = 0 then (1 : ℝ) else -1) * (1 / J)| = 1 / J := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / J)]; split_ifs <;> norm_num
        linarith
      rw [hact, show -(((((if s.val = 0 then (1 : ℝ) else -1) * ((if b.val = 0 then (1 : ℝ) else -1) * (1 / J) - a / (2 * J))) : ℝ) : ℂ) •
          tensorAct (1 - P1) (Bhat s b) v) =
          ((-(((if s.val = 0 then (1 : ℝ) else -1) * ((if b.val = 0 then (1 : ℝ) else -1) * (1 / J) - a / (2 * J)))) : ℝ) : ℂ) •
          tensorAct (1 : H_A →L[ℂ] H_A) (Bhat s b) (tensorAct (1 - P1) (1 : H_B →L[ℂ] H_B) v) by
            rw [← tensorAct_mul, one_mul, mul_one]; ext φ; simp only [Complex.ofReal_neg, smul_apply, neg_apply, neg_smul]]
      rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      calc _ ≤ 1 * hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (Bhat s b) (tensorAct (1 - P1) (1 : H_B →L[ℂ] H_B) v)) :=
            mul_le_mul_of_nonneg_right hcoef_le (hsNorm_nonneg _)
        _ ≤ 1 * (‖(1 : H_A →L[ℂ] H_A)‖ * ‖Bhat s b‖ * hsNorm (tensorAct (1 - P1) (1 : H_B →L[ℂ] H_B) v)) := by
            gcongr; exact hsNorm_tensorAct_le _ _ (isHilbertSchmidt_tensorAct _ _ hv_hs)
        _ ≤ 1 * (1 * 1 * (2 * C_mis * η)) := by
            gcongr; exact hsNorm_nonneg _; exact ContinuousLinearMap.norm_id_le; exact (hBhat_props s b).2.2
        _ = 2 * C_mis * η := by ring
    have ht2 : hsNorm (tensorAct R0 (Bhat s b - Bsb) v) ≤ 3 * C_mis * η := by
      fin_cases b
      · have hdiffB : Bhat s 0 - Bsb = 1 - Ts := by
          dsimp only [Bhat, Bsb, Ts]; simp only [Fin.val_zero, ↓reduceIte]; abel
        erw [hdiffB, show tensorAct R0 (1 - Ts) v = tensorAct R0 (1 : H_B →L[ℂ] H_B) (tensorAct (1 : H_A →L[ℂ] H_A) (1 - Ts) v) by
          rw [← tensorAct_mul, mul_one, one_mul]]
        calc _ ≤ ‖R0‖ * ‖(1 : H_B →L[ℂ] H_B)‖ * hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (1 - Ts) v) :=
              hsNorm_tensorAct_le _ _ (isHilbertSchmidt_tensorAct _ _ hv_hs)
          _ ≤ 3 * 1 * (C_mis * η) := by
              gcongr; exact hsNorm_nonneg _; exact hR_norm s 0; exact ContinuousLinearMap.norm_id_le; exact h1Ts_v s
          _ = 3 * C_mis * η := by ring
      · have hdiffB : Bhat s 1 - Bsb = 0 := by
          dsimp only [Bhat, Bsb]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte, sub_self]
        erw [hdiffB, tensorAct_zero_right, hsNorm_zero]; positivity
    have ht3 : hsNorm (tensorAct R0 Bsb (v - S.psi)) ≤ 3 * C_mis * η := by
      have hBsb_Ts : Bsb * Ts = Bsb := by
        have hB := S.B_pvm (layerBobQ l s)
        dsimp only [Bsb, Ts]; split_ifs
        · rw [mul_add, hB.2.1 e.1, hB.2.2.1 e.1 e.2 hne, add_zero]
        · rw [mul_add, hB.2.2.1 e.2 e.1 hne.symm, hB.2.1 e.2, zero_add]
      have hBsb_norm : ‖Bsb‖ ≤ 1 := by
        have hB := S.B_pvm (layerBobQ l s)
        dsimp only [Bsb]; split_ifs <;> exact projection_opNorm_le_one _ (hB.1 _) (hB.2.1 _)
      have hrew : tensorAct R0 Bsb (v - S.psi) = tensorAct R0 Bsb (v - tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) := by
        have h1 : tensorAct R0 Bsb (v - S.psi) = tensorAct R0 Bsb v - tensorAct R0 Bsb S.psi := by
          ext φ; simp [tensorAct]
        have h2 : tensorAct R0 Bsb (v - tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) =
            tensorAct R0 Bsb v - tensorAct R0 Bsb (tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) := by
          ext φ; simp [tensorAct]
        rw [h1, h2, ← tensorAct_mul, mul_one, hBsb_Ts]
      rw [hrew]
      have hdist : hsNorm (v - tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) ≤ C_mis * η := by
        fin_cases s <;> rw [hsNorm_sub_rev] <;> [exact hT0_dist; exact hT1_dist]
      calc _ ≤ ‖R0‖ * ‖Bsb‖ * hsNorm (v - tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) :=
            hsNorm_tensorAct_le _ _ (isHilbertSchmidt_sub hv_hs (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1))
        _ ≤ 3 * 1 * (C_mis * η) := by gcongr; exact hsNorm_nonneg _; exact hR_norm s b
        _ = 3 * C_mis * η := by ring
    have htri_all : hsNorm (tensorAct Rhat (Bhat s b) v - tensorAct R0 Bsb S.psi) ≤ 8 * C_mis * η := by
      rw [hsplit]
      have hleft := isHilbertSchmidt_tensorAct (Rhat - R0) (Bhat s b) hv_hs
      have hmid := isHilbertSchmidt_tensorAct R0 (Bhat s b - Bsb) hv_hs
      have h1 := hsNorm_add_le (isHilbertSchmidt_add hleft hmid)
        (isHilbertSchmidt_tensorAct R0 Bsb (isHilbertSchmidt_sub hv_hs S.psi_unit.1))
      have h2 := hsNorm_add_le hleft hmid
      change hsNorm _ ≤ hsNorm (tensorAct (Rhat - R0) (Bhat s b) v + tensorAct R0 (Bhat s b - Bsb) v) +
        hsNorm (tensorAct R0 Bsb (v - S.psi)) at h1
      change hsNorm _ ≤ hsNorm (tensorAct (Rhat - R0) (Bhat s b) v) +
        hsNorm (tensorAct R0 (Bhat s b - Bsb) v) at h2
      linarith only [h1, h2, ht1, ht2, ht3]
    have htri_fin := hsNorm_add_le
      (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct Rhat (Bhat s b) hv_hs)
        (isHilbertSchmidt_tensorAct R0 Bsb S.psi_unit.1))
      (isHilbertSchmidt_tensorAct R0 Bsb S.psi_unit.1)
    have hadd_eq : (tensorAct Rhat (Bhat s b) v - tensorAct R0 Bsb S.psi) + tensorAct R0 Bsb S.psi =
        tensorAct Rhat (Bhat s b) v := by
      ext φ; simp only [add_apply, sub_apply, sub_add_cancel]
    rw [hadd_eq] at htri_fin
    change hsNorm _ ≤ hsNorm (tensorAct Rhat (Bhat s b) v - tensorAct R0 Bsb S.psi) +
      hsNorm (tensorAct R0 Bsb S.psi) at htri_fin
    linarith only [htri_fin, htri_all]
  exact ⟨hBhat_props, hRhat_dist⟩

end Section7

end ColadangeloCHSHNoCross
