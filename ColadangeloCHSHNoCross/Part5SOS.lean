/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Part5Residual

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

/-- Bamps–Pironio linear maps `bpR`, `bpL`, `bpK` on bipartite HS states for reflections
`Z, X` on `H_A` and `U, V` on `H_B` (`S = U + V`, `D = U - V`). -/
def bpR (Z X : H_A →L[ℂ] H_A) (U V : H_B →L[ℂ] H_B) (a : ℝ)
    (Φ : StrongDual ℂ H_B →L[ℂ] H_A) : StrongDual ℂ H_B →L[ℂ] H_A :=
  ((tiltJ a : ℝ) : ℂ) • Φ - (a : ℂ) • tensorAct Z (1 : H_B →L[ℂ] H_B) Φ -
    tensorAct Z (U + V) Φ - tensorAct X (U - V) Φ

def bpL (Z X : H_A →L[ℂ] H_A) (U V : H_B →L[ℂ] H_B) (a : ℝ)
    (Φ : StrongDual ℂ H_B →L[ℂ] H_A) : StrongDual ℂ H_B →L[ℂ] H_A :=
  (2 : ℂ) • tensorAct Z (1 : H_B →L[ℂ] H_B) Φ - ((tiltJ a / 2 : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) (U + V) Φ +
    ((a / 2 : ℝ) : ℂ) • (tensorAct Z (U + V) Φ - tensorAct X (U - V) Φ)

def bpK (Z X : H_A →L[ℂ] H_A) (U V : H_B →L[ℂ] H_B) (a : ℝ)
    (Φ : StrongDual ℂ H_B →L[ℂ] H_A) : StrongDual ℂ H_B →L[ℂ] H_A :=
  (2 : ℂ) • tensorAct X (1 : H_B →L[ℂ] H_B) Φ - ((tiltJ a / 2 : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) (U - V) Φ +
    ((a / 2 : ℝ) : ℂ) • (tensorAct Z (U - V) Φ - tensorAct X (U + V) Φ)

set_option maxHeartbeats 1200000 in
/-- Helper: `hsNormSq (bpL Φ) + hsNormSq (bpK Φ) = 2 * J * (hsInner Φ (bpR Φ)).re`
for self-adjoint involutions `Z, X, U, V`. -/
lemma bamps_pironio_sos {Z X : H_A →L[ℂ] H_A} {U V : H_B →L[ℂ] H_B}
    (hZsa : ContinuousLinearMap.adjoint Z = Z) (hZ2 : Z * Z = 1)
    (hXsa : ContinuousLinearMap.adjoint X = X) (hX2 : X * X = 1)
    (hUsa : ContinuousLinearMap.adjoint U = U) (hU2 : U * U = 1)
    (hVsa : ContinuousLinearMap.adjoint V = V) (hV2 : V * V = 1)
    (a : ℝ) {Φ : StrongDual ℂ H_B →L[ℂ] H_A} (hΦ : IsHilbertSchmidt Φ) :
    hsNormSq (bpL Z X U V a Φ) + hsNormSq (bpK Z X U V a Φ) =
      2 * tiltJ a * (hsInner Φ (bpR Z X U V a Φ)).re := by
  set J := tiltJ a
  have hJ2 : J ^ 2 = 8 + 2 * a ^ 2 := tiltJ_sq a
  set Sop := U + V
  set Dop := U - V
  have hSsa : ContinuousLinearMap.adjoint Sop = Sop := by simp [Sop, map_add, hUsa, hVsa]
  have hDsa : ContinuousLinearMap.adjoint Dop = Dop := by simp [Dop, map_sub, hUsa, hVsa]
  have hSD_sq : Sop * Sop + Dop * Dop = (4 : ℂ) • (1 : H_B →L[ℂ] H_B) := by
    dsimp only [Sop, Dop]
    simp only [add_mul, mul_add, sub_mul, mul_sub, hU2, hV2]
    ext y; simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]; module
  have hSD_anti : Sop * Dop + Dop * Sop = 0 := by
    dsimp only [Sop, Dop]
    simp only [add_mul, mul_add, sub_mul, mul_sub, hU2, hV2]; abel
  -- Clean exact lemma for `hsInner (tensorAct A₁ B₁ Φ) (tensorAct A₂ B₂ Φ)`!
  have hcross : ∀ (A₁ A₂ : H_A →L[ℂ] H_A) (B₁ B₂ : H_B →L[ℂ] H_B),
      ContinuousLinearMap.adjoint A₁ = A₁ → ContinuousLinearMap.adjoint B₁ = B₁ →
      hsInner (tensorAct A₁ B₁ Φ) (tensorAct A₂ B₂ Φ) =
        hsInner Φ (tensorAct (A₁ * A₂) (B₁ * B₂) Φ) := by
    intro A₁ A₂ B₁ B₂ h1 h2
    have h' := hsInner_tensorAct A₁ B₁ hΦ (isHilbertSchmidt_tensorAct A₂ B₂ hΦ)
    rw [h1, h2, ← tensorAct_mul] at h'
    exact h'.symm
  -- Express `hsNormSq (x₁ + x₂ + x₃)` cleanly!
  have hnorm3 : ∀ (u₁ u₂ u₃ : StrongDual ℂ H_B →L[ℂ] H_A),
      IsHilbertSchmidt u₁ → IsHilbertSchmidt u₂ → IsHilbertSchmidt u₃ →
      hsNormSq (u₁ + u₂ + u₃) =
        hsNormSq u₁ + hsNormSq u₂ + hsNormSq u₃ +
        2 * (hsInner u₁ u₂).re + 2 * (hsInner u₁ u₃).re + 2 * (hsInner u₂ u₃).re := by
    intro u₁ u₂ u₃ h1 h2 h3
    rw [hsNormSq_add (isHilbertSchmidt_add h1 h2) h3, hsNormSq_add h1 h2,
        hsInner_add_left h1 h2 h3, Complex.add_re]
    ring
  have hΦ_hs := hΦ
  have hZ1 := isHilbertSchmidt_tensorAct_left Z hΦ
  have hX1 := isHilbertSchmidt_tensorAct_left X hΦ
  have h1S := isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) Sop hΦ
  have h1D := isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) Dop hΦ
  have hZS := isHilbertSchmidt_tensorAct Z Sop hΦ
  have hXD := isHilbertSchmidt_tensorAct X Dop hΦ
  have hZD := isHilbertSchmidt_tensorAct Z Dop hΦ
  have hXS := isHilbertSchmidt_tensorAct X Sop hΦ
  -- Rewrite `bpL` and `bpK` as 3-term sums!
  have hL3 : bpL Z X U V a Φ =
      (2 : ℂ) • tensorAct Z (1 : H_B →L[ℂ] H_B) Φ + ((-(J / 2) : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Sop Φ +
      ((a / 2 : ℝ) : ℂ) • (tensorAct Z Sop Φ - tensorAct X Dop Φ) := by
    unfold bpL
    ext ψ
    simp only [Sop, Dop, J, add_apply, sub_apply, smul_apply, Complex.ofReal_neg,
      neg_smul, sub_eq_add_neg]
  have hK3 : bpK Z X U V a Φ =
      (2 : ℂ) • tensorAct X (1 : H_B →L[ℂ] H_B) Φ + ((-(J / 2) : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Dop Φ +
      ((a / 2 : ℝ) : ℂ) • (tensorAct Z Dop Φ - tensorAct X Sop Φ) := by
    unfold bpK
    ext ψ
    simp only [Sop, Dop, J, add_apply, sub_apply, smul_apply, Complex.ofReal_neg,
      neg_smul, sub_eq_add_neg]
  rw [hL3, hK3,
      hnorm3 _ _ _ (isHilbertSchmidt_smul _ hZ1) (isHilbertSchmidt_smul _ h1S)
        (isHilbertSchmidt_smul _ (isHilbertSchmidt_sub hZS hXD)),
      hnorm3 _ _ _ (isHilbertSchmidt_smul _ hX1) (isHilbertSchmidt_smul _ h1D)
        (isHilbertSchmidt_smul _ (isHilbertSchmidt_sub hZD hXS))]
  -- Evaluate each of the 6 paired groups!
  -- Group 1: `‖2 Z Φ‖² + ‖2 X Φ‖² = 8 ‖Φ‖²`
  have hg1 : hsNormSq ((2 : ℂ) • tensorAct Z (1 : H_B →L[ℂ] H_B) Φ) + hsNormSq ((2 : ℂ) • tensorAct X (1 : H_B →L[ℂ] H_B) Φ) =
      8 * hsNormSq Φ := by
    rw [hsNormSq_smul, hsNormSq_smul, ← hsNorm_sq, ← hsNorm_sq,
        hsNorm_tensorAct_left_selfAdjoint_involution hZsa hZ2 hΦ,
        hsNorm_tensorAct_left_selfAdjoint_involution hXsa hX2 hΦ, hsNorm_sq]
    norm_num; ring
  -- Group 2: `‖(-J/2) S Φ‖² + ‖(-J/2) D Φ‖² = J² ‖Φ‖²`
  have hSD_norm : hsNormSq (tensorAct (1 : H_A →L[ℂ] H_A) Sop Φ) + hsNormSq (tensorAct (1 : H_A →L[ℂ] H_A) Dop Φ) = 4 * hsNormSq Φ := by
    have hS2 : (hsNormSq (tensorAct (1 : H_A →L[ℂ] H_A) Sop Φ) : ℂ) = hsInner Φ (tensorAct (1 : H_A →L[ℂ] H_A) (Sop * Sop) Φ) := by
      rw [← hsInner_self, hcross 1 1 Sop Sop adjoint_one_eq hSsa, one_mul]
    have hD2 : (hsNormSq (tensorAct (1 : H_A →L[ℂ] H_A) Dop Φ) : ℂ) = hsInner Φ (tensorAct (1 : H_A →L[ℂ] H_A) (Dop * Dop) Φ) := by
      rw [← hsInner_self, hcross 1 1 Dop Dop adjoint_one_eq hDsa, one_mul]
    have hsum : ((hsNormSq (tensorAct (1 : H_A →L[ℂ] H_A) Sop Φ) + hsNormSq (tensorAct (1 : H_A →L[ℂ] H_A) Dop Φ) : ℝ) : ℂ) =
        ((4 * hsNormSq Φ : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, hS2, hD2,
          ← hsInner_add_right hΦ (isHilbertSchmidt_tensorAct _ _ hΦ) (isHilbertSchmidt_tensorAct _ _ hΦ),
          ← tensorAct_add_right, hSD_sq, tensorAct_smul_right, hsInner_smul_right,
          tensorAct_one_one, hsInner_self, Complex.ofReal_mul]; norm_num
    exact_mod_cast hsum
  have hg2 : hsNormSq (((-(J / 2) : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Sop Φ) +
      hsNormSq (((-(J / 2) : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Dop Φ) = J ^ 2 * hsNormSq Φ := by
    rw [hsNormSq_smul, hsNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← mul_add, hSD_norm]; ring
  -- Group 3: `‖(a/2)(ZS - XD)Φ‖² + ‖(a/2)(ZD - XS)Φ‖² = 2 a² ‖Φ‖²`!
  have hg3 : hsNormSq (((a / 2 : ℝ) : ℂ) • (tensorAct Z Sop Φ - tensorAct X Dop Φ)) +
      hsNormSq (((a / 2 : ℝ) : ℂ) • (tensorAct Z Dop Φ - tensorAct X Sop Φ)) =
      2 * a ^ 2 * hsNormSq Φ := by
    rw [hsNormSq_smul, hsNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        hsNormSq_sub hZS hXD, hsNormSq_sub hZD hXS]
    have hZ_sum : hsNormSq (tensorAct Z Sop Φ) + hsNormSq (tensorAct Z Dop Φ) = 4 * hsNormSq Φ := by
      have h1 : tensorAct Z Sop Φ = tensorAct Z (1 : H_B →L[ℂ] H_B) (tensorAct (1 : H_A →L[ℂ] H_A) Sop Φ) := by rw [← tensorAct_mul]; simp
      have h2 : tensorAct Z Dop Φ = tensorAct Z (1 : H_B →L[ℂ] H_B) (tensorAct (1 : H_A →L[ℂ] H_A) Dop Φ) := by rw [← tensorAct_mul]; simp
      rw [h1, h2, ← hsNorm_sq, ← hsNorm_sq,
          hsNorm_tensorAct_left_selfAdjoint_involution hZsa hZ2 h1S,
          hsNorm_tensorAct_left_selfAdjoint_involution hZsa hZ2 h1D, hsNorm_sq, hsNorm_sq, hSD_norm]
    have hX_sum : hsNormSq (tensorAct X Dop Φ) + hsNormSq (tensorAct X Sop Φ) = 4 * hsNormSq Φ := by
      have h1 : tensorAct X Dop Φ = tensorAct X (1 : H_B →L[ℂ] H_B) (tensorAct (1 : H_A →L[ℂ] H_A) Dop Φ) := by rw [← tensorAct_mul]; simp
      have h2 : tensorAct X Sop Φ = tensorAct X (1 : H_B →L[ℂ] H_B) (tensorAct (1 : H_A →L[ℂ] H_A) Sop Φ) := by rw [← tensorAct_mul]; simp
      rw [h1, h2, ← hsNorm_sq, ← hsNorm_sq,
          hsNorm_tensorAct_left_selfAdjoint_involution hXsa hX2 h1D,
          hsNorm_tensorAct_left_selfAdjoint_involution hXsa hX2 h1S, hsNorm_sq, hsNorm_sq]
      linarith [hSD_norm]
    have hcross0 : (hsInner (tensorAct Z Sop Φ) (tensorAct X Dop Φ)).re +
        (hsInner (tensorAct Z Dop Φ) (tensorAct X Sop Φ)).re = 0 := by
      rw [hcross Z X Sop Dop hZsa hSsa, hcross Z X Dop Sop hZsa hDsa,
          ← Complex.add_re, ← hsInner_add_right hΦ (isHilbertSchmidt_tensorAct _ _ hΦ)
            (isHilbertSchmidt_tensorAct _ _ hΦ),
          ← tensorAct_add_right, hSD_anti, tensorAct_zero_right, hsInner_zero_right, Complex.zero_re]
    linear_combination (a / 2) ^ 2 * hZ_sum + (a / 2) ^ 2 * hX_sum - 2 * (a / 2) ^ 2 * hcross0
  -- Mixed Group 12: `2 Re ⟪2 Z, (-J/2) S⟫ + 2 Re ⟪2 X, (-J/2) D⟫ = -2 J Re ⟪Φ, (ZS + XD) Φ⟫`!
  have hm12 : 2 * (hsInner ((2 : ℂ) • tensorAct Z (1 : H_B →L[ℂ] H_B) Φ) (((-(J / 2) : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Sop Φ)).re +
      2 * (hsInner ((2 : ℂ) • tensorAct X (1 : H_B →L[ℂ] H_B) Φ) (((-(J / 2) : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Dop Φ)).re =
      -2 * J * ((hsInner Φ (tensorAct Z Sop Φ)).re + (hsInner Φ (tensorAct X Dop Φ)).re) := by
    rw [hsInner_smul_left, hsInner_smul_right, hsInner_smul_left, hsInner_smul_right,
        hcross Z 1 1 Sop hZsa adjoint_one_eq, hcross X 1 1 Dop hXsa adjoint_one_eq,
        mul_one, one_mul, mul_one, one_mul]
    simp only [map_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  -- Mixed Group 13: `2 Re ⟪2 Z, (a/2)(ZS - XD)⟫ + 2 Re ⟪2 X, (a/2)(ZD - XS)⟫ = 0`!
  have hm13 : 2 * (hsInner ((2 : ℂ) • tensorAct Z (1 : H_B →L[ℂ] H_B) Φ) (((a / 2 : ℝ) : ℂ) • (tensorAct Z Sop Φ - tensorAct X Dop Φ))).re +
      2 * (hsInner ((2 : ℂ) • tensorAct X (1 : H_B →L[ℂ] H_B) Φ) (((a / 2 : ℝ) : ℂ) • (tensorAct Z Dop Φ - tensorAct X Sop Φ))).re = 0 := by
    rw [hsInner_smul_left, hsInner_smul_right, hsInner_smul_left, hsInner_smul_right,
        hsInner_sub_right hZ1 hZS hXD, hsInner_sub_right hX1 hZD hXS,
        hcross Z Z 1 Sop hZsa adjoint_one_eq, hcross Z X 1 Dop hZsa adjoint_one_eq,
        hcross X Z 1 Dop hXsa adjoint_one_eq, hcross X X 1 Sop hXsa adjoint_one_eq,
        hZ2, hX2, one_mul, one_mul]
    -- Note `Re ⟪Φ, (ZX ⊗ D) Φ⟫ = Re ⟪Φ, (XZ ⊗ D) Φ⟫` because `(ZX ⊗ D)† = (XZ ⊗ D)`!
    have hZX_XZ : (hsInner Φ (tensorAct (Z * X) Dop Φ)).re = (hsInner Φ (tensorAct (X * Z) Dop Φ)).re := by
      rw [hsInner_tensorAct (Z * X) Dop hΦ hΦ, adjoint_mul_eq, hZsa, hXsa, hDsa,
          ← hsInner_conj_symm, Complex.conj_re]
    simp only [map_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero, hZX_XZ]
    ring
  -- Mixed Group 23: `2 Re ⟪(-J/2) S, (a/2)(ZS - XD)⟫ + 2 Re ⟪(-J/2) D, (a/2)(ZD - XS)⟫ = -2 J a Re ⟪Φ, (Z ⊗ 1) Φ⟫`!
  have hm23 : 2 * (hsInner (((-(J / 2) : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Sop Φ)
        (((a / 2 : ℝ) : ℂ) • (tensorAct Z Sop Φ - tensorAct X Dop Φ))).re +
      2 * (hsInner (((-(J / 2) : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) Dop Φ)
        (((a / 2 : ℝ) : ℂ) • (tensorAct Z Dop Φ - tensorAct X Sop Φ))).re =
      -2 * J * a * (hsInner Φ (tensorAct Z (1 : H_B →L[ℂ] H_B) Φ)).re := by
    rw [hsInner_smul_left, hsInner_smul_right, hsInner_smul_left, hsInner_smul_right,
        hsInner_sub_right h1S hZS hXD, hsInner_sub_right h1D hZD hXS,
        hcross 1 Z Sop Sop adjoint_one_eq hSsa, hcross 1 X Sop Dop adjoint_one_eq hSsa,
        hcross 1 Z Dop Dop adjoint_one_eq hDsa, hcross 1 X Dop Sop adjoint_one_eq hDsa,
        one_mul, one_mul]
    have hZSD : (hsInner Φ (tensorAct Z (Sop * Sop) Φ)).re + (hsInner Φ (tensorAct Z (Dop * Dop) Φ)).re =
        4 * (hsInner Φ (tensorAct Z (1 : H_B →L[ℂ] H_B) Φ)).re := by
      rw [← Complex.add_re, ← hsInner_add_right hΦ (isHilbertSchmidt_tensorAct _ _ hΦ)
            (isHilbertSchmidt_tensorAct _ _ hΦ),
          ← tensorAct_add_right, hSD_sq, tensorAct_smul_right, hsInner_smul_right]
      simp [Complex.mul_re]
    have hXSD : (hsInner Φ (tensorAct X (Sop * Dop) Φ)).re + (hsInner Φ (tensorAct X (Dop * Sop) Φ)).re = 0 := by
      rw [← Complex.add_re, ← hsInner_add_right hΦ (isHilbertSchmidt_tensorAct _ _ hΦ)
            (isHilbertSchmidt_tensorAct _ _ hΦ),
          ← tensorAct_add_right, hSD_anti, tensorAct_zero_right, hsInner_zero_right, Complex.zero_re]
    simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, zero_mul, sub_zero]
    linear_combination -(J * a / 2) * hZSD + (J * a / 2) * hXSD
  -- Evaluate RHS `2 * J * (hsInner Φ (bpR Z X U V a Φ)).re`!
  have hRHS : 2 * J * (hsInner Φ (bpR Z X U V a Φ)).re =
      2 * J ^ 2 * hsNormSq Φ - 2 * J * a * (hsInner Φ (tensorAct Z (1 : H_B →L[ℂ] H_B) Φ)).re -
      2 * J * ((hsInner Φ (tensorAct Z Sop Φ)).re + (hsInner Φ (tensorAct X Dop Φ)).re) := by
    unfold bpR
    rw [hsInner_sub_right hΦ (isHilbertSchmidt_sub (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ hΦ)
          (isHilbertSchmidt_smul _ hZ1)) hZS) hXD,
        hsInner_sub_right hΦ (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ hΦ) (isHilbertSchmidt_smul _ hZ1)) hZS,
        hsInner_sub_right hΦ (isHilbertSchmidt_smul _ hΦ) (isHilbertSchmidt_smul _ hZ1),
        hsInner_smul_right, hsInner_smul_right, hsInner_self]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change 2 * J * (J * hsNormSq Φ - a * (hsInner Φ (tensorAct Z (1 : H_B →L[ℂ] H_B) Φ)).re -
      (hsInner Φ (tensorAct Z Sop Φ)).re - (hsInner Φ (tensorAct X Dop Φ)).re) = _
    ring
  rw [hRHS]
  linear_combination hg1 + hg2 + hg3 + hm12 + hm13 + hm23 - hsNormSq Φ * hJ2

/-- Algebraic factorization: `bpL Φ - (a/2) • bpR Φ = (J/2 • 1 - a • Z) ((J/2) • Z - S) Φ`. -/
lemma bpL_sub_half_a_bpR {Z X : H_A →L[ℂ] H_A} {U V : H_B →L[ℂ] H_B}
    (hZ2 : Z * Z = 1) (a : ℝ) (Φ : StrongDual ℂ H_B →L[ℂ] H_A) :
    bpL Z X U V a Φ - ((a / 2 : ℝ) : ℂ) • bpR Z X U V a Φ =
      tensorAct (((tiltJ a / 2 : ℝ) : ℂ) • 1 - (a : ℂ) • Z) 1
        (((tiltJ a / 2 : ℝ) : ℂ) • tensorAct Z (1 : H_B →L[ℂ] H_B) Φ - tensorAct (1 : H_A →L[ℂ] H_A) (U + V) Φ) := by
  set J := tiltJ a
  have hsub : ∀ (A : H_A →L[ℂ] H_A) (Ψ₁ Ψ₂ : StrongDual ℂ H_B →L[ℂ] H_A),
      tensorAct A (1 : H_B →L[ℂ] H_B) (Ψ₁ - Ψ₂) =
        tensorAct A (1 : H_B →L[ℂ] H_B) Ψ₁ - tensorAct A (1 : H_B →L[ℂ] H_B) Ψ₂ := by
    intro A Ψ₁ Ψ₂; ext φ; simp [tensorAct]
  have hsubA : ∀ (A₁ A₂ : H_A →L[ℂ] H_A) (Ψ : StrongDual ℂ H_B →L[ℂ] H_A),
      tensorAct (A₁ - A₂) (1 : H_B →L[ℂ] H_B) Ψ =
        tensorAct A₁ (1 : H_B →L[ℂ] H_B) Ψ - tensorAct A₂ (1 : H_B →L[ℂ] H_B) Ψ := by
    intro A₁ A₂ Ψ; ext φ; rfl
  rw [hsubA, tensorAct_smul_left, tensorAct_smul_left, tensorAct_one_one,
      hsub, tensorAct_smul_state, ← tensorAct_mul, ← tensorAct_mul,
      hZ2, one_mul, mul_one, one_mul, tensorAct_one_one]
  unfold bpL bpR
  have hcoef2 : (2 : ℂ) + ((a / 2 : ℝ) : ℂ) * (a : ℂ) = ((J / 2 : ℝ) : ℂ) * ((J / 2 : ℝ) : ℂ) := by
    have : (2 : ℝ) + (a / 2) * a = (J / 2) * (J / 2) := by nlinarith [tiltJ_sq a]
    exact_mod_cast this
  have hsq : ((J / 2 : ℝ) : ℂ) • (((J / 2 : ℝ) : ℂ) • tensorAct Z (1 : H_B →L[ℂ] H_B) Φ) =
      ((2 : ℂ) + ((a / 2 : ℝ) : ℂ) * (a : ℂ)) • tensorAct Z (1 : H_B →L[ℂ] H_B) Φ := by
    rw [smul_smul, hcoef2]
  change _ = ((J / 2 : ℝ) : ℂ) • (((J / 2 : ℝ) : ℂ) • tensorAct Z (1 : H_B →L[ℂ] H_B) Φ - tensorAct (1 : H_A →L[ℂ] H_A) (U + V) Φ) - _
  have dist : ∀ u v : StrongDual ℂ H_B →L[ℂ] H_A,
      ((J / 2 : ℝ) : ℂ) • (u - v) =
        ((J / 2 : ℝ) : ℂ) • u - ((J / 2 : ℝ) : ℂ) • v := by
    intro u v
    ext ψ
    simp only [smul_apply, sub_apply, smul_sub]
  conv_rhs => lhs; rw [dist, hsq]
  ext ψ
  simp only [smul_apply, sub_apply, add_apply]
  unfold J
  push_cast
  module

end Section7

end ColadangeloCHSHNoCross
