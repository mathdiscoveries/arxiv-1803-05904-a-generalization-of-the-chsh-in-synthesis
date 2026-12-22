/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Part4
public import ColadangeloCHSHNoCross.Part5Simplex

set_option autoImplicit false

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

universe uA uB

/-! ### 1. Generic Hilbert–Schmidt Lifting & Positive-Operator Cauchy–Schwarz Helpers -/

section HSLifting

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-- Real Hilbert–Schmidt norm `‖Φ‖_HS = √(hsNormSq Φ)`. -/
def hsNorm (Φ : StrongDual ℂ H_B →L[ℂ] H_A) : ℝ :=
  Real.sqrt (hsNormSq Φ)

lemma hsNorm_nonneg (Φ : StrongDual ℂ H_B →L[ℂ] H_A) : 0 ≤ hsNorm Φ :=
  Real.sqrt_nonneg _

lemma hsNorm_sq (Φ : StrongDual ℂ H_B →L[ℂ] H_A) : hsNorm Φ ^ 2 = hsNormSq Φ :=
  Real.sq_sqrt (hsNormSq_nonneg Φ)

lemma hsNorm_zero : hsNorm (0 : StrongDual ℂ H_B →L[ℂ] H_A) = 0 := by
  unfold hsNorm; rw [hsNormSq_zero, Real.sqrt_zero]

lemma hsNorm_eq_zero_iff {Φ : StrongDual ℂ H_B →L[ℂ] H_A} (hΦ : IsHilbertSchmidt Φ) :
    hsNorm Φ = 0 ↔ Φ = 0 := by
  rw [← hsNormSq_eq_zero_iff hΦ, ← hsNorm_sq, sq_eq_zero_iff]

lemma hsNorm_smul (c : ℂ) (Φ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsNorm (c • Φ) = ‖c‖ * hsNorm Φ := by
  unfold hsNorm
  rw [hsNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

lemma hsNorm_sub_rev (Φ Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsNorm (Φ - Ψ) = hsNorm (Ψ - Φ) := by
  unfold hsNorm hsNormSq
  apply congrArg Real.sqrt
  refine tsum_congr fun i => ?_
  simp only [ContinuousLinearMap.sub_apply]
  rw [norm_sub_rev]

lemma hsNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → (StrongDual ℂ H_B →L[ℂ] H_A))
    (hf : ∀ i ∈ s, IsHilbertSchmidt (f i)) :
    hsNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hsNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsNorm_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ht_hs : IsHilbertSchmidt (∑ i ∈ t, f i) :=
      isHilbertSchmidt_sum t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 := hsNorm_add_le (hf a (Finset.mem_insert_self _ _)) ht_hs
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    change hsNorm (f a + ∑ i ∈ t, f i) ≤ hsNorm (f a) + hsNorm (∑ i ∈ t, f i) at h1
    linarith

lemma hsNorm_tensorAct_le (A : H_A →L[ℂ] H_A) (B : H_B →L[ℂ] H_B)
    {Φ : StrongDual ℂ H_B →L[ℂ] H_A} (hΦ : IsHilbertSchmidt Φ) :
    hsNorm (tensorAct A B Φ) ≤ ‖A‖ * ‖B‖ * hsNorm Φ := by
  unfold hsNorm
  calc Real.sqrt (hsNormSq (tensorAct A B Φ))
      ≤ Real.sqrt (‖A‖ ^ 2 * ‖B‖ ^ 2 * hsNormSq Φ) := Real.sqrt_le_sqrt (hsNormSq_tensorAct_le A B hΦ)
    _ = ‖A‖ * ‖B‖ * Real.sqrt (hsNormSq Φ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (norm_nonneg A), Real.sqrt_sq (norm_nonneg B)]

lemma hsNorm_tensorAct_left_le_of_pointwise {M N : H_A →L[ℂ] H_A} {C : ℝ} (hC : 0 ≤ C)
    (hpt : ∀ x : H_A, ‖M x‖ ≤ C * ‖N x‖)
    {Φ : StrongDual ℂ H_B →L[ℂ] H_A} (hΦ : IsHilbertSchmidt Φ) :
    hsNorm (tensorAct M (1 : H_B →L[ℂ] H_B) Φ) ≤ C * hsNorm (tensorAct N (1 : H_B →L[ℂ] H_B) Φ) := by
  have hsq : hsNormSq (tensorAct M (1 : H_B →L[ℂ] H_B) Φ) ≤ C ^ 2 * hsNormSq (tensorAct N (1 : H_B →L[ℂ] H_B) Φ) := by
    have hM := isHilbertSchmidt_tensorAct M (1 : H_B →L[ℂ] H_B) hΦ
    have hN := isHilbertSchmidt_tensorAct N (1 : H_B →L[ℂ] H_B) hΦ
    unfold hsNormSq
    rw [← tsum_mul_left]
    refine hM.tsum_le_tsum (fun k => ?_) (hN.mul_left _)
    have h1 : ∀ A : H_A →L[ℂ] H_A,
        tensorAct A (1 : H_B →L[ℂ] H_B) Φ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B k)) =
        A (Φ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B k))) := fun A => by
      rfl
    rw [h1 M, h1 N]
    have hle := pow_le_pow_left₀ (norm_nonneg _)
      (hpt (Φ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B k)))) 2
    rwa [mul_pow] at hle
  calc hsNorm (tensorAct M (1 : H_B →L[ℂ] H_B) Φ)
      ≤ Real.sqrt (C ^ 2 * hsNormSq (tensorAct N (1 : H_B →L[ℂ] H_B) Φ)) := Real.sqrt_le_sqrt hsq
    _ = C * hsNorm (tensorAct N (1 : H_B →L[ℂ] H_B) Φ) := by
        rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]; rfl

lemma hsNorm_tensorAct_right_le_of_pointwise {M N : H_B →L[ℂ] H_B} {C : ℝ} (hC : 0 ≤ C)
    (hpt : ∀ y : H_B, ‖M y‖ ≤ C * ‖N y‖)
    {Φ : StrongDual ℂ H_B →L[ℂ] H_A} (hΦ : IsHilbertSchmidt Φ) :
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) M Φ) ≤ C * hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) N Φ) := by
  have hflip_eq : ∀ B : H_B →L[ℂ] H_B,
      hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) B Φ) = hsNorm (tensorAct B (1 : H_A →L[ℂ] H_A) (hsFlip Φ)) := by
    intro B; unfold hsNorm
    rw [← hsNormSq_hsFlip (tensorAct (1 : H_A →L[ℂ] H_A) B Φ), hsFlip_tensorAct]
  rw [hflip_eq M, hflip_eq N]
  exact hsNorm_tensorAct_left_le_of_pointwise hC hpt ((isHilbertSchmidt_hsFlip_iff Φ).mpr hΦ)

lemma hsNorm_tensorAct_right_sign_bound {D : H_B →L[ℂ] H_B}
    (hD : ContinuousLinearMap.adjoint D = D) {k : ℝ} (hk : 0 < k)
    {Φ : StrongDual ℂ H_B →L[ℂ] H_A} (hΦ : IsHilbertSchmidt Φ) :
    k * hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (D - (k : ℂ) • signOp D) Φ) ≤
      hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (D * D - ((k ^ 2 : ℝ) : ℂ) • 1) Φ) := by
  have h1 := hsNorm_tensorAct_right_le_of_pointwise (M := D - (k : ℂ) • signOp D)
    (N := D * D - ((k ^ 2 : ℝ) : ℂ) • 1) (C := k⁻¹) (by positivity)
    (fun y => by
      have h := spectral_sign_dist_bound hD hk y
      rw [inv_mul_eq_div, le_div_iff₀ hk, mul_comm]; exact h) hΦ
  have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hk)
  rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hk), one_mul] at hmul

lemma hsNorm_tensorAct_right_posProj_neg_bound {S : H_B →L[ℂ] H_B}
    (hS : ContinuousLinearMap.adjoint S = S) {b : ℝ} (hb : 0 < b)
    {Φ : StrongDual ℂ H_B →L[ℂ] H_A} (hΦ : IsHilbertSchmidt Φ) :
    b * hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj S) Φ) ≤
      hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (S - (b : ℂ) • 1) Φ) := by
  have h1 := hsNorm_tensorAct_right_le_of_pointwise (M := 1 - posProj S)
    (N := S - (b : ℂ) • 1) (C := b⁻¹) (by positivity)
    (fun y => by
      have h := spectral_posProj_neg_bound hS hb y
      rw [inv_mul_eq_div, le_div_iff₀ hb, mul_comm]; exact h) hΦ
  have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hb)
  rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hb), one_mul] at hmul

lemma hsNorm_tensorAct_right_posProj_pos_bound {S : H_B →L[ℂ] H_B}
    (hS : ContinuousLinearMap.adjoint S = S) {b : ℝ} (hb : 0 < b)
    {Φ : StrongDual ℂ H_B →L[ℂ] H_A} (hΦ : IsHilbertSchmidt Φ) :
    b * hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (posProj S) Φ) ≤
      hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (S + (b : ℂ) • 1) Φ) := by
  have h1 := hsNorm_tensorAct_right_le_of_pointwise (M := posProj S)
    (N := S + (b : ℂ) • 1) (C := b⁻¹) (by positivity)
    (fun y => by
      have h := spectral_posProj_pos_bound hS hb y
      rw [inv_mul_eq_div, le_div_iff₀ hb, mul_comm]; exact h) hΦ
  have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hb)
  rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hb), one_mul] at hmul

lemma hsInner_re_le_hsNorm_mul {Φ Ψ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΦ : IsHilbertSchmidt Φ) (hΨ : IsHilbertSchmidt Ψ) :
    |(hsInner Φ Ψ).re| ≤ hsNorm Φ * hsNorm Ψ := by
  exact (Complex.abs_re_le_norm _).trans (norm_hsInner_le hΦ hΨ)

lemma hsNorm_tensorAct_left_selfAdjoint_involution {U : H_A →L[ℂ] H_A}
    (hUsa : ContinuousLinearMap.adjoint U = U) (hU2 : U * U = 1)
    {Φ : StrongDual ℂ H_B →L[ℂ] H_A} (hΦ : IsHilbertSchmidt Φ) :
    hsNorm (tensorAct U (1 : H_B →L[ℂ] H_B) Φ) = hsNorm Φ := by
  unfold hsNorm; congr 1
  have h1 := hsInner_self (tensorAct U (1 : H_B →L[ℂ] H_B) Φ)
  rw [hsInner_tensorAct U (1 : H_B →L[ℂ] H_B) (isHilbertSchmidt_tensorAct U (1 : H_B →L[ℂ] H_B) hΦ) hΦ, ← tensorAct_mul,
      hUsa, adjoint_one_eq] at h1
  rw [hU2, one_mul, tensorAct_one_one, hsInner_self] at h1
  exact_mod_cast h1.symm

lemma hsNorm_tensorAct_right_selfAdjoint_involution {V : H_B →L[ℂ] H_B}
    (hVsa : ContinuousLinearMap.adjoint V = V) (hV2 : V * V = 1)
    {Φ : StrongDual ℂ H_B →L[ℂ] H_A} (hΦ : IsHilbertSchmidt Φ) :
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) V Φ) = hsNorm Φ := by
  unfold hsNorm; congr 1
  have h1 := hsInner_self (tensorAct (1 : H_A →L[ℂ] H_A) V Φ)
  rw [hsInner_tensorAct (1 : H_A →L[ℂ] H_A) V (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) V hΦ) hΦ, ← tensorAct_mul,
      adjoint_one_eq, hVsa] at h1
  rw [one_mul, hV2, tensorAct_one_one, hsInner_self] at h1
  exact_mod_cast h1.symm

lemma hsNorm_tensorAct_unitary {U : H_A →L[ℂ] H_A} {V : H_B →L[ℂ] H_B}
    (hU : ContinuousLinearMap.adjoint U * U = 1)
    (hV : ContinuousLinearMap.adjoint V * V = 1)
    {Φ : StrongDual ℂ H_B →L[ℂ] H_A} (hΦ : IsHilbertSchmidt Φ) :
    hsNorm (tensorAct U V Φ) = hsNorm Φ := by
  unfold hsNorm; congr 1
  have h1 := hsInner_self (tensorAct U V Φ)
  rw [hsInner_tensorAct U V (isHilbertSchmidt_tensorAct U V hΦ) hΦ, ← tensorAct_mul] at h1
  rw [hU, hV, tensorAct_one_one, hsInner_self] at h1
  exact_mod_cast h1.symm

/-- Generic real positive-semidefinite quadratic bound on `StrongDual ℂ H_B →L[ℂ] H_A`:
if `R` is a linear endomorphism on HS states that is symmetric, positive (`0 ≤ (hsInner Φ (R Φ)).re`),
and bounded (`hsNorm (R Φ) ≤ M * hsNorm Φ`), then `hsNorm (R Φ) ^ 2 ≤ M * (hsInner Φ (R Φ)).re`. -/
lemma hsNorm_sq_le_bound_mul_inner_of_pos
    (R : (StrongDual ℂ H_B →L[ℂ] H_A) → (StrongDual ℂ H_B →L[ℂ] H_A))
    (hR_hs : ∀ Φ, IsHilbertSchmidt Φ → IsHilbertSchmidt (R Φ))
    (hR_add : ∀ Φ Ψ, R (Φ + Ψ) = R Φ + R Ψ)
    (hR_smul : ∀ (c : ℝ) Φ, R ((c : ℂ) • Φ) = (c : ℂ) • R Φ)
    (hR_sym : ∀ Φ Ψ, IsHilbertSchmidt Φ → IsHilbertSchmidt Ψ →
      (hsInner Φ (R Ψ)).re = (hsInner (R Φ) Ψ).re)
    (hR_pos : ∀ Φ, IsHilbertSchmidt Φ → 0 ≤ (hsInner Φ (R Φ)).re)
    {M : ℝ} (hM : 0 ≤ M)
    (hR_bound : ∀ Φ, IsHilbertSchmidt Φ → hsNorm (R Φ) ≤ M * hsNorm Φ)
    {Φ : StrongDual ℂ H_B →L[ℂ] H_A} (hΦ : IsHilbertSchmidt Φ) :
    hsNorm (R Φ) ^ 2 ≤ M * (hsInner Φ (R Φ)).re := by
  set Ψ := R Φ
  have hΨ : IsHilbertSchmidt Ψ := hR_hs Φ hΦ
  -- For every `t : ℝ`, `0 ≤ Re ⟪Φ + t Ψ, R (Φ + t Ψ)⟫ = A + 2 B t + C t²`!
  set A := (hsInner Φ (R Φ)).re
  set B := (hsInner Ψ (R Φ)).re
  set C := (hsInner Ψ (R Ψ)).re
  have hB_eq : B = hsNorm Ψ ^ 2 := by
    dsimp only [B, Ψ]; rw [hsInner_self, Complex.ofReal_re, hsNorm_sq]
  have hC_le : C ≤ M * hsNorm Ψ ^ 2 := by
    have h1 := hsInner_re_le_hsNorm_mul hΨ (hR_hs Ψ hΨ)
    have h2 : C ≤ hsNorm Ψ * hsNorm (R Ψ) := (abs_le.mp h1).2
    have h3 := hR_bound Ψ hΨ
    have h4 : hsNorm Ψ * hsNorm (R Ψ) ≤ hsNorm Ψ * (M * hsNorm Ψ) :=
      mul_le_mul_of_nonneg_left h3 (hsNorm_nonneg Ψ)
    nlinarith
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * B * t + C * t ^ 2 := by
    intro t
    have hΦt : IsHilbertSchmidt (Φ + (t : ℂ) • Ψ) :=
      isHilbertSchmidt_add hΦ (isHilbertSchmidt_smul _ hΨ)
    have hp := hR_pos _ hΦt
    rw [hR_add, hR_smul,
        hsInner_add_left hΦ (isHilbertSchmidt_smul _ hΨ) (isHilbertSchmidt_add hΨ (isHilbertSchmidt_smul _ (hR_hs Ψ hΨ))),
        hsInner_add_right hΦ hΨ (isHilbertSchmidt_smul _ (hR_hs Ψ hΨ)),
        hsInner_add_right (isHilbertSchmidt_smul _ hΨ) hΨ (isHilbertSchmidt_smul _ (hR_hs Ψ hΨ)),
        hsInner_smul_right, hsInner_smul_left, hsInner_smul_left, hsInner_smul_right] at hp
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_ofReal, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hp
    have hsym_re : (hsInner Φ (R Ψ)).re = B := hR_sym Φ Ψ hΦ hΨ
    rw [hsym_re] at hp
    change 0 ≤ A + t * B + (t * B + t * (t * C)) at hp
    linarith
  have hdisc : B ^ 2 ≤ A * C := by
    by_cases hC0 : C = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have hq := hquad (-(A + 1) / (2 * B))
        rw [hC0, zero_mul, add_zero] at hq
        have hcalc : A + 2 * B * (-(A + 1) / (2 * B)) = -1 := by
          have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
          field_simp [h2B]; ring
        linarith
      rw [hB0, hC0]; norm_num
    · have hCpos : 0 < C := lt_of_le_of_ne (hR_pos Ψ hΨ) (Ne.symm hC0)
      have hq := hquad (-B / C)
      have hmul := mul_nonneg (le_of_lt hCpos) hq
      have hcalc : C * (A + 2 * B * (-B / C) + C * (-B / C) ^ 2) = A * C - B ^ 2 := by
        field_simp [hC0]; ring
      linarith
  have hA_nn : 0 ≤ A := hR_pos Φ hΦ
  rw [hB_eq] at hdisc
  by_cases hΨ0 : hsNorm Ψ = 0
  · rw [hΨ0, zero_pow (by decide : 2 ≠ 0)]; exact mul_nonneg hM hA_nn
  have hΨ2_pos : 0 < hsNorm Ψ ^ 2 := sq_pos_of_ne_zero hΨ0
  have h1 : hsNorm Ψ ^ 2 * hsNorm Ψ ^ 2 ≤ hsNorm Ψ ^ 2 * (M * A) := by
    have h2 : A * C ≤ A * (M * hsNorm Ψ ^ 2) := mul_le_mul_of_nonneg_left hC_le hA_nn
    nlinarith
  exact le_of_mul_le_mul_left h1 hΨ2_pos

end HSLifting

/-! ### 2. Diagonal Realization of `objW u zStar` (Section 5 Attainment) -/

section DiagonalAttainment

/-- Realize `objW u z` with `crossPenalty = 0` using `idealAngleStrategy` on `evenTwoLayers d hd`
with amplitudes `q_i = √(z_i)` and optimal Bob angles `tan μ_e = 2 √(z_i z_j) / (z_i + z_j)`. -/
lemma exists_strategy_scoreF_eq_objW {d : ℕ} (heven : Even d) (hd : 4 ≤ d)
    (u : Fin d → ℝ) (δ : ℝ) {z : Fin d → ℝ}
    (hz : IsProbSimplex z) (hz_pos : ∀ i : Fin d, 0 < z i) :
    ∃ (S : QuantumStrategy d 2 (EuclideanSpace ℂ (Fin d)) (EuclideanSpace ℂ (Fin d))),
      scoreF hd u δ S = objW u z ∧ crossPenalty hd S = 0 := by
  have hd0 : 0 < d := by omega
  have hmod : d % 2 = 0 := Nat.even_iff.mp heven
  have hvalid := isValidLayerPartition_evenTwoLayers heven hd
  let q : Fin d → ℝ := fun i => Real.sqrt (z i)
  have hq : ∑ i : Fin d, (q i) ^ 2 = 1 := by
    have h1 : ∀ i : Fin d, (q i) ^ 2 = z i := fun i => Real.sq_sqrt (hz.1 i)
    simp_rw [h1]; exact hz.2
  let μ : Fin 2 → (Fin d × Fin d) → ℝ := fun _ e =>
    Real.arctan (2 * Real.sqrt (z e.1 * z e.2) / (z e.1 + z e.2))
  let S := idealAngleStrategy (evenTwoLayers d hd) hvalid hq μ
  have hC0 : crossPenalty hd S = 0 := by
    unfold crossPenalty
    exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      diffBlockProb_idealAngleStrategy (evenTwoLayers d hd) hvalid hq μ l r s
  refine ⟨S, ?_, hC0⟩
  unfold scoreF objW
  rw [hC0, mul_zero, sub_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [S]
  have he_mem : cycleEdge k ∈ (evenTwoLayers d hd ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩).pairs := by
    unfold evenTwoLayers cycleEdge
    simp only [List.mem_map, List.mem_range]
    refine ⟨k.val / 2, by omega, ?_⟩
    have hdiv : 2 * (k.val / 2) + k.val % 2 = k.val := Nat.div_add_mod k.val 2
    ext <;> simp [hdiv, Nat.mod_eq_of_lt k.isLt]
  have hH := pairCHSH_idealAngleStrategy (evenTwoLayers d hd) hvalid hq μ
    ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ he_mem
  have hm1 := stratMargA_idealAngleStrategy (evenTwoLayers d hd) hvalid hq μ (cycleEdge k).1
  have hm2 := stratMargA_idealAngleStrategy (evenTwoLayers d hd) hvalid hq μ (cycleEdge k).2
  rw [hH, hm1, hm2]
  set x := z (cycleEdge k).1
  set y := z (cycleEdge k).2
  have hx : 0 < x := hz_pos (cycleEdge k).1
  have hy : 0 < y := hz_pos (cycleEdge k).2
  have hxy : 0 < x + y := by linarith
  have hq1 : (q (cycleEdge k).1) ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hq2 : (q (cycleEdge k).2) ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
  have hq12 : q (cycleEdge k).1 * q (cycleEdge k).2 = Real.sqrt (x * y) :=
    (Real.sqrt_mul (le_of_lt hx) y).symm
  rw [hq1, hq2, mul_assoc 4, hq12]
  dsimp only [μ]
  set t := 2 * Real.sqrt (x * y) / (x + y)
  have hcos : Real.cos (Real.arctan t) = 1 / Real.sqrt (1 + t ^ 2) := Real.cos_arctan t
  have hsin : Real.sin (Real.arctan t) = t / Real.sqrt (1 + t ^ 2) := Real.sin_arctan t
  have hden : Real.sqrt (1 + t ^ 2) = Real.sqrt ((x + y) ^ 2 + 4 * x * y) / (x + y) := by
    have h1 : 1 + t ^ 2 = ((x + y) ^ 2 + 4 * x * y) / (x + y) ^ 2 := by
      dsimp only [t]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hxy]; ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hxy)]
  have hsq_pos : 0 < Real.sqrt ((x + y) ^ 2 + 4 * x * y) := Real.sqrt_pos.mpr (by positivity)
  have hH_val : 2 * (x + y) * Real.cos (Real.arctan t) + 4 * Real.sqrt (x * y) * Real.sin (Real.arctan t) =
      2 * Real.sqrt ((x + y) ^ 2 + 4 * x * y) := by
    rw [hcos, hsin, hden]
    dsimp only [t]
    field_simp [ne_of_gt hxy, ne_of_gt hsq_pos]
    rw [Real.sq_sqrt (by positivity : 0 ≤ x * y),
      Real.sq_sqrt (by positivity : 0 ≤ (x + y) ^ 2 + x * y * 4)]
    ring
  rw [hH_val]

end DiagonalAttainment

end ColadangeloCHSHNoCross
