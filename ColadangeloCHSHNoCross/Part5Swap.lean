/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Part5Equations

set_option autoImplicit false

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

variable {H_A H_B : Type*}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

lemma tensorAct_sub_state (A : H_A →L[ℂ] H_A) (B : H_B →L[ℂ] H_B)
    (v w : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct A B (v - w) = tensorAct A B v - tensorAct A B w := by
  ext φ
  simp [tensorAct]

lemma tensorAct_sub_right (A : H_A →L[ℂ] H_A) (B C : H_B →L[ℂ] H_B)
    (v : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct A (B - C) v = tensorAct A B v - tensorAct A C v := by
  ext φ
  simp [tensorAct]

lemma tensorAct_right_sub_scalar (S : H_B →L[ℂ] H_B) (b : ℂ)
    (v : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct (1 : H_A →L[ℂ] H_A) (S - b • 1) v =
      tensorAct (1 : H_A →L[ℂ] H_A) S v - b • v := by
  rw [tensorAct_sub_right, tensorAct_smul_right, tensorAct_one_one]

/-- A residual at eigenvalue b controls replacement of D by its scaled sign
when S² + D² = 4I and b² + k² = 4. -/
lemma edge_sign_residual {S D : H_B →L[ℂ] H_B}
    (hD : ContinuousLinearMap.adjoint D = D)
    (hSD : S * S + D * D = (4 : ℂ) • (1 : H_B →L[ℂ] H_B))
    (hS : ‖S‖ ≤ 2) {b k : ℝ} (hb : 0 < b) (hb2 : b ≤ 2)
    (hk : 0 < k) (hbk : 4 - k ^ 2 = b ^ 2)
    {v : StrongDual ℂ H_B →L[ℂ] H_A} (hv : IsHilbertSchmidt v)
    {ε : ℝ} (hε : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) S v - (b : ℂ) • v) ≤ ε) :
    k * hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (D - (k : ℂ) • signOp D) v) ≤ 4 * ε := by
  have hfac : D * D - ((k ^ 2 : ℝ) : ℂ) • 1 =
      -(S + (b : ℂ) • 1) * (S - (b : ℂ) • 1) := by
    have hc : (4 : ℂ) - ((k ^ 2 : ℝ) : ℂ) = (b : ℂ) * b := by
      rw [← Complex.ofReal_mul, ← sq]
      exact_mod_cast hbk
    rw [eq_sub_of_add_eq' hSD, sub_right_comm, ← sub_smul, hc]
    rw [neg_mul, mul_sub, add_mul, add_mul]
    simp only [mul_smul_comm, smul_mul_assoc, one_mul, mul_one, smul_smul]
    abel
  have hnorm : ‖-(S + (b : ℂ) • (1 : H_B →L[ℂ] H_B))‖ ≤ 4 := by
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    have hi : ‖(1 : H_B →L[ℂ] H_B)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith only [hS, hb2, mul_le_of_le_one_right hb.le hi]
  refine (hsNorm_tensorAct_right_sign_bound hD hk hv).trans ?_
  rw [hfac, show (1 : H_A →L[ℂ] H_A) = 1 * 1 from (one_mul _).symm, tensorAct_mul]
  refine (hsNorm_tensorAct_le _ _ (isHilbertSchmidt_tensorAct _ _ hv)).trans ?_
  rw [tensorAct_right_sub_scalar]
  exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _)
    (show ‖(1 : H_A →L[ℂ] H_A)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)).trans hnorm)
    hε (hsNorm_nonneg _) (by norm_num)

/-- The two eigenvalue residuals bound the opposite spectral projections. -/
lemma edge_projection_residuals {S : H_B →L[ℂ] H_B}
    (hS : ContinuousLinearMap.adjoint S = S) {b : ℝ} (hb : 0 < b)
    {v w : StrongDual ℂ H_B →L[ℂ] H_A} (hv : IsHilbertSchmidt v) (hw : IsHilbertSchmidt w)
    {ε : ℝ} (hvε : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) S v - (b : ℂ) • v) ≤ ε)
    (hwε : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) S w + (b : ℂ) • w) ≤ ε) :
    b * hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj S) v) ≤ ε ∧
    b * hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (posProj S) w) ≤ ε := by
  constructor
  · refine (hsNorm_tensorAct_right_posProj_neg_bound hS hb hv).trans ?_
    rwa [tensorAct_right_sub_scalar]
  · refine (hsNorm_tensorAct_right_posProj_pos_bound hS hb hw).trans ?_
    rwa [tensorAct_add_right, tensorAct_smul_right, tensorAct_one_one]

/-- The optimal tilt fixes the relative normalization of the two endpoints. -/
lemma edge_swap_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {k : ℝ} (hk : 0 < k)
    (hk2 : k ^ 2 = (tiltJ (optEdgeTilt x y) / 2) ^ 2 - optEdgeTilt x y ^ 2) :
    (tiltJ (optEdgeTilt x y) / 2 + optEdgeTilt x y) / (k * Real.sqrt x) =
      (Real.sqrt y)⁻¹ := by
  let a := optEdgeTilt x y
  let b := tiltJ a / 2
  have hb : 0 < b := half_pos (tiltJ_pos a)
  change k ^ 2 = b ^ 2 - a ^ 2 at hk2
  change (b + a) / (k * Real.sqrt x) = (Real.sqrt y)⁻¹
  have hxy := add_pos hx hy
  have ht : |(x - y) / (x + y)| < 1 := by
    rw [abs_div, abs_of_pos hxy, div_lt_one hxy, abs_lt]
    constructor <;> linarith
  have ht2 : ((x - y) / (x + y)) ^ 2 < 2 := by
    nlinarith only [sq_abs ((x - y) / (x + y)), ht, abs_nonneg ((x - y) / (x + y))]
  have hr := two_mul_invTilt_div_tiltJ ht2
  change 2 * a / tiltJ a = (x - y) / (x + y) at hr
  have hr' : a / b = (x - y) / (x + y) := by
    rw [← hr]; dsimp only [b]; ring
  have hc : (b + a) * y = (b - a) * x := by
    linarith only [(div_eq_div_iff hb.ne' hxy.ne').mp hr']
  have hba : 0 < b + a := by
    nlinarith only [hb, hk2, sq_pos_of_pos hk]
  have heq : (b + a) ^ 2 * y = k ^ 2 * x := by
    rw [hk2]
    linear_combination (b + a) * hc
  have hs : ((b + a) * Real.sqrt y) ^ 2 = (k * Real.sqrt x) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hy.le, Real.sq_sqrt hx.le, heq]
  rw [← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hs


end ColadangeloCHSHNoCross
