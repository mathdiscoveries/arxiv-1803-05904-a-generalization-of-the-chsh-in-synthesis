/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Part5Attainment

set_option autoImplicit false

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

universe uA uB


/-! ### 3. Section 6 Weighted Operator Bound with Residuals (Equations (5) and (6)) -/

section Section6

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-- With `β = (-1)^b`, `z = (-1)^s`, `w = 1/J(a)` and `λ = a/(2J(a))`, Alice's Section 6
residual is `R_{sb} = I/2 - (λ + β w) Z - z (β w - λ) X`. -/
def sec6ResidualOp (Z X : H_A →L[ℂ] H_A) (a : ℝ) (s b : Fin 2) : H_A →L[ℂ] H_A :=
  let J := tiltJ a
  let w := 1 / J
  let lam := a / (2 * J)
  let zv : ℝ := if s.val = 0 then 1 else -1
  let bv : ℝ := if b.val = 0 then 1 else -1
  ((1 / 2 : ℝ) : ℂ) • (1 : H_A →L[ℂ] H_A) -
    ((lam + bv * w : ℝ) : ℂ) • Z -
    ((zv * (bv * w - lam) : ℝ) : ℂ) • X

/-- Section 6 edge residual squared norm `N_k = ∑_{s, b} ‖(R_{sb} ⊗ B_{sb}) ψ‖²`. -/
def edgeResidualSq {d : ℕ} (S : QuantumStrategy d 2 H_A H_B)
    (a : Fin d → ℝ) (k : Fin d) : ℝ :=
  let e := cycleEdge k
  let l : Fin 2 := ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩
  let Z := S.A 0 e.1 - S.A 0 e.2
  let X := S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2
  ∑ s : Fin 2, ∑ b : Fin 2,
    let Bsb := if b.val = 0 then S.B (layerBobQ l s) e.1 else S.B (layerBobQ l s) e.2
    hsNormSq (tensorAct (sec6ResidualOp Z X (a k) s b) Bsb S.psi)

/-- Section 6 positive constant `κ = 17/24 - √2/2 > 0`. -/
def sec6Kappa : ℝ := 17 / 24 - Real.sqrt 2 / 2

lemma sec6Kappa_pos : 0 < sec6Kappa := by
  unfold sec6Kappa
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 < 17 / 12 := by
    have : Real.sqrt 2 ^ 2 < (17 / 12 : ℝ) ^ 2 := by rw [hsq2]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  linarith

private lemma bornProb_pos_proj_nonneg {Φ : StrongDual ℂ H_B →L[ℂ] H_A} (hΦ : IsHilbertSchmidt Φ)
    {A : H_A →L[ℂ] H_A} {B : H_B →L[ℂ] H_B}
    (hA : ∀ x : H_A, 0 ≤ (⟪x, A x⟫_ℂ).re)
    (hBsa : ContinuousLinearMap.adjoint B = B) (hBid : B * B = B) :
    0 ≤ bornProb Φ A B := by
  unfold bornProb
  let Ψ := tensorAct (1 : H_A →L[ℂ] H_A) B Φ
  have hΨ : IsHilbertSchmidt Ψ := isHilbertSchmidt_tensorAct _ B hΦ
  have hEq : hsInner Φ (tensorAct A B Φ) = hsInner Ψ (tensorAct A (1 : H_B →L[ℂ] H_B) Ψ) := by
    have h2 : tensorAct A B Φ = tensorAct (1 : H_A →L[ℂ] H_A) B
        (tensorAct A (1 : H_B →L[ℂ] H_B) Ψ) := by
      unfold Ψ
      rw [← tensorAct_mul, ← tensorAct_mul, one_mul, mul_one, mul_one, hBid]
    rw [h2, hsInner_tensorAct _ B hΦ (isHilbertSchmidt_tensorAct_left A hΨ),
      adjoint_one_eq, hBsa]
  rw [hEq]
  unfold hsInner
  have hsumm : Summable fun k => ⟪Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B k)),
      tensorAct A (1 : H_B →L[ℂ] H_B) Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B k))⟫_ℂ :=
    summable_hsInner_terms (chosenHilbertBasis H_B) hΨ (isHilbertSchmidt_tensorAct_left A hΨ)
  have hre : (∑' k, ⟪Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B k)),
      tensorAct A (1 : H_B →L[ℂ] H_B) Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B k))⟫_ℂ).re =
      ∑' k, (⟪Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B k)),
      A (Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B k)))⟫_ℂ).re := by
    exact Complex.reCLM.map_tsum hsumm
  rw [hre]
  exact tsum_nonneg fun k => hA _

set_option maxHeartbeats 1800000 in
/-- Section 6 single-edge inequality (Equation (5)):
for any `a` with `|a| < 2` and any edge `e = (i, j)` in layer `l`,
`(pairCHSH S l e + a (p_i - p_j)) / J(a) + N_e ≤ p_i + p_j + ∑_s ((1/2) U_{0s} - (1/4 + c) V_{0s} + (1/4 - c) V_{1s})`. -/
lemma section6_edge_bound {d : ℕ} (S : QuantumStrategy d 2 H_A H_B)
    (l : Fin 2) {e : Fin d × Fin d} (he : e.1 ≠ e.2) {a : ℝ} (ha : |a| < 2) :
    let J := tiltJ a
    let c := (1 / 2 : ℝ) * (1 / 2 - |a| / J) ^ 2
    let P0 := S.A 0 e.1 + S.A 0 e.2
    let P1 := S.A (layerAliceQ l 1) e.1 + S.A (layerAliceQ l 1) e.2
    let T : Fin 2 → (H_B →L[ℂ] H_B) := fun s => S.B (layerBobQ l s) e.1 + S.B (layerBobQ l s) e.2
    let Z := S.A 0 e.1 - S.A 0 e.2
    let X := S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2
    let Ne := ∑ s : Fin 2, ∑ b : Fin 2,
      hsNormSq (tensorAct (sec6ResidualOp Z X a s b)
        (if b.val = 0 then S.B (layerBobQ l s) e.1 else S.B (layerBobQ l s) e.2) S.psi)
    (pairCHSH S l e + a * (stratMargA S e.1 - stratMargA S e.2)) / J + Ne ≤
      (stratMargA S e.1 + stratMargA S e.2) +
      ∑ s : Fin 2,
        ((1 / 2 : ℝ) * bornProb S.psi (1 - P0) (T s) -
         (1 / 4 + c) * bornProb S.psi P0 (1 - T s) +
         (1 / 4 - c) * bornProb S.psi P1 (1 - T s)) := by
  intro J c P0 P1 T Z X Ne
  have hJpos : 0 < J := tiltJ_pos a
  have hJ2 : J ^ 2 = 8 + 2 * a ^ 2 := tiltJ_sq a
  set w := 1 / J
  set lam := a / (2 * J)
  set μ := w ^ 2 - lam ^ 2
  have h2wl : 2 * (w ^ 2 + lam ^ 2) = 1 / 4 := by
    dsimp only [w, lam]
    field_simp [ne_of_gt hJpos]; nlinarith [hJ2]
  have hμ_pos : 0 < μ := by
    dsimp only [μ, w, lam]
    have ha2 : a ^ 2 < 4 := by nlinarith [abs_lt.mp ha]
    have h1 : 1 / J ^ 2 - a ^ 2 / (4 * J ^ 2) = (4 - a ^ 2) / (4 * J ^ 2) := by ring
    rw [div_pow, one_pow, div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, h1]
    exact div_pos (by linarith) (by positivity)
  have hc_eq : 1 / 4 - |lam| - μ = c := by
    dsimp only [c, μ, w, lam]
    have habs_lam : |a / (2 * J)| = |a| / (2 * J) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * J)]
    rw [habs_lam]
    field_simp [ne_of_gt hJpos]
    have hsqa : |a| ^ 2 = a ^ 2 := sq_abs a
    nlinarith [hJ2, hsqa]
  -- Algebraic properties of `Z, X, P0, P1`!
  have hA0 := S.A_pvm 0
  have hA1 := S.A_pvm (layerAliceQ l 1)
  have hZsa : ContinuousLinearMap.adjoint Z = Z := by simp [Z, map_sub, hA0.1]
  have hXsa : ContinuousLinearMap.adjoint X = X := by simp [X, map_sub, hA1.1]
  have hZ2 : Z * Z = P0 := by
    dsimp only [Z, P0]
    rw [sub_mul, mul_sub, mul_sub, hA0.2.1 e.1, hA0.2.1 e.2,
        hA0.2.2.1 e.1 e.2 he, hA0.2.2.1 e.2 e.1 he.symm]; abel
  have hX2 : X * X = P1 := by
    dsimp only [X, P1]
    rw [sub_mul, mul_sub, mul_sub, hA1.2.1 e.1, hA1.2.1 e.2,
        hA1.2.2.1 e.1 e.2 he, hA1.2.2.1 e.2 e.1 he.symm]; abel
  have hP0_sa : ContinuousLinearMap.adjoint P0 = P0 := by simp [P0, map_add, hA0.1]
  have hP1_sa : ContinuousLinearMap.adjoint P1 = P1 := by simp [P1, map_add, hA1.1]
  have hP0_id : P0 * P0 = P0 := by
    dsimp only [P0]; rw [add_mul, mul_add, mul_add, hA0.2.1 e.1, hA0.2.1 e.2,
      hA0.2.2.1 e.1 e.2 he, hA0.2.2.1 e.2 e.1 he.symm]; abel
  have hP1_id : P1 * P1 = P1 := by
    dsimp only [P1]; rw [add_mul, mul_add, mul_add, hA1.2.1 e.1, hA1.2.1 e.2,
      hA1.2.2.1 e.1 e.2 he, hA1.2.2.1 e.2 e.1 he.symm]; abel
  have hT_props : ∀ s : Fin 2,
      ContinuousLinearMap.adjoint (T s) = T s ∧ T s * T s = T s ∧
      ContinuousLinearMap.adjoint (1 - T s) = 1 - T s ∧ (1 - T s) * (1 - T s) = 1 - T s := by
    intro s
    have hB := S.B_pvm (layerBobQ l s)
    have hsa : ContinuousLinearMap.adjoint (T s) = T s := by simp [T, map_add, hB.1]
    have hid : T s * T s = T s := by
      dsimp only [T]; rw [add_mul, mul_add, mul_add, hB.2.1 e.1, hB.2.1 e.2,
        hB.2.2.1 e.1 e.2 he, hB.2.2.1 e.2 e.1 he.symm]; abel
    refine ⟨hsa, hid, by simp [map_sub, adjoint_one_eq, hsa], ?_⟩
    simp only [sub_mul, mul_sub, one_mul, mul_one, hid]; abel
  let Y : Fin 2 → (H_A →L[ℂ] H_A) := fun s =>
    let zv : ℝ := if s.val = 0 then 1 else -1
    ((1 / 2 : ℝ) : ℂ) • (1 : H_A →L[ℂ] H_A) +
      (zv : ℂ) • ((lam : ℂ) • X + (μ : ℂ) • (Z * X + X * Z))
  -- Step 1: Inside identity on `(s, b)`!
  have hinside : ∀ (s b : Fin 2),
      let zv : ℝ := if s.val = 0 then 1 else -1
      let bv : ℝ := if b.val = 0 then 1 else -1
      let Bsb := if b.val = 0 then S.B (layerBobQ l s) e.1 else S.B (layerBobQ l s) e.2
      hsNormSq (tensorAct (sec6ResidualOp Z X a s b) Bsb S.psi) ≤
        bornProb S.psi (Y s - (lam : ℂ) • Z - ((bv * w : ℝ) : ℂ) • (Z + (zv : ℂ) • X)) Bsb := by
    intro s b zv bv Bsb
    have hB := S.B_pvm (layerBobQ l s)
    have hBsb_sa : ContinuousLinearMap.adjoint Bsb = Bsb := by
      dsimp only [Bsb]; split_ifs <;> exact hB.1 _
    have hBsb_id : Bsb * Bsb = Bsb := by
      dsimp only [Bsb]; split_ifs <;> exact hB.2.1 _
    have hRsb_sa : ContinuousLinearMap.adjoint (sec6ResidualOp Z X a s b) = sec6ResidualOp Z X a s b := by
      unfold sec6ResidualOp
      simp only [map_sub, map_smulₛₗ, Complex.conj_ofReal, adjoint_one_eq, hZsa, hXsa]
    have hident : Y s - (lam : ℂ) • Z - ((bv * w : ℝ) : ℂ) • (Z + (zv : ℂ) • X) =
        sec6ResidualOp Z X a s b * sec6ResidualOp Z X a s b +
        (((lam + bv * w) ^ 2 : ℝ) : ℂ) • (1 - P0) +
        (((bv * w - lam) ^ 2 : ℝ) : ℂ) • (1 - P1) := by
      have hbv2 : bv ^ 2 = 1 := by dsimp only [bv]; split_ifs <;> norm_num
      have hzv2 : zv ^ 2 = 1 := by dsimp only [zv]; split_ifs <;> norm_num
      have hcoef_id : (1 / 4 : ℝ) + (lam + bv * w) ^ 2 + (bv * w - lam) ^ 2 = 1 / 2 := by
        linear_combination h2wl + 2 * w ^ 2 * hbv2
      have hcoef_zx : (lam + bv * w) * (zv * (bv * w - lam)) = zv * μ := by
        unfold μ
        linear_combination zv * w ^ 2 * hbv2
      have hcoef_q : (zv * (bv * w - lam)) ^ 2 = (bv * w - lam) ^ 2 := by
        rw [mul_pow, hzv2, one_mul]
      unfold sec6ResidualOp Y
      change ((1 / 2 : ℝ) : ℂ) • (1 : H_A →L[ℂ] H_A) +
          (zv : ℂ) • ((lam : ℂ) • X + (μ : ℂ) • (Z * X + X * Z)) -
          (lam : ℂ) • Z - ((bv * w : ℝ) : ℂ) • (Z + (zv : ℂ) • X) =
        (((1 / 2 : ℝ) : ℂ) • 1 - ((lam + bv * w : ℝ) : ℂ) • Z - ((zv * (bv * w - lam) : ℝ) : ℂ) • X) *
        (((1 / 2 : ℝ) : ℂ) • 1 - ((lam + bv * w : ℝ) : ℂ) • Z - ((zv * (bv * w - lam) : ℝ) : ℂ) • X) +
        (((lam + bv * w) ^ 2 : ℝ) : ℂ) • (1 - P0) +
        (((bv * w - lam) ^ 2 : ℝ) : ℂ) • (1 - P1)
      -- Collect the two diagonal squares and the mixed product before
      -- expanding their coefficients. The operators need not commute.
      let p : ℂ := ((lam + bv * w : ℝ) : ℂ)
      let q : ℂ := ((zv * (bv * w - lam) : ℝ) : ℂ)
      let t : ℂ := ((1 / 2 : ℝ) : ℂ)
      have hp : p * p = (((lam + bv * w) ^ 2 : ℝ) : ℂ) := by
        unfold p
        rw [← Complex.ofReal_mul, sq]
      have hq : q * q = (((bv * w - lam) ^ 2 : ℝ) : ℂ) := by
        unfold q
        rw [← Complex.ofReal_mul, ← sq, hcoef_q]
      have hpq : p * q = (zv : ℂ) * (μ : ℂ) := by
        unfold p q
        rw [← Complex.ofReal_mul, hcoef_zx, Complex.ofReal_mul]
      have ht : t * t + p * p + q * q = t := by
        rw [hp, hq]
        unfold t
        rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
        congr 1
        linarith only [hcoef_id]
      have hsq : (t • (1 : H_A →L[ℂ] H_A) - p • Z - q • X) *
          (t • 1 - p • Z - q • X) + (p * p) • (1 - P0) + (q * q) • (1 - P1) =
          t • 1 - ((t + t) * p) • Z - ((t + t) * q) • X +
          (p * q) • (Z * X + X * Z) := by
        conv_rhs => lhs; lhs; lhs; rw [← ht]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hZ2, hX2]
        module
      have htt : t + t = 1 := by unfold t; norm_num
      rw [htt, one_mul, one_mul, hp, hq, hpq] at hsq
      rw [hsq]
      unfold p q t
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      module
    have hborn_R2 : bornProb S.psi (sec6ResidualOp Z X a s b * sec6ResidualOp Z X a s b) Bsb =
        hsNormSq (tensorAct (sec6ResidualOp Z X a s b) Bsb S.psi) := by
      unfold bornProb
      let R := sec6ResidualOp Z X a s b
      have h1 := hsInner_tensorAct R Bsb S.psi_unit.1
        (isHilbertSchmidt_tensorAct R Bsb S.psi_unit.1)
      change ContinuousLinearMap.adjoint R = R at hRsb_sa
      rw [← tensorAct_mul, hRsb_sa, hBsb_sa, hBsb_id, hsInner_self] at h1
      exact (congrArg Complex.re h1).trans (Complex.ofReal_re _)
    have hnn1 : 0 ≤ bornProb S.psi ((((lam + bv * w) ^ 2 : ℝ) : ℂ) • (1 - P0)) Bsb := by
      apply bornProb_pos_proj_nonneg S.psi_unit.1 _ hBsb_sa hBsb_id
      intro x
      simp only [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      refine mul_nonneg (sq_nonneg _) ?_
      have h1P : (1 - P0) * (1 - P0) = 1 - P0 := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, hP0_id]; abel
      have h1P_sa : ContinuousLinearMap.adjoint (1 - P0) = 1 - P0 := by
        simp [map_sub, adjoint_one_eq, hP0_sa]
      have hin : ⟪x, (1 - P0) x⟫_ℂ = ⟪(1 - P0) x, (1 - P0) x⟫_ℂ := by
        calc ⟪x, (1 - P0) x⟫_ℂ = ⟪x, ((1 - P0) * (1 - P0)) x⟫_ℂ := by rw [h1P]
          _ = ⟪(1 - P0) x, (1 - P0) x⟫_ℂ := by
              rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, h1P_sa]
      rw [hin, inner_self_re_eq_norm_sq]
      exact sq_nonneg _
    have hnn2 : 0 ≤ bornProb S.psi ((((bv * w - lam) ^ 2 : ℝ) : ℂ) • (1 - P1)) Bsb := by
      apply bornProb_pos_proj_nonneg S.psi_unit.1 _ hBsb_sa hBsb_id
      intro x
      simp only [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      refine mul_nonneg (sq_nonneg _) ?_
      have h1P : (1 - P1) * (1 - P1) = 1 - P1 := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, hP1_id]; abel
      have h1P_sa : ContinuousLinearMap.adjoint (1 - P1) = 1 - P1 := by
        simp [map_sub, adjoint_one_eq, hP1_sa]
      have hin : ⟪x, (1 - P1) x⟫_ℂ = ⟪(1 - P1) x, (1 - P1) x⟫_ℂ := by
        calc ⟪x, (1 - P1) x⟫_ℂ = ⟪x, ((1 - P1) * (1 - P1)) x⟫_ℂ := by rw [h1P]
          _ = ⟪(1 - P1) x, (1 - P1) x⟫_ℂ := by
              rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, h1P_sa]
      rw [hin, inner_self_re_eq_norm_sq]
      exact sq_nonneg _
    have hborn_add : ∀ (A₁ A₂ : H_A →L[ℂ] H_A),
        bornProb S.psi (A₁ + A₂) Bsb = bornProb S.psi A₁ Bsb + bornProb S.psi A₂ Bsb := fun A₁ A₂ => by
      unfold bornProb
      rw [tensorAct_add_left, hsInner_add_right S.psi_unit.1
        (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1),
        Complex.add_re]
    rw [hident, hborn_add, hborn_add, hborn_R2]
    linarith
  -- Step 2: Outside inequality on `1 - T s`!
  have houtside : ∀ s : Fin 2,
      bornProb S.psi (((1 / 4 : ℝ) : ℂ) • ((2 : ℂ) • 1 - P0 - P1) + (c : ℂ) • (P0 + P1)) (1 - T s) ≤
        bornProb S.psi (Y s - (lam : ℂ) • Z) (1 - T s) := by
    intro s
    set zv : ℝ := if s.val = 0 then 1 else -1
    have hzv2 : zv ^ 2 = 1 := by dsimp only [zv]; split_ifs <;> norm_num
    have hdiff_pos : ∀ x : H_A,
        0 ≤ (⟪x, ((Y s - (lam : ℂ) • Z) -
          (((1 / 4 : ℝ) : ℂ) • ((2 : ℂ) • 1 - P0 - P1) + (c : ℂ) • (P0 + P1))) x⟫_ℂ).re := by
      intro x
      have hdecomp : (Y s - (lam : ℂ) • Z) -
          (((1 / 4 : ℝ) : ℂ) • ((2 : ℂ) • 1 - P0 - P1) + (c : ℂ) • (P0 + P1)) =
          ((|lam| : ℝ) : ℂ) • (if 0 ≤ lam then P0 - Z else P0 + Z) +
          ((|lam| : ℝ) : ℂ) • (if 0 ≤ zv * lam then P1 + X else P1 - X) +
          (μ : ℂ) • ((Z + (zv : ℂ) • X) * (Z + (zv : ℂ) • X)) := by
        have hsq_ZX : (Z + (zv : ℂ) • X) * (Z + (zv : ℂ) • X) =
            P0 + P1 + (zv : ℂ) • (Z * X + X * Z) := by
          have hzz : (zv : ℂ) * (zv : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← sq, hzv2, Complex.ofReal_one]
          simp only [add_mul, mul_add, hZ2, hX2, smul_mul_assoc, mul_smul_comm,
            smul_smul, hzz, one_smul, smul_add]
          abel
        rw [hsq_ZX]
        have hlam_z : ((|lam| : ℝ) : ℂ) • (if 0 ≤ lam then P0 - Z else P0 + Z) =
            ((|lam| : ℝ) : ℂ) • P0 - (lam : ℂ) • Z := by
          split_ifs with hl
          · rw [abs_of_nonneg hl, smul_sub]
          · push Not at hl; rw [abs_of_neg hl, smul_add, Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
            congr 1; simp [neg_smul]
        have hlam_x : ((|lam| : ℝ) : ℂ) • (if 0 ≤ zv * lam then P1 + X else P1 - X) =
            ((|lam| : ℝ) : ℂ) • P1 + ((zv * lam : ℝ) : ℂ) • X := by
          have habs_zl : |zv * lam| = |lam| := by
            rw [abs_mul]; have : |zv| = 1 := by dsimp only [zv]; split_ifs <;> norm_num
            rw [this, one_mul]
          split_ifs with hl
          · rw [← habs_zl, abs_of_nonneg hl, smul_add]
          · push Not at hl
            rw [← habs_zl, abs_of_neg hl, smul_sub, Complex.ofReal_neg]
            simp only [neg_smul, sub_neg_eq_add]
        rw [hlam_z, hlam_x]
        unfold Y
        change (((1 / 2 : ℝ) : ℂ) • 1 + (zv : ℂ) • ((lam : ℂ) • X + (μ : ℂ) • (Z * X + X * Z)) -
            (lam : ℂ) • Z) -
          (((1 / 4 : ℝ) : ℂ) • ((2 : ℂ) • 1 - P0 - P1) + (c : ℂ) • (P0 + P1)) = _
        have h14c : ((1 / 4 : ℝ) : ℂ) - (c : ℂ) = ((|lam| : ℝ) : ℂ) + (μ : ℂ) := by
          rw [← Complex.ofReal_sub, ← Complex.ofReal_add]; congr 1; linarith
        ext y
        simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, smul_add, smul_sub,
          smul_smul, ← Complex.ofReal_mul]
        have hhalf : ((1 / 4 : ℝ) : ℂ) * (2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
        rw [hhalf]
        have hP : (((1 / 4 : ℝ) : ℂ) - (c : ℂ)) • P0 y = ((|lam| : ℝ) : ℂ) • P0 y + (μ : ℂ) • P0 y := by
          rw [h14c, add_smul]
        have hQ : (((1 / 4 : ℝ) : ℂ) - (c : ℂ)) • P1 y = ((|lam| : ℝ) : ℂ) • P1 y + (μ : ℂ) • P1 y := by
          rw [h14c, add_smul]
        have hP' : ((1 / 4 : ℝ) : ℂ) • P0 y - (c : ℂ) • P0 y = ((|lam| : ℝ) : ℂ) • P0 y + (μ : ℂ) • P0 y := by
          rw [← sub_smul, hP]
        have hQ' : ((1 / 4 : ℝ) : ℂ) • P1 y - (c : ℂ) • P1 y = ((|lam| : ℝ) : ℂ) • P1 y + (μ : ℂ) • P1 y := by
          rw [← sub_smul, hQ]
        calc _ = (((1 / 4 : ℝ) : ℂ) • P0 y - (c : ℂ) • P0 y) +
                 (((1 / 4 : ℝ) : ℂ) • P1 y - (c : ℂ) • P1 y) +
                 ((zv * lam : ℝ) : ℂ) • X y - (lam : ℂ) • Z y +
                 ((zv * μ : ℝ) : ℂ) • (Z * X) y + ((zv * μ : ℝ) : ℂ) • (X * Z) y := by
                   simp only [Complex.ofReal_mul]; abel
          _ = ((|lam| : ℝ) : ℂ) • P0 y + (μ : ℂ) • P0 y +
              ((|lam| : ℝ) : ℂ) • P1 y + (μ : ℂ) • P1 y +
              ((zv * lam : ℝ) : ℂ) • X y - (lam : ℂ) • Z y +
              ((zv * μ : ℝ) : ℂ) • (Z * X) y + ((zv * μ : ℝ) : ℂ) • (X * Z) y := by
                rw [hP', hQ']; abel
          _ = _ := by
                rw [mul_comm μ zv]
                abel
      rw [hdecomp]
      have hproj_nn : ∀ (M : H_A →L[ℂ] H_A), ContinuousLinearMap.adjoint M = M → M * M = M →
          0 ≤ (⟪x, M x⟫_ℂ).re := fun M hsa hid => by
        have hin : ⟪x, M x⟫_ℂ = ⟪M x, M x⟫_ℂ := by
          calc ⟪x, M x⟫_ℂ = ⟪x, (M * M) x⟫_ℂ := by rw [hid]
            _ = ⟪M x, M x⟫_ℂ := by rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, hsa]
        rw [hin, inner_self_re_eq_norm_sq]
        exact sq_nonneg _
      have ht1 : 0 ≤ (⟪x, (((|lam| : ℝ) : ℂ) • (if 0 ≤ lam then P0 - Z else P0 + Z)) x⟫_ℂ).re := by
        simp only [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        refine mul_nonneg (abs_nonneg lam) ?_
        split_ifs
        · have heq : P0 - Z = (2 : ℂ) • S.A 0 e.2 := by
            dsimp only [P0, Z]; ext y; simp only [add_apply, sub_apply, smul_apply]; module
          rw [heq]; simp only [smul_apply, inner_smul_right, Complex.mul_re, Complex.re_ofNat,
            Complex.im_ofNat, zero_mul, sub_zero]
          exact mul_nonneg (by norm_num) (hproj_nn _ (hA0.1 e.2) (hA0.2.1 e.2))
        · have heq : P0 + Z = (2 : ℂ) • S.A 0 e.1 := by
            dsimp only [P0, Z]; ext y; simp only [add_apply, sub_apply, smul_apply]; module
          rw [heq]; simp only [smul_apply, inner_smul_right, Complex.mul_re, Complex.re_ofNat,
            Complex.im_ofNat, zero_mul, sub_zero]
          exact mul_nonneg (by norm_num) (hproj_nn _ (hA0.1 e.1) (hA0.2.1 e.1))
      have ht2 : 0 ≤ (⟪x, (((|lam| : ℝ) : ℂ) • (if 0 ≤ zv * lam then P1 + X else P1 - X)) x⟫_ℂ).re := by
        simp only [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        refine mul_nonneg (abs_nonneg lam) ?_
        split_ifs
        · have heq : P1 + X = (2 : ℂ) • S.A (layerAliceQ l 1) e.1 := by
            dsimp only [P1, X]; ext y; simp only [add_apply, sub_apply, smul_apply]; module
          rw [heq]; simp only [smul_apply, inner_smul_right, Complex.mul_re, Complex.re_ofNat,
            Complex.im_ofNat, zero_mul, sub_zero]
          exact mul_nonneg (by norm_num) (hproj_nn _ (hA1.1 e.1) (hA1.2.1 e.1))
        · have heq : P1 - X = (2 : ℂ) • S.A (layerAliceQ l 1) e.2 := by
            dsimp only [P1, X]; ext y; simp only [add_apply, sub_apply, smul_apply]; module
          rw [heq]; simp only [smul_apply, inner_smul_right, Complex.mul_re, Complex.re_ofNat,
            Complex.im_ofNat, zero_mul, sub_zero]
          exact mul_nonneg (by norm_num) (hproj_nn _ (hA1.1 e.2) (hA1.2.1 e.2))
      have ht3 : 0 ≤ (⟪x, ((μ : ℂ) • ((Z + (zv : ℂ) • X) * (Z + (zv : ℂ) • X))) x⟫_ℂ).re := by
        simp only [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have hZXsa : ContinuousLinearMap.adjoint (Z + (zv : ℂ) • X) = Z + (zv : ℂ) • X := by
          simp only [map_add, map_smulₛₗ, Complex.conj_ofReal, hZsa, hXsa]
        exact mul_nonneg (le_of_lt hμ_pos) (mul_self_pos hZXsa x)
      simp only [add_apply, inner_add_right, Complex.add_re]
      linarith
    have hnn := bornProb_pos_proj_nonneg S.psi_unit.1 hdiff_pos (hT_props s).2.2.1 (hT_props s).2.2.2
    have hsub : bornProb S.psi ((Y s - (lam : ℂ) • Z) -
        (((1 / 4 : ℝ) : ℂ) • ((2 : ℂ) • 1 - P0 - P1) + (c : ℂ) • (P0 + P1))) (1 - T s) =
        bornProb S.psi (Y s - (lam : ℂ) • Z) (1 - T s) -
        bornProb S.psi (((1 / 4 : ℝ) : ℂ) • ((2 : ℂ) • 1 - P0 - P1) + (c : ℂ) • (P0 + P1)) (1 - T s) := by
      unfold bornProb
      have h1 : tensorAct ((Y s - (lam : ℂ) • Z) -
          (((1 / 4 : ℝ) : ℂ) • ((2 : ℂ) • 1 - P0 - P1) + (c : ℂ) • (P0 + P1))) (1 - T s) S.psi =
          tensorAct (Y s - (lam : ℂ) • Z) (1 - T s) S.psi -
          tensorAct (((1 / 4 : ℝ) : ℂ) • ((2 : ℂ) • 1 - P0 - P1) + (c : ℂ) • (P0 + P1)) (1 - T s) S.psi := by
        ext φ; rfl
      rw [h1, hsInner_sub_right S.psi_unit.1
        (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1),
        Complex.sub_re]
    linarith
  -- Step 3: Sum Step 1 and Step 2 over `s : Fin 2` and simplify using `Y 0 + Y 1 = 1`!
  have hborn_addL : ∀ (A₁ A₂ : H_A →L[ℂ] H_A) (B : H_B →L[ℂ] H_B),
      bornProb S.psi (A₁ + A₂) B = bornProb S.psi A₁ B + bornProb S.psi A₂ B := fun A₁ A₂ B => by
    unfold bornProb; rw [tensorAct_add_left, hsInner_add_right S.psi_unit.1
      (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1), Complex.add_re]
  have hborn_subL : ∀ (A₁ A₂ : H_A →L[ℂ] H_A) (B : H_B →L[ℂ] H_B),
      bornProb S.psi (A₁ - A₂) B = bornProb S.psi A₁ B - bornProb S.psi A₂ B := fun A₁ A₂ B => by
    unfold bornProb
    have h1 : tensorAct (A₁ - A₂) B S.psi = tensorAct A₁ B S.psi - tensorAct A₂ B S.psi := by ext φ; simp [tensorAct]
    rw [h1, hsInner_sub_right S.psi_unit.1
      (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1), Complex.sub_re]
  have hborn_addR : ∀ (A : H_A →L[ℂ] H_A) (B₁ B₂ : H_B →L[ℂ] H_B),
      bornProb S.psi A (B₁ + B₂) = bornProb S.psi A B₁ + bornProb S.psi A B₂ := fun A B₁ B₂ => by
    unfold bornProb; rw [tensorAct_add_right, hsInner_add_right S.psi_unit.1
      (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1), Complex.add_re]
  have hborn_subR : ∀ (A : H_A →L[ℂ] H_A) (B₁ B₂ : H_B →L[ℂ] H_B),
      bornProb S.psi A (B₁ - B₂) = bornProb S.psi A B₁ - bornProb S.psi A B₂ := fun A B₁ B₂ => by
    unfold bornProb
    have h1 : tensorAct A (B₁ - B₂) S.psi = tensorAct A B₁ S.psi - tensorAct A B₂ S.psi := by ext φ; simp [tensorAct]
    rw [h1, hsInner_sub_right S.psi_unit.1
      (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1), Complex.sub_re]
  have hborn_smulL : ∀ (r : ℝ) (A : H_A →L[ℂ] H_A) (B : H_B →L[ℂ] H_B),
      bornProb S.psi ((r : ℂ) • A) B = r * bornProb S.psi A B := fun r A B => by
    unfold bornProb; rw [tensorAct_smul_left, hsInner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hborn_one : bornProb S.psi 1 1 = 1 := by
    unfold bornProb; rw [tensorAct_one_one, hsInner_self, Complex.ofReal_re, S.psi_unit.2]
  -- Evaluate `pairCHSH S l e` as `∑_s (bornProb (Z + (-1)^s X) (B_{s,0} - B_{s,1}))`!
  have hpairCHSH_eq : pairCHSH S l e =
      ∑ s : Fin 2, bornProb S.psi (Z + (((if s.val = 0 then 1 else -1) : ℝ) : ℂ) • X)
        (S.B (layerBobQ l s) e.1 - S.B (layerBobQ l s) e.2) := by
    have hcell : ∀ r s : Fin 2,
        (∑ a : Fin d, ∑ b : Fin d, pairSign e a * pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b) =
        bornProb S.psi (S.A (layerAliceQ l r) e.1 - S.A (layerAliceQ l r) e.2)
                       (S.B (layerBobQ l s) e.1 - S.B (layerBobQ l s) e.2) := by
      intro r s
      have hsum_a : ∀ b : Fin d,
          (∑ a : Fin d, pairSign e a * stratProb S (layerAliceQ l r) (layerBobQ l s) a b) =
          stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
          stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b := fun b => by
        have h1 : ∀ a : Fin d, pairSign e a * stratProb S (layerAliceQ l r) (layerBobQ l s) a b =
            (if a = e.1 then stratProb S (layerAliceQ l r) (layerBobQ l s) a b else 0) -
            (if a = e.2 then stratProb S (layerAliceQ l r) (layerBobQ l s) a b else 0) :=
          fun a => by unfold pairSign; split_ifs <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      have h2 : ∀ b : Fin d,
          (∑ a : Fin d, pairSign e a * pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b) =
          pairSign e b * (stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
                          stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b) := fun b => by
        rw [← hsum_a b, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      simp_rw [h2]
      have h3 : ∀ b : Fin d, pairSign e b * (stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
          stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b) =
          (if b = e.1 then stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
                           stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b else 0) -
          (if b = e.2 then stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
                           stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b else 0) :=
        fun b => by unfold pairSign; split_ifs <;> ring
      simp_rw [h3, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hborn_subR, hborn_subL, hborn_subL]; rfl
    unfold pairCHSH
    simp_rw [hcell]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, mul_zero, mul_one, pow_zero, pow_one,
      one_mul, neg_mul, hborn_addL, hborn_smulL, layerAliceQ]
    change (bornProb S.psi Z (S.B (layerBobQ l 0) e.1 - S.B (layerBobQ l 0) e.2) +
            bornProb S.psi Z (S.B (layerBobQ l 1) e.1 - S.B (layerBobQ l 1) e.2)) +
           (bornProb S.psi X (S.B (layerBobQ l 0) e.1 - S.B (layerBobQ l 0) e.2) +
           -bornProb S.psi X (S.B (layerBobQ l 1) e.1 - S.B (layerBobQ l 1) e.2)) = _
    ring
  -- Sum inside + outside for each `s : Fin 2`!
  have hsum_s : ∀ s : Fin 2,
      (∑ b : Fin 2, hsNormSq (tensorAct (sec6ResidualOp Z X a s b)
          (if b.val = 0 then S.B (layerBobQ l s) e.1 else S.B (layerBobQ l s) e.2) S.psi)) +
      (1 / 4 : ℝ) * (2 * bornProb S.psi 1 (1 - T s) - bornProb S.psi P0 (1 - T s) - bornProb S.psi P1 (1 - T s)) +
      c * (bornProb S.psi P0 (1 - T s) + bornProb S.psi P1 (1 - T s)) ≤
      bornProb S.psi (Y s) 1 - lam * bornProb S.psi Z 1 -
        w * bornProb S.psi (Z + (((if s.val = 0 then 1 else -1) : ℝ) : ℂ) • X)
          (S.B (layerBobQ l s) e.1 - S.B (layerBobQ l s) e.2) := by
    intro s
    have h0 := hinside s 0
    have h1 := hinside s 1
    have hout := houtside s
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] at h0 h1 ⊢
    have h0' : bornProb S.psi (Y s - (lam : ℂ) • Z - ((1 * w : ℝ) : ℂ) • (Z + (((if s.val = 0 then 1 else -1) : ℝ) : ℂ) • X))
          (S.B (layerBobQ l s) e.1) =
        bornProb S.psi (Y s) (S.B (layerBobQ l s) e.1) - lam * bornProb S.psi Z (S.B (layerBobQ l s) e.1) -
        w * bornProb S.psi (Z + (((if s.val = 0 then 1 else -1) : ℝ) : ℂ) • X) (S.B (layerBobQ l s) e.1) := by
      rw [hborn_subL, hborn_subL, hborn_smulL, hborn_smulL, one_mul]
    have h1' : bornProb S.psi (Y s - (lam : ℂ) • Z - (((-1 : ℝ) * w : ℝ) : ℂ) • (Z + (((if s.val = 0 then 1 else -1) : ℝ) : ℂ) • X))
          (S.B (layerBobQ l s) e.2) =
        bornProb S.psi (Y s) (S.B (layerBobQ l s) e.2) - lam * bornProb S.psi Z (S.B (layerBobQ l s) e.2) +
        w * bornProb S.psi (Z + (((if s.val = 0 then 1 else -1) : ℝ) : ℂ) • X) (S.B (layerBobQ l s) e.2) := by
      rw [hborn_subL, hborn_subL, hborn_smulL, hborn_smulL]; ring
    have hout_lhs : bornProb S.psi (((1 / 4 : ℝ) : ℂ) • ((2 : ℂ) • 1 - P0 - P1) + (c : ℂ) • (P0 + P1)) (1 - T s) =
        (1 / 4 : ℝ) * (2 * bornProb S.psi 1 (1 - T s) - bornProb S.psi P0 (1 - T s) - bornProb S.psi P1 (1 - T s)) +
        c * (bornProb S.psi P0 (1 - T s) + bornProb S.psi P1 (1 - T s)) := by
      rw [hborn_addL, hborn_smulL, hborn_smulL, hborn_subL, hborn_subL, hborn_addL P0 P1]
      have h2 : bornProb S.psi ((2 : ℂ) • (1 : H_A →L[ℂ] H_A)) (1 - T s) = 2 * bornProb S.psi 1 (1 - T s) := by
        simpa using hborn_smulL 2 1 (1 - T s)
      rw [h2]
    have hout_rhs : bornProb S.psi (Y s - (lam : ℂ) • Z) (1 - T s) =
        bornProb S.psi (Y s) (1 - T s) - lam * bornProb S.psi Z (1 - T s) := by
      rw [hborn_subL, hborn_smulL]
    have hsum_B : ∀ A : H_A →L[ℂ] H_A,
        bornProb S.psi A (S.B (layerBobQ l s) e.1) + bornProb S.psi A (S.B (layerBobQ l s) e.2) +
        bornProb S.psi A (1 - T s) = bornProb S.psi A 1 := fun A => by
      rw [← hborn_addR, ← hborn_addR]
      have : S.B (layerBobQ l s) e.1 + S.B (layerBobQ l s) e.2 + (1 - T s) = 1 := by
        dsimp only [T]; abel
      rw [this]
    rw [h0'] at h0; rw [h1'] at h1; rw [hout_lhs, hout_rhs] at hout
    conv_rhs => rw [hborn_subR]
    have hZsum := congrArg (fun r : ℝ => lam * r) (hsum_B Z)
    linarith only [hsum_B (Y s), hZsum, h0, h1, hout]
  have htot := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin 2))) => hsum_s s
  have hYsum : ∑ s : Fin 2, bornProb S.psi (Y s) 1 = 1 := by
    rw [Fin.sum_univ_two, ← hborn_addL]
    have hY1 : Y 0 + Y 1 = 1 := by
      unfold Y; simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
      ext x; simp only [add_apply, smul_apply, one_apply_eq_self]
      push_cast
      module
    rw [hY1, hborn_one]
  have hZ_marg : bornProb S.psi Z 1 = stratMargA S e.1 - stratMargA S e.2 := by
    dsimp only [Z]; rw [hborn_subL]; rfl
  have hP0_marg : bornProb S.psi P0 1 = stratMargA S e.1 + stratMargA S e.2 := by
    dsimp only [P0]; rw [hborn_addL]; rfl
  -- Check exact algebraic identity on each `s : Fin 2` for `(1/4)(2 ⟨1-T_s⟩ - ⟨P0(1-T_s)⟩ - ⟨P1(1-T_s)⟩)`!
  have hUV_id : ∀ s : Fin 2,
      (1 / 4 : ℝ) * (2 * bornProb S.psi 1 (1 - T s) - bornProb S.psi P0 (1 - T s) - bornProb S.psi P1 (1 - T s)) =
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * bornProb S.psi P0 1 -
        (1 / 2 : ℝ) * bornProb S.psi (1 - P0) (T s) +
        (1 / 4 : ℝ) * bornProb S.psi P0 (1 - T s) -
        (1 / 4 : ℝ) * bornProb S.psi P1 (1 - T s) := by
    intro s
    have h1 : bornProb S.psi 1 (1 - T s) = 1 - bornProb S.psi 1 (T s) := by
      rw [hborn_subR, hborn_one]
    have h2 : bornProb S.psi (1 - P0) (T s) - bornProb S.psi P0 (1 - T s) =
        bornProb S.psi 1 (T s) - bornProb S.psi P0 1 := by
      rw [hborn_subL, hborn_subR]; ring
    linarith
  have hUV_sum : ∑ s : Fin 2,
      ((1 / 4 : ℝ) * (2 * bornProb S.psi 1 (1 - T s) - bornProb S.psi P0 (1 - T s) - bornProb S.psi P1 (1 - T s)) +
       c * (bornProb S.psi P0 (1 - T s) + bornProb S.psi P1 (1 - T s))) =
      1 - (stratMargA S e.1 + stratMargA S e.2) -
        ∑ s : Fin 2,
          ((1 / 2 : ℝ) * bornProb S.psi (1 - P0) (T s) -
           (1 / 4 + c) * bornProb S.psi P0 (1 - T s) +
           (1 / 4 - c) * bornProb S.psi P1 (1 - T s)) := by
    have hpt : ∀ s : Fin 2,
        (1 / 4 : ℝ) * (2 * bornProb S.psi 1 (1 - T s) - bornProb S.psi P0 (1 - T s) - bornProb S.psi P1 (1 - T s)) +
        c * (bornProb S.psi P0 (1 - T s) + bornProb S.psi P1 (1 - T s)) =
        (1 / 2 : ℝ) - (1 / 2 : ℝ) * (stratMargA S e.1 + stratMargA S e.2) -
          ((1 / 2 : ℝ) * bornProb S.psi (1 - P0) (T s) -
           (1 / 4 + c) * bornProb S.psi P0 (1 - T s) +
           (1 / 4 - c) * bornProb S.psi P1 (1 - T s)) := fun s => by
      rw [hUV_id s, hP0_marg]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have h2lam : 2 * lam = a / J := by dsimp only [lam]; ring
  have hpair_div : (pairCHSH S l e + a * (stratMargA S e.1 - stratMargA S e.2)) / J =
      w * pairCHSH S l e + (2 * lam) * (stratMargA S e.1 - stratMargA S e.2) := by
    rw [h2lam]; dsimp only [w]; ring
  change (pairCHSH S l e + a * (stratMargA S e.1 - stratMargA S e.2)) / J + Ne ≤ _
  rw [hpair_div, hpairCHSH_eq]
  dsimp only [Ne]
  rw [hZ_marg] at htot
  simp only [Fin.sum_univ_two] at htot hUV_sum hYsum ⊢
  linarith only [htot, hUV_sum, hYsum]

/-- Key elementary inequality from Section 6:
for `|a| < 2`, `|u| < 2`, `J = tiltJ a`, `c = (1/2)(1/2 - |a|/J)²`,
`(tiltJ a / tiltJ u) * (1/4 + c) > 5 / 24`. -/
lemma section6_weight_lower_bound {a u : ℝ} (ha : |a| < 2) (hu : |u| < 2) :
    (5 / 24 : ℝ) < (tiltJ a / tiltJ u) * (1 / 4 + (1 / 2) * (1 / 2 - |a| / tiltJ a) ^ 2) := by
  have hJpos : 0 < tiltJ a := tiltJ_pos a
  have hJ2 : (tiltJ a) ^ 2 = 8 + 2 * a ^ 2 := tiltJ_sq a
  have hdiv_ge : (1 / 4 : ℝ) * tiltJ a < tiltJ a / tiltJ u := by
    have hlt4 : tiltJ u < 4 := tiltJ_lt_four hu
    have hu_pos : 0 < tiltJ u := tiltJ_pos u
    rw [lt_div_iff₀ hu_pos]; nlinarith
  set t := 2 * |a| / tiltJ a
  have ht_nn : 0 ≤ t := by positivity
  have ht_lt1 : t < 1 := by
    have h1 := abs_two_mul_div_tiltJ_lt_one ha
    rwa [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hJpos] at h1
  have ht2_lt2 : t ^ 2 < 2 := by nlinarith
  have hJ_eq : tiltJ a = 4 / Real.sqrt (2 - t ^ 2) := by
    have h1 : 2 - t ^ 2 = 16 / (tiltJ a) ^ 2 := by
      dsimp only [t]; rw [div_pow, mul_pow, sq_abs]
      field_simp [ne_of_gt hJpos]; nlinarith [hJ2]
    rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_sq (le_of_lt hJpos),
        show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [ne_of_gt hJpos]
  have hfactor : (1 / 4 : ℝ) * tiltJ a * (1 / 4 + (1 / 2) * (1 / 2 - |a| / tiltJ a) ^ 2) =
      (3 - 2 * t + t ^ 2) / (8 * Real.sqrt (2 - t ^ 2)) := by
    have ha_t : |a| / tiltJ a = t / 2 := by dsimp only [t]; ring
    rw [ha_t, hJ_eq]
    have hsq_pos : 0 < Real.sqrt (2 - t ^ 2) := Real.sqrt_pos.mpr (by linarith)
    field_simp [ne_of_gt hsq_pos]; ring
  have hamgm : Real.sqrt (2 - t ^ 2) ≤ 57 / 40 - 2 * t ^ 2 / 5 := by
    -- AM-GM: `√(2 - t²) * (5/4) ≤ ((2 - t²) + (5/4)²) / 2`!
    have h1 : 0 ≤ (Real.sqrt (2 - t ^ 2) - 5 / 4) ^ 2 := sq_nonneg _
    have hsq : Real.sqrt (2 - t ^ 2) ^ 2 = 2 - t ^ 2 := Real.sq_sqrt (by linarith)
    nlinarith
  have hpoly : 5 * (57 / 40 - 2 * t ^ 2 / 5) < 3 * (3 - 2 * t + t ^ 2) := by
    nlinarith [sq_nonneg (t - 3 / 5)]
  have h524 : (5 / 24 : ℝ) < (3 - 2 * t + t ^ 2) / (8 * Real.sqrt (2 - t ^ 2)) := by
    have hsq_pos : 0 < Real.sqrt (2 - t ^ 2) := Real.sqrt_pos.mpr (by linarith)
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [hamgm, hpoly]
  have hpos_c : 0 < 1 / 4 + (1 / 2) * (1 / 2 - |a| / tiltJ a) ^ 2 := by positivity
  have h1 : (1 / 4 : ℝ) * tiltJ a * (1 / 4 + (1 / 2) * (1 / 2 - |a| / tiltJ a) ^ 2) <
      (tiltJ a / tiltJ u) * (1 / 4 + (1 / 2) * (1 / 2 - |a| / tiltJ a) ^ 2) :=
    mul_lt_mul_of_pos_right hdiv_ge hpos_c
  linarith

/-- In each parity layer of an even cycle of length at least four,
the edge containing a given vertex exists and is unique. -/
lemma evenCycle_edgeOf_props {d : ℕ} (heven : Even d) (hd : 4 ≤ d) :
    let edgeOf : Fin 2 → Fin d → Fin d := fun l x =>
      if x.val % 2 = l.val then x else ⟨(x.val + d - 1) % d, Nat.mod_lt _ (Fin.pos x)⟩
    ∀ (l : Fin 2) (x : Fin d),
      (edgeOf l x).val % 2 = l.val ∧
      ((cycleEdge (edgeOf l x)).1 = x ∨ (cycleEdge (edgeOf l x)).2 = x) ∧
      (∀ k : Fin d, k.val % 2 = l.val → ((x = (cycleEdge k).1 ∨ x = (cycleEdge k).2) ↔ k = edgeOf l x)) := by
  intro edgeOf
  have hd0 : 0 < d := by omega
  have hmod : d % 2 = 0 := Nat.even_iff.mp heven
  intro l x
  have hpar : (edgeOf l x).val % 2 = l.val := by
    dsimp only [edgeOf]
    split_ifs with h
    · exact h
    · change (x.val + d - 1) % d % 2 = l.val
      by_cases hx0 : x.val = 0
      · rw [hx0, zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega)]
        omega
      · rw [show x.val + d - 1 = (x.val - 1) + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show x.val - 1 < d by omega)]; omega
  have hmem : (cycleEdge (edgeOf l x)).1 = x ∨ (cycleEdge (edgeOf l x)).2 = x := by
    dsimp only [edgeOf]
    split_ifs with h
    · left; rfl
    · right; apply Fin.ext; unfold cycleEdge
      change (((x.val + d - 1) % d + 1) % d) = x.val
      by_cases hx0 : x.val = 0
      · rw [hx0, zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega), show d - 1 + 1 = d by omega, Nat.mod_self]
      · rw [show x.val + d - 1 = (x.val - 1) + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show x.val - 1 < d by omega), show x.val - 1 + 1 = x.val by omega, Nat.mod_eq_of_lt x.isLt]
  refine ⟨hpar, hmem, ?_⟩
  intro k hk
  constructor
  · intro hx
    rcases hx with hfirst | hsecond
    · rw [hfirst]
      change k = edgeOf l k
      simp only [edgeOf, ite_eq_left hk]
    · rw [hsecond]
      have hk2 : (cycleEdge k).2.val % 2 ≠ l.val := by
        change (k.val + 1) % d % 2 ≠ l.val
        by_cases hlt : k.val + 1 < d
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [show k.val + 1 = d by omega, Nat.mod_self]; omega
      dsimp only [edgeOf]; rw [ite_eq_right hk2]
      apply Fin.ext
      change k.val = (((k.val + 1) % d + d - 1) % d)
      by_cases hlt : k.val + 1 < d
      · rw [Nat.mod_eq_of_lt hlt, show k.val + 1 + d - 1 = k.val + d by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      · have hkd : k.val = d - 1 := by omega
        rw [show k.val + 1 = d by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega), hkd]
  · intro hke
    rw [hke]
    exact hmem.imp Eq.symm Eq.symm

set_option maxHeartbeats 1800000 in
/-- **Section 6 Master Bound (Equation (6)):**
For even `d ≥ 4`, `∀ k, |u k| < 2`, simplex maximizer `zStar`, and `δ ≥ 1/2`:
`objW u zStar - scoreF hd u δ S ≥ sec6Kappa * crossPenalty hd S + ∑ k, h_k * edgeResidualSq S a k`. -/
lemma section6_master_bound {d : ℕ} (heven : Even d) (hd : 4 ≤ d)
    {u : Fin d → ℝ} (hu : ∀ k : Fin d, |u k| < 2)
    {zStar : Fin d → ℝ} (hzStar : IsProbSimplex zStar)
    (hmax : ∀ z : Fin d → ℝ, IsProbSimplex z → objW u z ≤ objW u zStar)
    {δ : ℝ} (hδ : (1 / 2 : ℝ) ≤ δ)
    (S : QuantumStrategy d 2 H_A H_B) :
    let a : Fin d → ℝ := fun k => optEdgeTilt (zStar (cycleEdge k).1) (zStar (cycleEdge k).2)
    let h : Fin d → ℝ := fun k => tiltJ (a k) / tiltJ (u k)
    sec6Kappa * crossPenalty hd S + ∑ k : Fin d, h k * edgeResidualSq S a k ≤
      objW u zStar - scoreF hd u δ S := by
  intro a h
  have hd0 : 0 < d := by omega
  have hmod : d % 2 = 0 := Nat.even_iff.mp heven
  have hpStar : ∀ i : Fin d, 0 < zStar i := max_objW_strict_pos hd hu hzStar hmax
  have ha_lt2 : ∀ k : Fin d, |a k| < 2 := fun k =>
    optEdgeTilt_abs_lt_two (hpStar (cycleEdge k).1) (hpStar (cycleEdge k).2)
  have hh_pos : ∀ k : Fin d, 0 < h k := fun k =>
    div_pos (tiltJ_pos (a k)) (tiltJ_pos (u k))
  have hh_le_sqrt2 : ∀ k : Fin d, h k ≤ Real.sqrt 2 := fun k =>
    tiltJ_div_le_sqrt_two (le_of_lt (ha_lt2 k))
  -- Step 1: Equation (4) from `supporting_linear_form_eq`!
  have hsum_marg : ∑ i : Fin d, stratMargA S i = 1 := by
    unfold stratMargA
    have hadd : ∀ s : Finset (Fin d), ∑ i ∈ s, bornProb S.psi (S.A 0 i) 1 =
        bornProb S.psi (∑ i ∈ s, S.A 0 i) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => unfold bornProb; simp [tensorAct_zero_left, hsInner_zero_right]
      | insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
        unfold bornProb; rw [tensorAct_add_left, hsInner_add_right S.psi_unit.1
          (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1),
          Complex.add_re]
    rw [hadd, (S.A_pvm 0).2.2.2]
    unfold bornProb; rw [tensorAct_one_one, hsInner_self, Complex.ofReal_re, S.psi_unit.2]
  have heq4 : objW u zStar - scoreF hd u δ S =
      δ * crossPenalty hd S +
      ∑ k : Fin d, h k * ((stratMargA S (cycleEdge k).1 + stratMargA S (cycleEdge k).2) -
        (pairCHSH S ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ (cycleEdge k) +
          a k * (stratMargA S (cycleEdge k).1 - stratMargA S (cycleEdge k).2)) / tiltJ (a k)) := by
    have hsup := supporting_linear_form_eq hd hu hzStar hmax (stratMargA S)
    rw [hsum_marg, mul_one] at hsup
    rw [← hsup]
    unfold scoreF
    have hsub : (∑ k : Fin d,
        (tiltJ (a k) * (stratMargA S (cycleEdge k).1 + stratMargA S (cycleEdge k).2) +
          (u k - a k) * (stratMargA S (cycleEdge k).1 - stratMargA S (cycleEdge k).2)) / tiltJ (u k)) -
        (∑ k : Fin d,
          (pairCHSH S ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ (cycleEdge k) +
            u k * (stratMargA S (cycleEdge k).1 - stratMargA S (cycleEdge k).2)) / tiltJ (u k)) =
        ∑ k : Fin d, h k * ((stratMargA S (cycleEdge k).1 + stratMargA S (cycleEdge k).2) -
          (pairCHSH S ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ (cycleEdge k) +
            a k * (stratMargA S (cycleEdge k).1 - stratMargA S (cycleEdge k).2)) / tiltJ (a k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [h]
      have hJa : tiltJ (a k) ≠ 0 := ne_of_gt (tiltJ_pos (a k))
      have hJu : tiltJ (u k) ≠ 0 := ne_of_gt (tiltJ_pos (u k))
      field_simp [hJa, hJu]; ring
    linarith
  -- Step 2: Apply `section6_edge_bound` on every edge `k : Fin d`!
  let c : Fin d → ℝ := fun k => (1 / 2 : ℝ) * (1 / 2 - |a k| / tiltJ (a k)) ^ 2
  have hedge_sum :
      ∑ k : Fin d, h k * edgeResidualSq S a k -
        ∑ k : Fin d, h k * ∑ s : Fin 2,
          ((1 / 2 : ℝ) * bornProb S.psi (1 - (S.A 0 (cycleEdge k).1 + S.A 0 (cycleEdge k).2))
            (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
             S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2) -
           (1 / 4 + c k) * bornProb S.psi (S.A 0 (cycleEdge k).1 + S.A 0 (cycleEdge k).2)
            (1 - (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
                  S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2)) +
           (1 / 4 - c k) * bornProb S.psi
            (S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).1 +
             S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)
            (1 - (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
                  S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2))) ≤
      ∑ k : Fin d, h k * ((stratMargA S (cycleEdge k).1 + stratMargA S (cycleEdge k).2) -
        (pairCHSH S ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ (cycleEdge k) +
          a k * (stratMargA S (cycleEdge k).1 - stratMargA S (cycleEdge k).2)) / tiltJ (a k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hne : (cycleEdge k).1 ≠ (cycleEdge k).2 := by
      intro hEq
      have hv : k.val = (k.val + 1) % d := congrArg Fin.val hEq
      by_cases hk : k.val + 1 < d
      · rw [Nat.mod_eq_of_lt hk] at hv; omega
      · have hkd : k.val = d - 1 := by omega
        rw [show k.val + 1 = d by omega, Nat.mod_self] at hv; omega
    have hb := section6_edge_bound S ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ hne (ha_lt2 k)
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hh_pos k).le
    dsimp only [edgeResidualSq, c]
    dsimp only at hb
    linarith only [hb]
  -- Step 3: Express the `U`/`V` weighted sum in terms of `stratProb` on each layer and bound by
  -- `(√2 / 2 - 5 / 24) * crossPenalty hd S`!
  -- For any layer `l : Fin 2` and label `x : Fin d`, `edgeOf l x : Fin d` is the unique edge `k` in layer `l` containing `x`!
  let edgeOf : Fin 2 → Fin d → Fin d := fun l x =>
    if x.val % 2 = l.val then x else ⟨(x.val + d - 1) % d, Nat.mod_lt _ hd0⟩
  have hedgeOf_props : ∀ (l : Fin 2) (x : Fin d),
      (edgeOf l x).val % 2 = l.val ∧
      ((cycleEdge (edgeOf l x)).1 = x ∨ (cycleEdge (edgeOf l x)).2 = x) ∧
      (∀ k : Fin d, k.val % 2 = l.val → ((x = (cycleEdge k).1 ∨ x = (cycleEdge k).2) ↔ k = edgeOf l x)) :=
    evenCycle_edgeOf_props heven hd
  have hsameBlock_iff : ∀ (l : Fin 2) (x y : Fin d),
      sameBlock (evenTwoLayers d hd l) x y = true ↔ edgeOf l x = edgeOf l y := by
    intro l x y
    unfold sameBlock evenTwoLayers
    simp only [List.any_nil, Bool.and_false, Bool.or_false, List.any_eq_true, List.mem_map,
      List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨e, ⟨m, hm, rfl⟩, hx, hy⟩
      let k : Fin d := ⟨2 * m + l.val, by omega⟩
      have hk_par : k.val % 2 = l.val := by dsimp only [k]; omega
      have he_eq : (⟨(2 * m + l.val) % d, Nat.mod_lt _ hd0⟩, ⟨(2 * m + l.val + 1) % d, Nat.mod_lt _ hd0⟩) =
          cycleEdge k := by
        unfold cycleEdge; ext <;> simp [k, Nat.mod_eq_of_lt (by omega : 2 * m + l.val < d)]
      rw [he_eq] at hx hy
      have hkx := ((hedgeOf_props l x).2.2 k hk_par).mp hx
      have hky := ((hedgeOf_props l y).2.2 k hk_par).mp hy
      exact hkx.symm.trans hky
    · intro heq
      let k := edgeOf l x
      have hk_par : k.val % 2 = l.val := (hedgeOf_props l x).1
      refine ⟨cycleEdge k, ⟨k.val / 2, by omega, ?_⟩, ?_, ?_⟩
      · have hdiv : 2 * (k.val / 2) + l.val = k.val := by rw [← hk_par]; exact Nat.div_add_mod k.val 2
        unfold cycleEdge; ext <;> simp [hdiv, Nat.mod_eq_of_lt k.isLt]
      · exact (hedgeOf_props l x).2.1.imp Eq.symm Eq.symm
      · unfold k
        rw [heq]
        exact (hedgeOf_props l y).2.1.imp Eq.symm Eq.symm
  -- Express `bornProb (1 - P) T` and `bornProb P (1 - T)` as double sums of `stratProb`!
  have hUV_prob : ∀ (l : Fin 2) (r s : Fin 2) (k : Fin d), k.val % 2 = l.val →
      let P := S.A (layerAliceQ l r) (cycleEdge k).1 + S.A (layerAliceQ l r) (cycleEdge k).2
      let T := S.B (layerBobQ l s) (cycleEdge k).1 + S.B (layerBobQ l s) (cycleEdge k).2
      bornProb S.psi (1 - P) T =
        (∑ x : Fin d, ∑ y : Fin d,
          if edgeOf l x ≠ k ∧ edgeOf l y = k then stratProb S (layerAliceQ l r) (layerBobQ l s) x y else 0) ∧
      bornProb S.psi P (1 - T) =
        ∑ x : Fin d, ∑ y : Fin d,
          if edgeOf l x = k ∧ edgeOf l y ≠ k then stratProb S (layerAliceQ l r) (layerBobQ l s) x y else 0 := by
    intro l r s k hk P T
    have hA := S.A_pvm (layerAliceQ l r)
    have hB := S.B_pvm (layerBobQ l s)
    have hborn_sumL : ∀ (F : Finset (Fin d)) (f : Fin d → (H_A →L[ℂ] H_A)) (B : H_B →L[ℂ] H_B),
        bornProb S.psi (∑ x ∈ F, f x) B = ∑ x ∈ F, bornProb S.psi (f x) B := by
      intro F f B; classical
      induction F using Finset.induction_on with
      | empty => unfold bornProb; simp [tensorAct_zero_left, hsInner_zero_right]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        unfold bornProb; rw [tensorAct_add_left, hsInner_add_right S.psi_unit.1
          (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1), Complex.add_re]
    have hborn_sumR : ∀ (A : H_A →L[ℂ] H_A) (F : Finset (Fin d)) (g : Fin d → (H_B →L[ℂ] H_B)),
        bornProb S.psi A (∑ y ∈ F, g y) = ∑ y ∈ F, bornProb S.psi A (g y) := by
      intro A F g; classical
      induction F using Finset.induction_on with
      | empty => unfold bornProb; simp [tensorAct_zero_right, hsInner_zero_right]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        unfold bornProb; rw [tensorAct_add_right, hsInner_add_right S.psi_unit.1
          (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1), Complex.add_re]
    have hne : (cycleEdge k).1 ≠ (cycleEdge k).2 := by
      intro hEq
      have hv : k.val = (k.val + 1) % d := congrArg Fin.val hEq
      by_cases hlt : k.val + 1 < d
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show k.val + 1 = d by omega, Nat.mod_self] at hv; omega
    have hP_sum : P = ∑ x : Fin d, if edgeOf l x = k then S.A (layerAliceQ l r) x else 0 := by
      have h1 : ∀ x : Fin d, (if edgeOf l x = k then S.A (layerAliceQ l r) x else 0) =
          (if x = (cycleEdge k).1 then S.A (layerAliceQ l r) x else 0) +
          (if x = (cycleEdge k).2 then S.A (layerAliceQ l r) x else 0) := by
        intro x
        have hiff := (hedgeOf_props l x).2.2 k hk
        by_cases h1 : x = (cycleEdge k).1
        · rw [ite_eq_left (hiff.mp (Or.inl h1)).symm, ite_eq_left h1,
            ite_eq_right (fun he => hne (h1.symm.trans he)), add_zero]
        · by_cases h2 : x = (cycleEdge k).2
          · rw [ite_eq_left (hiff.mp (Or.inr h2)).symm, ite_eq_right h1,
              ite_eq_left h2, zero_add]
          · have hnk : edgeOf l x ≠ k := fun h => by rcases hiff.mpr h.symm with h' | h' <;> [exact h1 h'; exact h2 h']
            simp [h1, h2, hnk]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
    have h1P_sum : 1 - P = ∑ x : Fin d, if edgeOf l x ≠ k then S.A (layerAliceQ l r) x else 0 := by
      rw [← hA.2.2.2, hP_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases he : edgeOf l x = k <;> simp [he]
    have hT_sum : T = ∑ y : Fin d, if edgeOf l y = k then S.B (layerBobQ l s) y else 0 := by
      have h1 : ∀ y : Fin d, (if edgeOf l y = k then S.B (layerBobQ l s) y else 0) =
          (if y = (cycleEdge k).1 then S.B (layerBobQ l s) y else 0) +
          (if y = (cycleEdge k).2 then S.B (layerBobQ l s) y else 0) := by
        intro y
        have hiff := (hedgeOf_props l y).2.2 k hk
        by_cases h1 : y = (cycleEdge k).1
        · rw [ite_eq_left (hiff.mp (Or.inl h1)).symm, ite_eq_left h1,
            ite_eq_right (fun he => hne (h1.symm.trans he)), add_zero]
        · by_cases h2 : y = (cycleEdge k).2
          · rw [ite_eq_left (hiff.mp (Or.inr h2)).symm, ite_eq_right h1,
              ite_eq_left h2, zero_add]
          · have hnk : edgeOf l y ≠ k := fun h => by rcases hiff.mpr h.symm with h' | h' <;> [exact h1 h'; exact h2 h']
            simp [h1, h2, hnk]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
    have h1T_sum : 1 - T = ∑ y : Fin d, if edgeOf l y ≠ k then S.B (layerBobQ l s) y else 0 := by
      rw [← hB.2.2.2, hT_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases he : edgeOf l y = k <;> simp [he]
    constructor
    · rw [h1P_sum, hT_sum, hborn_sumL]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hborn_sumR]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : edgeOf l x = k <;> by_cases hy : edgeOf l y = k <;>
        simp [hx, hy, stratProb, bornProb, tensorAct_zero_left, tensorAct_zero_right, hsInner_zero_right]
    · rw [hP_sum, h1T_sum, hborn_sumL]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hborn_sumR]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : edgeOf l x = k <;> by_cases hy : edgeOf l y = k <;>
        simp [hx, hy, stratProb, bornProb, tensorAct_zero_left, tensorAct_zero_right, hsInner_zero_right]
  -- Bound the weighted mismatch sum by `(√2 / 2 - 5 / 24) * crossPenalty hd S`!
  have hmismatch_le :
      ∑ k : Fin d, h k * ∑ s : Fin 2,
        ((1 / 2 : ℝ) * bornProb S.psi (1 - (S.A 0 (cycleEdge k).1 + S.A 0 (cycleEdge k).2))
          (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
           S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2) -
         (1 / 4 + c k) * bornProb S.psi (S.A 0 (cycleEdge k).1 + S.A 0 (cycleEdge k).2)
          (1 - (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
                S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2)) +
         (1 / 4 - c k) * bornProb S.psi
          (S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).1 +
           S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)
          (1 - (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
                S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2))) ≤
      (Real.sqrt 2 / 2 - 5 / 24) * crossPenalty hd S := by
    -- Split outer sum over `k : Fin d` into `l : Fin 2` via fiber `k.val % 2 = l.val`!
    have hfib : ∀ f : Fin d → ℝ,
        ∑ k : Fin d, f k = ∑ l : Fin 2, ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val % 2 = l.val), f k := by
      intro f
      have h1 := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin d)))
        (t := (Finset.univ : Finset (Fin 2)))
        (g := fun k : Fin d => (⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ : Fin 2))
        (f := f) (fun _ _ => Finset.mem_univ _)
      rw [← h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
    rw [hfib]
    unfold crossPenalty
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hlayer_rew :
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val % 2 = l.val),
          h k * ∑ s : Fin 2,
            ((1 / 2 : ℝ) * bornProb S.psi (1 - (S.A 0 (cycleEdge k).1 + S.A 0 (cycleEdge k).2))
              (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
               S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2) -
             (1 / 4 + c k) * bornProb S.psi (S.A 0 (cycleEdge k).1 + S.A 0 (cycleEdge k).2)
              (1 - (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
                    S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2)) +
             (1 / 4 - c k) * bornProb S.psi
              (S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).1 +
               S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)
              (1 - (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
                    S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2))) =
        ∑ s : Fin 2,
          ((∑ x : Fin d, ∑ y : Fin d,
              if edgeOf l x = edgeOf l y then 0
              else ((1 / 2 : ℝ) * h (edgeOf l y) - (1 / 4 + c (edgeOf l x)) * h (edgeOf l x)) *
                stratProb S (layerAliceQ l 0) (layerBobQ l s) x y) +
           (∑ x : Fin d, ∑ y : Fin d,
              if edgeOf l x = edgeOf l y then 0
              else ((1 / 4 - c (edgeOf l x)) * h (edgeOf l x)) *
                stratProb S (layerAliceQ l 1) (layerBobQ l s) x y)) := by
      have hcongr_l : ∀ k ∈ Finset.univ.filter (fun k : Fin d => k.val % 2 = l.val),
          (⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ : Fin 2) = l := fun k hk =>
        Fin.ext (Finset.mem_filter.mp hk).2
      have hstep1 :
          ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val % 2 = l.val),
            h k * ∑ s : Fin 2,
              ((1 / 2 : ℝ) * bornProb S.psi (1 - (S.A 0 (cycleEdge k).1 + S.A 0 (cycleEdge k).2))
                (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
                 S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2) -
               (1 / 4 + c k) * bornProb S.psi (S.A 0 (cycleEdge k).1 + S.A 0 (cycleEdge k).2)
                (1 - (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
                      S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2)) +
               (1 / 4 - c k) * bornProb S.psi
                (S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).1 +
                 S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)
                (1 - (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
                      S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2))) =
          ∑ s : Fin 2, ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val % 2 = l.val),
            (((1 / 2 : ℝ) * h k) * (∑ x : Fin d, ∑ y : Fin d,
                if edgeOf l x ≠ k ∧ edgeOf l y = k then stratProb S (layerAliceQ l 0) (layerBobQ l s) x y else 0) -
             ((1 / 4 + c k) * h k) * (∑ x : Fin d, ∑ y : Fin d,
                if edgeOf l x = k ∧ edgeOf l y ≠ k then stratProb S (layerAliceQ l 0) (layerBobQ l s) x y else 0) +
             ((1 / 4 - c k) * h k) * (∑ x : Fin d, ∑ y : Fin d,
                if edgeOf l x = k ∧ edgeOf l y ≠ k then stratProb S (layerAliceQ l 1) (layerBobQ l s) x y else 0)) := by
        have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin d => k.val % 2 = l.val),
            h k * ∑ s : Fin 2,
              ((1 / 2 : ℝ) * bornProb S.psi (1 - (S.A 0 (cycleEdge k).1 + S.A 0 (cycleEdge k).2))
                (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
                 S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2) -
               (1 / 4 + c k) * bornProb S.psi (S.A 0 (cycleEdge k).1 + S.A 0 (cycleEdge k).2)
                (1 - (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
                      S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2)) +
               (1 / 4 - c k) * bornProb S.psi
                (S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).1 +
                 S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)
                (1 - (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).1 +
                      S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ s) (cycleEdge k).2))) =
            ∑ s : Fin 2,
              (((1 / 2 : ℝ) * h k) * (∑ x : Fin d, ∑ y : Fin d,
                  if edgeOf l x ≠ k ∧ edgeOf l y = k then stratProb S (layerAliceQ l 0) (layerBobQ l s) x y else 0) -
               ((1 / 4 + c k) * h k) * (∑ x : Fin d, ∑ y : Fin d,
                  if edgeOf l x = k ∧ edgeOf l y ≠ k then stratProb S (layerAliceQ l 0) (layerBobQ l s) x y else 0) +
               ((1 / 4 - c k) * h k) * (∑ x : Fin d, ∑ y : Fin d,
                  if edgeOf l x = k ∧ edgeOf l y ≠ k then stratProb S (layerAliceQ l 1) (layerBobQ l s) x y else 0)) := by
          intro k hk
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hlk := hcongr_l k hk
          have hkpar : k.val % 2 = l.val := (Finset.mem_filter.mp hk).2
          have h0 := hUV_prob l 0 s k hkpar
          have h1' := hUV_prob l 1 s k hkpar
          rw [hlk]
          change h k * ((1 / 2 : ℝ) * bornProb S.psi (1 - (S.A (layerAliceQ l 0) (cycleEdge k).1 + S.A (layerAliceQ l 0) (cycleEdge k).2)) _ -
            (1 / 4 + c k) * bornProb S.psi (S.A (layerAliceQ l 0) (cycleEdge k).1 + S.A (layerAliceQ l 0) (cycleEdge k).2) _ +
            (1 / 4 - c k) * bornProb S.psi (S.A (layerAliceQ l 1) (cycleEdge k).1 + S.A (layerAliceQ l 1) (cycleEdge k).2) _) = _
          rw [h0.1, h0.2, h1'.2]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      rw [hstep1]
      refine Finset.sum_congr rfl fun s _ => ?_
      -- Collapse `∑_{k : k%2 = l} (if edgeOf l y = k ...)` via `Finset.sum_ite_eq'`!
      have hcoll_y : ∀ (w : Fin d → ℝ) (P : Fin d → Fin d → ℝ),
          ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val % 2 = l.val),
            w k * ∑ x : Fin d, ∑ y : Fin d, (if edgeOf l x ≠ k ∧ edgeOf l y = k then P x y else 0) =
          ∑ x : Fin d, ∑ y : Fin d, if edgeOf l x = edgeOf l y then 0 else w (edgeOf l y) * P x y := by
        intro w P
        have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin d => k.val % 2 = l.val),
            w k * ∑ x : Fin d, ∑ y : Fin d, (if edgeOf l x ≠ k ∧ edgeOf l y = k then P x y else 0) =
            ∑ x : Fin d, ∑ y : Fin d, if edgeOf l x ≠ k ∧ edgeOf l y = k then w k * P x y else 0 := by
          intro k _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases heq : edgeOf l x = edgeOf l y
        · rw [ite_eq_left heq]; refine Finset.sum_eq_zero fun k _ => by rw [ite_eq_right]; intro h; exact h.1 (heq.trans h.2)
        · rw [ite_eq_right heq]
          rw [Finset.sum_eq_single (edgeOf l y)]
          · simp [heq]
          · intro k _ hkne; simp [Ne.symm hkne]
          · intro hmem
            exfalso
            apply hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hedgeOf_props l y).1⟩
      have hcoll_x : ∀ (w : Fin d → ℝ) (P : Fin d → Fin d → ℝ),
          ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val % 2 = l.val),
            w k * ∑ x : Fin d, ∑ y : Fin d, (if edgeOf l x = k ∧ edgeOf l y ≠ k then P x y else 0) =
          ∑ x : Fin d, ∑ y : Fin d, if edgeOf l x = edgeOf l y then 0 else w (edgeOf l x) * P x y := by
        intro w P
        have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin d => k.val % 2 = l.val),
            w k * ∑ x : Fin d, ∑ y : Fin d, (if edgeOf l x = k ∧ edgeOf l y ≠ k then P x y else 0) =
            ∑ x : Fin d, ∑ y : Fin d, if edgeOf l x = k ∧ edgeOf l y ≠ k then w k * P x y else 0 := by
          intro k _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases heq : edgeOf l x = edgeOf l y
        · rw [ite_eq_left heq]; refine Finset.sum_eq_zero fun k _ => by rw [ite_eq_right]; intro h; exact h.2 (heq.symm.trans h.1)
        · rw [ite_eq_right heq]
          rw [Finset.sum_eq_single (edgeOf l x)]
          · simp [Ne.symm heq]
          · intro k _ hkne; simp [Ne.symm hkne]
          · intro hmem
            exfalso
            apply hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hedgeOf_props l x).1⟩
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hcoll_y, hcoll_x, hcoll_x]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hlayer_rew]
    conv_rhs => rw [Fin.sum_univ_two, mul_add]
    rw [show (Real.sqrt 2 / 2 - 5 / 24) * ∑ s : Fin 2, diffBlockProb (evenTwoLayers d hd) S l 0 s +
        (Real.sqrt 2 / 2 - 5 / 24) * ∑ s : Fin 2, diffBlockProb (evenTwoLayers d hd) S l 1 s =
        ∑ s : Fin 2, ((Real.sqrt 2 / 2 - 5 / 24) * diffBlockProb (evenTwoLayers d hd) S l 0 s +
          (Real.sqrt 2 / 2 - 5 / 24) * diffBlockProb (evenTwoLayers d hd) S l 1 s) by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]]
    refine Finset.sum_le_sum fun s _ => add_le_add ?_ ?_
    · unfold diffBlockProb; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hsiff := hsameBlock_iff l x y
      by_cases heq : edgeOf l x = edgeOf l y
      · simp [heq, hsiff.mpr heq]
      · have hsf : sameBlock (evenTwoLayers d hd l) x y = false :=
          Bool.eq_false_iff.mpr fun h => heq (hsiff.mp h)
        simp only [heq, hsf, Bool.false_eq_true, ↓reduceIte]
        have hc1 : (1 / 2 : ℝ) * h (edgeOf l y) ≤ Real.sqrt 2 / 2 := by
          have := hh_le_sqrt2 (edgeOf l y); linarith
        have hc2 : (5 / 24 : ℝ) < (1 / 4 + c (edgeOf l x)) * h (edgeOf l x) := by
          rw [mul_comm]
          exact section6_weight_lower_bound (ha_lt2 (edgeOf l x)) (hu (edgeOf l x))
        exact mul_le_mul_of_nonneg_right (by linarith) (stratProb_nonneg S _ _ _ _)
    · unfold diffBlockProb; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hsiff := hsameBlock_iff l x y
      by_cases heq : edgeOf l x = edgeOf l y
      · simp [heq, hsiff.mpr heq]
      · have hsf : sameBlock (evenTwoLayers d hd l) x y = false :=
          Bool.eq_false_iff.mpr fun h => heq (hsiff.mp h)
        simp only [heq, hsf, Bool.false_eq_true, ↓reduceIte]
        have hc_nn : 0 ≤ c (edgeOf l x) := by dsimp only [c]; positivity
        have hsq2_ge : (5 / 24 : ℝ) ≤ Real.sqrt 2 / 4 := by
          have : (5 / 24 : ℝ) ^ 2 ≤ (Real.sqrt 2 / 4) ^ 2 := by
            rw [div_pow (Real.sqrt 2), Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        have hcoef : (1 / 4 - c (edgeOf l x)) * h (edgeOf l x) ≤ Real.sqrt 2 / 2 - 5 / 24 := by
          have h1 : (1 / 4 - c (edgeOf l x)) * h (edgeOf l x) ≤ (1 / 4 : ℝ) * h (edgeOf l x) := by
            nlinarith [hh_pos (edgeOf l x)]
          have h2 : (1 / 4 : ℝ) * h (edgeOf l x) ≤ Real.sqrt 2 / 4 := by
            linarith [hh_le_sqrt2 (edgeOf l x)]
          linarith
        exact mul_le_mul_of_nonneg_right hcoef (stratProb_nonneg S _ _ _ _)
  -- Combine Equations (4), (5), and the mismatch bound!
  have hCnn := crossPenalty_nonneg hd S
  have hkap : sec6Kappa * crossPenalty hd S ≤ (δ - (Real.sqrt 2 / 2 - 5 / 24)) * crossPenalty hd S := by
    unfold sec6Kappa
    exact mul_le_mul_of_nonneg_right (by linarith) hCnn
  linarith [heq4, hedge_sum, hmismatch_le, hkap]

end Section6

end ColadangeloCHSHNoCross
