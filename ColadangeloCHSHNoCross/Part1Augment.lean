/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.FiniteModels
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

set_option autoImplicit false

/-!
# Bell-Pair Augmentation, Randomized Reflections, and Section 1–2 Bounds (`Part1Augment.lean`)

Proves Section 1 and the first half of Section 2 of `proof.md` over arbitrary complex
Hilbert spaces `H_A : Type uA`, `H_B : Type uB`:
1. Uniqueness of the positive operator square root `sqrtOp_unique`;
2. Bell-pair augmentation `bellAug Ψ` on `WithLp 2 (H_A × H_A)` and `WithLp 2 (H_B × H_B)`
   with `2 × 2` block operators `blockOp A m00 m01 m10 m11`;
3. Randomized sign reflections `A(σ), E(σ), U(σ), V(σ)` for any valid `LayerPartition`;
4. Universal upper bound `scoreG layers S ≤ L`, deficit identity `𝔼(a² + b²) = 4 ε_l`,
   and anticommutator bound `‖{A, E} ω‖ ≤ (1 + √2)(a + b)`;
5. Block-diagonal compression `D_0 = ∑_i P_i D P_i`, `L h² ≤ 4 ε`, and Section 2 equation (2):
   `B ≤ 80 ε`.
-/

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

universe uA uB

/-! ### 1. Uniqueness of the Positive Operator Square Root -/

lemma sqrtOp_unique {H : Type uA} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T R : H →L[ℂ] H}
    (hTsa : ContinuousLinearMap.adjoint T = T)
    (hTpos : ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re)
    (hRsa : ContinuousLinearMap.adjoint R = R)
    (hRpos : ∀ x : H, 0 ≤ (⟪x, R x⟫_ℂ).re)
    (hRsq : R * R = T) : R = sqrtOp T := by
  set S := sqrtOp T
  have hSsa : ContinuousLinearMap.adjoint S = S := sqrtOp_selfAdjoint hTsa hTpos
  have hSpos := sqrtOp_pos hTsa hTpos
  have hSsq : S * S = T := sqrtOp_mul_self hTsa hTpos
  have hRT : R * T = T * R := by rw [← hRsq, mul_assoc]
  have hRS : R * S = S * R := sqrtOp_comm hTsa hTpos hRT
  set W := R - S
  have hWsa : ContinuousLinearMap.adjoint W = W := by simp [W, map_sub, hRsa, hSsa]
  have hsumW : (R + S) * W = 0 := by
    simp only [W, add_mul, mul_sub, hRsq, hSsq, hRS]; abel
  ext x
  have hinner0 : (⟪W x, (R + S) (W x)⟫_ℂ).re = 0 := by
    have h1 : (R + S) (W x) = 0 := by
      change ((R + S) * W) x = 0; rw [hsumW]; simp
    rw [h1, inner_zero_right, Complex.zero_re]
  simp only [add_apply, inner_add_right, Complex.add_re] at hinner0
  have hRW0 : (⟪W x, R (W x)⟫_ℂ).re = 0 := by linarith [hRpos (W x), hSpos (W x)]
  have hSW0 : (⟪W x, S (W x)⟫_ℂ).re = 0 := by linarith [hRpos (W x), hSpos (W x)]
  -- For positive self-adjoint `A`, `⟪y, A y⟫.re = 0 → A y = 0` via `sqrtOp A`!
  have hpos_ker : ∀ (A : H →L[ℂ] H), ContinuousLinearMap.adjoint A = A →
      (∀ z, 0 ≤ (⟪z, A z⟫_ℂ).re) → ∀ y, (⟪y, A y⟫_ℂ).re = 0 → A y = 0 := by
    intro A hAsa hApos y hy
    set B := sqrtOp A
    have hBsq : B * B = A := sqrtOp_mul_self hAsa hApos
    have hBsa : ContinuousLinearMap.adjoint B = B := sqrtOp_selfAdjoint hAsa hApos
    have hBy : ‖B y‖ ^ 2 = 0 := by
      have h1 : ⟪B y, B y⟫_ℂ = ⟪y, A y⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hBsa, ← mul_apply_eq_comp, hBsq]
      have hre := congrArg Complex.re h1
      simpa [inner_self_eq_norm_sq_to_K, sq, hy] using hre
    have hBy0 : B y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hBy)
    rw [← hBsq, mul_apply_eq_comp, hBy0, map_zero]
  have hRW : R (W x) = 0 := hpos_ker R hRsa hRpos (W x) hRW0
  have hSW : S (W x) = 0 := hpos_ker S hSsa hSpos (W x) hSW0
  have hW2 : W (W x) = 0 := by
    change R (W x) - S (W x) = 0
    rw [hRW, hSW, sub_zero]
  have hWx0 : W x = 0 := by
    have h1 : ⟪W x, W x⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hWsa, hW2, inner_zero_right]
    exact inner_self_eq_zero.mp h1
  exact sub_eq_zero.mp hWx0

/-! ### 2. Doubled Hilbert Space `WithLp 2 (H × H)`, `blockOp`, and `bellAug` -/

section DoubledSpace

variable {H : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-- Left/right embeddings and projections for `WithLp 2 (H × H)`. -/
def inl2 : H →L[ℂ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ H H)

def inr2 : H →L[ℂ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ H H)

def fst2 : WithLp 2 (H × H) →L[ℂ] H :=
  (ContinuousLinearMap.fst ℂ H H).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap

def snd2 : WithLp 2 (H × H) →L[ℂ] H :=
  (ContinuousLinearMap.snd ℂ H H).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap

omit [CompleteSpace H] in
lemma inl2_apply (x : H) : (inl2 x).ofLp = (x, 0) := rfl
omit [CompleteSpace H] in
lemma inr2_apply (x : H) : (inr2 x).ofLp = (0, x) := rfl
omit [CompleteSpace H] in
lemma fst2_apply (u : WithLp 2 (H × H)) : fst2 u = u.ofLp.1 := rfl
omit [CompleteSpace H] in
lemma snd2_apply (u : WithLp 2 (H × H)) : snd2 u = u.ofLp.2 := rfl

omit [CompleteSpace H] in
lemma fst2_comp_inl2 : (fst2 (H := H)).comp inl2 = 1 := by ext x; rfl
omit [CompleteSpace H] in
lemma snd2_comp_inr2 : (snd2 (H := H)).comp inr2 = 1 := by ext x; rfl
omit [CompleteSpace H] in
lemma fst2_comp_inr2 : (fst2 (H := H)).comp inr2 = 0 := by ext x; rfl
omit [CompleteSpace H] in
lemma snd2_comp_inl2 : (snd2 (H := H)).comp inl2 = 0 := by ext x; rfl

omit [CompleteSpace H] in
lemma inl2_comp_fst2_add_inr2_comp_snd2 :
    (inl2 (H := H)).comp fst2 + inr2.comp snd2 = 1 := by
  ext u : 1
  apply WithLp.ofLp_injective 2
  ext <;> simp [inl2_apply, inr2_apply, fst2_apply, snd2_apply]

lemma adjoint_inl2 : ContinuousLinearMap.adjoint (inl2 (H := H)) = fst2 := by
  ext u; apply ext_inner_left ℂ; intro x
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply]
  simp [inl2_apply, fst2_apply]

lemma adjoint_inr2 : ContinuousLinearMap.adjoint (inr2 (H := H)) = snd2 := by
  ext u; apply ext_inner_left ℂ; intro x
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply]
  simp [inr2_apply, snd2_apply]

lemma adjoint_fst2 : ContinuousLinearMap.adjoint (fst2 (H := H)) = inl2 := by
  rw [← adjoint_inl2, ContinuousLinearMap.adjoint_adjoint]

lemma adjoint_snd2 : ContinuousLinearMap.adjoint (snd2 (H := H)) = inr2 := by
  rw [← adjoint_inr2, ContinuousLinearMap.adjoint_adjoint]

/-- Real `2 × 2` qubit matrix tensored with an operator `A : H →L[ℂ] H`. -/
def blockOp (A : H →L[ℂ] H) (m00 m01 m10 m11 : ℝ) :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  (m00 : ℂ) • (inl2.comp (A.comp fst2)) +
  (m01 : ℂ) • (inl2.comp (A.comp snd2)) +
  (m10 : ℂ) • (inr2.comp (A.comp fst2)) +
  (m11 : ℂ) • (inr2.comp (A.comp snd2))

omit [CompleteSpace H] in
lemma blockOp_apply_fst (A : H →L[ℂ] H) (m00 m01 m10 m11 : ℝ) (u : WithLp 2 (H × H)) :
    (blockOp A m00 m01 m10 m11 u).ofLp.1 = (m00 : ℂ) • A u.ofLp.1 + (m01 : ℂ) • A u.ofLp.2 := by
  simp [blockOp, inl2_apply, inr2_apply, fst2_apply, snd2_apply]

omit [CompleteSpace H] in
lemma blockOp_apply_snd (A : H →L[ℂ] H) (m00 m01 m10 m11 : ℝ) (u : WithLp 2 (H × H)) :
    (blockOp A m00 m01 m10 m11 u).ofLp.2 = (m10 : ℂ) • A u.ofLp.1 + (m11 : ℂ) • A u.ofLp.2 := by
  simp [blockOp, inl2_apply, inr2_apply, fst2_apply, snd2_apply]

lemma blockOp_adjoint (A : H →L[ℂ] H) (m00 m01 m10 m11 : ℝ) :
    ContinuousLinearMap.adjoint (blockOp A m00 m01 m10 m11) =
      blockOp (ContinuousLinearMap.adjoint A) m00 m10 m01 m11 := by
  unfold blockOp
  simp only [map_add, map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.adjoint_comp,
    adjoint_inl2, adjoint_inr2, adjoint_fst2, adjoint_snd2, ContinuousLinearMap.comp_assoc]
  abel

omit [CompleteSpace H] in
lemma blockOp_mul (A B : H →L[ℂ] H) (m00 m01 m10 m11 n00 n01 n10 n11 : ℝ) :
    blockOp A m00 m01 m10 m11 * blockOp B n00 n01 n10 n11 =
      blockOp (A * B)
        (m00 * n00 + m01 * n10) (m00 * n01 + m01 * n11)
        (m10 * n00 + m11 * n10) (m10 * n01 + m11 * n11) := by
  ext u : 1
  apply WithLp.ofLp_injective 2
  ext
  · simp only [mul_apply_eq_comp, blockOp_apply_fst, blockOp_apply_snd,
      map_add, map_smul, smul_add, smul_smul, Complex.ofReal_add, Complex.ofReal_mul]
    module
  · simp only [mul_apply_eq_comp, blockOp_apply_fst, blockOp_apply_snd,
      map_add, map_smul, smul_add, smul_smul, Complex.ofReal_add, Complex.ofReal_mul]
    module

omit [CompleteSpace H] in
lemma blockOp_one_id : blockOp (1 : H →L[ℂ] H) 1 0 0 1 = 1 := by
  ext u : 1
  apply WithLp.ofLp_injective 2
  ext <;> simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, blockOp_apply_fst, blockOp_apply_snd]

omit [CompleteSpace H] in
lemma blockOp_zero_op (m00 m01 m10 m11 : ℝ) :
    blockOp (0 : H →L[ℂ] H) m00 m01 m10 m11 = 0 := by
  ext u : 1; apply WithLp.ofLp_injective 2; ext <;> simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, blockOp_apply_fst, blockOp_apply_snd]

omit [CompleteSpace H] in
lemma blockOp_add_op (A B : H →L[ℂ] H) (m00 m01 m10 m11 : ℝ) :
    blockOp (A + B) m00 m01 m10 m11 = blockOp A m00 m01 m10 m11 + blockOp B m00 m01 m10 m11 := by
  ext u : 1; apply WithLp.ofLp_injective 2
  ext <;> simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, blockOp_apply_fst, blockOp_apply_snd, smul_add] <;> abel

omit [CompleteSpace H] in
lemma blockOp_sub_op (A B : H →L[ℂ] H) (m00 m01 m10 m11 : ℝ) :
    blockOp (A - B) m00 m01 m10 m11 = blockOp A m00 m01 m10 m11 - blockOp B m00 m01 m10 m11 := by
  ext u : 1; apply WithLp.ofLp_injective 2
  ext <;> simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, blockOp_apply_fst, blockOp_apply_snd, smul_sub] <;> abel

omit [CompleteSpace H] in
lemma blockOp_smul_real (c : ℝ) (A : H →L[ℂ] H) (m00 m01 m10 m11 : ℝ) :
    (c : ℂ) • blockOp A m00 m01 m10 m11 = blockOp A (c * m00) (c * m01) (c * m10) (c * m11) := by
  ext u : 1; apply WithLp.ofLp_injective 2
  ext <;> simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, blockOp_apply_fst, blockOp_apply_snd, smul_add, smul_smul, ← Complex.ofReal_mul]

omit [CompleteSpace H] in
lemma blockOp_add_mat (A : H →L[ℂ] H) (m00 m01 m10 m11 n00 n01 n10 n11 : ℝ) :
    blockOp A m00 m01 m10 m11 + blockOp A n00 n01 n10 n11 =
      blockOp A (m00 + n00) (m01 + n01) (m10 + n10) (m11 + n11) := by
  ext u : 1; apply WithLp.ofLp_injective 2
  ext <;> simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, blockOp_apply_fst, blockOp_apply_snd, Complex.ofReal_add, add_smul] <;> abel

omit [CompleteSpace H] in
lemma blockOp_sub_mat (A : H →L[ℂ] H) (m00 m01 m10 m11 n00 n01 n10 n11 : ℝ) :
    blockOp A m00 m01 m10 m11 - blockOp A n00 n01 n10 n11 =
      blockOp A (m00 - n00) (m01 - n01) (m10 - n10) (m11 - n11) := by
  ext u : 1; apply WithLp.ofLp_injective 2
  ext <;> simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, blockOp_apply_fst, blockOp_apply_snd, Complex.ofReal_sub, sub_smul] <;> abel

/-- Bell-pair augmented bipartite state `ω = Ψ ⊗ Φ_2`. -/
def bellAug (Ψ : StrongDual ℂ H_B →L[ℂ] H) :
    StrongDual ℂ (WithLp 2 (H_B × H_B)) →L[ℂ] WithLp 2 (H × H) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (tensorAct inl2 inl2 Ψ + tensorAct inr2 inr2 Ψ)

lemma isHilbertSchmidt_bellAug {Ψ : StrongDual ℂ H_B →L[ℂ] H} (hΨ : IsHilbertSchmidt Ψ) :
    IsHilbertSchmidt (bellAug Ψ) :=
  isHilbertSchmidt_smul _ (isHilbertSchmidt_add (isHilbertSchmidt_tensorAct _ _ hΨ)
    (isHilbertSchmidt_tensorAct _ _ hΨ))

lemma hsInner_inl2_inr2 (Ψ Φ : StrongDual ℂ H_B →L[ℂ] H)
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    hsInner (tensorAct inl2 inl2 Ψ) (tensorAct inr2 inr2 Φ) = 0 := by
  rw [hsInner_tensorAct _ _ (isHilbertSchmidt_tensorAct _ _ hΨ) hΦ,
      ← tensorAct_comp, adjoint_inr2, adjoint_inr2, snd2_comp_inl2, tensorAct_zero_left,
      hsInner_zero_left]

lemma hsInner_inr2_inl2 (Ψ Φ : StrongDual ℂ H_B →L[ℂ] H)
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    hsInner (tensorAct inr2 inr2 Ψ) (tensorAct inl2 inl2 Φ) = 0 := by
  rw [← hsInner_conj_symm, hsInner_inl2_inr2 Φ Ψ hΦ hΨ, map_zero]

lemma hsInner_inl2_inl2 (Ψ Φ : StrongDual ℂ H_B →L[ℂ] H)
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    hsInner (tensorAct inl2 inl2 Ψ) (tensorAct inl2 inl2 Φ) = hsInner Ψ Φ := by
  rw [hsInner_tensorAct _ _ (isHilbertSchmidt_tensorAct _ _ hΨ) hΦ,
      ← tensorAct_comp, adjoint_inl2, adjoint_inl2, fst2_comp_inl2, fst2_comp_inl2, tensorAct_one_one]

lemma hsInner_inr2_inr2 (Ψ Φ : StrongDual ℂ H_B →L[ℂ] H)
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    hsInner (tensorAct inr2 inr2 Ψ) (tensorAct inr2 inr2 Φ) = hsInner Ψ Φ := by
  rw [hsInner_tensorAct _ _ (isHilbertSchmidt_tensorAct _ _ hΨ) hΦ,
      ← tensorAct_comp, adjoint_inr2, adjoint_inr2, snd2_comp_inr2, snd2_comp_inr2, tensorAct_one_one]

lemma hsNormSq_bellAug {Ψ : StrongDual ℂ H_B →L[ℂ] H} (hΨ : IsHilbertSchmidt Ψ) :
    hsNormSq (bellAug Ψ) = hsNormSq Ψ := by
  unfold bellAug
  rw [hsNormSq_smul, hsNormSq_add (isHilbertSchmidt_tensorAct _ _ hΨ) (isHilbertSchmidt_tensorAct _ _ hΨ),
      hsInner_inl2_inr2 Ψ Ψ hΨ hΨ, Complex.zero_re, mul_zero, add_zero]
  have h1 : hsNormSq (tensorAct (inl2 (H := H)) (inl2 (H := H_B)) Ψ) = hsNormSq Ψ := by
    have := hsInner_self (tensorAct (inl2 (H := H)) (inl2 (H := H_B)) Ψ)
    rw [hsInner_inl2_inl2 Ψ Ψ hΨ hΨ, hsInner_self] at this
    exact_mod_cast this.symm
  have h2 : hsNormSq (tensorAct (inr2 (H := H)) (inr2 (H := H_B)) Ψ) = hsNormSq Ψ := by
    have := hsInner_self (tensorAct (inr2 (H := H)) (inr2 (H := H_B)) Ψ)
    rw [hsInner_inr2_inr2 Ψ Ψ hΨ hΨ, hsInner_self] at this
    exact_mod_cast this.symm
  rw [h1, h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_pow,
      one_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Exact Born expectation of two real `2 × 2` block operators on `bellAug Ψ`. -/
lemma bornProb_bellAug_blockOp {Ψ : StrongDual ℂ H_B →L[ℂ] H} (hΨ : IsHilbertSchmidt Ψ)
    (A : H →L[ℂ] H) (B : H_B →L[ℂ] H_B)
    (m00 m01 m10 m11 n00 n01 n10 n11 : ℝ) :
    bornProb (bellAug Ψ) (blockOp A m00 m01 m10 m11) (blockOp B n00 n01 n10 n11) =
      ((m00 * n00 + m01 * n01 + m10 * n10 + m11 * n11) / 2) * bornProb Ψ A B := by
  set M := blockOp A m00 m01 m10 m11
  set N := blockOp B n00 n01 n10 n11
  have hMinl : M.comp inl2 = (m00 : ℂ) • (inl2.comp A) + (m10 : ℂ) • (inr2.comp A) := by
    ext x : 1; apply WithLp.ofLp_injective 2
    ext <;> simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, M, blockOp_apply_fst, blockOp_apply_snd, inl2_apply, inr2_apply]
  have hMinr : M.comp inr2 = (m01 : ℂ) • (inl2.comp A) + (m11 : ℂ) • (inr2.comp A) := by
    ext x : 1; apply WithLp.ofLp_injective 2
    ext <;> simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, M, blockOp_apply_fst, blockOp_apply_snd, inl2_apply, inr2_apply]
  have hNinl : N.comp inl2 = (n00 : ℂ) • (inl2.comp B) + (n10 : ℂ) • (inr2.comp B) := by
    ext x : 1; apply WithLp.ofLp_injective 2
    ext <;> simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, N, blockOp_apply_fst, blockOp_apply_snd, inl2_apply, inr2_apply]
  have hNinr : N.comp inr2 = (n01 : ℂ) • (inl2.comp B) + (n11 : ℂ) • (inr2.comp B) := by
    ext x : 1; apply WithLp.ofLp_injective 2
    ext <;> simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, N, blockOp_apply_fst, blockOp_apply_snd, inl2_apply, inr2_apply]
  -- Evaluate `hsInner (tensorAct inl2 inl2 Ψ) (tensorAct M N (tensorAct inl2 inl2 Ψ))` etc.
  have hAB : IsHilbertSchmidt (tensorAct A B Ψ) := isHilbertSchmidt_tensorAct A B hΨ
  have hcross : ∀ (fA : H →L[ℂ] WithLp 2 (H × H)) (fB : H_B →L[ℂ] WithLp 2 (H_B × H_B))
      (gA : H →L[ℂ] WithLp 2 (H × H)) (gB : H_B →L[ℂ] WithLp 2 (H_B × H_B))
      (a0 a1 b0 b1 : ℝ),
      M.comp gA = (a0 : ℂ) • (inl2.comp A) + (a1 : ℂ) • (inr2.comp A) →
      N.comp gB = (b0 : ℂ) • (inl2.comp B) + (b1 : ℂ) • (inr2.comp B) →
      (fA = inl2 ∧ fB = inl2 →
        hsInner (tensorAct fA fB Ψ) (tensorAct M N (tensorAct gA gB Ψ)) =
          ((a0 * b0 : ℝ) : ℂ) * hsInner Ψ (tensorAct A B Ψ)) ∧
      (fA = inr2 ∧ fB = inr2 →
        hsInner (tensorAct fA fB Ψ) (tensorAct M N (tensorAct gA gB Ψ)) =
          ((a1 * b1 : ℝ) : ℂ) * hsInner Ψ (tensorAct A B Ψ)) := by
    intro fA fB gA gB a0 a1 b0 b1 hM hN
    have hexp : tensorAct M N (tensorAct gA gB Ψ) =
        ((a0 * b0 : ℝ) : ℂ) • tensorAct inl2 inl2 (tensorAct A B Ψ) +
        ((a0 * b1 : ℝ) : ℂ) • tensorAct inl2 inr2 (tensorAct A B Ψ) +
        ((a1 * b0 : ℝ) : ℂ) • tensorAct inr2 inl2 (tensorAct A B Ψ) +
        ((a1 * b1 : ℝ) : ℂ) • tensorAct inr2 inr2 (tensorAct A B Ψ) := by
      rw [← tensorAct_comp, hM, hN, tensorAct_add_left, tensorAct_add_right, tensorAct_add_right,
          tensorAct_smul_left, tensorAct_smul_left, tensorAct_smul_right, tensorAct_smul_right,
          tensorAct_smul_right, tensorAct_smul_right, tensorAct_smul_left, tensorAct_smul_left,
          tensorAct_comp, tensorAct_comp, tensorAct_comp, tensorAct_comp]
      simp only [smul_smul, Complex.ofReal_mul, mul_comm]
      abel
    have hll_lr : hsInner (tensorAct inl2 inl2 Ψ) (tensorAct inl2 inr2 (tensorAct A B Ψ)) = 0 := by
      rw [hsInner_tensorAct _ _ (isHilbertSchmidt_tensorAct _ _ hΨ) hAB,
          ← tensorAct_comp, adjoint_inr2, snd2_comp_inl2, tensorAct_zero_right, hsInner_zero_left]
    have hll_rl : hsInner (tensorAct inl2 inl2 Ψ) (tensorAct inr2 inl2 (tensorAct A B Ψ)) = 0 := by
      rw [hsInner_tensorAct _ _ (isHilbertSchmidt_tensorAct _ _ hΨ) hAB,
          ← tensorAct_comp, adjoint_inr2, snd2_comp_inl2, tensorAct_zero_left, hsInner_zero_left]
    have hrr_lr : hsInner (tensorAct inr2 inr2 Ψ) (tensorAct inl2 inr2 (tensorAct A B Ψ)) = 0 := by
      rw [hsInner_tensorAct _ _ (isHilbertSchmidt_tensorAct _ _ hΨ) hAB,
          ← tensorAct_comp, adjoint_inl2, fst2_comp_inr2, tensorAct_zero_left, hsInner_zero_left]
    have hrr_rl : hsInner (tensorAct inr2 inr2 Ψ) (tensorAct inr2 inl2 (tensorAct A B Ψ)) = 0 := by
      rw [hsInner_tensorAct _ _ (isHilbertSchmidt_tensorAct _ _ hΨ) hAB,
          ← tensorAct_comp, adjoint_inl2, fst2_comp_inr2, tensorAct_zero_right, hsInner_zero_left]
    constructor
    · rintro ⟨rfl, rfl⟩
      rw [hexp, hsInner_add_right (isHilbertSchmidt_tensorAct _ _ hΨ)
            (isHilbertSchmidt_add (isHilbertSchmidt_add (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB))
              (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB)))
              (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB)))
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB)),
          hsInner_add_right (isHilbertSchmidt_tensorAct _ _ hΨ)
            (isHilbertSchmidt_add (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB))
              (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB)))
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB)),
          hsInner_add_right (isHilbertSchmidt_tensorAct _ _ hΨ)
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB))
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB)),
          hsInner_smul_right, hsInner_smul_right, hsInner_smul_right, hsInner_smul_right,
          hsInner_inl2_inl2 Ψ _ hΨ hAB, hll_lr, hll_rl, hsInner_inl2_inr2 Ψ _ hΨ hAB]
      ring
    · rintro ⟨rfl, rfl⟩
      rw [hexp, hsInner_add_right (isHilbertSchmidt_tensorAct _ _ hΨ)
            (isHilbertSchmidt_add (isHilbertSchmidt_add (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB))
              (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB)))
              (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB)))
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB)),
          hsInner_add_right (isHilbertSchmidt_tensorAct _ _ hΨ)
            (isHilbertSchmidt_add (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB))
              (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB)))
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB)),
          hsInner_add_right (isHilbertSchmidt_tensorAct _ _ hΨ)
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB))
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hAB)),
          hsInner_smul_right, hsInner_smul_right, hsInner_smul_right, hsInner_smul_right,
          hsInner_inr2_inl2 Ψ _ hΨ hAB, hrr_lr, hrr_rl, hsInner_inr2_inr2 Ψ _ hΨ hAB]
      ring
  unfold bornProb bellAug
  rw [tensorAct_smul_state, tensorAct_add_state, hsInner_smul_left, hsInner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
  have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [hhalf]
  have hL := isHilbertSchmidt_tensorAct (inl2 (H := H)) (inl2 (H := H_B)) hΨ
  have hR := isHilbertSchmidt_tensorAct (inr2 (H := H)) (inr2 (H := H_B)) hΨ
  have hML := isHilbertSchmidt_tensorAct M N hL
  have hMR := isHilbertSchmidt_tensorAct M N hR
  rw [hsInner_add_left hL hR (isHilbertSchmidt_add hML hMR),
      hsInner_add_right hL hML hMR, hsInner_add_right hR hML hMR,
      (hcross inl2 inl2 inl2 inl2 m00 m10 n00 n10 hMinl hNinl).1 ⟨rfl, rfl⟩,
      (hcross inl2 inl2 inr2 inr2 m01 m11 n01 n11 hMinr hNinr).1 ⟨rfl, rfl⟩,
      (hcross inr2 inr2 inl2 inl2 m00 m10 n00 n10 hMinl hNinl).2 ⟨rfl, rfl⟩,
      (hcross inr2 inr2 inr2 inr2 m01 m11 n01 n11 hMinr hNinr).2 ⟨rfl, rfl⟩]
  have hcomb : (((1 / 2 : ℝ) : ℂ) *
      (((m00 * n00 : ℝ) : ℂ) * hsInner Ψ (tensorAct A B Ψ) +
       ((m01 * n01 : ℝ) : ℂ) * hsInner Ψ (tensorAct A B Ψ) +
      (((m10 * n10 : ℝ) : ℂ) * hsInner Ψ (tensorAct A B Ψ) +
       ((m11 * n11 : ℝ) : ℂ) * hsInner Ψ (tensorAct A B Ψ)))) =
      (((m00 * n00 + m01 * n01 + m10 * n10 + m11 * n11) / 2 : ℝ) : ℂ) *
        hsInner Ψ (tensorAct A B Ψ) := by
    push_cast; ring
  rw [hcomb, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Explicit Hilbert basis of `WithLp 2 (H × H)` built from `chosenHilbertBasis H` on `Sum`. -/
def doubledHilbertBasis :
    HilbertBasis ((exists_hilbertBasis ℂ H).choose ⊕ (exists_hilbertBasis ℂ H).choose)
      ℂ (WithLp 2 (H × H)) :=
  let b := chosenHilbertBasis H
  HilbertBasis.mk
    (v := Sum.elim (fun i => inl2 (b i)) (fun i => inr2 (b i)))
    (by
      refine ⟨fun s => ?_, fun s t hst => ?_⟩
      · cases s with
        | inl i =>
          have hsq : ‖inl2 (b i)‖ ^ 2 = 1 := by
            rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]; simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, inl2_apply, b.orthonormal.1 i]
          change ‖inl2 (b i)‖ = 1
          nlinarith [norm_nonneg (inl2 (b i))]
        | inr i =>
          have hsq : ‖inr2 (b i)‖ ^ 2 = 1 := by
            rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]; simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, inr2_apply, b.orthonormal.1 i]
          change ‖inr2 (b i)‖ = 1
          nlinarith [norm_nonneg (inr2 (b i))]
      · cases s <;> cases t
        · rw [WithLp.prod_inner_apply]; simp [inl2_apply, b.orthonormal.2 (fun h => hst (congrArg Sum.inl h))]
        · rw [WithLp.prod_inner_apply]; simp [inl2_apply, inr2_apply]
        · rw [WithLp.prod_inner_apply]; simp [inl2_apply, inr2_apply]
        · rw [WithLp.prod_inner_apply]; simp [inr2_apply, b.orthonormal.2 (fun h => hst (congrArg Sum.inr h))])
    (by
      intro u _
      have hu1 : u.ofLp.1 ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure := by
        rw [b.dense_span]; trivial
      have hu2 : u.ofLp.2 ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure := by
        rw [b.dense_span]; trivial
      have hinl_mem : inl2 u.ofLp.1 ∈
          (Submodule.span ℂ (Set.range (Sum.elim (fun i => inl2 (b i)) (fun i => inr2 (b i))))).topologicalClosure := by
        have hmap : inl2 '' (Submodule.span ℂ (Set.range b) : Set H) ⊆
            (Submodule.span ℂ (Set.range (Sum.elim (fun i => inl2 (b i)) (fun i => inr2 (b i)))) : Set (WithLp 2 (H × H))) := by
          rintro _ ⟨x, hx, rfl⟩
          refine Submodule.span_induction (s := Set.range b)
            (p := fun z _ => inl2 z ∈ Submodule.span ℂ
              (Set.range (Sum.elim (fun i => inl2 (b i)) (fun i => inr2 (b i)))))
            (fun y ⟨i, hi⟩ => by subst hi; exact Submodule.subset_span ⟨Sum.inl i, rfl⟩)
            (by simp) (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
            (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
        exact closure_mono hmap (image_closure_subset_closure_image inl2.continuous ⟨u.ofLp.1, hu1, rfl⟩)
      have hinr_mem : inr2 u.ofLp.2 ∈
          (Submodule.span ℂ (Set.range (Sum.elim (fun i => inl2 (b i)) (fun i => inr2 (b i))))).topologicalClosure := by
        have hmap : inr2 '' (Submodule.span ℂ (Set.range b) : Set H) ⊆
            (Submodule.span ℂ (Set.range (Sum.elim (fun i => inl2 (b i)) (fun i => inr2 (b i)))) : Set (WithLp 2 (H × H))) := by
          rintro _ ⟨x, hx, rfl⟩
          refine Submodule.span_induction (s := Set.range b)
            (p := fun z _ => inr2 z ∈ Submodule.span ℂ
              (Set.range (Sum.elim (fun i => inl2 (b i)) (fun i => inr2 (b i)))))
            (fun y ⟨i, hi⟩ => by subst hi; exact Submodule.subset_span ⟨Sum.inr i, rfl⟩)
            (by simp) (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
            (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
        exact closure_mono hmap (image_closure_subset_closure_image inr2.continuous ⟨u.ofLp.2, hu2, rfl⟩)
      have husplit : u = inl2 u.ofLp.1 + inr2 u.ofLp.2 := by
        apply WithLp.ofLp_injective 2; ext <;> simp [inl2_apply, inr2_apply]
      rw [husplit]
      exact Submodule.add_mem _ hinl_mem hinr_mem)

lemma isHSOp_blockOp {T : H →L[ℂ] H} (hT : IsHSOp T) (m00 m01 m10 m11 : ℝ) :
    IsHSOp (blockOp T m00 m01 m10 m11) := by
  rw [isHSOp_iff_summable_of_hilbertBasis doubledHilbertBasis]
  apply Summable.sum
  all_goals simp only [Function.comp_def]
  · have hfun : (fun i => ‖blockOp T m00 m01 m10 m11 (doubledHilbertBasis (Sum.inl i))‖ ^ 2) =
        fun i => (m00 ^ 2 + m10 ^ 2) * ‖T (chosenHilbertBasis H i)‖ ^ 2 := by
      ext i
      rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
      simp only [doubledHilbertBasis, HilbertBasis.coe_mk, Sum.elim_inl,
        blockOp_apply_fst, blockOp_apply_snd, inl2_apply, map_zero, smul_zero, add_zero,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hfun]; exact hT.mul_left _
  · have hfun : (fun i => ‖blockOp T m00 m01 m10 m11 (doubledHilbertBasis (Sum.inr i))‖ ^ 2) =
        fun i => (m01 ^ 2 + m11 ^ 2) * ‖T (chosenHilbertBasis H i)‖ ^ 2 := by
      ext i
      rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
      simp only [doubledHilbertBasis, HilbertBasis.coe_mk, Sum.elim_inr,
        blockOp_apply_fst, blockOp_apply_snd, inr2_apply, map_zero, smul_zero, zero_add,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hfun]; exact hT.mul_left _

set_option maxHeartbeats 800000 in
lemma hsOpNormSq_blockOp {T : H →L[ℂ] H} (hT : IsHSOp T) (m00 m01 m10 m11 : ℝ) :
    hsOpNormSq (blockOp T m00 m01 m10 m11) =
      (m00 ^ 2 + m01 ^ 2 + m10 ^ 2 + m11 ^ 2) * hsOpNormSq T := by
  rw [hsOpNormSq_eq_tsum_of_hilbertBasis doubledHilbertBasis]
  have h1 : Summable fun i => ‖blockOp T m00 m01 m10 m11 (doubledHilbertBasis (Sum.inl i))‖ ^ 2 := by
    have hfun : (fun i => ‖blockOp T m00 m01 m10 m11 (doubledHilbertBasis (Sum.inl i))‖ ^ 2) =
        fun i => (m00 ^ 2 + m10 ^ 2) * ‖T (chosenHilbertBasis H i)‖ ^ 2 := by
      ext i; rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
      simp only [doubledHilbertBasis, HilbertBasis.coe_mk, Sum.elim_inl,
        blockOp_apply_fst, blockOp_apply_snd, inl2_apply, map_zero, smul_zero, add_zero,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [hfun]; exact hT.mul_left _
  have h2 : Summable fun i => ‖blockOp T m00 m01 m10 m11 (doubledHilbertBasis (Sum.inr i))‖ ^ 2 := by
    have hfun : (fun i => ‖blockOp T m00 m01 m10 m11 (doubledHilbertBasis (Sum.inr i))‖ ^ 2) =
        fun i => (m01 ^ 2 + m11 ^ 2) * ‖T (chosenHilbertBasis H i)‖ ^ 2 := by
      ext i; rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
      simp only [doubledHilbertBasis, HilbertBasis.coe_mk, Sum.elim_inr,
        blockOp_apply_fst, blockOp_apply_snd, inr2_apply, map_zero, smul_zero, zero_add,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [hfun]; exact hT.mul_left _
  rw [Summable.tsum_sum (h₁ := h1) (h₂ := h2)]
  have hL : (∑' i, ‖blockOp T m00 m01 m10 m11 (doubledHilbertBasis (Sum.inl i))‖ ^ 2) =
      (m00 ^ 2 + m10 ^ 2) * hsOpNormSq T := by
    have hfun : (fun i => ‖blockOp T m00 m01 m10 m11 (doubledHilbertBasis (Sum.inl i))‖ ^ 2) =
        fun i => (m00 ^ 2 + m10 ^ 2) * ‖T (chosenHilbertBasis H i)‖ ^ 2 := by
      ext i; rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
      simp only [doubledHilbertBasis, HilbertBasis.coe_mk, Sum.elim_inl,
        blockOp_apply_fst, blockOp_apply_snd, inl2_apply, map_zero, smul_zero, add_zero,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [hfun, tsum_mul_left]; rfl
  have hR : (∑' i, ‖blockOp T m00 m01 m10 m11 (doubledHilbertBasis (Sum.inr i))‖ ^ 2) =
      (m01 ^ 2 + m11 ^ 2) * hsOpNormSq T := by
    have hfun : (fun i => ‖blockOp T m00 m01 m10 m11 (doubledHilbertBasis (Sum.inr i))‖ ^ 2) =
        fun i => (m01 ^ 2 + m11 ^ 2) * ‖T (chosenHilbertBasis H i)‖ ^ 2 := by
      ext i; rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
      simp only [doubledHilbertBasis, HilbertBasis.coe_mk, Sum.elim_inr,
        blockOp_apply_fst, blockOp_apply_snd, inr2_apply, map_zero, smul_zero, zero_add,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [hfun, tsum_mul_left]; rfl
  rw [hL, hR]; ring

omit [CompleteSpace H] in
private lemma scaled_product (c : ℂ) (X Y : H →L[ℂ] H) :
    (c • X) * (c • Y) = (c * c) • (X * Y) := by
  ext x
  simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul]

lemma sqrtRhoA_bellAug (Ψ : StrongDual ℂ H_B →L[ℂ] H) :
    sqrtRhoA (bellAug Ψ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) • blockOp (sqrtRhoA Ψ) 1 0 0 1 := by
  have hrho : rhoA (bellAug Ψ) = ((1 / 2 : ℝ) : ℂ) • blockOp (rhoA Ψ) 1 0 0 1 := by
    apply ContinuousLinearMap.ext; intro v
    apply ext_inner_left ℂ; intro u
    rw [inner_rhoA]
    have hflip : ∀ w : WithLp 2 (H × H),
        hsFlip (bellAug Ψ) (InnerProductSpace.toDual ℂ _ w) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) •
            (inl2 (hsFlip Ψ (InnerProductSpace.toDual ℂ H w.ofLp.1)) +
             inr2 (hsFlip Ψ (InnerProductSpace.toDual ℂ H w.ofLp.2))) := by
      intro w
      unfold bellAug
      rw [hsFlip_smul, hsFlip_add, hsFlip_tensorAct, hsFlip_tensorAct]
      simp only [smul_apply, add_apply, tensorAct, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        toDual_comp_eq_toDual_adjoint, adjoint_inl2, adjoint_inr2, fst2_apply, snd2_apply]
    rw [hflip v, hflip u, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul,
        show (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 by
          rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)],
        WithLp.prod_inner_apply]
    simp only [smul_apply, inner_smul_right, WithLp.prod_inner_apply, blockOp_apply_fst,
      blockOp_apply_snd, inl2_apply, inr2_apply, Complex.ofReal_one, Complex.ofReal_zero,
      one_smul, zero_smul, add_zero, zero_add, inner_rhoA]
    simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, inl2_apply, inr2_apply]
  set R : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • blockOp (sqrtRhoA Ψ) 1 0 0 1
  have hRsa : ContinuousLinearMap.adjoint R = R := by
    simp only [R, map_smulₛₗ, Complex.conj_ofReal, blockOp_adjoint, sqrtRhoA_selfAdjoint]
  have hRpos : ∀ u : WithLp 2 (H × H), 0 ≤ (⟪u, R u⟫_ℂ).re := by
    intro u
    simp only [R, smul_apply, inner_smul_right, WithLp.prod_inner_apply,
      blockOp_apply_fst, blockOp_apply_snd, Complex.ofReal_one, Complex.ofReal_zero,
      one_smul, zero_smul, add_zero, zero_add, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
    exact mul_nonneg (by positivity) (add_nonneg (sqrtRhoA_pos Ψ _) (sqrtRhoA_pos Ψ _))
  have hRsq : R * R = rhoA (bellAug Ψ) := by
    rw [hrho]
    simp only [R, scaled_product, blockOp_mul, sqrtRhoA_sq,
      ← Complex.ofReal_mul,
      show (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]]
    norm_num
  exact (sqrtOp_unique (rhoA_selfAdjoint _) (rhoA_pos _) hRsa hRpos hRsq).symm

end DoubledSpace

/-! ### 3. Randomized Sign Reflections for a Single Valid Layer (Section 1) -/

section LayerReflections

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-- Sign `±1` from a boolean bit. -/
def bitSign (b : Bool) : ℝ := if b then 1 else -1

lemma bitSign_sq (b : Bool) : (bitSign b) ^ 2 = 1 := by cases b <;> norm_num [bitSign]
lemma bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by cases b <;> norm_num [bitSign]

/-- Uniform average of `bitSign (σ u) * bitSign (σ v)` over `σ : Fin d → Bool` is `δ_{u,v}`. -/
lemma sum_bitSign_mul {d : ℕ} (u v : Fin d) :
    (∑ σ : Fin d → Bool, bitSign (σ u) * bitSign (σ v)) =
      if u = v then (2 ^ d : ℝ) else 0 := by
  by_cases huv : u = v
  · subst huv
    simp only [bitSign_mul_self, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [huv, ↓reduceIte]
    -- Involution flipping `σ u` negates the summand!
    let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun σ k => if k = u then !(σ u) else σ k
        invFun := fun σ k => if k = u then !(σ u) else σ k
        left_inv := fun σ => by ext k; by_cases hk : k = u <;> simp [hk]
        right_inv := fun σ => by ext k; by_cases hk : k = u <;> simp [hk] }
    have hflip : ∀ σ : Fin d → Bool,
        bitSign (flip σ u) * bitSign (flip σ v) = -(bitSign (σ u) * bitSign (σ v)) := by
      intro σ
      have hv : flip σ v = σ v := by simp [flip, Ne.symm huv]
      have hu : flip σ u = !(σ u) := by simp [flip]
      rw [hv, hu]
      cases σ u <;> cases σ v <;> simp [bitSign]
    have hsum : (∑ σ : Fin d → Bool, bitSign (σ u) * bitSign (σ v)) =
        -(∑ σ : Fin d → Bool, bitSign (σ u) * bitSign (σ v)) := by
      calc ∑ σ : Fin d → Bool, bitSign (σ u) * bitSign (σ v)
          = ∑ σ : Fin d → Bool, bitSign (flip σ u) * bitSign (flip σ v) :=
            (Equiv.sum_comp flip _).symm
        _ = ∑ σ : Fin d → Bool, -(bitSign (σ u) * bitSign (σ v)) :=
            Finset.sum_congr rfl fun σ _ => hflip σ
        _ = -(∑ σ : Fin d → Bool, bitSign (σ u) * bitSign (σ v)) := Finset.sum_neg_distrib _
    linarith

/-- Randomized reflection built from a valid `LayerPartition`, a PVM `M`, a sign assignment
`σ : Fin d → Bool`, and the `2 × 2` real qubit matrix `(q00, q01, q10, q11)` used on singletons. -/
def layerReflection {d : ℕ} {H : Type uA}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : LayerPartition d) (M : Fin d → (H →L[ℂ] H)) (σ : Fin d → Bool)
    (q00 q01 q10 q11 : ℝ) :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  (P.pairs.map fun e =>
    blockOp (M e.1 - M e.2) (bitSign (σ e.1)) 0 0 (bitSign (σ e.1))).sum +
  (P.singletons.map fun i =>
    blockOp (M i) (bitSign (σ i) * q00) (bitSign (σ i) * q01)
                  (bitSign (σ i) * q10) (bitSign (σ i) * q11)).sum

/-- Each `layerReflection` is self-adjoint and squares to `1` when `(q00, q01, q10, q11)` is a
real symmetric reflection (`q01 = q10`, `q00² + q01² = 1`, `q01² + q11² = 1`, `q00*q01 + q01*q11 = 0`). -/
lemma layerReflection_props {d : ℕ} {H : Type uA}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : LayerPartition d} (hP : IsValidLayerPartition P)
    {M : Fin d → (H →L[ℂ] H)} (hM : IsPVM M) (σ : Fin d → Bool)
    {q00 q01 q10 q11 : ℝ} (hqsym : q01 = q10)
    (hq1 : q00 ^ 2 + q01 ^ 2 = 1) (hq2 : q01 ^ 2 + q11 ^ 2 = 1) (hq3 : q00 * q01 + q01 * q11 = 0) :
    ContinuousLinearMap.adjoint (layerReflection P M σ q00 q01 q10 q11) =
      layerReflection P M σ q00 q01 q10 q11 ∧
    layerReflection P M σ q00 q01 q10 q11 * layerReflection P M σ q00 q01 q10 q11 = 1 ∧
    ‖layerReflection P M σ q00 q01 q10 q11‖ ≤ 1 := by
  have hp := validLayerPartition_props hP
  have hsa : ContinuousLinearMap.adjoint (layerReflection P M σ q00 q01 q10 q11) =
      layerReflection P M σ q00 q01 q10 q11 := by
    unfold layerReflection
    rw [map_add]
    have hmap_sum : ∀ {α : Type} (l : List α) (f : α → (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))),
        ContinuousLinearMap.adjoint (l.map f).sum = (l.map fun x => ContinuousLinearMap.adjoint (f x)).sum := by
      intro α l f
      induction l with
      | nil => simp
      | cons a t ih => simp [map_add, ih]
    rw [hmap_sum, hmap_sum]
    congr 1
    · congr 1; refine List.map_congr_left fun e _ => ?_
      rw [blockOp_adjoint, map_sub, hM.1 e.1, hM.1 e.2]
    · congr 1; refine List.map_congr_left fun i _ => ?_
      rw [blockOp_adjoint, hM.1 i, hqsym]
  -- Write `layerReflection` as a sum over `a : Fin d` of orthogonal projectors `M a` tensored with reflections!
  have hsum_fin : ∀ (f : Fin d → (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))),
      (P.pairs.map fun e => f e.1 + f e.2).sum + (P.singletons.map f).sum = ∑ a : Fin d, f a := by
    intro f
    unfold IsValidLayerPartition at hP
    have hset : (P.pairs.flatMap (fun e => [e.1, e.2]) ++ P.singletons).toFinset = Finset.univ := by
      ext v; rw [List.mem_toFinset]; exact iff_of_true (hP.2 v) (Finset.mem_univ v)
    have h1 : ∑ a : Fin d, f a = ((P.pairs.flatMap (fun e => [e.1, e.2]) ++ P.singletons).map f).sum := by
      rw [← hset, List.sum_toFinset _ hP.1]
    rw [h1, List.map_append, List.sum_append]
    congr 1
    clear h1 hset hP
    induction P.pairs with
    | nil => simp
    | cons e es ih => simp [ih, add_assoc]
  -- Define per-label block term `term a`
  let term : Fin d → (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := fun a =>
    match P.pairs.find? (fun e => a == e.1 || a == e.2) with
    | some e =>
      if a = e.1 then blockOp (M a) (bitSign (σ e.1)) 0 0 (bitSign (σ e.1))
      else blockOp (M a) (-bitSign (σ e.1)) 0 0 (-bitSign (σ e.1))
    | none => blockOp (M a) (bitSign (σ a) * q00) (bitSign (σ a) * q01)
                            (bitSign (σ a) * q10) (bitSign (σ a) * q11)
  have hfind_pair : ∀ e ∈ P.pairs, ∀ a : Fin d, (a = e.1 ∨ a = e.2) →
      P.pairs.find? (fun e' => a == e'.1 || a == e'.2) = some e := by
    intro e he a ha
    cases hf : P.pairs.find? (fun e' => a == e'.1 || a == e'.2) with
    | none =>
      have hnone := List.find?_eq_none.mp hf e he
      rcases ha with rfl | rfl <;> simp at hnone
    | some e' =>
      have he'_mem := List.mem_of_find?_eq_some hf
      have ha' : a = e'.1 ∨ a = e'.2 := by simpa [Bool.or_eq_true, beq_iff_eq] using List.find?_some hf
      by_cases heq : e' = e
      · rw [heq]
      · have hd := hp.2.1 e' he'_mem e he heq
        rcases ha with rfl | rfl <;> rcases ha' with h1 | h2 <;> simp_all
  have hfind_sing : ∀ i ∈ P.singletons, P.pairs.find? (fun e => i == e.1 || i == e.2) = none := by
    intro i hi
    rw [List.find?_eq_none]
    intro e he; have hd := hp.2.2.1 e he i hi; simp [hd.1, hd.2]
  have hrefl_eq : layerReflection P M σ q00 q01 q10 q11 = ∑ a : Fin d, term a := by
    rw [← hsum_fin term]
    unfold layerReflection
    congr 1
    · congr 1; refine List.map_congr_left fun e he => ?_
      have hne := hp.1 e he
      have ht1 : term e.1 = blockOp (M e.1) (bitSign (σ e.1)) 0 0 (bitSign (σ e.1)) := by
        simp only [term, hfind_pair e he e.1 (Or.inl rfl), ↓reduceIte]
      have ht2 : term e.2 = blockOp (M e.2) (-bitSign (σ e.1)) 0 0 (-bitSign (σ e.1)) := by
        simp only [term, hfind_pair e he e.2 (Or.inr rfl), ite_eq_right hne.symm]
      rw [ht1, ht2]
      ext u : 1; apply WithLp.ofLp_injective 2
      ext <;> simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, blockOp_apply_fst, blockOp_apply_snd, sub_eq_add_neg, smul_sub] <;> ring
    · congr 1; refine List.map_congr_left fun i hi => ?_
      simp only [term, hfind_sing i hi]
  have hsq : layerReflection P M σ q00 q01 q10 q11 * layerReflection P M σ q00 q01 q10 q11 = 1 := by
    rw [hrefl_eq, Finset.sum_mul]
    have hrow : ∀ a : Fin d, term a * (∑ b : Fin d, term b) = blockOp (M a) 1 0 0 1 := by
      intro a
      rw [Finset.mul_sum, Finset.sum_eq_single a]
      · rcases hp.2.2.2.2.2 a with ⟨e, he, ha⟩ | ha
        · have hne := hp.1 e he
          rcases ha with rfl | rfl
          · simp only [term, hfind_pair e he e.1 (Or.inl rfl), ↓reduceIte, blockOp_mul, hM.2.1 e.1,
              bitSign_mul_self, mul_zero, zero_mul, add_zero, zero_add]
          · simp only [term, hfind_pair e he e.2 (Or.inr rfl), ite_eq_right hne.symm, blockOp_mul, hM.2.1 e.2,
              neg_mul_neg, bitSign_mul_self, mul_zero, zero_mul, add_zero, zero_add]
        · simp only [term, hfind_sing a ha, blockOp_mul, hM.2.1 a]
          have hs := bitSign_sq (σ a)
          have c00 : bitSign (σ a) * q00 * (bitSign (σ a) * q00) + bitSign (σ a) * q01 * (bitSign (σ a) * q10) = 1 := by
            rw [← hqsym]; nlinarith
          have c01 : bitSign (σ a) * q00 * (bitSign (σ a) * q01) + bitSign (σ a) * q01 * (bitSign (σ a) * q11) = 0 := by
            nlinarith
          have c10 : bitSign (σ a) * q10 * (bitSign (σ a) * q00) + bitSign (σ a) * q11 * (bitSign (σ a) * q10) = 0 := by
            rw [← hqsym]; nlinarith
          have c11 : bitSign (σ a) * q10 * (bitSign (σ a) * q01) + bitSign (σ a) * q11 * (bitSign (σ a) * q11) = 1 := by
            rw [← hqsym]; nlinarith
          rw [c00, c01, c10, c11]
      · intro b _ hba
        have hM0 : M a * M b = 0 := hM.2.2.1 a b hba.symm
        simp only [term]
        cases P.pairs.find? (fun e => a == e.1 || a == e.2) <;>
        cases P.pairs.find? (fun e => b == e.1 || b == e.2) <;>
        simp [blockOp_mul, hM0, blockOp_zero_op] <;> split_ifs <;> simp [blockOp_mul, hM0, blockOp_zero_op]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp_rw [hrow]
    have hsum_id : ∑ a : Fin d, blockOp (M a) 1 0 0 1 = blockOp (∑ a : Fin d, M a) 1 0 0 1 := by
      have hgen : ∀ s : Finset (Fin d), ∑ a ∈ s, blockOp (M a) 1 0 0 1 = blockOp (∑ a ∈ s, M a) 1 0 0 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [blockOp_zero_op]
        | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, blockOp_add_op]
      exact hgen Finset.univ
    rw [hsum_id, hM.2.2.2, blockOp_one_id]
  have hnorm : ‖layerReflection P M σ q00 q01 q10 q11‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u; rw [one_mul]
    have hsq_u : ‖layerReflection P M σ q00 q01 q10 q11 u‖ ^ 2 = ‖u‖ ^ 2 := by
      have h1 : ⟪layerReflection P M σ q00 q01 q10 q11 u, layerReflection P M σ q00 q01 q10 q11 u⟫_ℂ = ⟪u, u⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hsa, ← mul_apply_eq_comp, hsq]
        simp
      simpa [inner_self_eq_norm_sq_to_K, sq] using congrArg Complex.re h1
    nlinarith [norm_nonneg (layerReflection P M σ q00 q01 q10 q11 u), norm_nonneg u]
  exact ⟨hsa, hsq, hnorm⟩

/-- Layer `l` zero-penalty score contribution. -/
def layerScore {d L : ℕ} (layers : Fin L → LayerPartition d)
    (S : QuantumStrategy d L H_A H_B) (l : Fin L) : ℝ :=
  ((layers l).pairs.map (fun e => pairCHSH S l e / Real.sqrt 8)).sum +
  ((layers l).singletons.map (fun i => singletonDiag S l i)).sum

/-- The four randomized sign reflections `A, E, U, V` for layer `l` and sign vector `σ : Fin d → Bool`. -/
def reflA {d L : ℕ} (layers : Fin L → LayerPartition d) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (σ : Fin d → Bool) : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A) :=
  layerReflection (layers l) (S.A (layerAliceQ l 0)) σ 1 0 0 (-1)

def reflE {d L : ℕ} (layers : Fin L → LayerPartition d) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (σ : Fin d → Bool) : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A) :=
  layerReflection (layers l) (S.A (layerAliceQ l 1)) σ 0 1 1 0

def reflU {d L : ℕ} (layers : Fin L → LayerPartition d) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (σ : Fin d → Bool) : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B) :=
  let s := 1 / Real.sqrt 2
  layerReflection (layers l) (S.B (layerBobQ l 0)) σ s s s (-s)

def reflV {d L : ℕ} (layers : Fin L → LayerPartition d) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (σ : Fin d → Bool) : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B) :=
  let s := 1 / Real.sqrt 2
  layerReflection (layers l) (S.B (layerBobQ l 1)) σ s (-s) (-s) (-s)

def opS {d L : ℕ} (layers : Fin L → LayerPartition d) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (σ : Fin d → Bool) : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (reflU layers S l σ + reflV layers S l σ)

def opT {d L : ℕ} (layers : Fin L → LayerPartition d) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (σ : Fin d → Bool) : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (reflU layers S l σ - reflV layers S l σ)

lemma reflA_props {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l)) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (σ : Fin d → Bool) :
    ContinuousLinearMap.adjoint (reflA layers S l σ) = reflA layers S l σ ∧
    reflA layers S l σ * reflA layers S l σ = 1 ∧ ‖reflA layers S l σ‖ ≤ 1 :=
  layerReflection_props (hvalid l) (S.A_pvm _) σ rfl (by norm_num) (by norm_num) (by norm_num)

lemma reflE_props {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l)) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (σ : Fin d → Bool) :
    ContinuousLinearMap.adjoint (reflE layers S l σ) = reflE layers S l σ ∧
    reflE layers S l σ * reflE layers S l σ = 1 ∧ ‖reflE layers S l σ‖ ≤ 1 :=
  layerReflection_props (hvalid l) (S.A_pvm _) σ rfl (by norm_num) (by norm_num) (by norm_num)

lemma reflU_props {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l)) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (σ : Fin d → Bool) :
    ContinuousLinearMap.adjoint (reflU layers S l σ) = reflU layers S l σ ∧
    reflU layers S l σ * reflU layers S l σ = 1 ∧ ‖reflU layers S l σ‖ ≤ 1 := by
  have hs : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  exact layerReflection_props (hvalid l) (S.B_pvm _) σ rfl (by linarith) (by linarith) (by ring)

lemma reflV_props {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l)) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (σ : Fin d → Bool) :
    ContinuousLinearMap.adjoint (reflV layers S l σ) = reflV layers S l σ ∧
    reflV layers S l σ * reflV layers S l σ = 1 ∧ ‖reflV layers S l σ‖ ≤ 1 := by
  have hs : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  exact layerReflection_props (hvalid l) (S.B_pvm _) σ rfl (by nlinarith) (by nlinarith) (by ring)

lemma opS_opT_props {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l)) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (σ : Fin d → Bool) :
    let Sop := opS layers S l σ
    let Top := opT layers S l σ
    ContinuousLinearMap.adjoint Sop = Sop ∧
    ContinuousLinearMap.adjoint Top = Top ∧
    Sop * Sop + Top * Top = (2 : ℂ) • (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) ∧
    Sop * Top + Top * Sop = 0 ∧
    ‖Sop‖ ≤ Real.sqrt 2 ∧
    ‖Top‖ ≤ Real.sqrt 2 := by
  have hU := reflU_props layers hvalid S l σ
  have hV := reflV_props layers hvalid S l σ
  set U := reflU layers S l σ
  set V := reflV layers S l σ
  have hhalf : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hSsa : ContinuousLinearMap.adjoint (opS layers S l σ) = opS layers S l σ := by
    unfold opS; rw [map_smulₛₗ, Complex.conj_ofReal, map_add, hU.1, hV.1]
  have hTsa : ContinuousLinearMap.adjoint (opT layers S l σ) = opT layers S l σ := by
    unfold opT; rw [map_smulₛₗ, Complex.conj_ofReal, map_sub, hU.1, hV.1]
  have hsq : opS layers S l σ * opS layers S l σ + opT layers S l σ * opT layers S l σ =
      (2 : ℂ) • 1 := by
    have hcomb : (U + V) * (U + V) + (U - V) * (U - V) = (4 : ℂ) • 1 := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, hU.2.1, hV.2.1]
      ext x; simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]; module
    unfold opS opT
    rw [scaled_product, scaled_product, hhalf]
    have h42 : ((1 / 2 : ℝ) : ℂ) * 4 = 2 := by norm_num
    refine (smul_add ((1 / 2 : ℝ) : ℂ) ((U + V) * (U + V)) ((U - V) * (U - V))).symm.trans ?_
    rw [hcomb, smul_smul, h42]
  have hanti : opS layers S l σ * opT layers S l σ + opT layers S l σ * opS layers S l σ = 0 := by
    have h0 : (U + V) * (U - V) + (U - V) * (U + V) = 0 := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, hU.2.1, hV.2.1]
      abel
    unfold opS opT
    rw [scaled_product, scaled_product, hhalf]
    refine (smul_add ((1 / 2 : ℝ) : ℂ) ((U + V) * (U - V)) ((U - V) * (U + V))).symm.trans ?_
    rw [h0, smul_zero]
  have hSn : ‖opS layers S l σ‖ ≤ Real.sqrt 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    rw [opS, smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), add_apply]
    have hu : ‖U x‖ ≤ ‖x‖ := by simpa using U.le_of_opNorm_le hU.2.2 x
    have hv : ‖V x‖ ≤ ‖x‖ := by simpa using V.le_of_opNorm_le hV.2.2 x
    calc (1 / Real.sqrt 2) * ‖U x + V x‖ ≤ (1 / Real.sqrt 2) * (‖x‖ + ‖x‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hu hv)) (by positivity)
      _ = Real.sqrt 2 * ‖x‖ := by
          field_simp
          ring_nf
          rw [Real.sq_sqrt (by norm_num)]
  have hTn : ‖opT layers S l σ‖ ≤ Real.sqrt 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    rw [opT, smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), sub_apply]
    have hu : ‖U x‖ ≤ ‖x‖ := by simpa using U.le_of_opNorm_le hU.2.2 x
    have hv : ‖V x‖ ≤ ‖x‖ := by simpa using V.le_of_opNorm_le hV.2.2 x
    calc (1 / Real.sqrt 2) * ‖U x - V x‖ ≤ (1 / Real.sqrt 2) * (‖x‖ + ‖x‖) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hu hv)) (by positivity)
      _ = Real.sqrt 2 * ‖x‖ := by
          field_simp
          ring_nf
          rw [Real.sq_sqrt (by norm_num)]
  exact ⟨hSsa, hTsa, hsq, hanti, hSn, hTn⟩

set_option maxHeartbeats 1800000 in
/-- Section 1 exact expectation identity: averaging `(⟨A⊗S⟩ + ⟨E⊗T⟩) / 2` over `σ : Fin d → Bool`
equals `layerScore layers S l`! -/
lemma avg_bornProb_refl_eq_layerScore {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l)) (S : QuantumStrategy d L H_A H_B) (l : Fin L) :
    (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
      (bornProb (bellAug S.psi) (reflA layers S l σ) (opS layers S l σ) +
       bornProb (bellAug S.psi) (reflE layers S l σ) (opT layers S l σ)) / 2 =
      layerScore layers S l := by
  have hp := validLayerPartition_props (hvalid l)
  -- Helper: Born expectation of two `layerReflection`s averaged over `σ : Fin d → Bool`!
  have havg_refl : ∀ (x : Fin (L + 1)) (y : Fin (2 * L))
      (a00 a01 a10 a11 b00 b01 b10 b11 : ℝ),
      (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
        bornProb (bellAug S.psi)
          (layerReflection (layers l) (S.A x) σ a00 a01 a10 a11)
          (layerReflection (layers l) (S.B y) σ b00 b01 b10 b11) =
        ((layers l).pairs.map fun e =>
          bornProb S.psi (S.A x e.1 - S.A x e.2) (S.B y e.1 - S.B y e.2)).sum +
        ((a00 * b00 + a01 * b01 + a10 * b10 + a11 * b11) / 2) *
          ((layers l).singletons.map fun i => stratProb S x y i i).sum := by
    intro x y a00 a01 a10 a11 b00 b01 b10 b11
    -- Bilinearity of `bornProb` on `List.sum`!
    have hborn_add_L : ∀ (X₁ X₂ : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) (Y : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)),
        bornProb (bellAug S.psi) (X₁ + X₂) Y =
          bornProb (bellAug S.psi) X₁ Y + bornProb (bellAug S.psi) X₂ Y := by
      intro X₁ X₂ Y; unfold bornProb
      have hω := isHilbertSchmidt_bellAug S.psi_unit.1
      rw [tensorAct_add_left, hsInner_add_right hω (isHilbertSchmidt_tensorAct _ _ hω)
          (isHilbertSchmidt_tensorAct _ _ hω), Complex.add_re]
    have hborn_add_R : ∀ (X : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) (Y₁ Y₂ : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)),
        bornProb (bellAug S.psi) X (Y₁ + Y₂) =
          bornProb (bellAug S.psi) X Y₁ + bornProb (bellAug S.psi) X Y₂ := by
      intro X Y₁ Y₂; unfold bornProb
      have hω := isHilbertSchmidt_bellAug S.psi_unit.1
      rw [tensorAct_add_right, hsInner_add_right hω (isHilbertSchmidt_tensorAct _ _ hω)
          (isHilbertSchmidt_tensorAct _ _ hω), Complex.add_re]
    have hborn_list_L : ∀ {α : Type} (ls : List α)
        (f : α → (WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A))) (Y : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)),
        bornProb (bellAug S.psi) (ls.map f).sum Y = (ls.map fun a => bornProb (bellAug S.psi) (f a) Y).sum := by
      intro α ls f Y
      induction ls with
      | nil => unfold bornProb; simp [tensorAct_zero_left, hsInner_zero_right]
      | cons a t ih => simp [hborn_add_L, ih]
    have hborn_list_R : ∀ {α : Type} (ls : List α)
        (X : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) (g : α → (WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B))),
        bornProb (bellAug S.psi) X (ls.map g).sum = (ls.map fun a => bornProb (bellAug S.psi) X (g a)).sum := by
      intro α ls X g
      induction ls with
      | nil => unfold bornProb; simp [tensorAct_zero_right, hsInner_zero_right]
      | cons a t ih => simp [hborn_add_R, ih]
    have hsum_list_comm : ∀ {α : Type} (ls : List α) (f : (Fin d → Bool) → α → ℝ),
        ∑ σ : Fin d → Bool, (ls.map fun a => f σ a).sum =
          (ls.map fun a => ∑ σ : Fin d → Bool, f σ a).sum := by
      intro α ls f
      induction ls with
      | nil => simp
      | cons a t ih => simp [Finset.sum_add_distrib, ih]
    -- Expand `bornProb (layerReflection ...) (layerReflection ...)` into 4 list double-sums and average each!
    have h4 : ∀ σ : Fin d → Bool,
        bornProb (bellAug S.psi)
          (layerReflection (layers l) (S.A x) σ a00 a01 a10 a11)
          (layerReflection (layers l) (S.B y) σ b00 b01 b10 b11) =
        ((layers l).pairs.map fun e₁ => ((layers l).pairs.map fun e₂ =>
          (bitSign (σ e₁.1) * bitSign (σ e₂.1)) *
            bornProb S.psi (S.A x e₁.1 - S.A x e₁.2) (S.B y e₂.1 - S.B y e₂.2)).sum).sum +
        ((layers l).pairs.map fun e₁ => ((layers l).singletons.map fun i₂ =>
          (bitSign (σ e₁.1) * bitSign (σ i₂)) * ((b00 + b11) / 2 *
            bornProb S.psi (S.A x e₁.1 - S.A x e₁.2) (S.B y i₂))).sum).sum +
        ((layers l).singletons.map fun i₁ => ((layers l).pairs.map fun e₂ =>
          (bitSign (σ i₁) * bitSign (σ e₂.1)) * ((a00 + a11) / 2 *
            bornProb S.psi (S.A x i₁) (S.B y e₂.1 - S.B y e₂.2))).sum).sum +
        ((layers l).singletons.map fun i₁ => ((layers l).singletons.map fun i₂ =>
          (bitSign (σ i₁) * bitSign (σ i₂)) *
            ((a00 * b00 + a01 * b01 + a10 * b10 + a11 * b11) / 2 * stratProb S x y i₁ i₂)).sum).sum := by
      intro σ
      unfold layerReflection
      rw [hborn_add_L, hborn_add_R, hborn_add_R, hborn_list_L, hborn_list_L]
      have hpp : ((layers l).pairs.map fun e₁ =>
          bornProb (bellAug S.psi) (blockOp (S.A x e₁.1 - S.A x e₁.2) (bitSign (σ e₁.1)) 0 0 (bitSign (σ e₁.1)))
            ((layers l).pairs.map fun e₂ => blockOp (S.B y e₂.1 - S.B y e₂.2) (bitSign (σ e₂.1)) 0 0 (bitSign (σ e₂.1))).sum) =
          ((layers l).pairs.map fun e₁ => ((layers l).pairs.map fun e₂ =>
            (bitSign (σ e₁.1) * bitSign (σ e₂.1)) *
              bornProb S.psi (S.A x e₁.1 - S.A x e₁.2) (S.B y e₂.1 - S.B y e₂.2)).sum) := by
        refine List.map_congr_left fun e₁ _ => ?_
        rw [hborn_list_R]; congr 1; refine List.map_congr_left fun e₂ _ => ?_
        rw [bornProb_bellAug_blockOp S.psi_unit.1]; ring
      have hps : ((layers l).pairs.map fun e₁ =>
          bornProb (bellAug S.psi) (blockOp (S.A x e₁.1 - S.A x e₁.2) (bitSign (σ e₁.1)) 0 0 (bitSign (σ e₁.1)))
            ((layers l).singletons.map fun i₂ => blockOp (S.B y i₂) (bitSign (σ i₂) * b00) (bitSign (σ i₂) * b01)
              (bitSign (σ i₂) * b10) (bitSign (σ i₂) * b11)).sum) =
          ((layers l).pairs.map fun e₁ => ((layers l).singletons.map fun i₂ =>
            (bitSign (σ e₁.1) * bitSign (σ i₂)) * ((b00 + b11) / 2 *
              bornProb S.psi (S.A x e₁.1 - S.A x e₁.2) (S.B y i₂))).sum) := by
        refine List.map_congr_left fun e₁ _ => ?_
        rw [hborn_list_R]; congr 1; refine List.map_congr_left fun i₂ _ => ?_
        rw [bornProb_bellAug_blockOp S.psi_unit.1]; ring
      have hsp : ((layers l).singletons.map fun i₁ =>
          bornProb (bellAug S.psi) (blockOp (S.A x i₁) (bitSign (σ i₁) * a00) (bitSign (σ i₁) * a01)
              (bitSign (σ i₁) * a10) (bitSign (σ i₁) * a11))
            ((layers l).pairs.map fun e₂ => blockOp (S.B y e₂.1 - S.B y e₂.2) (bitSign (σ e₂.1)) 0 0 (bitSign (σ e₂.1))).sum) =
          ((layers l).singletons.map fun i₁ => ((layers l).pairs.map fun e₂ =>
            (bitSign (σ i₁) * bitSign (σ e₂.1)) * ((a00 + a11) / 2 *
              bornProb S.psi (S.A x i₁) (S.B y e₂.1 - S.B y e₂.2))).sum) := by
        refine List.map_congr_left fun i₁ _ => ?_
        rw [hborn_list_R]; congr 1; refine List.map_congr_left fun e₂ _ => ?_
        rw [bornProb_bellAug_blockOp S.psi_unit.1]; ring
      have hss : ((layers l).singletons.map fun i₁ =>
          bornProb (bellAug S.psi) (blockOp (S.A x i₁) (bitSign (σ i₁) * a00) (bitSign (σ i₁) * a01)
              (bitSign (σ i₁) * a10) (bitSign (σ i₁) * a11))
            ((layers l).singletons.map fun i₂ => blockOp (S.B y i₂) (bitSign (σ i₂) * b00) (bitSign (σ i₂) * b01)
              (bitSign (σ i₂) * b10) (bitSign (σ i₂) * b11)).sum) =
          ((layers l).singletons.map fun i₁ => ((layers l).singletons.map fun i₂ =>
            (bitSign (σ i₁) * bitSign (σ i₂)) *
              ((a00 * b00 + a01 * b01 + a10 * b10 + a11 * b11) / 2 * stratProb S x y i₁ i₂)).sum) := by
        refine List.map_congr_left fun i₁ _ => ?_
        rw [hborn_list_R]; congr 1; refine List.map_congr_left fun i₂ _ => ?_
        rw [bornProb_bellAug_blockOp S.psi_unit.1]; unfold stratProb; ring
      rw [hpp, hps, hborn_list_L, hborn_list_L, hsp, hss]; ring
    simp_rw [h4, Finset.sum_add_distrib, hsum_list_comm]
    -- Now evaluate each of the 4 double sums using `sum_bitSign_mul`!
    have h2d_ne : (2 ^ d : ℝ) ≠ 0 := by positivity
    have hpp_avg :
        ((layers l).pairs.map fun e₁ => ((layers l).pairs.map fun e₂ =>
          ∑ σ : Fin d → Bool, (bitSign (σ e₁.1) * bitSign (σ e₂.1)) *
            bornProb S.psi (S.A x e₁.1 - S.A x e₁.2) (S.B y e₂.1 - S.B y e₂.2)).sum).sum =
        (2 ^ d : ℝ) * ((layers l).pairs.map fun e =>
          bornProb S.psi (S.A x e.1 - S.A x e.2) (S.B y e.1 - S.B y e.2)).sum := by
      have hinner : ∀ e₁ ∈ (layers l).pairs,
          ((layers l).pairs.map fun e₂ =>
            ∑ σ : Fin d → Bool, (bitSign (σ e₁.1) * bitSign (σ e₂.1)) *
              bornProb S.psi (S.A x e₁.1 - S.A x e₁.2) (S.B y e₂.1 - S.B y e₂.2)).sum =
          (2 ^ d : ℝ) * bornProb S.psi (S.A x e₁.1 - S.A x e₁.2) (S.B y e₁.1 - S.B y e₁.2) := by
        intro e₁ he₁
        have hstep : ((layers l).pairs.map fun e₂ =>
            ∑ σ : Fin d → Bool, (bitSign (σ e₁.1) * bitSign (σ e₂.1)) *
              bornProb S.psi (S.A x e₁.1 - S.A x e₁.2) (S.B y e₂.1 - S.B y e₂.2)) =
            ((layers l).pairs.map fun e₂ =>
              if e₂ = e₁ then (2 ^ d : ℝ) * bornProb S.psi (S.A x e₁.1 - S.A x e₁.2) (S.B y e₁.1 - S.B y e₁.2) else 0) := by
          refine List.map_congr_left fun e₂ he₂ => ?_
          rw [← Finset.sum_mul, sum_bitSign_mul]
          by_cases heq : e₂ = e₁
          · subst heq; simp
          · have hne : e₁.1 ≠ e₂.1 := (hp.2.1 e₁ he₁ e₂ he₂ (Ne.symm heq)).1
            simp [heq, hne]
        rw [hstep, ← List.sum_toFinset _ hp.2.2.2.1]
        simp [Finset.sum_ite_eq', List.mem_toFinset.mpr he₁]
      rw [List.map_congr_left hinner]
      clear hinner
      induction (layers l).pairs with
      | nil => simp
      | cons e es ih => simp [ih, mul_add]
    have hps_avg :
        ((layers l).pairs.map fun e₁ => ((layers l).singletons.map fun i₂ =>
          ∑ σ : Fin d → Bool, (bitSign (σ e₁.1) * bitSign (σ i₂)) * ((b00 + b11) / 2 *
            bornProb S.psi (S.A x e₁.1 - S.A x e₁.2) (S.B y i₂))).sum).sum = 0 := by
      refine List.sum_eq_zero fun r hr => ?_
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hr
      refine List.sum_eq_zero fun s hs => ?_
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_map.mp hs
      rw [← Finset.sum_mul, sum_bitSign_mul, ite_eq_right (hp.2.2.1 e₁ he₁ i₂ hi₂).1.symm, zero_mul]
    have hsp_avg :
        ((layers l).singletons.map fun i₁ => ((layers l).pairs.map fun e₂ =>
          ∑ σ : Fin d → Bool, (bitSign (σ i₁) * bitSign (σ e₂.1)) * ((a00 + a11) / 2 *
            bornProb S.psi (S.A x i₁) (S.B y e₂.1 - S.B y e₂.2))).sum).sum = 0 := by
      refine List.sum_eq_zero fun r hr => ?_
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_map.mp hr
      refine List.sum_eq_zero fun s hs => ?_
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hs
      rw [← Finset.sum_mul, sum_bitSign_mul, ite_eq_right (hp.2.2.1 e₂ he₂ i₁ hi₁).1, zero_mul]
    have hss_avg :
        ((layers l).singletons.map fun i₁ => ((layers l).singletons.map fun i₂ =>
          ∑ σ : Fin d → Bool, (bitSign (σ i₁) * bitSign (σ i₂)) *
            ((a00 * b00 + a01 * b01 + a10 * b10 + a11 * b11) / 2 * stratProb S x y i₁ i₂)).sum).sum =
        (2 ^ d : ℝ) * ((a00 * b00 + a01 * b01 + a10 * b10 + a11 * b11) / 2) *
          ((layers l).singletons.map fun i => stratProb S x y i i).sum := by
      have hinner : ∀ i₁ ∈ (layers l).singletons,
          ((layers l).singletons.map fun i₂ =>
            ∑ σ : Fin d → Bool, (bitSign (σ i₁) * bitSign (σ i₂)) *
              ((a00 * b00 + a01 * b01 + a10 * b10 + a11 * b11) / 2 * stratProb S x y i₁ i₂)).sum =
          (2 ^ d : ℝ) * ((a00 * b00 + a01 * b01 + a10 * b10 + a11 * b11) / 2) * stratProb S x y i₁ i₁ := by
        intro i₁ hi₁
        have hstep : ((layers l).singletons.map fun i₂ =>
            ∑ σ : Fin d → Bool, (bitSign (σ i₁) * bitSign (σ i₂)) *
              ((a00 * b00 + a01 * b01 + a10 * b10 + a11 * b11) / 2 * stratProb S x y i₁ i₂)) =
            ((layers l).singletons.map fun i₂ =>
              if i₂ = i₁ then (2 ^ d : ℝ) * ((a00 * b00 + a01 * b01 + a10 * b10 + a11 * b11) / 2) * stratProb S x y i₁ i₁ else 0) := by
          refine List.map_congr_left fun i₂ _ => ?_
          rw [← Finset.sum_mul, sum_bitSign_mul]
          by_cases heq : i₂ = i₁
          · subst heq; simp; ring
          · simp [heq, Ne.symm heq]
        rw [hstep, ← List.sum_toFinset _ hp.2.2.2.2.1]
        simp [Finset.sum_ite_eq', List.mem_toFinset.mpr hi₁]
      rw [List.map_congr_left hinner]
      clear hinner
      induction (layers l).singletons with
      | nil => simp
      | cons i is ih => simp [ih, mul_add]
    rw [hpp_avg, hps_avg, hsp_avg, hss_avg]
    field_simp [h2d_ne]
    ring
  -- Now expand `opS = (U + V)/√2` and `opT = (U - V)/√2`, apply `havg_refl` 4 times, and combine!
  have hborn_ST : ∀ σ : Fin d → Bool,
      (bornProb (bellAug S.psi) (reflA layers S l σ) (opS layers S l σ) +
       bornProb (bellAug S.psi) (reflE layers S l σ) (opT layers S l σ)) / 2 =
      (1 / Real.sqrt 8) *
        (bornProb (bellAug S.psi) (reflA layers S l σ) (reflU layers S l σ) +
         bornProb (bellAug S.psi) (reflA layers S l σ) (reflV layers S l σ) +
         bornProb (bellAug S.psi) (reflE layers S l σ) (reflU layers S l σ) -
         bornProb (bellAug S.psi) (reflE layers S l σ) (reflV layers S l σ)) := by
    intro σ
    have hω := isHilbertSchmidt_bellAug S.psi_unit.1
    have hlin : ∀ (X : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) (Y₁ Y₂ : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)),
        bornProb (bellAug S.psi) X (((1 / Real.sqrt 2 : ℝ) : ℂ) • (Y₁ + Y₂)) =
          (1 / Real.sqrt 2) * (bornProb (bellAug S.psi) X Y₁ + bornProb (bellAug S.psi) X Y₂) ∧
        bornProb (bellAug S.psi) X (((1 / Real.sqrt 2 : ℝ) : ℂ) • (Y₁ - Y₂)) =
          (1 / Real.sqrt 2) * (bornProb (bellAug S.psi) X Y₁ - bornProb (bellAug S.psi) X Y₂) := by
      intro X Y₁ Y₂
      constructor
      · unfold bornProb
        rw [tensorAct_smul_right, tensorAct_add_right, hsInner_smul_right,
            hsInner_add_right hω (isHilbertSchmidt_tensorAct _ _ hω) (isHilbertSchmidt_tensorAct _ _ hω),
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
      · unfold bornProb
        have hsub : tensorAct X (Y₁ - Y₂) (bellAug S.psi) =
            tensorAct X Y₁ (bellAug S.psi) - tensorAct X Y₂ (bellAug S.psi) := by
          ext φ; simp [tensorAct]
        rw [tensorAct_smul_right, hsub, hsInner_smul_right,
            hsInner_sub_right hω (isHilbertSchmidt_tensorAct _ _ hω) (isHilbertSchmidt_tensorAct _ _ hω),
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
    unfold opS opT
    rw [(hlin _ _ _).1, (hlin _ _ _).2]
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [h8]; ring
  simp_rw [hborn_ST, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 := havg_refl (layerAliceQ l 0) (layerBobQ l 0) 1 0 0 (-1) (1 / Real.sqrt 2) (1 / Real.sqrt 2) (1 / Real.sqrt 2) (-(1 / Real.sqrt 2))
  have h2 := havg_refl (layerAliceQ l 0) (layerBobQ l 1) 1 0 0 (-1) (1 / Real.sqrt 2) (-(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2))
  have h3 := havg_refl (layerAliceQ l 1) (layerBobQ l 0) 0 1 1 0 (1 / Real.sqrt 2) (1 / Real.sqrt 2) (1 / Real.sqrt 2) (-(1 / Real.sqrt 2))
  have h4 := havg_refl (layerAliceQ l 1) (layerBobQ l 1) 0 1 1 0 (1 / Real.sqrt 2) (-(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2))
  -- Identify `pairCHSH S l e` with the 4-term signed sum of `bornProb (A e.1 - A e.2) (B e.1 - B e.2)`!
  have hpair_id : ∀ e : Fin d × Fin d,
      bornProb S.psi (S.A (layerAliceQ l 0) e.1 - S.A (layerAliceQ l 0) e.2)
                     (S.B (layerBobQ l 0) e.1 - S.B (layerBobQ l 0) e.2) +
      bornProb S.psi (S.A (layerAliceQ l 0) e.1 - S.A (layerAliceQ l 0) e.2)
                     (S.B (layerBobQ l 1) e.1 - S.B (layerBobQ l 1) e.2) +
      bornProb S.psi (S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2)
                     (S.B (layerBobQ l 0) e.1 - S.B (layerBobQ l 0) e.2) -
      bornProb S.psi (S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2)
                     (S.B (layerBobQ l 1) e.1 - S.B (layerBobQ l 1) e.2) =
      pairCHSH S l e := by
    intro e
    have hcell : ∀ r s : Fin 2,
        bornProb S.psi (S.A (layerAliceQ l r) e.1 - S.A (layerAliceQ l r) e.2)
                       (S.B (layerBobQ l s) e.1 - S.B (layerBobQ l s) e.2) =
          ∑ a : Fin d, ∑ b : Fin d,
            pairSign e a * pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b := by
      intro r s
      have hsub_born : ∀ (A₁ A₂ : H_A →L[ℂ] H_A) (B₁ B₂ : H_B →L[ℂ] H_B),
          bornProb S.psi (A₁ - A₂) (B₁ - B₂) =
            (bornProb S.psi A₁ B₁ - bornProb S.psi A₂ B₁) -
            (bornProb S.psi A₁ B₂ - bornProb S.psi A₂ B₂) := by
        intro A₁ A₂ B₁ B₂
        have hL : ∀ X Y Z, bornProb S.psi (X - Y) Z = bornProb S.psi X Z - bornProb S.psi Y Z := by
          intro X Y Z; unfold bornProb
          have hsub : tensorAct (X - Y) Z S.psi = tensorAct X Z S.psi - tensorAct Y Z S.psi := by ext φ; simp [tensorAct]
          rw [hsub, hsInner_sub_right S.psi_unit.1 (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
            (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1), Complex.sub_re]
        have hR : ∀ X Y Z, bornProb S.psi X (Y - Z) = bornProb S.psi X Y - bornProb S.psi X Z := by
          intro X Y Z; unfold bornProb
          have hsub : tensorAct X (Y - Z) S.psi = tensorAct X Y S.psi - tensorAct X Z S.psi := by ext φ; simp [tensorAct]
          rw [hsub, hsInner_sub_right S.psi_unit.1 (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
            (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1), Complex.sub_re]
        rw [hR, hL, hL]
      rw [hsub_born]
      -- Expand RHS `pairSign` sums
      have hsum_a : ∀ b : Fin d,
          (∑ a : Fin d, pairSign e a * pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b) =
          pairSign e b * (stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
                          stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b) := by
        intro b
        have h1 : ∀ a : Fin d,
            pairSign e a * pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b =
            (if a = e.1 then pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b else 0) -
            (if a = e.2 then pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b else 0) := by
          intro a; unfold pairSign; split_ifs <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      rw [Finset.sum_comm]
      simp_rw [hsum_a]
      have h2 : ∀ b : Fin d,
          pairSign e b * (stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
                          stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b) =
          (if b = e.1 then stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
                           stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b else 0) -
          (if b = e.2 then stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
                           stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b else 0) := by
        intro b; unfold pairSign; split_ifs <;> ring
      simp_rw [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    unfold pairCHSH
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_mul, mul_one, pow_zero, pow_one,
      one_mul, neg_mul, ← hcell]
    ring
  have hpair_sum :
      (((layers l).pairs.map fun e => bornProb S.psi (S.A (layerAliceQ l 0) e.1 - S.A (layerAliceQ l 0) e.2)
          (S.B (layerBobQ l 0) e.1 - S.B (layerBobQ l 0) e.2)).sum +
       ((layers l).pairs.map fun e => bornProb S.psi (S.A (layerAliceQ l 0) e.1 - S.A (layerAliceQ l 0) e.2)
          (S.B (layerBobQ l 1) e.1 - S.B (layerBobQ l 1) e.2)).sum +
       ((layers l).pairs.map fun e => bornProb S.psi (S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2)
          (S.B (layerBobQ l 0) e.1 - S.B (layerBobQ l 0) e.2)).sum -
       ((layers l).pairs.map fun e => bornProb S.psi (S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2)
          (S.B (layerBobQ l 1) e.1 - S.B (layerBobQ l 1) e.2)).sum) / Real.sqrt 8 =
      ((layers l).pairs.map fun e => pairCHSH S l e / Real.sqrt 8).sum := by
    have hcomb : ∀ ls : List (Fin d × Fin d),
        ((ls.map fun e => bornProb S.psi (S.A (layerAliceQ l 0) e.1 - S.A (layerAliceQ l 0) e.2)
            (S.B (layerBobQ l 0) e.1 - S.B (layerBobQ l 0) e.2)).sum +
         (ls.map fun e => bornProb S.psi (S.A (layerAliceQ l 0) e.1 - S.A (layerAliceQ l 0) e.2)
            (S.B (layerBobQ l 1) e.1 - S.B (layerBobQ l 1) e.2)).sum +
         (ls.map fun e => bornProb S.psi (S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2)
            (S.B (layerBobQ l 0) e.1 - S.B (layerBobQ l 0) e.2)).sum -
         (ls.map fun e => bornProb S.psi (S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2)
            (S.B (layerBobQ l 1) e.1 - S.B (layerBobQ l 1) e.2)).sum) / Real.sqrt 8 =
        (ls.map fun e => pairCHSH S l e / Real.sqrt 8).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons e es ih => simp only [List.map_cons, List.sum_cons]; rw [← ih, ← hpair_id e]; ring
    exact hcomb (layers l).pairs
  have hsing_sum :
      (((layers l).singletons.map fun i => stratProb S (layerAliceQ l 0) (layerBobQ l 0) i i).sum +
       ((layers l).singletons.map fun i => stratProb S (layerAliceQ l 0) (layerBobQ l 1) i i).sum +
       ((layers l).singletons.map fun i => stratProb S (layerAliceQ l 1) (layerBobQ l 0) i i).sum +
       ((layers l).singletons.map fun i => stratProb S (layerAliceQ l 1) (layerBobQ l 1) i i).sum) / 4 =
      ((layers l).singletons.map fun i => singletonDiag S l i).sum := by
    have hcomb : ∀ ls : List (Fin d),
        ((ls.map fun i => stratProb S (layerAliceQ l 0) (layerBobQ l 0) i i).sum +
         (ls.map fun i => stratProb S (layerAliceQ l 0) (layerBobQ l 1) i i).sum +
         (ls.map fun i => stratProb S (layerAliceQ l 1) (layerBobQ l 0) i i).sum +
         (ls.map fun i => stratProb S (layerAliceQ l 1) (layerBobQ l 1) i i).sum) / 4 =
        (ls.map fun i => singletonDiag S l i).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons i is ih =>
        simp only [List.map_cons, List.sum_cons]
        have hsd : singletonDiag S l i =
            (stratProb S (layerAliceQ l 0) (layerBobQ l 0) i i +
             stratProb S (layerAliceQ l 0) (layerBobQ l 1) i i +
             stratProb S (layerAliceQ l 1) (layerBobQ l 0) i i +
             stratProb S (layerAliceQ l 1) (layerBobQ l 1) i i) / 4 := by
          unfold singletonDiag; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
        rw [← ih, hsd]; ring
    exact hcomb (layers l).singletons
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsq2 : (1 / Real.sqrt 2) / Real.sqrt 8 = 1 / 4 := by
    rw [h8]; field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    rw [Real.sq_sqrt (by norm_num)]; ring
  -- Combine `h1, h2, h3, h4` cleanly!
  simp only [reflA, reflE, reflU, reflV, layerScore] at h1 h2 h3 h4 ⊢
  calc (2 ^ d : ℝ)⁻¹ * (1 / Real.sqrt 8 *
        ((∑ σ, bornProb (bellAug S.psi) (layerReflection (layers l) (S.A (layerAliceQ l 0)) σ 1 0 0 (-1))
                (layerReflection (layers l) (S.B (layerBobQ l 0)) σ (1 / Real.sqrt 2) (1 / Real.sqrt 2)
                  (1 / Real.sqrt 2) (-(1 / Real.sqrt 2)))) +
         (∑ σ, bornProb (bellAug S.psi) (layerReflection (layers l) (S.A (layerAliceQ l 0)) σ 1 0 0 (-1))
                (layerReflection (layers l) (S.B (layerBobQ l 1)) σ (1 / Real.sqrt 2) (-(1 / Real.sqrt 2))
                  (-(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2)))) +
         (∑ σ, bornProb (bellAug S.psi) (layerReflection (layers l) (S.A (layerAliceQ l 1)) σ 0 1 1 0)
                (layerReflection (layers l) (S.B (layerBobQ l 0)) σ (1 / Real.sqrt 2) (1 / Real.sqrt 2)
                  (1 / Real.sqrt 2) (-(1 / Real.sqrt 2)))) -
         (∑ σ, bornProb (bellAug S.psi) (layerReflection (layers l) (S.A (layerAliceQ l 1)) σ 0 1 1 0)
                (layerReflection (layers l) (S.B (layerBobQ l 1)) σ (1 / Real.sqrt 2) (-(1 / Real.sqrt 2))
                  (-(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2))))))
      = (1 / Real.sqrt 8) * (
          ((2 ^ d : ℝ)⁻¹ * ∑ σ, bornProb (bellAug S.psi) (layerReflection (layers l) (S.A (layerAliceQ l 0)) σ 1 0 0 (-1))
                (layerReflection (layers l) (S.B (layerBobQ l 0)) σ (1 / Real.sqrt 2) (1 / Real.sqrt 2)
                  (1 / Real.sqrt 2) (-(1 / Real.sqrt 2)))) +
          ((2 ^ d : ℝ)⁻¹ * ∑ σ, bornProb (bellAug S.psi) (layerReflection (layers l) (S.A (layerAliceQ l 0)) σ 1 0 0 (-1))
                (layerReflection (layers l) (S.B (layerBobQ l 1)) σ (1 / Real.sqrt 2) (-(1 / Real.sqrt 2))
                  (-(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2)))) +
          ((2 ^ d : ℝ)⁻¹ * ∑ σ, bornProb (bellAug S.psi) (layerReflection (layers l) (S.A (layerAliceQ l 1)) σ 0 1 1 0)
                (layerReflection (layers l) (S.B (layerBobQ l 0)) σ (1 / Real.sqrt 2) (1 / Real.sqrt 2)
                  (1 / Real.sqrt 2) (-(1 / Real.sqrt 2)))) -
          ((2 ^ d : ℝ)⁻¹ * ∑ σ, bornProb (bellAug S.psi) (layerReflection (layers l) (S.A (layerAliceQ l 1)) σ 0 1 1 0)
                (layerReflection (layers l) (S.B (layerBobQ l 1)) σ (1 / Real.sqrt 2) (-(1 / Real.sqrt 2))
                  (-(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2))))) := by ring
    _ = ((layers l).pairs.map fun e => pairCHSH S l e / Real.sqrt 8).sum +
        ((layers l).singletons.map fun i => singletonDiag S l i).sum := by
          rw [h1, h2, h3, h4, ← hpair_sum, ← hsing_sum]
          have hcoef : (1 / Real.sqrt 8) * (1 / Real.sqrt 2) = 1 / 4 := by
            rw [← hsq2]; ring
          calc (1 / Real.sqrt 8) *
                ((((layers l).pairs.map fun e => bornProb S.psi (S.A (layerAliceQ l 0) e.1 - S.A (layerAliceQ l 0) e.2)
                      (S.B (layerBobQ l 0) e.1 - S.B (layerBobQ l 0) e.2)).sum +
                  (1 * (1 / Real.sqrt 2) + 0 * (1 / Real.sqrt 2) + 0 * (1 / Real.sqrt 2) + -1 * -(1 / Real.sqrt 2)) / 2 *
                    ((layers l).singletons.map fun i => stratProb S (layerAliceQ l 0) (layerBobQ l 0) i i).sum) +
                 (((layers l).pairs.map fun e => bornProb S.psi (S.A (layerAliceQ l 0) e.1 - S.A (layerAliceQ l 0) e.2)
                      (S.B (layerBobQ l 1) e.1 - S.B (layerBobQ l 1) e.2)).sum +
                  (1 * (1 / Real.sqrt 2) + 0 * -(1 / Real.sqrt 2) + 0 * -(1 / Real.sqrt 2) + -1 * -(1 / Real.sqrt 2)) / 2 *
                    ((layers l).singletons.map fun i => stratProb S (layerAliceQ l 0) (layerBobQ l 1) i i).sum) +
                 (((layers l).pairs.map fun e => bornProb S.psi (S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2)
                      (S.B (layerBobQ l 0) e.1 - S.B (layerBobQ l 0) e.2)).sum +
                  (0 * (1 / Real.sqrt 2) + 1 * (1 / Real.sqrt 2) + 1 * (1 / Real.sqrt 2) + 0 * -(1 / Real.sqrt 2)) / 2 *
                    ((layers l).singletons.map fun i => stratProb S (layerAliceQ l 1) (layerBobQ l 0) i i).sum) -
                 (((layers l).pairs.map fun e => bornProb S.psi (S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2)
                      (S.B (layerBobQ l 1) e.1 - S.B (layerBobQ l 1) e.2)).sum +
                  (0 * (1 / Real.sqrt 2) + 1 * -(1 / Real.sqrt 2) + 1 * -(1 / Real.sqrt 2) + 0 * -(1 / Real.sqrt 2)) / 2 *
                    ((layers l).singletons.map fun i => stratProb S (layerAliceQ l 1) (layerBobQ l 1) i i).sum))
              = (((layers l).pairs.map fun e => bornProb S.psi (S.A (layerAliceQ l 0) e.1 - S.A (layerAliceQ l 0) e.2)
                      (S.B (layerBobQ l 0) e.1 - S.B (layerBobQ l 0) e.2)).sum +
                 ((layers l).pairs.map fun e => bornProb S.psi (S.A (layerAliceQ l 0) e.1 - S.A (layerAliceQ l 0) e.2)
                      (S.B (layerBobQ l 1) e.1 - S.B (layerBobQ l 1) e.2)).sum +
                 ((layers l).pairs.map fun e => bornProb S.psi (S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2)
                      (S.B (layerBobQ l 0) e.1 - S.B (layerBobQ l 0) e.2)).sum -
                 ((layers l).pairs.map fun e => bornProb S.psi (S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2)
                      (S.B (layerBobQ l 1) e.1 - S.B (layerBobQ l 1) e.2)).sum) / Real.sqrt 8 +
                ((1 / Real.sqrt 8) * (1 / Real.sqrt 2)) *
                (((layers l).singletons.map fun i => stratProb S (layerAliceQ l 0) (layerBobQ l 0) i i).sum +
                 ((layers l).singletons.map fun i => stratProb S (layerAliceQ l 0) (layerBobQ l 1) i i).sum +
                 ((layers l).singletons.map fun i => stratProb S (layerAliceQ l 1) (layerBobQ l 0) i i).sum +
                 ((layers l).singletons.map fun i => stratProb S (layerAliceQ l 1) (layerBobQ l 1) i i).sum) := by ring
            _ = _ := by rw [hcoef]; ring

set_option maxHeartbeats 1800000 in
/-- Section 1 sum-of-squares identity on `ω = bellAug S.psi`:
`‖(A - S) ω‖² + ‖(E - T) ω‖² = 4 - 2 (⟨A ⊗ S⟩ + ⟨E ⊗ T⟩)`. -/
lemma refl_sos_identity {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l)) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (σ : Fin d → Bool) :
    hsNormSq (tensorAct (reflA layers S l σ) 1 (bellAug S.psi) -
              tensorAct 1 (opS layers S l σ) (bellAug S.psi)) +
    hsNormSq (tensorAct (reflE layers S l σ) 1 (bellAug S.psi) -
              tensorAct 1 (opT layers S l σ) (bellAug S.psi)) =
      4 - 2 * (bornProb (bellAug S.psi) (reflA layers S l σ) (opS layers S l σ) +
               bornProb (bellAug S.psi) (reflE layers S l σ) (opT layers S l σ)) := by
  set ω := bellAug S.psi
  have hω : IsHilbertSchmidt ω := isHilbertSchmidt_bellAug S.psi_unit.1
  have hω1 : hsNormSq ω = 1 := by rw [hsNormSq_bellAug S.psi_unit.1, S.psi_unit.2]
  have hA := reflA_props layers hvalid S l σ
  have hE := reflE_props layers hvalid S l σ
  have hST := opS_opT_props layers hvalid S l σ
  set A := reflA layers S l σ
  set E := reflE layers S l σ
  set Sop := opS layers S l σ
  set Top := opT layers S l σ
  have hA1 : hsNormSq (tensorAct A (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) ω) = 1 := by
    have h1 := hsInner_self (tensorAct A (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) ω)
    rw [hsInner_tensorAct A 1 (isHilbertSchmidt_tensorAct A 1 hω) hω,
        ← tensorAct_mul, hA.1, adjoint_one_eq] at h1
    rw [hA.2.1, one_mul, tensorAct_one_one, hsInner_self, hω1] at h1
    exact_mod_cast h1.symm
  have hE1 : hsNormSq (tensorAct E (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) ω) = 1 := by
    have h1 := hsInner_self (tensorAct E (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) ω)
    rw [hsInner_tensorAct E 1 (isHilbertSchmidt_tensorAct E 1 hω) hω,
        ← tensorAct_mul, hE.1, adjoint_one_eq] at h1
    rw [hE.2.1, one_mul, tensorAct_one_one, hsInner_self, hω1] at h1
    exact_mod_cast h1.symm
  have hST2 : hsNormSq (tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Sop ω) + hsNormSq (tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Top ω) = 2 := by
    have hS2 : (hsNormSq (tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Sop ω) : ℂ) = hsInner ω (tensorAct 1 (Sop * Sop) ω) := by
      rw [← hsInner_self, hsInner_tensorAct 1 Sop (isHilbertSchmidt_tensorAct 1 Sop hω) hω,
          ← tensorAct_mul, adjoint_one_eq, hST.1]
      rw [one_mul]
      have hsym := hsInner_tensorAct 1 (Sop * Sop) hω hω
      rw [adjoint_one_eq, adjoint_mul_eq, hST.1] at hsym
      exact hsym.symm
    have hT2 : (hsNormSq (tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Top ω) : ℂ) = hsInner ω (tensorAct 1 (Top * Top) ω) := by
      rw [← hsInner_self, hsInner_tensorAct 1 Top (isHilbertSchmidt_tensorAct 1 Top hω) hω,
          ← tensorAct_mul, adjoint_one_eq, hST.2.1]
      rw [one_mul]
      have hsym := hsInner_tensorAct 1 (Top * Top) hω hω
      rw [adjoint_one_eq, adjoint_mul_eq, hST.2.1] at hsym
      exact hsym.symm
    have hsum : ((hsNormSq (tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Sop ω) + hsNormSq (tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Top ω) : ℝ) : ℂ) = (2 : ℂ) := by
      rw [Complex.ofReal_add, hS2, hT2,
          ← hsInner_add_right hω (isHilbertSchmidt_tensorAct _ _ hω) (isHilbertSchmidt_tensorAct _ _ hω),
          ← tensorAct_add_right, hST.2.2.1, tensorAct_smul_right, hsInner_smul_right,
          tensorAct_one_one, hsInner_self, hω1, Complex.ofReal_one, mul_one]
    exact_mod_cast hsum
  have hcrossA : (hsInner (tensorAct A (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) ω) (tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Sop ω)).re = bornProb ω A Sop := by

    have h1 : hsInner (tensorAct A (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) ω) (tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Sop ω) = hsInner ω (tensorAct A Sop ω) := by
      rw [← hsInner_conj_symm, hsInner_tensorAct A 1 (isHilbertSchmidt_tensorAct 1 Sop hω) hω,
          ← tensorAct_mul, hA.1, adjoint_one_eq]
      rw [mul_one, one_mul, hsInner_conj_symm]
    rw [h1]; rfl
  have hcrossE : (hsInner (tensorAct E (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) ω) (tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Top ω)).re = bornProb ω E Top := by
    have h1 : hsInner (tensorAct E (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) ω) (tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Top ω) = hsInner ω (tensorAct E Top ω) := by
      rw [← hsInner_conj_symm, hsInner_tensorAct E 1 (isHilbertSchmidt_tensorAct 1 Top hω) hω,
          ← tensorAct_mul, hE.1, adjoint_one_eq]
      rw [mul_one, one_mul, hsInner_conj_symm]
    rw [h1]; rfl
  rw [hsNormSq_sub (isHilbertSchmidt_tensorAct A 1 hω) (isHilbertSchmidt_tensorAct 1 Sop hω),
      hsNormSq_sub (isHilbertSchmidt_tensorAct E 1 hω) (isHilbertSchmidt_tensorAct 1 Top hω),
      hA1, hE1, hcrossA, hcrossE]
  linarith

/-- Universal layer upper bound `layerScore layers S l ≤ 1` and total upper bound `scoreG layers S ≤ L`. -/
lemma layerScore_le_one {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l)) (S : QuantumStrategy d L H_A H_B) (l : Fin L) :
    layerScore layers S l ≤ 1 := by
  have havg := avg_bornProb_refl_eq_layerScore layers hvalid S l
  have hnn : ∀ σ : Fin d → Bool,
      (bornProb (bellAug S.psi) (reflA layers S l σ) (opS layers S l σ) +
       bornProb (bellAug S.psi) (reflE layers S l σ) (opT layers S l σ)) / 2 ≤ 1 := by
    intro σ
    have hsos := refl_sos_identity layers hvalid S l σ
    linarith [hsNormSq_nonneg (tensorAct (reflA layers S l σ) 1 (bellAug S.psi) -
                tensorAct 1 (opS layers S l σ) (bellAug S.psi)),
              hsNormSq_nonneg (tensorAct (reflE layers S l σ) 1 (bellAug S.psi) -
                tensorAct 1 (opT layers S l σ) (bellAug S.psi))]
  rw [← havg]
  have hsum_le : ∑ σ : Fin d → Bool,
      (bornProb (bellAug S.psi) (reflA layers S l σ) (opS layers S l σ) +
       bornProb (bellAug S.psi) (reflE layers S l σ) (opT layers S l σ)) / 2 ≤ (2 ^ d : ℝ) := by
    calc _ ≤ ∑ _σ : Fin d → Bool, (1 : ℝ) := Finset.sum_le_sum fun σ _ => hnn σ
      _ = (2 ^ d : ℝ) := by
          simp [Finset.sum_const, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h2pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  calc (2 ^ d : ℝ)⁻¹ * _ ≤ (2 ^ d : ℝ)⁻¹ * (2 ^ d : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt h2pos)

lemma scoreG_le_L {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l)) (S : QuantumStrategy d L H_A H_B) :
    scoreG layers S ≤ (L : ℝ) := by
  unfold scoreG
  calc ∑ l : Fin L, _ = ∑ l : Fin L, layerScore layers S l := rfl
    _ ≤ ∑ _l : Fin L, (1 : ℝ) := Finset.sum_le_sum fun l _ => layerScore_le_one layers hvalid S l
    _ = (L : ℝ) := by simp

/-- Average squared residual identity: `𝔼_σ (a(σ)² + b(σ)²) = 4 * (1 - layerScore l)`. -/
lemma avg_residual_sq_eq {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l)) (S : QuantumStrategy d L H_A H_B) (l : Fin L) :
    (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
      (hsNormSq (tensorAct (reflA layers S l σ) 1 (bellAug S.psi) -
                 tensorAct 1 (opS layers S l σ) (bellAug S.psi)) +
       hsNormSq (tensorAct (reflE layers S l σ) 1 (bellAug S.psi) -
                 tensorAct 1 (opT layers S l σ) (bellAug S.psi))) =
      4 * (1 - layerScore layers S l) := by
  simp_rw [refl_sos_identity layers hvalid S l]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have havg := avg_bornProb_refl_eq_layerScore layers hvalid S l
  have h2pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have hsum_avg : ∑ σ : Fin d → Bool,
      (bornProb (bellAug S.psi) (reflA layers S l σ) (opS layers S l σ) +
       bornProb (bellAug S.psi) (reflE layers S l σ) (opT layers S l σ)) =
      2 * (2 ^ d : ℝ) * layerScore layers S l := by
    have h1 : (2 ^ d : ℝ)⁻¹ * ((∑ σ : Fin d → Bool,
        (bornProb (bellAug S.psi) (reflA layers S l σ) (opS layers S l σ) +
         bornProb (bellAug S.psi) (reflE layers S l σ) (opT layers S l σ))) / 2) =
        layerScore layers S l := by
      rw [Finset.sum_div]; exact havg
    field_simp [ne_of_gt h2pos] at h1
    linarith
  rw [← Finset.mul_sum, hsum_avg]
  field_simp [ne_of_gt h2pos]
  ring

set_option maxHeartbeats 800000 in
/-- Section 1 anticommutator bound: `‖{A, E} ω‖ ≤ (1 + √2) (a + b)`. -/
lemma anticommutator_norm_le {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l)) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (σ : Fin d → Bool) :
    Real.sqrt (hsNormSq (tensorAct (reflA layers S l σ * reflE layers S l σ +
      reflE layers S l σ * reflA layers S l σ) (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) (bellAug S.psi))) ≤
      (1 + Real.sqrt 2) *
        (Real.sqrt (hsNormSq (tensorAct (reflA layers S l σ) 1 (bellAug S.psi) -
                              tensorAct 1 (opS layers S l σ) (bellAug S.psi))) +
         Real.sqrt (hsNormSq (tensorAct (reflE layers S l σ) 1 (bellAug S.psi) -
                              tensorAct 1 (opT layers S l σ) (bellAug S.psi)))) := by
  set ω := bellAug S.psi
  have hω : IsHilbertSchmidt ω := isHilbertSchmidt_bellAug S.psi_unit.1
  set A := reflA layers S l σ
  set E := reflE layers S l σ
  set Sop := opS layers S l σ
  set Top := opT layers S l σ
  have hA := reflA_props layers hvalid S l σ
  have hE := reflE_props layers hvalid S l σ
  have hST := opS_opT_props layers hvalid S l σ
  set dA := tensorAct A (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) ω - tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Sop ω
  set dE := tensorAct E (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) ω - tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Top ω
  have hdA : IsHilbertSchmidt dA := isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ hω) (isHilbertSchmidt_tensorAct _ _ hω)
  have hdE : IsHilbertSchmidt dE := isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ hω) (isHilbertSchmidt_tensorAct _ _ hω)
  -- Exact identity: `(AE + EA) ⊗ 1 ω = (A ⊗ 1) dE + (1 ⊗ T) dA + (E ⊗ 1) dA + (1 ⊗ S) dE`!
  have hident : tensorAct (A * E + E * A) 1 ω =
      (tensorAct A 1 dE + tensorAct 1 Top dA) + (tensorAct E 1 dA + tensorAct 1 Sop dE) := by
    have hsub_act : ∀ (X : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) (Y : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) (P Q),
        tensorAct X Y (P - Q) = tensorAct X Y P - tensorAct X Y Q := by
      intro X Y P Q; ext φ; simp [tensorAct]
    have hanti : tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) (Top * Sop) ω + tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) (Sop * Top) ω = 0 := by
      rw [← tensorAct_add_right, add_comm, hST.2.2.2.1, tensorAct_zero_right]
    dsimp only [dA, dE]
    simp only [hsub_act, ← tensorAct_mul, tensorAct_add_left, mul_one, one_mul]
    calc tensorAct (A * E) 1 ω + tensorAct (E * A) 1 ω
        = (tensorAct (A * E) 1 ω + tensorAct (E * A) 1 ω) -
          (tensorAct 1 (Top * Sop) ω + tensorAct 1 (Sop * Top) ω) := by rw [hanti]; abel
      _ = _ := by abel
  have hbound_op : ∀ (X : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) (Y : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) (Φ),
      IsHilbertSchmidt Φ →
      Real.sqrt (hsNormSq (tensorAct X Y Φ)) ≤ ‖X‖ * ‖Y‖ * Real.sqrt (hsNormSq Φ) := by
    intro X Y Φ hΦ
    calc Real.sqrt (hsNormSq (tensorAct X Y Φ))
        ≤ Real.sqrt (‖X‖ ^ 2 * ‖Y‖ ^ 2 * hsNormSq Φ) := Real.sqrt_le_sqrt (hsNormSq_tensorAct_le X Y hΦ)
      _ = ‖X‖ * ‖Y‖ * Real.sqrt (hsNormSq Φ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq (norm_nonneg X), Real.sqrt_sq (norm_nonneg Y)]
  rw [hident]
  have h1 := hsNorm_add_le
    (isHilbertSchmidt_add (isHilbertSchmidt_tensorAct A 1 hdE) (isHilbertSchmidt_tensorAct 1 Top hdA))
    (isHilbertSchmidt_add (isHilbertSchmidt_tensorAct E 1 hdA) (isHilbertSchmidt_tensorAct 1 Sop hdE))
  have h2 := hsNorm_add_le (isHilbertSchmidt_tensorAct A 1 hdE) (isHilbertSchmidt_tensorAct 1 Top hdA)
  have h3 := hsNorm_add_le (isHilbertSchmidt_tensorAct E 1 hdA) (isHilbertSchmidt_tensorAct 1 Sop hdE)
  have hIA : ‖(1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A))‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x; simp
  have hIB : ‖(1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B))‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x; simp
  have hb1 : Real.sqrt (hsNormSq (tensorAct A (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) dE)) ≤ Real.sqrt (hsNormSq dE) := by
    calc
      _ ≤ ‖A‖ * ‖(1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B))‖ * Real.sqrt (hsNormSq dE) := hbound_op A 1 dE hdE
      _ ≤ 1 * 1 * Real.sqrt (hsNormSq dE) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hA.2.2 hIB (norm_nonneg (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B))) (by norm_num)) (Real.sqrt_nonneg _)
      _ = Real.sqrt (hsNormSq dE) := by ring
  have hb2 : Real.sqrt (hsNormSq (tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Top dA)) ≤ Real.sqrt 2 * Real.sqrt (hsNormSq dA) := by
    calc
      _ ≤ ‖(1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A))‖ * ‖Top‖ * Real.sqrt (hsNormSq dA) := hbound_op 1 Top dA hdA
      _ ≤ 1 * Real.sqrt 2 * Real.sqrt (hsNormSq dA) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hIA hST.2.2.2.2.2 (norm_nonneg Top) (by norm_num)) (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * Real.sqrt (hsNormSq dA) := by ring
  have hb3 : Real.sqrt (hsNormSq (tensorAct E (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B)) dA)) ≤ Real.sqrt (hsNormSq dA) := by
    calc
      _ ≤ ‖E‖ * ‖(1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B))‖ * Real.sqrt (hsNormSq dA) := hbound_op E 1 dA hdA
      _ ≤ 1 * 1 * Real.sqrt (hsNormSq dA) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hE.2.2 hIB (norm_nonneg (1 : WithLp 2 (H_B × H_B) →L[ℂ] WithLp 2 (H_B × H_B))) (by norm_num)) (Real.sqrt_nonneg _)
      _ = Real.sqrt (hsNormSq dA) := by ring
  have hb4 : Real.sqrt (hsNormSq (tensorAct (1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A)) Sop dE)) ≤ Real.sqrt 2 * Real.sqrt (hsNormSq dE) := by
    calc
      _ ≤ ‖(1 : WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A))‖ * ‖Sop‖ * Real.sqrt (hsNormSq dE) := hbound_op 1 Sop dE hdE
      _ ≤ 1 * Real.sqrt 2 * Real.sqrt (hsNormSq dE) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hIA hST.2.2.2.2.1 (norm_nonneg Sop) (by norm_num)) (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * Real.sqrt (hsNormSq dE) := by ring
  refine (h1.trans (add_le_add (h2.trans (add_le_add hb1 hb2))
    (h3.trans (add_le_add hb3 hb4)))).trans_eq ?_
  ring

/-! ### 4. Compression `D_0`, `L h² ≤ 4 ε`, and Section-2 Equation (2) `B ≤ 80 ε` -/

/-- Block-diagonal compression `D_0 = ∑ i : Fin d, A_0^i * D * A_0^i`. -/
def compressedD {d L : ℕ} (S : QuantumStrategy d L H_A H_B) : H_A →L[ℂ] H_A :=
  ∑ i : Fin d, S.A 0 i * sqrtRhoA S.psi * S.A 0 i

/-- Augmented `D_0' = (1/√2) • blockOp D_0 1 0 0 1`. -/
def augCompressedD {d L : ℕ} (S : QuantumStrategy d L H_A H_B) :
    WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • blockOp (compressedD S) 1 0 0 1

lemma compressedD_selfAdjoint {d L : ℕ} (S : QuantumStrategy d L H_A H_B) :
    ContinuousLinearMap.adjoint (compressedD S) = compressedD S := by
  unfold compressedD
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjoint_mul_eq, adjoint_mul_eq, (S.A_pvm 0).1 i, sqrtRhoA_selfAdjoint, mul_assoc]

lemma isHSOp_compressedD {d L : ℕ} (S : QuantumStrategy d L H_A H_B) :
    IsHSOp (compressedD S) :=
  isHSOp_sum Finset.univ _ fun i _ =>
    isHSOp_mul_right (isHSOp_mul_left _ (isHSOp_sqrtRhoA S.psi_unit.1)) _

lemma hsOpNormSq_augDiff {d L : ℕ} (S : QuantumStrategy d L H_A H_B) :
    hsOpNormSq (sqrtRhoA (bellAug S.psi) - augCompressedD S) =
      hsOpNormSq (sqrtRhoA S.psi - compressedD S) := by
  rw [sqrtRhoA_bellAug]
  unfold augCompressedD
  rw [← smul_sub, ← blockOp_sub_op, hsOpNormSq_smul,
      hsOpNormSq_blockOp (isHSOp_sub (isHSOp_sqrtRhoA S.psi_unit.1) (isHSOp_compressedD S)),
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]
  ring

set_option maxHeartbeats 2000000 in
/-- Section 2 compression bound: `2 * ‖D - D_0‖_HS² ≤ 𝔼_σ ‖[D', A(σ)]‖_HS² ≤ 8 (1 - layerScore l)`. -/
lemma two_mul_compression_sq_le_eight_deficit {d L : ℕ}
    (layers : Fin L → LayerPartition d) (hvalid : ∀ l, IsValidLayerPartition (layers l))
    (S : QuantumStrategy d L H_A H_B) (l : Fin L) :
    2 * hsOpNormSq (sqrtRhoA S.psi - compressedD S) ≤ 8 * (1 - layerScore layers S l) := by
  set D := sqrtRhoA S.psi
  set D0 := compressedD S
  set D' := sqrtRhoA (bellAug S.psi)
  have hDhs := isHSOp_sqrtRhoA S.psi_unit.1
  have hP := S.A_pvm 0
  have hp := validLayerPartition_props (hvalid l)
  -- Step 1: Decompose `D - D0 = ∑_{i ≠ j} P_i D P_j` and show `‖D - D0‖_HS² = ∑_{i ≠ j} ‖P_i D P_j‖_HS²`!
  -- Clean two-step Pythagoras (left sum, then adjoint + right sum)
  have hleft_pyth : ∀ (X : Fin d → (H_A →L[ℂ] H_A)),
      (∀ i, IsHSOp (S.A 0 i * X i)) →
      hsOpNormSq (∑ i : Fin d, S.A 0 i * X i) = ∑ i : Fin d, hsOpNormSq (S.A 0 i * X i) := by
    intro X hX
    have hgen : ∀ s : Finset (Fin d),
        hsOpNormSq (∑ i ∈ s, S.A 0 i * X i) = ∑ i ∈ s, hsOpNormSq (S.A 0 i * X i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hsOpNormSq_zero]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
            hsOpNormSq_add (hX a) (isHSOp_sum t _ fun i _ => hX i), ih]
        have hin0 : hsOpInner (S.A 0 a * X a) (∑ i ∈ t, S.A 0 i * X i) = 0 := by
          unfold hsOpInner
          have hfun : (fun k : (exists_hilbertBasis ℂ H_A).choose =>
              ⟪(S.A 0 a * X a) (chosenHilbertBasis H_A k),
                (∑ i ∈ t, S.A 0 i * X i) (chosenHilbertBasis H_A k)⟫_ℂ) = fun _ => 0 := by
            ext k
            rw [sum_apply, inner_sum]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hai : a ≠ i := fun h => ha (h ▸ hi)
            rw [mul_apply_eq_comp, mul_apply_eq_comp,
                ← ContinuousLinearMap.adjoint_inner_right (S.A 0 a), hP.1 a,
                ← mul_apply_eq_comp, hP.2.2.1 a i hai,
                zero_apply, inner_zero_right]
          rw [hfun, tsum_zero]
        rw [hin0, Complex.zero_re, mul_zero, add_zero]
    exact hgen Finset.univ
  have hright_pyth : ∀ (Y : Fin d → (H_A →L[ℂ] H_A)),
      (∀ j, IsHSOp (Y j * S.A 0 j)) →
      hsOpNormSq (∑ j : Fin d, Y j * S.A 0 j) = ∑ j : Fin d, hsOpNormSq (Y j * S.A 0 j) := by
    intro Y hY
    rw [← hsOpNormSq_adjoint, map_sum]
    have h1 : (∑ j : Fin d, ContinuousLinearMap.adjoint (Y j * S.A 0 j)) =
        ∑ j : Fin d, S.A 0 j * ContinuousLinearMap.adjoint (Y j) := by
      refine Finset.sum_congr rfl fun j _ => by rw [adjoint_mul_eq, hP.1 j]
    rw [h1, hleft_pyth (fun j => ContinuousLinearMap.adjoint (Y j)) (fun j => by
      have := (isHSOp_adjoint_iff (Y j * S.A 0 j)).mpr (hY j)
      rwa [adjoint_mul_eq, hP.1 j] at this)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsOpNormSq_adjoint (Y j * S.A 0 j), adjoint_mul_eq, hP.1 j]
  have hD_diff_norm : hsOpNormSq (D - D0) =
      ∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else hsOpNormSq (S.A 0 i * D * S.A 0 j) := by
    have hD_eq : D = ∑ i : Fin d, ∑ j : Fin d, S.A 0 i * D * S.A 0 j := by
      calc D = 1 * D * 1 := by simp
        _ = (∑ i : Fin d, S.A 0 i) * D * (∑ j : Fin d, S.A 0 j) := by rw [hP.2.2.2]
        _ = ∑ i : Fin d, ∑ j : Fin d, S.A 0 i * D * S.A 0 j := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
    have hsub_eq : D - D0 = ∑ i : Fin d, S.A 0 i * (∑ j : Fin d, (if i = j then 0 else D) * S.A 0 j) := by
      conv_lhs => rw [hD_eq]
      unfold D0 compressedD
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      have hterm : ∀ j : Fin d,
          S.A 0 i * ((if i = j then 0 else D) * S.A 0 j) =
          if i = j then 0 else S.A 0 i * D * S.A 0 j := fun j => by
        by_cases hij : i = j <;> simp [hij, mul_assoc]
      simp_rw [hterm]
      have hdiag : (∑ j : Fin d, S.A 0 i * D * S.A 0 j) =
          (∑ j : Fin d, if i = j then 0 else S.A 0 i * D * S.A 0 j) + S.A 0 i * D * S.A 0 i := by
        have hsp : ∀ j : Fin d, S.A 0 i * D * S.A 0 j =
            (if i = j then 0 else S.A 0 i * D * S.A 0 j) + (if i = j then S.A 0 i * D * S.A 0 j else 0) :=
          fun j => by by_cases hij : i = j <;> simp [hij]
        conv_lhs => arg 2; ext j; rw [hsp j]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hdiag]; simp [D]
    rw [hsub_eq, hleft_pyth _ (fun i => isHSOp_mul_left _ (isHSOp_sum _ _ fun j _ => by
      split
      · rw [zero_mul]; exact isHSOp_zero
      · exact isHSOp_mul_right hDhs _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpull : S.A 0 i * (∑ j : Fin d, (if i = j then 0 else D) * S.A 0 j) =
        ∑ j : Fin d, (S.A 0 i * (if i = j then 0 else D)) * S.A 0 j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [mul_assoc]
    rw [hpull, hright_pyth _ (fun j => by
      split
      · rw [mul_zero, zero_mul]; exact isHSOp_zero
      · exact isHSOp_mul_right (isHSOp_mul_left _ hDhs) _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij, hsOpNormSq_zero]
    · simp [hij]
  -- Step 2: Express `D' * A(σ) - A(σ) * D'` via block decomposition and compute `𝔼_σ ‖[D', A(σ)]‖_HS²`!
  -- Each label `a` has qubit diagonal `(m0 a σ, m1 a σ)` in `A(σ)`:
  let m0 : Fin d → (Fin d → Bool) → ℝ := fun a σ =>
    match (layers l).pairs.find? (fun e => a == e.1 || a == e.2) with
    | some e => if a = e.1 then bitSign (σ e.1) else -bitSign (σ e.1)
    | none => bitSign (σ a)
  let m1 : Fin d → (Fin d → Bool) → ℝ := fun a σ =>
    match (layers l).pairs.find? (fun e => a == e.1 || a == e.2) with
    | some e => if a = e.1 then bitSign (σ e.1) else -bitSign (σ e.1)
    | none => -bitSign (σ a)
  have hA_decomp : ∀ σ : Fin d → Bool,
      reflA layers S l σ = ∑ a : Fin d, blockOp (S.A 0 a) (m0 a σ) 0 0 (m1 a σ) := by
    intro σ
    have hsum_fin : ∀ (f : Fin d → (WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A))),
        ((layers l).pairs.map fun e => f e.1 + f e.2).sum + ((layers l).singletons.map f).sum = ∑ a : Fin d, f a := by
      intro f
      have hv := hvalid l
      unfold IsValidLayerPartition at hv
      have hset : ((layers l).pairs.flatMap (fun e => [e.1, e.2]) ++ (layers l).singletons).toFinset = Finset.univ := by
        ext v; rw [List.mem_toFinset]; exact iff_of_true (hv.2 v) (Finset.mem_univ v)
      have h1 : ∑ a : Fin d, f a = (((layers l).pairs.flatMap (fun e => [e.1, e.2]) ++ (layers l).singletons).map f).sum := by
        rw [← hset, List.sum_toFinset _ hv.1]
      rw [h1, List.map_append, List.sum_append]; congr 1
      clear h1 hset hv
      induction (layers l).pairs with
      | nil => simp
      | cons e es ih => simp [ih, add_assoc]
    rw [← hsum_fin]
    unfold reflA layerReflection layerAliceQ
    simp only [Fin.val_zero, ↓reduceIte]
    have hfind_pair : ∀ e ∈ (layers l).pairs, ∀ a : Fin d, (a = e.1 ∨ a = e.2) →
        (layers l).pairs.find? (fun e' => a == e'.1 || a == e'.2) = some e := by
      intro e he a ha
      cases hf : (layers l).pairs.find? (fun e' => a == e'.1 || a == e'.2) with
      | none =>
        have hn := List.find?_eq_none.mp hf e he
        rcases ha with rfl | rfl <;> simp at hn
      | some e' =>
        have he'_mem := List.mem_of_find?_eq_some hf
        have ha' : a = e'.1 ∨ a = e'.2 := by simpa [Bool.or_eq_true, beq_iff_eq] using List.find?_some hf
        by_cases heq : e' = e
        · rw [heq]
        · have hd := hp.2.1 e' he'_mem e he heq
          rcases ha with rfl | rfl <;> rcases ha' with h1 | h2 <;> simp_all
    have hfind_sing : ∀ i ∈ (layers l).singletons, (layers l).pairs.find? (fun e => i == e.1 || i == e.2) = none := by
      intro i hi; rw [List.find?_eq_none]; intro e he; have hd := hp.2.2.1 e he i hi; simp [hd.1, hd.2]
    congr 1
    · congr 1; refine List.map_congr_left fun e he => ?_
      have hne := hp.1 e he
      simp only [m0, m1, hfind_pair e he e.1 (Or.inl rfl), hfind_pair e he e.2 (Or.inr rfl),
        ↓reduceIte, ite_eq_right hne.symm]
      ext u : 1; apply WithLp.ofLp_injective 2
      ext <;> simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, blockOp_apply_fst, blockOp_apply_snd, sub_eq_add_neg]
    · congr 1; refine List.map_congr_left fun i hi => ?_
      simp [m0, m1, hfind_sing i hi]
  -- Evaluate `hsOpNormSq (D' * A(σ) - A(σ) * D')` cleanly using `doubledHilbertBasis`!
  have hcomm_norm : ∀ σ : Fin d → Bool,
      hsOpNormSq (D' * reflA layers S l σ - reflA layers S l σ * D') =
        ∑ i : Fin d, ∑ j : Fin d,
          (((m0 j σ - m0 i σ) ^ 2 + (m1 j σ - m1 i σ) ^ 2) / 2) * hsOpNormSq (S.A 0 i * D * S.A 0 j) := by
    intro σ
    have hcomm_block : D' * reflA layers S l σ - reflA layers S l σ * D' =
        blockOp (∑ i : Fin d, ∑ j : Fin d, ((m0 j σ - m0 i σ : ℝ) : ℂ) • (S.A 0 i * D * S.A 0 j))
          (1 / Real.sqrt 2) 0 0 0 +
        blockOp (∑ i : Fin d, ∑ j : Fin d, ((m1 j σ - m1 i σ : ℝ) : ℂ) • (S.A 0 i * D * S.A 0 j))
          0 0 0 (1 / Real.sqrt 2) := by
      -- Check directly on `(u.1, u.2)`!
      have hD' : D' = blockOp D (1 / Real.sqrt 2) 0 0 (1 / Real.sqrt 2) := by
        dsimp only [D', D]; rw [sqrtRhoA_bellAug, blockOp_smul_real]; norm_num
      rw [hD', hA_decomp σ]
      have hD_sum : D = ∑ i : Fin d, ∑ j : Fin d, S.A 0 i * D * S.A 0 j := by
        calc D = (∑ i : Fin d, S.A 0 i) * D * (∑ j : Fin d, S.A 0 j) := by simp [hP.2.2.2]
          _ = ∑ i : Fin d, ∑ j : Fin d, S.A 0 i * D * S.A 0 j := by
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      have swapScale (t : ℂ) (v : H_A) :
          t • (((1 / Real.sqrt 2 : ℝ) : ℂ) • v) = ((1 / Real.sqrt 2 : ℝ) : ℂ) • t • v :=
        smul_comm _ _ _
      ext u : 1; apply WithLp.ofLp_injective 2
      ext
      · simp only [sub_apply, mul_apply_eq_comp, sum_apply,
          add_apply, blockOp_apply_fst, blockOp_apply_snd, Complex.ofReal_zero, zero_smul, add_zero,
          WithLp.ofLp_sub, WithLp.ofLp_add, Prod.fst_sub, Prod.fst_add,
          WithLp.ofLp_sum, Prod.fst_sum, zero_add]
        have hL1 : D (∑ j : Fin d, (Complex.ofReal (m0 j σ)) • S.A 0 j u.ofLp.1) =
            ∑ i : Fin d, ∑ j : Fin d, (Complex.ofReal (m0 j σ)) • (S.A 0 i * D * S.A 0 j) u.ofLp.1 := by
          have hI : ∀ y : H_A, y = ∑ i : Fin d, S.A 0 i y := fun y => by
            have := congrArg (fun T : H_A →L[ℂ] H_A => T y) hP.2.2.2
            simpa using this.symm
          rw [hI (D _), map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [map_smul, mul_apply_eq_comp]
        have hR1 : (∑ i : Fin d, (Complex.ofReal (m0 i σ)) • S.A 0 i (D u.ofLp.1)) =
            ∑ i : Fin d, ∑ j : Fin d, (Complex.ofReal (m0 i σ)) • (S.A 0 i * D * S.A 0 j) u.ofLp.1 := by
          have hI : ∀ y : H_A, y = ∑ j : Fin d, S.A 0 j y := fun y => by
            have := congrArg (fun T : H_A →L[ℂ] H_A => T y) hP.2.2.2
            simpa using this.symm
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [hI u.ofLp.1]
          rw [map_sum, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [mul_apply_eq_comp]
        simp only [map_smul, swapScale, ← Finset.smul_sum]
        rw [← smul_sub, hL1, hR1, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Complex.ofReal_sub, sub_smul, sub_apply, smul_apply]
      · simp only [sub_apply, mul_apply_eq_comp, sum_apply,
          add_apply, blockOp_apply_fst, blockOp_apply_snd, Complex.ofReal_zero, zero_smul, zero_add,
          WithLp.ofLp_sub, WithLp.ofLp_add, Prod.snd_sub, Prod.snd_add,
          WithLp.ofLp_sum, Prod.snd_sum, add_zero]
        have hI : ∀ y : H_A, y = ∑ i : Fin d, S.A 0 i y := fun y => by
          have := congrArg (fun T : H_A →L[ℂ] H_A => T y) hP.2.2.2
          simpa using this.symm
        have hL2 : D (∑ j : Fin d, (Complex.ofReal (m1 j σ)) • S.A 0 j u.ofLp.2) =
            ∑ i : Fin d, ∑ j : Fin d, (Complex.ofReal (m1 j σ)) • (S.A 0 i * D * S.A 0 j) u.ofLp.2 := by
          rw [hI (D _), map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [map_smul, mul_apply_eq_comp]
        have hR2 : (∑ i : Fin d, (Complex.ofReal (m1 i σ)) • S.A 0 i (D u.ofLp.2)) =
            ∑ i : Fin d, ∑ j : Fin d, (Complex.ofReal (m1 i σ)) • (S.A 0 i * D * S.A 0 j) u.ofLp.2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [hI u.ofLp.2]
          rw [map_sum, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [mul_apply_eq_comp]
        simp only [map_smul, swapScale, ← Finset.smul_sum]
        rw [← smul_sub, hL2, hR2, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Complex.ofReal_sub, sub_smul, sub_apply, smul_apply]
    -- Now compute `hsOpNormSq` of the diagonal sum `blockOp X0 (1/√2) 0 0 0 + blockOp X1 0 0 0 (1/√2)`!
    set X0 := ∑ i : Fin d, ∑ j : Fin d, ((m0 j σ - m0 i σ : ℝ) : ℂ) • (S.A 0 i * D * S.A 0 j)
    set X1 := ∑ i : Fin d, ∑ j : Fin d, ((m1 j σ - m1 i σ : ℝ) : ℂ) • (S.A 0 i * D * S.A 0 j)
    have hX0hs : IsHSOp X0 := isHSOp_sum _ _ fun i _ => isHSOp_sum _ _ fun j _ =>
      isHSOp_smul _ (isHSOp_mul_right (isHSOp_mul_left _ hDhs) _)
    have hX1hs : IsHSOp X1 := isHSOp_sum _ _ fun i _ => isHSOp_sum _ _ fun j _ =>
      isHSOp_smul _ (isHSOp_mul_right (isHSOp_mul_left _ hDhs) _)
    have hdiag_norm : hsOpNormSq (blockOp X0 (1 / Real.sqrt 2) 0 0 0 + blockOp X1 0 0 0 (1 / Real.sqrt 2)) =
        (1 / 2 : ℝ) * (hsOpNormSq X0 + hsOpNormSq X1) := by
      rw [hsOpNormSq_eq_tsum_of_hilbertBasis doubledHilbertBasis]
      have h1 : Summable fun k => ‖(blockOp X0 (1 / Real.sqrt 2) 0 0 0 + blockOp X1 0 0 0 (1 / Real.sqrt 2))
          (doubledHilbertBasis (Sum.inl k))‖ ^ 2 := by
        have hfun : (fun k => ‖(blockOp X0 (1 / Real.sqrt 2) 0 0 0 + blockOp X1 0 0 0 (1 / Real.sqrt 2))
            (doubledHilbertBasis (Sum.inl k))‖ ^ 2) = fun k => (1 / 2 : ℝ) * ‖X0 (chosenHilbertBasis H_A k)‖ ^ 2 := by
          ext k; rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
          simp only [doubledHilbertBasis, HilbertBasis.coe_mk, Sum.elim_inl, add_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
            blockOp_apply_fst, blockOp_apply_snd, inl2_apply, map_zero, smul_zero, add_zero, zero_add,
            Complex.ofReal_zero, zero_smul, norm_zero, zero_pow two_ne_zero, norm_smul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2), mul_pow,
            div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hfun]; exact hX0hs.mul_left _
      have h2 : Summable fun k => ‖(blockOp X0 (1 / Real.sqrt 2) 0 0 0 + blockOp X1 0 0 0 (1 / Real.sqrt 2))
          (doubledHilbertBasis (Sum.inr k))‖ ^ 2 := by
        have hfun : (fun k => ‖(blockOp X0 (1 / Real.sqrt 2) 0 0 0 + blockOp X1 0 0 0 (1 / Real.sqrt 2))
            (doubledHilbertBasis (Sum.inr k))‖ ^ 2) = fun k => (1 / 2 : ℝ) * ‖X1 (chosenHilbertBasis H_A k)‖ ^ 2 := by
          ext k; rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
          simp only [doubledHilbertBasis, HilbertBasis.coe_mk, Sum.elim_inr, add_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
            blockOp_apply_fst, blockOp_apply_snd, inr2_apply, map_zero, smul_zero, add_zero, zero_add,
            Complex.ofReal_zero, zero_smul, norm_zero, zero_pow two_ne_zero, norm_smul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2), mul_pow,
            div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hfun]; exact hX1hs.mul_left _
      rw [Summable.tsum_sum (h₁ := h1) (h₂ := h2)]
      have hL : (∑' k, ‖(blockOp X0 (1 / Real.sqrt 2) 0 0 0 + blockOp X1 0 0 0 (1 / Real.sqrt 2))
          (doubledHilbertBasis (Sum.inl k))‖ ^ 2) = (1 / 2 : ℝ) * hsOpNormSq X0 := by
        have hfun : (fun k => ‖(blockOp X0 (1 / Real.sqrt 2) 0 0 0 + blockOp X1 0 0 0 (1 / Real.sqrt 2))
            (doubledHilbertBasis (Sum.inl k))‖ ^ 2) = fun k => (1 / 2 : ℝ) * ‖X0 (chosenHilbertBasis H_A k)‖ ^ 2 := by
          ext k; rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
          simp only [doubledHilbertBasis, HilbertBasis.coe_mk, Sum.elim_inl, add_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
            blockOp_apply_fst, blockOp_apply_snd, inl2_apply, map_zero, smul_zero, add_zero, zero_add,
            Complex.ofReal_zero, zero_smul, norm_zero, zero_pow two_ne_zero, norm_smul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2), mul_pow,
            div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hfun, tsum_mul_left]; rfl
      have hR : (∑' k, ‖(blockOp X0 (1 / Real.sqrt 2) 0 0 0 + blockOp X1 0 0 0 (1 / Real.sqrt 2))
          (doubledHilbertBasis (Sum.inr k))‖ ^ 2) = (1 / 2 : ℝ) * hsOpNormSq X1 := by
        have hfun : (fun k => ‖(blockOp X0 (1 / Real.sqrt 2) 0 0 0 + blockOp X1 0 0 0 (1 / Real.sqrt 2))
            (doubledHilbertBasis (Sum.inr k))‖ ^ 2) = fun k => (1 / 2 : ℝ) * ‖X1 (chosenHilbertBasis H_A k)‖ ^ 2 := by
          ext k; rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
          simp only [doubledHilbertBasis, HilbertBasis.coe_mk, Sum.elim_inr, add_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
            blockOp_apply_fst, blockOp_apply_snd, inr2_apply, map_zero, smul_zero, add_zero, zero_add,
            Complex.ofReal_zero, zero_smul, norm_zero, zero_pow two_ne_zero, norm_smul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2), mul_pow,
            div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hfun, tsum_mul_left]; rfl
      rw [hL, hR]; ring
    have hX_eval : ∀ (m : Fin d → ℝ),
        hsOpNormSq (∑ i : Fin d, ∑ j : Fin d, ((m j - m i : ℝ) : ℂ) • (S.A 0 i * D * S.A 0 j)) =
          ∑ i : Fin d, ∑ j : Fin d, (m j - m i) ^ 2 * hsOpNormSq (S.A 0 i * D * S.A 0 j) := by
      intro m
      have hrew : (∑ i : Fin d, ∑ j : Fin d, ((m j - m i : ℝ) : ℂ) • (S.A 0 i * D * S.A 0 j)) =
          ∑ i : Fin d, S.A 0 i * (∑ j : Fin d, (((m j - m i : ℝ) : ℂ) • D) * S.A 0 j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [smul_mul_assoc, mul_smul_comm, mul_assoc]
      rw [hrew, hleft_pyth _ (fun i => isHSOp_mul_left _ (isHSOp_sum _ _ fun j _ =>
        isHSOp_mul_right (isHSOp_smul _ hDhs) _))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrew2 : S.A 0 i * (∑ j : Fin d, (((m j - m i : ℝ) : ℂ) • D) * S.A 0 j) =
          ∑ j : Fin d, (((m j - m i : ℝ) : ℂ) • (S.A 0 i * D)) * S.A 0 j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [mul_smul_comm, smul_mul_assoc, mul_assoc]
      rw [hrew2, hright_pyth _ (fun j => isHSOp_mul_right (isHSOp_smul _ (isHSOp_mul_left _ hDhs)) _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, hsOpNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hcomm_block, hdiag_norm, hX_eval (fun a => m0 a σ), hX_eval (fun a => m1 a σ),
        ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Step 3: Average `((m0 j σ - m0 i σ)² + (m1 j σ - m1 i σ)²) / 2` over `σ` is `≥ 2` for every `i ≠ j`!
  have havg_ge2 : ∀ i j : Fin d, i ≠ j →
      (2 : ℝ) ≤ (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
        ((m0 j σ - m0 i σ) ^ 2 + (m1 j σ - m1 i σ) ^ 2) / 2 := by
    intro i j hij
    have h2pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
    have hfind_pair : ∀ e ∈ (layers l).pairs, ∀ a : Fin d, (a = e.1 ∨ a = e.2) →
        (layers l).pairs.find? (fun e' => a == e'.1 || a == e'.2) = some e := by
      intro e he a ha
      cases hf : (layers l).pairs.find? (fun e' => a == e'.1 || a == e'.2) with
      | none =>
        have hn := List.find?_eq_none.mp hf e he
        rcases ha with rfl | rfl <;> simp at hn
      | some e' =>
        have he'_mem := List.mem_of_find?_eq_some hf
        have ha' : a = e'.1 ∨ a = e'.2 := by simpa [Bool.or_eq_true, beq_iff_eq] using List.find?_some hf
        by_cases heq : e' = e
        · rw [heq]
        · have hd := hp.2.1 e' he'_mem e he heq
          rcases ha with rfl | rfl <;> rcases ha' with h1 | h2 <;> simp_all
    have hfind_sing : ∀ a ∈ (layers l).singletons, (layers l).pairs.find? (fun e => a == e.1 || a == e.2) = none := by
      intro a ha; rw [List.find?_eq_none]; intro e he; have hd := hp.2.2.1 e he a ha; simp [hd.1, hd.2]
    -- Helper: for any `u ≠ v` and signs `c0, c1 ∈ {-1, 1}`, average of `((c0 s_v - s_u)² + (c1 s_v - d s_u)²)/2` is `2`!
    have hindep : ∀ (u v : Fin d) (α₀ β₀ α₁ β₁ : ℝ), u ≠ v →
        α₀ ^ 2 = 1 → β₀ ^ 2 = 1 → α₁ ^ 2 = 1 → β₁ ^ 2 = 1 →
        (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
          ((α₀ * bitSign (σ v) - β₀ * bitSign (σ u)) ^ 2 +
           (α₁ * bitSign (σ v) - β₁ * bitSign (σ u)) ^ 2) / 2 = 2 := by
      intro u v α₀ β₀ α₁ β₁ huv hα₀ hβ₀ hα₁ hβ₁
      have hterm : ∀ σ : Fin d → Bool,
          ((α₀ * bitSign (σ v) - β₀ * bitSign (σ u)) ^ 2 +
           (α₁ * bitSign (σ v) - β₁ * bitSign (σ u)) ^ 2) / 2 =
          2 - (α₀ * β₀ + α₁ * β₁) * (bitSign (σ v) * bitSign (σ u)) := by
        intro σ
        have hsu := bitSign_sq (σ u)
        have hsv := bitSign_sq (σ v)
        nlinarith [hα₀, hβ₀, hα₁, hβ₁]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bitSign_mul v u,
        ite_eq_right huv.symm, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [ne_of_gt h2pos]
    rcases hp.2.2.2.2.2 i with ⟨ei, hei, hi⟩ | hi <;>
    rcases hp.2.2.2.2.2 j with ⟨ej, hej, hj⟩ | hj
    · by_cases heq : ei = ej
      · subst heq
        have hne := hp.1 ei hei
        have h4 : ∀ σ : Fin d → Bool, ((m0 j σ - m0 i σ) ^ 2 + (m1 j σ - m1 i σ) ^ 2) / 2 = 4 := by
          intro σ
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · exact absurd rfl hij
          · simp only [m0, m1, hfind_pair ei hei ei.1 (Or.inl rfl), hfind_pair ei hei ei.2 (Or.inr rfl),
              ↓reduceIte, ite_eq_right hne.symm]
            nlinarith [bitSign_sq (σ ei.1)]
          · simp only [m0, m1, hfind_pair ei hei ei.1 (Or.inl rfl), hfind_pair ei hei ei.2 (Or.inr rfl),
              ↓reduceIte, ite_eq_right hne.symm]
            nlinarith [bitSign_sq (σ ei.1)]
          · exact absurd rfl hij
        simp_rw [h4, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h2pos), one_mul]; norm_num
      · have hne1 := (hp.2.1 ei hei ej hej heq).1
        have hnei := hp.1 ei hei
        have hnej := hp.1 ej hej
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · simp only [m0, m1, hfind_pair ei hei ei.1 (Or.inl rfl), hfind_pair ej hej ej.1 (Or.inl rfl), ↓reduceIte]
          have := hindep ei.1 ej.1 1 1 1 1 hne1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          simpa using this.ge
        · simp only [m0, m1, hfind_pair ei hei ei.1 (Or.inl rfl), hfind_pair ej hej ej.2 (Or.inr rfl),
            ↓reduceIte, ite_eq_right hnej.symm]
          have := hindep ei.1 ej.1 (-1) 1 (-1) 1 hne1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          simpa using this.ge
        · simp only [m0, m1, hfind_pair ei hei ei.2 (Or.inr rfl), hfind_pair ej hej ej.1 (Or.inl rfl),
            ↓reduceIte, ite_eq_right hnei.symm]
          have := hindep ei.1 ej.1 1 (-1) 1 (-1) hne1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          simpa using this.ge
        · simp only [m0, m1, hfind_pair ei hei ei.2 (Or.inr rfl), hfind_pair ej hej ej.2 (Or.inr rfl),
            ↓reduceIte, ite_eq_right hnei.symm, ite_eq_right hnej.symm]
          have := hindep ei.1 ej.1 (-1) (-1) (-1) (-1) hne1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          simpa using this.ge
    · have hne1 := (hp.2.2.1 ei hei j hj).1.symm
      have hnei := hp.1 ei hei
      rcases hi with rfl | rfl
      · simp only [m0, m1, hfind_pair ei hei ei.1 (Or.inl rfl), hfind_sing j hj, ↓reduceIte]
        have := hindep ei.1 j 1 1 (-1) 1 hne1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        simpa using this.ge
      · simp only [m0, m1, hfind_pair ei hei ei.2 (Or.inr rfl), hfind_sing j hj, ↓reduceIte, ite_eq_right hnei.symm]
        have := hindep ei.1 j 1 (-1) (-1) (-1) hne1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        simpa using this.ge
    · have hne1 := (hp.2.2.1 ej hej i hi).1
      have hnej := hp.1 ej hej
      rcases hj with rfl | rfl
      · simp only [m0, m1, hfind_sing i hi, hfind_pair ej hej ej.1 (Or.inl rfl), ↓reduceIte]
        have := hindep i ej.1 1 1 1 (-1) hne1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        simpa using this.ge
      · simp only [m0, m1, hfind_sing i hi, hfind_pair ej hej ej.2 (Or.inr rfl), ↓reduceIte, ite_eq_right hnej.symm]
        have := hindep i ej.1 (-1) 1 (-1) (-1) hne1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        simpa using this.ge
    · simp only [m0, m1, hfind_sing i hi, hfind_sing j hj]
      have := hindep i j 1 1 (-1) (-1) hij (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simpa using this.ge
  -- Combine Steps 1–3 with Commutator Bound (1) and `avg_residual_sq_eq`!
  have hlow : 2 * hsOpNormSq (D - D0) ≤
      (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool, hsOpNormSq (D' * reflA layers S l σ - reflA layers S l σ * D') := by
    rw [hD_diff_norm]
    simp_rw [hcomm_norm]
    conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    have hswap : (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool, ∑ j : Fin d,
        ((m0 j σ - m0 i σ) ^ 2 + (m1 j σ - m1 i σ) ^ 2) / 2 * hsOpNormSq (S.A 0 i * D * S.A 0 j) =
        ∑ j : Fin d, ((2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
          ((m0 j σ - m0 i σ) ^ 2 + (m1 j σ - m1 i σ) ^ 2) / 2) * hsOpNormSq (S.A 0 i * D * S.A 0 j) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← mul_assoc]
    rw [hswap]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hsOpNormSq_nonneg]
    · simp only [hij, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (havg_ge2 i j hij) (hsOpNormSq_nonneg _)
  have hhigh : (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
      hsOpNormSq (D' * reflA layers S l σ - reflA layers S l σ * D') ≤ 8 * (1 - layerScore layers S l) := by
    have hcomm1 : ∀ σ : Fin d → Bool,
        hsOpNormSq (D' * reflA layers S l σ - reflA layers S l σ * D') ≤
        2 * (hsNormSq (tensorAct (reflA layers S l σ) 1 (bellAug S.psi) -
                       tensorAct 1 (opS layers S l σ) (bellAug S.psi)) +
             hsNormSq (tensorAct (reflE layers S l σ) 1 (bellAug S.psi) -
                       tensorAct 1 (opT layers S l σ) (bellAug S.psi))) := by
      intro σ
      have hc := hsOpNormSq_comm_le_two_mul_diff (isHilbertSchmidt_bellAug S.psi_unit.1)
        (reflA_props layers hvalid S l σ).1 (opS_opT_props layers hvalid S l σ).1
      linarith [hsNormSq_nonneg (tensorAct (reflE layers S l σ) 1 (bellAug S.psi) -
        tensorAct 1 (opT layers S l σ) (bellAug S.psi))]
    calc (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
          hsOpNormSq (D' * reflA layers S l σ - reflA layers S l σ * D')
        ≤ (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
            2 * (hsNormSq (tensorAct (reflA layers S l σ) 1 (bellAug S.psi) -
                           tensorAct 1 (opS layers S l σ) (bellAug S.psi)) +
                 hsNormSq (tensorAct (reflE layers S l σ) 1 (bellAug S.psi) -
                           tensorAct 1 (opT layers S l σ) (bellAug S.psi))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hcomm1 σ) (by positivity)
      _ = 2 * ((2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
            (hsNormSq (tensorAct (reflA layers S l σ) 1 (bellAug S.psi) -
                       tensorAct 1 (opS layers S l σ) (bellAug S.psi)) +
             hsNormSq (tensorAct (reflE layers S l σ) 1 (bellAug S.psi) -
                       tensorAct 1 (opT layers S l σ) (bellAug S.psi)))) := by
          rw [← Finset.mul_sum]; ring
      _ = 8 * (1 - layerScore layers S l) := by rw [avg_residual_sq_eq layers hvalid S l]; ring
  exact le_trans hlow hhigh

set_option maxHeartbeats 1400000 in
/-- **Section 2 Equation (2):**
`B = ∑_l 𝔼_σ (‖[D_0', E(σ)]‖_HS² + (1/4) ‖{A(σ), E(σ)} D_0'‖_HS²) ≤ 80 * ε`. -/
lemma section2_B_le_80_eps {d L : ℕ}
    (layers : Fin L → LayerPartition d) (hvalid : ∀ l, IsValidLayerPartition (layers l))
    (S : QuantumStrategy d L H_A H_B) {ε : ℝ} (hscore : (L : ℝ) - ε ≤ scoreG layers S) :
    (L : ℝ) * hsOpNormSq (sqrtRhoA S.psi - compressedD S) ≤ 4 * ε ∧
    ∑ l : Fin L, (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
      (hsOpNormSq (augCompressedD S * reflE layers S l σ - reflE layers S l σ * augCompressedD S) +
       (1 / 4 : ℝ) * hsOpNormSq ((reflA layers S l σ * reflE layers S l σ +
         reflE layers S l σ * reflA layers S l σ) * augCompressedD S)) ≤ 80 * ε := by
  have hsum_eps : ∑ l : Fin L, (1 - layerScore layers S l) ≤ ε := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    change (L : ℝ) - scoreG layers S ≤ ε
    linarith
  have hLh2 : (L : ℝ) * hsOpNormSq (sqrtRhoA S.psi - compressedD S) ≤ 4 * ε := by
    have h1 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
      two_mul_compression_sq_le_eight_deficit layers hvalid S l
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h1
    linarith
  refine ⟨hLh2, ?_⟩
  set D' := sqrtRhoA (bellAug S.psi)
  set D0' := augCompressedD S
  have hD'hs : IsHSOp D' := isHSOp_sqrtRhoA (isHilbertSchmidt_bellAug S.psi_unit.1)
  have hD0'hs : IsHSOp D0' := isHSOp_smul _ (isHSOp_blockOp (isHSOp_compressedD S) 1 0 0 1)
  have hΔhs : IsHSOp (D' - D0') := isHSOp_sub hD'hs hD0'hs
  set hsq := hsOpNormSq (sqrtRhoA S.psi - compressedD S)
  have hΔsq : hsOpNormSq (D' - D0') = hsq := hsOpNormSq_augDiff S
  -- Bound each `(l, σ)` term pointwise!
  have hpoint : ∀ (l : Fin L) (σ : Fin d → Bool),
      hsOpNormSq (D0' * reflE layers S l σ - reflE layers S l σ * D0') +
      (1 / 4 : ℝ) * hsOpNormSq ((reflA layers S l σ * reflE layers S l σ +
        reflE layers S l σ * reflA layers S l σ) * D0') ≤
      (4 + (1 + Real.sqrt 2) ^ 2) *
        (hsNormSq (tensorAct (reflA layers S l σ) 1 (bellAug S.psi) -
                   tensorAct 1 (opS layers S l σ) (bellAug S.psi)) +
         hsNormSq (tensorAct (reflE layers S l σ) 1 (bellAug S.psi) -
                   tensorAct 1 (opT layers S l σ) (bellAug S.psi))) + 10 * hsq := by
    intro l σ
    set A := reflA layers S l σ
    set E := reflE layers S l σ
    have hA := reflA_props layers hvalid S l σ
    have hE := reflE_props layers hvalid S l σ
    have hST := opS_opT_props layers hvalid S l σ
    set a2 := hsNormSq (tensorAct A 1 (bellAug S.psi) - tensorAct 1 (opS layers S l σ) (bellAug S.psi))
    set b2 := hsNormSq (tensorAct E 1 (bellAug S.psi) - tensorAct 1 (opT layers S l σ) (bellAug S.psi))
    -- Term 1: `‖[D0', E]‖_HS ≤ ‖[D', E]‖_HS + 2 h`, so `‖[D0', E]‖_HS² ≤ 2 ‖[D', E]‖_HS² + 8 h²`!
    have hterm1 : hsOpNormSq (D0' * E - E * D0') ≤ 4 * b2 + 8 * hsq := by
      have hsplit : D0' * E - E * D0' = (D' * E - E * D') - ((D' - D0') * E - E * (D' - D0')) := by
        rw [sub_mul, mul_sub]; abel
      have htri : Real.sqrt (hsOpNormSq (D0' * E - E * D0')) ≤
          Real.sqrt (hsOpNormSq (D' * E - E * D')) + 2 * Real.sqrt hsq := by
        rw [hsplit]
        have h1 := hsOpNorm_sub_le (isHSOp_sub (isHSOp_mul_right hD'hs E) (isHSOp_mul_left E hD'hs))
          (isHSOp_sub (isHSOp_mul_right hΔhs E) (isHSOp_mul_left E hΔhs))
        have h2 := hsOpNorm_sub_le (isHSOp_mul_right hΔhs E) (isHSOp_mul_left E hΔhs)
        have h3 : Real.sqrt (hsOpNormSq ((D' - D0') * E)) ≤ Real.sqrt hsq := by
          rw [← hΔsq]
          exact Real.sqrt_le_sqrt (le_trans (hsOpNormSq_mul_right_le hΔhs E)
            (by calc ‖E‖ ^ 2 * hsOpNormSq (D' - D0') ≤ 1 ^ 2 * hsOpNormSq (D' - D0') := by
                      gcongr
                      · exact hsOpNormSq_nonneg _
                      · exact hE.2.2
                   _ = hsOpNormSq (D' - D0') := by ring))
        have h4 : Real.sqrt (hsOpNormSq (E * (D' - D0'))) ≤ Real.sqrt hsq := by
          rw [← hΔsq]
          exact Real.sqrt_le_sqrt (le_trans (hsOpNormSq_mul_left_le E hΔhs)
            (by calc ‖E‖ ^ 2 * hsOpNormSq (D' - D0') ≤ 1 ^ 2 * hsOpNormSq (D' - D0') := by
                      gcongr
                      · exact hsOpNormSq_nonneg _
                      · exact hE.2.2
                   _ = hsOpNormSq (D' - D0') := by ring))
        linarith
      have hsq1 : hsOpNormSq (D0' * E - E * D0') ≤ 2 * hsOpNormSq (D' * E - E * D') + 8 * hsq := by
        have hle := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
        rw [Real.sq_sqrt (hsOpNormSq_nonneg _)] at hle
        have h2xy : (Real.sqrt (hsOpNormSq (D' * E - E * D')) + 2 * Real.sqrt hsq) ^ 2 ≤
            2 * (Real.sqrt (hsOpNormSq (D' * E - E * D'))) ^ 2 + 2 * (2 * Real.sqrt hsq) ^ 2 := by
          nlinarith [sq_nonneg (Real.sqrt (hsOpNormSq (D' * E - E * D')) - 2 * Real.sqrt hsq)]
        rw [Real.sq_sqrt (hsOpNormSq_nonneg _), mul_pow, Real.sq_sqrt (hsOpNormSq_nonneg _)] at h2xy
        linarith
      have hcommE := hsOpNormSq_comm_le_two_mul_diff (isHilbertSchmidt_bellAug S.psi_unit.1) hE.1 hST.2.1
      linarith
    -- Term 2: `(1/4) ‖{A, E} D0'‖_HS² ≤ (1/2) ‖{A, E} D'‖_HS² + 2 h² ≤ (1 + √2)² (a² + b²) + 2 h²`!
    have hterm2 : (1 / 4 : ℝ) * hsOpNormSq ((A * E + E * A) * D0') ≤
        (1 + Real.sqrt 2) ^ 2 * (a2 + b2) + 2 * hsq := by
      have hAE_norm : ‖A * E + E * A‖ ≤ 2 := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        intro x
        have ha (y) : ‖A y‖ ≤ ‖y‖ := by simpa using A.le_of_opNorm_le hA.2.2 y
        have he (y) : ‖E y‖ ≤ ‖y‖ := by simpa using E.le_of_opNorm_le hE.2.2 y
        rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, two_mul]
        exact (norm_add_le _ _).trans
          (add_le_add ((ha _).trans (he x)) ((he _).trans (ha x)))
      have hsplit : (A * E + E * A) * D0' = (A * E + E * A) * D' - (A * E + E * A) * (D' - D0') := by
        rw [mul_sub]; abel
      have htri : Real.sqrt (hsOpNormSq ((A * E + E * A) * D0')) ≤
          Real.sqrt (hsOpNormSq ((A * E + E * A) * D')) + 2 * Real.sqrt hsq := by
        rw [hsplit]
        have h1 := hsOpNorm_sub_le (isHSOp_mul_left (A * E + E * A) hD'hs) (isHSOp_mul_left (A * E + E * A) hΔhs)
        have h2 : Real.sqrt (hsOpNormSq ((A * E + E * A) * (D' - D0'))) ≤ 2 * Real.sqrt hsq := by
          have hle := hsOpNormSq_mul_left_le (A * E + E * A) hΔhs
          rw [hΔsq] at hle
          have hsq_nonneg : 0 ≤ hsq := hΔsq ▸ hsOpNormSq_nonneg (D' - D0')
          calc Real.sqrt (hsOpNormSq ((A * E + E * A) * (D' - D0')))
              ≤ Real.sqrt (2 ^ 2 * hsq) := Real.sqrt_le_sqrt (le_trans hle (by gcongr))
            _ = 2 * Real.sqrt hsq := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        linarith
      have hsq2 : hsOpNormSq ((A * E + E * A) * D0') ≤
          2 * hsOpNormSq ((A * E + E * A) * D') + 8 * hsq := by
        have hle := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
        rw [Real.sq_sqrt (hsOpNormSq_nonneg _)] at hle
        have h2xy : (Real.sqrt (hsOpNormSq ((A * E + E * A) * D')) + 2 * Real.sqrt hsq) ^ 2 ≤
            2 * (Real.sqrt (hsOpNormSq ((A * E + E * A) * D'))) ^ 2 + 2 * (2 * Real.sqrt hsq) ^ 2 := by
          nlinarith [sq_nonneg (Real.sqrt (hsOpNormSq ((A * E + E * A) * D')) - 2 * Real.sqrt hsq)]
        rw [Real.sq_sqrt (hsOpNormSq_nonneg _), mul_pow, Real.sq_sqrt (hsOpNormSq_nonneg _)] at h2xy
        linarith
      have hanti := anticommutator_norm_le layers hvalid S l σ
      rw [hsNormSq_tensorAct_left_eq_hsOpNormSq] at hanti
      have hanti_sq : hsOpNormSq ((A * E + E * A) * D') ≤ 2 * (1 + Real.sqrt 2) ^ 2 * (a2 + b2) := by
        have hle := pow_le_pow_left₀ (Real.sqrt_nonneg _) hanti 2
        rw [Real.sq_sqrt (hsOpNormSq_nonneg _), mul_pow] at hle
        have h2ab : (Real.sqrt a2 + Real.sqrt b2) ^ 2 ≤ 2 * (a2 + b2) := by
          have : (Real.sqrt a2 + Real.sqrt b2) ^ 2 ≤ 2 * (Real.sqrt a2 ^ 2 + Real.sqrt b2 ^ 2) := by
            nlinarith [sq_nonneg (Real.sqrt a2 - Real.sqrt b2)]
          rw [Real.sq_sqrt (hsNormSq_nonneg _), Real.sq_sqrt (hsNormSq_nonneg _)] at this
          exact this
        have hmul := mul_le_mul_of_nonneg_left h2ab (sq_nonneg (1 + Real.sqrt 2))
        linarith
      linarith
    linarith [hsNormSq_nonneg (tensorAct A 1 (bellAug S.psi) - tensorAct 1 (opS layers S l σ) (bellAug S.psi))]
  -- Average over `σ` and sum over `l : Fin L`!
  have hlayer_bound : ∀ l : Fin L,
      (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
        (hsOpNormSq (D0' * reflE layers S l σ - reflE layers S l σ * D0') +
         (1 / 4 : ℝ) * hsOpNormSq ((reflA layers S l σ * reflE layers S l σ +
           reflE layers S l σ * reflA layers S l σ) * D0')) ≤
      (4 + (1 + Real.sqrt 2) ^ 2) * (4 * (1 - layerScore layers S l)) + 10 * hsq := by
    intro l
    have h2pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
    calc _ ≤ (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
            ((4 + (1 + Real.sqrt 2) ^ 2) *
              (hsNormSq (tensorAct (reflA layers S l σ) 1 (bellAug S.psi) -
                         tensorAct 1 (opS layers S l σ) (bellAug S.psi)) +
               hsNormSq (tensorAct (reflE layers S l σ) 1 (bellAug S.psi) -
                         tensorAct 1 (opT layers S l σ) (bellAug S.psi))) + 10 * hsq) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hpoint l σ) (by positivity)
      _ = (4 + (1 + Real.sqrt 2) ^ 2) * ((2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
            (hsNormSq (tensorAct (reflA layers S l σ) 1 (bellAug S.psi) -
                       tensorAct 1 (opS layers S l σ) (bellAug S.psi)) +
             hsNormSq (tensorAct (reflE layers S l σ) 1 (bellAug S.psi) -
                       tensorAct 1 (opT layers S l σ) (bellAug S.psi)))) + 10 * hsq := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
          field_simp [ne_of_gt h2pos]
      _ = _ := by rw [avg_residual_sq_eq layers hvalid S l]
  have htot := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hlayer_bound l
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  have hcoef_le : (4 + (1 + Real.sqrt 2) ^ 2) * 4 ≤ 40 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hlt : Real.sqrt 2 < 3 / 2 := by
      have : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [hsq2]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    nlinarith [hsq2, hlt]
  have hsum_nn : 0 ≤ ∑ l : Fin L, (1 - layerScore layers S l) :=
    Finset.sum_nonneg fun l _ => by linarith [layerScore_le_one layers hvalid S l]
  have h1 : (4 + (1 + Real.sqrt 2) ^ 2) * (4 * ∑ l : Fin L, (1 - layerScore layers S l)) ≤ 40 * ε := by
    calc (4 + (1 + Real.sqrt 2) ^ 2) * (4 * ∑ l : Fin L, (1 - layerScore layers S l))
        = ((4 + (1 + Real.sqrt 2) ^ 2) * 4) * ∑ l : Fin L, (1 - layerScore layers S l) := by ring
      _ ≤ 40 * ∑ l : Fin L, (1 - layerScore layers S l) := mul_le_mul_of_nonneg_right hcoef_le hsum_nn
      _ ≤ 40 * ε := by linarith
  rw [← Finset.mul_sum] at htot
  rw [← Finset.mul_sum]
  linarith [hLh2]

end LayerReflections

end ColadangeloCHSHNoCross
