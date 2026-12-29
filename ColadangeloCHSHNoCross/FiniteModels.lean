/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Spectral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false

/-!
# Finite-Dimensional Strategies, Ideal Models, and Extraction Obstructions (`FiniteModels.lean`)

Provides reusable finite-dimensional constructions on `EuclideanSpace ℂ (Fin d)` and
elementary obstruction theorems for Parts 1–5:
1. Diagonal states `diagState q = ∑ i, q_i |i⟩|i⟩` and exact Born probabilities;
2. Real 2D pair-plane projectors and ideal strategies for arbitrary valid `LayerPartition`s
   (including component-restricted strategies for disconnected graphs and tilted strategies);
3. Universal `extractionError` lower bound for `diagState q` against `Φ_d` (Part 2);
4. Universal `extractionError ≠ 0` obstructions for states on `ℂ^m ⊗ ℂ^m` with `m < d` against `Φ_d` (Part 1)
   and `Φ_d` against nonuniform positive `c` (Part 4) over arbitrary auxiliary spaces `H'_A, H'_B`.
-/

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

universe uA uB uA' uB'

/-! ### 1. Standard Basis and Diagonal States on `EuclideanSpace ℂ (Fin d)` -/

/-- `i`-th standard basis vector of `EuclideanSpace ℂ (Fin d)`. -/
def stdVec {d : ℕ} (i : Fin d) : EuclideanSpace ℂ (Fin d) :=
  EuclideanSpace.single i (1 : ℂ)

lemma stdVec_inner {d : ℕ} (i j : Fin d) :
    ⟪stdVec i, stdVec j⟫_ℂ = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin d))
  exact h i j

lemma stdVec_norm {d : ℕ} (i : Fin d) : ‖stdVec i‖ = 1 := by
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin d)).1 i

lemma stdVec_orthonormal (d : ℕ) : Orthonormal ℂ (stdVec (d := d)) :=
  EuclideanSpace.orthonormal_single

/-- Diagonal bipartite state `∑ i : Fin d, q_i • |i⟩|i⟩` on `EuclideanSpace ℂ (Fin d)`. -/
def diagState {d : ℕ} (q : Fin d → ℝ) :
    StrongDual ℂ (EuclideanSpace ℂ (Fin d)) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  ∑ i : Fin d, (q i : ℂ) • pureTensor (stdVec i) (stdVec i)

lemma isHilbertSchmidt_diagState {d : ℕ} (q : Fin d → ℝ) :
    IsHilbertSchmidt (diagState q) :=
  isHilbertSchmidt_sum Finset.univ _ fun _ _ =>
    isHilbertSchmidt_smul _ (isHilbertSchmidt_pureTensor _ _)

lemma hsInner_diagState_tensorAct {d : ℕ} (q : Fin d → ℝ)
    (A B : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    hsInner (diagState q) (tensorAct A B (diagState q)) =
      ∑ i : Fin d, ∑ j : Fin d,
        ((q i * q j : ℝ) : ℂ) * ⟪stdVec i, A (stdVec j)⟫_ℂ * ⟪stdVec i, B (stdVec j)⟫_ℂ := by
  have hact : tensorAct A B (diagState q) =
      ∑ j : Fin d, (q j : ℂ) • pureTensor (A (stdVec j)) (B (stdVec j)) := by
    unfold diagState
    have hsum : ∀ (s : Finset (Fin d)),
        tensorAct A B (∑ j ∈ s, (q j : ℂ) • pureTensor (stdVec j) (stdVec j)) =
          ∑ j ∈ s, (q j : ℂ) • pureTensor (A (stdVec j)) (B (stdVec j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => ext φ; simp [tensorAct]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, tensorAct_add_state, tensorAct_smul_state, tensorAct_pureTensor,
            ih, Finset.sum_insert ha]
    exact hsum Finset.univ
  have hleft : ∀ (s : Finset (Fin d)) (Φ : StrongDual ℂ (EuclideanSpace ℂ (Fin d)) →L[ℂ] EuclideanSpace ℂ (Fin d)),
      IsHilbertSchmidt Φ →
      hsInner (∑ i ∈ s, (q i : ℂ) • pureTensor (stdVec i) (stdVec i)) Φ =
        ∑ i ∈ s, (q i : ℂ) * hsInner (pureTensor (stdVec i) (stdVec i)) Φ := by
    intro s Φ hΦ
    induction s using Finset.induction_on with
    | empty => simp [hsInner_zero_left]
    | insert a t ha ih =>
      have ht : IsHilbertSchmidt (∑ i ∈ t, (q i : ℂ) • pureTensor (stdVec i) (stdVec i)) :=
        isHilbertSchmidt_sum t _ fun i _ => isHilbertSchmidt_smul _ (isHilbertSchmidt_pureTensor _ _)
      rw [Finset.sum_insert ha,
          hsInner_add_left (isHilbertSchmidt_smul _ (isHilbertSchmidt_pureTensor _ _)) ht hΦ,
          hsInner_smul_left, Complex.conj_ofReal, ih, Finset.sum_insert ha]
  rw [hact]
  have hΦ : IsHilbertSchmidt (∑ j : Fin d, (q j : ℂ) • pureTensor (A (stdVec j)) (B (stdVec j))) :=
    isHilbertSchmidt_sum Finset.univ _ fun j _ => isHilbertSchmidt_smul _ (isHilbertSchmidt_pureTensor _ _)
  unfold diagState
  rw [hleft Finset.univ _ hΦ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsInner_sum_right Finset.univ (isHilbertSchmidt_pureTensor _ _) _
        (fun j _ => isHilbertSchmidt_smul _ (isHilbertSchmidt_pureTensor _ _)),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsInner_smul_right, hsInner_pureTensor, Complex.ofReal_mul]
  ring

lemma hsNormSq_diagState {d : ℕ} (q : Fin d → ℝ) :
    hsNormSq (diagState q) = ∑ i : Fin d, (q i) ^ 2 := by
  have h1 := hsInner_diagState_tensorAct q 1 1
  rw [tensorAct_one_one, hsInner_self] at h1
  have hre := congrArg Complex.re h1
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, Finset.sum_eq_single i]
  · simp only [one_apply_eq_self, stdVec_inner, ↓reduceIte, mul_one,
      Complex.ofReal_re, sq]
  · intro j _ hji
    simp only [one_apply_eq_self, stdVec_inner, ite_eq_right (Ne.symm hji),
      mul_zero, Complex.zero_re]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma isUnitBipartiteState_diagState {d : ℕ} {q : Fin d → ℝ} (hq : ∑ i : Fin d, (q i) ^ 2 = 1) :
    IsUnitBipartiteState (diagState q) :=
  ⟨isHilbertSchmidt_diagState q, by rw [hsNormSq_diagState, hq]⟩

lemma bornProb_diagState {d : ℕ} (q : Fin d → ℝ)
    (A B : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    bornProb (diagState q) A B =
      ∑ i : Fin d, ∑ j : Fin d,
        q i * q j * (⟪stdVec i, A (stdVec j)⟫_ℂ * ⟪stdVec i, B (stdVec j)⟫_ℂ).re := by
  unfold bornProb
  rw [hsInner_diagState_tensorAct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma rhoA_diagState_stdVec {d : ℕ} (q : Fin d → ℝ) (i : Fin d) :
    rhoA (diagState q) (stdVec i) = (((q i) ^ 2 : ℝ) : ℂ) • stdVec i := by
  apply ext_inner_left ℂ; intro u
  rw [inner_rhoA, inner_smul_right]
  have hflip : ∀ (v : EuclideanSpace ℂ (Fin d)),
      hsFlip (diagState q) (InnerProductSpace.toDual ℂ _ v) =
        ∑ k : Fin d, ((q k : ℂ) * ⟪v, stdVec k⟫_ℂ) • stdVec k := by
    intro v
    apply ext_inner_left ℂ; intro w
    rw [inner_hsFlip_toDual, inner_sum]
    unfold diagState
    rw [sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_apply, pureTensor_apply, InnerProductSpace.toDual_apply_apply,
      inner_smul_right]
    ring
  rw [hflip (stdVec i), hflip u, sum_inner]
  have h1 : ∀ k : Fin d,
      ⟪((q k : ℂ) * ⟪stdVec i, stdVec k⟫_ℂ) • stdVec k,
        ∑ m : Fin d, ((q m : ℂ) * ⟪u, stdVec m⟫_ℂ) • stdVec m⟫_ℂ =
      if k = i then (((q i) ^ 2 : ℝ) : ℂ) * ⟪u, stdVec i⟫_ℂ else 0 := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, stdVec_inner, mul_one, inner_sum, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_one]; push_cast; ring
      · intro m _ hmk; simp [ite_eq_right (Ne.symm hmk)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hki, stdVec_inner, ite_eq_right (Ne.symm hki)]
  simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma rhoA_diagState_maxEnt {d : ℕ} (hd : 0 < d) :
    rhoA (diagState (maxEntCoeff d)) = (((1 / (d : ℝ)) : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] _) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hx : x = ∑ i : Fin d, x.ofLp i • stdVec i := by
    ext j
    simp [stdVec, Pi.single_apply]
  rw [hx, map_sum, smul_apply, one_apply_eq_self, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, rhoA_diagState_stdVec, smul_comm]
  congr 1
  unfold maxEntCoeff
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hd_pos)]

/-! ### 2. Universal Extraction Lower Bounds and Obstructions -/

/-- **Part 2 Overlap Lower Bound:** For any `diagState q` (`q ≥ 0`, `∑ q_i² = 1`) and ANY local
isometries `V_A, V_B` and unit `ξ` in arbitrary auxiliary spaces `H'_A, H'_B`:
`2 - 2 (∑ q_i) / √d ≤ extractionError (maxEntCoeff d) (diagState q) V_A V_B ξ ^ 2`. -/
lemma extractionError_sq_ge_of_diagState_maxEnt {d : ℕ} (hd : 0 < d)
    {q : Fin d → ℝ} (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin d, (q i) ^ 2 = 1)
    {H'_A : Type uA'} {H'_B : Type uB'}
    [NormedAddCommGroup H'_A] [InnerProductSpace ℂ H'_A] [CompleteSpace H'_A]
    [NormedAddCommGroup H'_B] [InnerProductSpace ℂ H'_B] [CompleteSpace H'_B]
    (V_A : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
    (V_B : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
    {ξ : StrongDual ℂ H'_B →L[ℂ] H'_A} (hξ : IsUnitBipartiteState ξ) :
    2 - 2 * (∑ i : Fin d, q i) / Real.sqrt (d : ℝ) ≤
      extractionError (maxEntCoeff d) (diagState q) V_A V_B ξ ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmc : ∑ i : Fin d, (maxEntCoeff d i) ^ 2 = 1 := by
    unfold maxEntCoeff
    simp [Real.sq_sqrt (le_of_lt hd_pos), Finset.sum_const, nsmul_eq_mul, ne_of_gt hd_pos]
  rw [extractionError_sq_eq hmc (isUnitBipartiteState_diagState hq_sum) V_A V_B hξ]
  -- Expand each `(V_{A,k} ⊗ V_{B,k}) (diagState q) = ∑ i, q_i • pureTensor (a_{k,i}) (b_{k,i})`
  have hoverlap : ∀ k : Fin d,
      (hsInner ξ (tensorAct ((piLpCoordProj k).comp V_A.toContinuousLinearMap)
                            ((piLpCoordProj k).comp V_B.toContinuousLinearMap) (diagState q))).re ≤
        ∑ i : Fin d, q i * ‖(V_A (stdVec i)).ofLp k‖ * ‖(V_B (stdVec i)).ofLp k‖ := by
    intro k
    have hact : tensorAct ((piLpCoordProj k).comp V_A.toContinuousLinearMap)
        ((piLpCoordProj k).comp V_B.toContinuousLinearMap) (diagState q) =
        ∑ i : Fin d, (q i : ℂ) • pureTensor ((V_A (stdVec i)).ofLp k) ((V_B (stdVec i)).ofLp k) := by
      unfold diagState
      have hsum : ∀ (s : Finset (Fin d)),
          tensorAct ((piLpCoordProj k).comp V_A.toContinuousLinearMap)
            ((piLpCoordProj k).comp V_B.toContinuousLinearMap)
            (∑ i ∈ s, (q i : ℂ) • pureTensor (stdVec i) (stdVec i)) =
          ∑ i ∈ s, (q i : ℂ) • pureTensor ((V_A (stdVec i)).ofLp k) ((V_B (stdVec i)).ofLp k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => ext φ; simp [tensorAct]
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, tensorAct_add_state, tensorAct_smul_state, tensorAct_pureTensor,
              ih, Finset.sum_insert ha]
          rfl
      exact hsum Finset.univ
    rw [hact, hsInner_sum_right Finset.univ hξ.1 _ (fun i _ => isHilbertSchmidt_smul _ (isHilbertSchmidt_pureTensor _ _)),
        Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hsInner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hq_nn i)
    calc (hsInner ξ (pureTensor ((V_A (stdVec i)).ofLp k) ((V_B (stdVec i)).ofLp k))).re
        ≤ ‖hsInner ξ (pureTensor ((V_A (stdVec i)).ofLp k) ((V_B (stdVec i)).ofLp k))‖ :=
          Complex.re_le_norm _
      _ ≤ Real.sqrt (hsNormSq ξ) * Real.sqrt (hsNormSq (pureTensor ((V_A (stdVec i)).ofLp k) ((V_B (stdVec i)).ofLp k))) :=
          norm_hsInner_le hξ.1 (isHilbertSchmidt_pureTensor _ _)
      _ = ‖(V_A (stdVec i)).ofLp k‖ * ‖(V_B (stdVec i)).ofLp k‖ := by
          rw [hξ.2, Real.sqrt_one, one_mul, hsNormSq_pureTensor,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hsum_ov :
      ∑ k : Fin d, maxEntCoeff d k *
        (hsInner ξ (tensorAct ((piLpCoordProj k).comp V_A.toContinuousLinearMap)
                              ((piLpCoordProj k).comp V_B.toContinuousLinearMap) (diagState q))).re ≤
      (∑ i : Fin d, q i) / Real.sqrt (d : ℝ) := by
    calc ∑ k : Fin d, maxEntCoeff d k *
          (hsInner ξ (tensorAct ((piLpCoordProj k).comp V_A.toContinuousLinearMap)
                                ((piLpCoordProj k).comp V_B.toContinuousLinearMap) (diagState q))).re
        ≤ ∑ k : Fin d, (1 / Real.sqrt (d : ℝ)) *
            ∑ i : Fin d, q i * ‖(V_A (stdVec i)).ofLp k‖ * ‖(V_B (stdVec i)).ofLp k‖ := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hoverlap k) (by unfold maxEntCoeff; positivity)
      _ = (1 / Real.sqrt (d : ℝ)) *
            ∑ i : Fin d, q i * ∑ k : Fin d, ‖(V_A (stdVec i)).ofLp k‖ * ‖(V_B (stdVec i)).ofLp k‖ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (1 / Real.sqrt (d : ℝ)) * ∑ i : Fin d, q i * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq_nn i)
          calc ∑ k : Fin d, ‖(V_A (stdVec i)).ofLp k‖ * ‖(V_B (stdVec i)).ofLp k‖
              ≤ Real.sqrt (∑ k : Fin d, ‖(V_A (stdVec i)).ofLp k‖ ^ 2) *
                Real.sqrt (∑ k : Fin d, ‖(V_B (stdVec i)).ofLp k‖ ^ 2) :=
                Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
            _ = ‖V_A (stdVec i)‖ * ‖V_B (stdVec i)‖ := by
                rw [PiLp.norm_eq_of_L2 (V_A (stdVec i)), PiLp.norm_eq_of_L2 (V_B (stdVec i))]
            _ = 1 := by rw [V_A.norm_map, V_B.norm_map, stdVec_norm, mul_one]
      _ = (∑ i : Fin d, q i) / Real.sqrt (d : ℝ) := by simp [div_eq_mul_inv, mul_comm]
  rw [mul_div_assoc]
  linarith

/-- Helper: when `extractionError c ψ V_A V_B ξ = 0`, `V_A * rhoA ψ * V_A†` acts diagonally on
`PiLp 2 (fun _ : Fin d => H'_A)` as `(c i)² • rhoA ξ` in the `i`-th coordinate! -/
lemma rhoA_of_extractionError_zero {d : ℕ} {c : Fin d → ℝ}
    {H_A : Type uA} {H_B : Type uB} {H'_A : Type uA'} {H'_B : Type uB'}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    [NormedAddCommGroup H'_A] [InnerProductSpace ℂ H'_A] [CompleteSpace H'_A]
    [NormedAddCommGroup H'_B] [InnerProductSpace ℂ H'_B] [CompleteSpace H'_B]
    {ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hψ : IsUnitBipartiteState ψ)
    (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
    (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
    {ξ : StrongDual ℂ H'_B →L[ℂ] H'_A} (hξ : IsUnitBipartiteState ξ)
    (h0 : extractionError c ψ V_A V_B ξ = 0)
    (i : Fin d) (w : H'_A) :
    V_A (rhoA ψ (ContinuousLinearMap.adjoint V_A.toContinuousLinearMap
      (WithLp.toLp 2 (Pi.single i w)))) =
      WithLp.toLp 2 (Pi.single i ((((c i) ^ 2 : ℝ) : ℂ) • rhoA ξ w)) := by
  have hsum0 : ∑ a : Fin d, ∑ b : Fin d,
      hsNormSq (tensorAct ((piLpCoordProj a).comp V_A.toContinuousLinearMap)
                          ((piLpCoordProj b).comp V_B.toContinuousLinearMap) ψ -
                if a = b then (c a : ℂ) • ξ else 0) = 0 := by
    unfold extractionError at h0
    exact le_antisymm (Real.sqrt_eq_zero'.mp h0)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hsNormSq_nonneg _)
  have hblock : ∀ a b : Fin d,
      tensorAct ((piLpCoordProj a).comp V_A.toContinuousLinearMap)
                ((piLpCoordProj b).comp V_B.toContinuousLinearMap) ψ =
        if a = b then (c a : ℂ) • ξ else 0 := by
    intro a b
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _)).mp hsum0 a (Finset.mem_univ a)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hsNormSq_nonneg _)).mp h1 b (Finset.mem_univ b)
    have hhs : IsHilbertSchmidt (tensorAct ((piLpCoordProj a).comp V_A.toContinuousLinearMap)
        ((piLpCoordProj b).comp V_B.toContinuousLinearMap) ψ -
        if a = b then (c a : ℂ) • ξ else 0) := by
      apply isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ hψ.1)
      split_ifs; exact isHilbertSchmidt_smul _ hξ.1; exact isHilbertSchmidt_zero
    exact sub_eq_zero.mp ((hsNormSq_eq_zero_iff hhs).mp h2)
  set Φ := tensorAct V_A.toContinuousLinearMap V_B.toContinuousLinearMap ψ
  -- Step 1: `rhoA Φ (embed i w) = V_A (rhoA ψ (V_A† (embed i w)))`!
  have hrho_Φ : rhoA Φ (WithLp.toLp 2 (Pi.single i w)) =
      V_A (rhoA ψ (ContinuousLinearMap.adjoint V_A.toContinuousLinearMap
        (WithLp.toLp 2 (Pi.single i w)))) := by
    apply ext_inner_left ℂ; intro u
    rw [inner_rhoA]
    have hflip_Φ : ∀ v, hsFlip Φ (InnerProductSpace.toDual ℂ _ v) =
        V_B (hsFlip ψ (InnerProductSpace.toDual ℂ _ (ContinuousLinearMap.adjoint V_A.toContinuousLinearMap v))) := by
      intro v
      dsimp only [Φ]
      rw [hsFlip_tensorAct]
      simp only [tensorAct, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, toDual_comp_eq_toDual_adjoint]
      rfl
    rw [hflip_Φ, hflip_Φ, V_B.inner_map_map, ← inner_rhoA]
    exact ContinuousLinearMap.adjoint_inner_left V_A.toContinuousLinearMap _ _
  rw [← hrho_Φ]
  -- Step 2: Compute `hsFlip Φ (toDual (embed i w))` coordinate-by-coordinate!
  have hflip_embed : ∀ (a : Fin d) (v : H'_A),
      hsFlip Φ (InnerProductSpace.toDual ℂ _ (WithLp.toLp 2 (Pi.single a v))) =
        WithLp.toLp 2 (Pi.single a ((c a : ℂ) • hsFlip ξ (InnerProductSpace.toDual ℂ _ v))) := by
    intro a v
    apply ext_inner_left ℂ; intro z
    rw [inner_hsFlip_toDual]
    have hpi_inner : ∀ (x y : PiLp 2 (fun _ : Fin d => H'_B)),
        ⟪x, y⟫_ℂ = ∑ b : Fin d, ⟪x.ofLp b, y.ofLp b⟫_ℂ := fun x y => by
      simp [PiLp.inner_apply]
    rw [hpi_inner]
    have hrhs : ∑ b : Fin d, ⟪z.ofLp b, (WithLp.toLp 2 (Pi.single a ((c a : ℂ) • hsFlip ξ
        (InnerProductSpace.toDual ℂ H'_A v)) : ∀ _ : Fin d, H'_B)).ofLp b⟫_ℂ =
        ⟪z.ofLp a, (c a : ℂ) • hsFlip ξ (InnerProductSpace.toDual ℂ _ v)⟫_ℂ := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Pi.single_eq_of_ne hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hrhs]
    -- Expand `z = ∑ b, embed b (z b)` on the LHS!
    have hz_eq : z = ∑ b : Fin d, WithLp.toLp 2 (Pi.single b (z.ofLp b)) := by
      ext b; simp [Pi.single_apply]
    have hcoord_Φ : ∀ (a b : Fin d) (x : H'_A) (y : H'_B),
        ⟪WithLp.toLp 2 (Pi.single a x), Φ (InnerProductSpace.toDual ℂ _ (WithLp.toLp 2 (Pi.single b y)))⟫_ℂ =
          ⟪x, (if a = b then (c a : ℂ) • ξ else 0) (InnerProductSpace.toDual ℂ _ y)⟫_ℂ := by
      intro a b x y
      have hproj_in : ∀ (v : PiLp 2 (fun _ : Fin d => H'_A)),
          ⟪WithLp.toLp 2 (Pi.single a x), v⟫_ℂ = ⟪x, (piLpCoordProj a) v⟫_ℂ := fun v => by
        rw [PiLp.inner_apply, Finset.sum_eq_single a]
        · simp [piLpCoordProj]
        · intro k _ hka; simp [Pi.single_eq_of_ne hka]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hdual_b : (InnerProductSpace.toDual ℂ (PiLp 2 (fun _ : Fin d => H'_B))
            (WithLp.toLp 2 (Pi.single b y))) =
          (InnerProductSpace.toDual ℂ H'_B y).comp (piLpCoordProj b) := by
        ext u
        simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
          PiLp.inner_apply, piLpCoordProj]
        rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hkb; simp [Pi.single_eq_of_ne hkb]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [hproj_in, hdual_b]
      have hact_eq : (piLpCoordProj a) (Φ ((InnerProductSpace.toDual ℂ H'_B y).comp (piLpCoordProj b))) =
          tensorAct ((piLpCoordProj a).comp V_A.toContinuousLinearMap)
                    ((piLpCoordProj b).comp V_B.toContinuousLinearMap) ψ
            (InnerProductSpace.toDual ℂ H'_B y) := rfl
      rw [hact_eq, hblock a b]
    conv_lhs => rw [hz_eq]
    rw [map_sum, map_sum, inner_sum, Finset.sum_eq_single a]
    · rw [hcoord_Φ a a v (z.ofLp a), ite_eq_left rfl, smul_apply, inner_smul_right,
          ← inner_hsFlip_toDual, inner_smul_right]
    · intro b _ hba
      rw [hcoord_Φ a b v (z.ofLp b), ite_eq_right (Ne.symm hba), zero_apply, inner_zero_right]
    · intro h; exact absurd (Finset.mem_univ a) h
  -- Step 3: Evaluate `⟪u, rhoA Φ (embed i w)⟫` for every `u = ∑ a, embed a (u a)`!
  apply ext_inner_left ℂ; intro u
  have hu_eq : u = ∑ a : Fin d, WithLp.toLp 2 (Pi.single a (u.ofLp a)) := by
    ext a; simp [Pi.single_apply]
  conv_lhs => rw [hu_eq]
  rw [sum_inner]
  have hterm : ∀ a : Fin d,
      ⟪WithLp.toLp 2 (Pi.single a (u.ofLp a)), rhoA Φ (WithLp.toLp 2 (Pi.single i w))⟫_ℂ =
        if a = i then ⟪u.ofLp i, (((c i) ^ 2 : ℝ) : ℂ) • rhoA ξ w⟫_ℂ else 0 := by
    intro a
    rw [inner_rhoA, hflip_embed i w, hflip_embed a (u.ofLp a), PiLp.inner_apply]
    by_cases hai : a = i
    · subst hai
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp only [Pi.single_eq_same, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          ← inner_rhoA]
        push_cast
        ring
      · intro b _ hba; simp [Pi.single_eq_of_ne hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    · simp only [hai, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hbi : b = i
      · subst hbi; simp [Pi.single_eq_of_ne (Ne.symm hai)]
      · simp [Pi.single_eq_of_ne hbi]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Part 1 Disconnected Obstruction:** A state `ψ` on a finite-dimensional space `ℂ^m` with `m < d`
cannot admit exact extraction (`extractionError = 0`) of `Φ_d` into ANY auxiliary spaces `H'_A, H'_B`. -/
lemma extractionError_ne_zero_of_lt_dim {d m : ℕ} (hmd : m < d)
    {ψ : StrongDual ℂ (EuclideanSpace ℂ (Fin m)) →L[ℂ] EuclideanSpace ℂ (Fin m)}
    (hψ : IsUnitBipartiteState ψ)
    {H'_A : Type uA'} {H'_B : Type uB'}
    [NormedAddCommGroup H'_A] [InnerProductSpace ℂ H'_A] [CompleteSpace H'_A]
    [NormedAddCommGroup H'_B] [InnerProductSpace ℂ H'_B] [CompleteSpace H'_B]
    (V_A : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
    (V_B : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
    {ξ : StrongDual ℂ H'_B →L[ℂ] H'_A} (hξ : IsUnitBipartiteState ξ) :
    extractionError (maxEntCoeff d) ψ V_A V_B ξ ≠ 0 := by
  intro h0
  have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le m) hmd
  -- Pick `w : H'_A` with `rhoA ξ w ≠ 0` (exists since `hsNormSq ξ = 1 > 0`).
  have hex_w : ∃ w : H'_A, rhoA ξ w ≠ 0 := by
    by_contra hall
    push Not at hall
    have hrho0 : rhoA ξ = 0 := by ext w; exact hall w
    have hD0 : sqrtRhoA ξ = 0 := by
      ext w
      have hsq : ‖sqrtRhoA ξ w‖ ^ 2 = 0 := by
        have h1 : ⟪sqrtRhoA ξ w, sqrtRhoA ξ w⟫_ℂ = ⟪w, rhoA ξ w⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, sqrtRhoA_selfAdjoint,
              ← mul_apply_eq_comp, sqrtRhoA_sq]
        rw [hrho0, zero_apply, inner_zero_right] at h1
        have hre := congrArg Complex.re h1
        simpa [inner_self_eq_norm_sq_to_K, sq] using hre
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hnorm0 : hsNormSq ξ = 0 := by
      rw [← hsOpNormSq_sqrtRhoA, hD0, hsOpNormSq_zero]
    linarith [hξ.2]
  obtain ⟨w, hw⟩ := hex_w
  -- The `d` vectors `y i := rhoA ψ (V_A† (embed i w)) ∈ ℂ^m` are pairwise orthogonal and nonzero!
  let y : Fin d → EuclideanSpace ℂ (Fin m) := fun i =>
    rhoA ψ (ContinuousLinearMap.adjoint V_A.toContinuousLinearMap (WithLp.toLp 2 (Pi.single i w)))
  have hVy : ∀ i : Fin d, V_A (y i) =
      WithLp.toLp 2 (Pi.single i ((((maxEntCoeff d i) ^ 2 : ℝ) : ℂ) • rhoA ξ w)) := fun i =>
    rhoA_of_extractionError_zero hψ V_A V_B hξ h0 i w
  have hy_ne : ∀ i : Fin d, y i ≠ 0 := by
    intro i hyi
    have h1 := hVy i
    rw [hyi, map_zero] at h1
    have hcoord := congrArg (fun z : PiLp 2 (fun _ : Fin d => H'_A) => z.ofLp i) h1
    simp only [WithLp.ofLp_zero, Pi.zero_apply, Pi.single_eq_same] at hcoord
    have hc_ne : (((maxEntCoeff d i) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      unfold maxEntCoeff
      have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      positivity
    exact hw ((smul_eq_zero.mp hcoord.symm).resolve_left hc_ne)
  have hy_orth : ∀ i j : Fin d, i ≠ j → ⟪y i, y j⟫_ℂ = 0 := by
    intro i j hij
    rw [← V_A.inner_map_map, hVy i, hVy j, PiLp.inner_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne hij]
    · simp [Pi.single_eq_of_ne hki]
  -- Pairwise orthogonal nonzero vectors in `ℂ^m` are linearly independent -> `d ≤ m`, contradiction!
  have hlin : LinearIndependent ℂ y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0' : ⟪y i, ∑ j : Fin d, g j • y j⟫_ℂ = 0 := by rw [hg, inner_zero_right]
    rw [inner_sum, Finset.sum_eq_single i] at h0'
    · rw [inner_smul_right] at h0'
      exact (mul_eq_zero.mp h0').resolve_right (inner_self_ne_zero.mpr (hy_ne i))
    · intro j _ hji; rw [inner_smul_right, hy_orth i j (Ne.symm hji), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hle := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
  omega

/-- **Part 4 Nonuniform Obstruction:** The maximally entangled state `diagState (maxEntCoeff d)`
on `ℂ^d ⊗ ℂ^d` cannot admit exact extraction (`extractionError = 0`) of ANY positive
nonuniform coefficient vector `c` into ANY auxiliary spaces `H'_A, H'_B`. -/
lemma extractionError_maxEnt_ne_zero_of_nonuniform {d : ℕ} (hd : 0 < d)
    {c : Fin d → ℝ} (hc_pos : ∀ i, 0 < c i) (hnonunif : ∃ i j, (c i) ^ 2 ≠ (c j) ^ 2)
    {H'_A : Type uA'} {H'_B : Type uB'}
    [NormedAddCommGroup H'_A] [InnerProductSpace ℂ H'_A] [CompleteSpace H'_A]
    [NormedAddCommGroup H'_B] [InnerProductSpace ℂ H'_B] [CompleteSpace H'_B]
    (V_A : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
    (V_B : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
    {ξ : StrongDual ℂ H'_B →L[ℂ] H'_A} (hξ : IsUnitBipartiteState ξ) :
    extractionError c (diagState (maxEntCoeff d)) V_A V_B ξ ≠ 0 := by
  intro h0
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmc : ∑ i : Fin d, (maxEntCoeff d i) ^ 2 = 1 := by
    unfold maxEntCoeff
    simp [Real.sq_sqrt (le_of_lt hd_pos), Finset.sum_const, nsmul_eq_mul, ne_of_gt hd_pos]
  have hψ := isUnitBipartiteState_diagState hmc
  -- Pick `w : H'_A` with `rhoA ξ w ≠ 0`.
  have hex_w : ∃ w : H'_A, rhoA ξ w ≠ 0 := by
    by_contra hall; push Not at hall
    have hrho0 : rhoA ξ = 0 := by ext w; exact hall w
    have hD0 : sqrtRhoA ξ = 0 := by
      ext w
      have hsq : ‖sqrtRhoA ξ w‖ ^ 2 = 0 := by
        have h1 : ⟪sqrtRhoA ξ w, sqrtRhoA ξ w⟫_ℂ = ⟪w, rhoA ξ w⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, sqrtRhoA_selfAdjoint,
              ← mul_apply_eq_comp, sqrtRhoA_sq]
        rw [hrho0, zero_apply, inner_zero_right] at h1
        simpa [inner_self_eq_norm_sq_to_K, sq] using congrArg Complex.re h1
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hnorm0 : hsNormSq ξ = 0 := by rw [← hsOpNormSq_sqrtRhoA, hD0, hsOpNormSq_zero]
    linarith [hξ.2]
  obtain ⟨w, hw⟩ := hex_w
  -- For EVERY `i : Fin d`, `(1 / d) • rhoA ξ w = (c i)² • rhoA ξ (rhoA ξ w)`!
  have heig : ∀ i : Fin d,
      (((1 / (d : ℝ)) : ℝ) : ℂ) • rhoA ξ w = (((c i) ^ 2 : ℝ) : ℂ) • rhoA ξ (rhoA ξ w) := by
    intro i
    have h1 := rhoA_of_extractionError_zero hψ V_A V_B hξ h0 i w
    have h2 := rhoA_of_extractionError_zero hψ V_A V_B hξ h0 i ((((c i) ^ 2 : ℝ) : ℂ) • rhoA ξ w)
    -- `V_A† (V_A x) = x` since `V_A` is an isometry!
    have hVA_inv : ∀ x, ContinuousLinearMap.adjoint V_A.toContinuousLinearMap (V_A x) = x := fun x => by
      apply ext_inner_left ℂ; intro y
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact V_A.inner_map_map y x
    -- `rhoA ψ = (1 / d) • 1` on `EuclideanSpace ℂ (Fin d)`.
    have hρ : ∀ y, rhoA (diagState (maxEntCoeff d)) y = (((1 / (d : ℝ)) : ℝ) : ℂ) • y := fun y => by
      rw [rhoA_diagState_maxEnt hd, smul_apply, one_apply_eq_self]
    rw [← h1, hVA_inv, hρ (rhoA _ _), map_smul, h1] at h2
    have hcoord := congrArg (fun z : PiLp 2 (fun _ : Fin d => H'_A) => z.ofLp i) h2
    simp only [WithLp.ofLp_smul, Pi.smul_apply, Pi.single_eq_same, map_smul, smul_smul] at hcoord
    have hc_ne : (((c i) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos (hc_pos i)))
    have hreord : (((c i) ^ 2 : ℝ) : ℂ) • ((((1 / (d : ℝ)) : ℝ) : ℂ) • rhoA ξ w) =
        (((c i) ^ 2 : ℝ) : ℂ) • ((((c i) ^ 2 : ℝ) : ℂ) • rhoA ξ (rhoA ξ w)) := by
      rw [smul_smul, smul_smul, mul_comm _ ((((1 / (d : ℝ)) : ℝ) : ℂ))]
      exact hcoord
    exact smul_right_injective H'_A hc_ne hreord
  have hrho2_ne : rhoA ξ (rhoA ξ w) ≠ 0 := by
    intro hzero
    have h1 : ⟪rhoA ξ w, rhoA ξ w⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, rhoA_selfAdjoint, hzero, inner_zero_right]
    exact hw (inner_self_eq_zero.mp h1)
  obtain ⟨i, j, hij⟩ := hnonunif
  have hcmp : (((c i) ^ 2 : ℝ) : ℂ) • rhoA ξ (rhoA ξ w) =
      (((c j) ^ 2 : ℝ) : ℂ) • rhoA ξ (rhoA ξ w) := (heig i).symm.trans (heig j)
  have hsub : ((((c i) ^ 2 - (c j) ^ 2 : ℝ) : ℂ)) • rhoA ξ (rhoA ξ w) = 0 := by
    rw [Complex.ofReal_sub, sub_smul, hcmp, sub_self]
  have hsc0 := (smul_eq_zero.mp hsub).resolve_right hrho2_ne
  exact hij (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc0))

/-! ### 3. General Ideal Strategy Constructor for Valid `LayerPartition`s -/

lemma stdVec_inner_self {d : ℕ} (i : Fin d) : ⟪stdVec i, stdVec i⟫_ℂ = 1 := by
  rw [stdVec_inner, ite_eq_left rfl]

lemma stdVec_inner_of_ne {d : ℕ} {i j : Fin d} (h : i ≠ j) : ⟪stdVec i, stdVec j⟫_ℂ = 0 := by
  rw [stdVec_inner, ite_eq_right h]

/-- Composition of rank-one operators: `|u⟩⟨v| |w⟩⟨z| = ⟨v, w⟩ |u⟩⟨z|`. -/
lemma rankOneOp_mul_rankOneOp_eq {d : ℕ} (u v w z : EuclideanSpace ℂ (Fin d)) :
    rankOneOp u v * rankOneOp w z = ⟪v, w⟫_ℂ • rankOneOp u z := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [mul_apply_eq_comp, smul_apply, rankOneOp_apply, inner_smul_right, smul_smul]
  rw [mul_comm]

/-- For `i ≠ j`, a spectral projection of `cos θ Z_e + sin θ X_e` on the pair plane, extended
by zero on its orthogonal complement. The eigenvalue is `+1` if `sgn = 1` and `-1` otherwise. -/
def pairAngleProj {d : ℕ} (i j : Fin d) (θ : ℝ) (sgn : ℝ) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  let a : ℝ := Real.cos (θ / 2)
  let b : ℝ := Real.sin (θ / 2)
  let v : EuclideanSpace ℂ (Fin d) :=
    if sgn = 1 then (a : ℂ) • stdVec i + (b : ℂ) • stdVec j
    else (-b : ℂ) • stdVec i + (a : ℂ) • stdVec j
  rankOneOp v v

/-- For `i ≠ j`, the unit vector whose rank-one projector is `pairAngleProj i j θ sgn`. -/
def pairAngleVec {d : ℕ} (i j : Fin d) (θ : ℝ) (sgn : ℝ) : EuclideanSpace ℂ (Fin d) :=
  if sgn = 1 then
    ((Real.cos (θ / 2) : ℝ) : ℂ) • stdVec i + ((Real.sin (θ / 2) : ℝ) : ℂ) • stdVec j
  else -((Real.sin (θ / 2) : ℝ) : ℂ) • stdVec i + ((Real.cos (θ / 2) : ℝ) : ℂ) • stdVec j

lemma pairAngleProj_eq_vec {d : ℕ} (i j : Fin d) (θ sgn : ℝ) :
    pairAngleProj i j θ sgn = rankOneOp (pairAngleVec i j θ sgn) (pairAngleVec i j θ sgn) :=
  rfl

/-- Ideal `pairAngleProj` properties when `i ≠ j`: self-adjoint, idempotent, orthogonal for `±1`,
and summing to `|i⟩⟨i| + |j⟩⟨j|`. -/
lemma pairAngleProj_properties {d : ℕ} {i j : Fin d} (hij : i ≠ j) (θ : ℝ) :
    let Pplus := pairAngleProj i j θ 1
    let Pminus := pairAngleProj i j θ (-1)
    ContinuousLinearMap.adjoint Pplus = Pplus ∧
    ContinuousLinearMap.adjoint Pminus = Pminus ∧
    Pplus * Pplus = Pplus ∧
    Pminus * Pminus = Pminus ∧
    Pplus * Pminus = 0 ∧
    Pminus * Pplus = 0 ∧
    Pplus + Pminus = rankOneOp (stdVec i) (stdVec i) + rankOneOp (stdVec j) (stdVec j) ∧
    Pplus - Pminus =
      ((Real.cos θ : ℝ) : ℂ) • (rankOneOp (stdVec i) (stdVec i) - rankOneOp (stdVec j) (stdVec j)) +
      ((Real.sin θ : ℝ) : ℂ) • (rankOneOp (stdVec i) (stdVec j) + rankOneOp (stdVec j) (stdVec i)) := by
  set a : ℝ := Real.cos (θ / 2)
  set b : ℝ := Real.sin (θ / 2)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]; rw [add_comm]; exact Real.sin_sq_add_cos_sq (θ / 2)
  have hcos : Real.cos θ = a ^ 2 - b ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    dsimp only [a, b]; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin : Real.sin θ = 2 * a * b := by
    have h1 := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    dsimp only [a, b]; linarith
  set vp : EuclideanSpace ℂ (Fin d) := (a : ℂ) • stdVec i + (b : ℂ) • stdVec j
  set vm : EuclideanSpace ℂ (Fin d) := (-b : ℂ) • stdVec i + (a : ℂ) • stdVec j
  have hvp_in : ⟪vp, vp⟫_ℂ = 1 := by
    simp only [vp, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, stdVec_inner, ↓reduceIte, ite_eq_right hij, ite_eq_right (Ne.symm hij),
      mul_zero, add_zero, zero_add, mul_one]
    have : (a : ℂ) * (a : ℂ) + (b : ℂ) * (b : ℂ) = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, hab, Complex.ofReal_one]
  have hvm_in : ⟪vm, vm⟫_ℂ = 1 := by
    simp only [vm, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_neg,
      Complex.conj_ofReal, stdVec_inner, ↓reduceIte, ite_eq_right hij, ite_eq_right (Ne.symm hij),
      mul_zero, add_zero, zero_add, mul_one]
    have hab' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
    linear_combination hab'
  have hvpm : ⟪vp, vm⟫_ℂ = 0 := by
    simp only [vp, vm, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, stdVec_inner, ↓reduceIte, ite_eq_right hij, ite_eq_right (Ne.symm hij),
      mul_zero, add_zero, zero_add, mul_one]
    ring
  have hvmp : ⟪vm, vp⟫_ℂ = 0 := by rw [← inner_conj_symm, hvpm, map_zero]
  have hPp_eq : pairAngleProj i j θ 1 = rankOneOp vp vp := by simp [pairAngleProj, vp, a, b]
  have hPm_eq : pairAngleProj i j θ (-1) = rankOneOp vm vm := by
    simp only [pairAngleProj, vm, a, b, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
  refine ⟨by rw [hPp_eq]; exact rankOneOp_adjoint vp vp,
          by rw [hPm_eq]; exact rankOneOp_adjoint vm vm,
          by
            rw [hPp_eq]; refine ContinuousLinearMap.ext fun x => ?_
            simp only [mul_apply_eq_comp, rankOneOp_apply, inner_smul_right, hvp_in, mul_one],
          by
            rw [hPm_eq]; refine ContinuousLinearMap.ext fun x => ?_
            simp only [mul_apply_eq_comp, rankOneOp_apply, inner_smul_right, hvm_in, mul_one],
          by
            rw [hPp_eq, hPm_eq]; refine ContinuousLinearMap.ext fun x => ?_
            simp only [mul_apply_eq_comp, zero_apply, rankOneOp_apply, inner_smul_right, hvpm,
              mul_zero, zero_smul],
          by
            rw [hPp_eq, hPm_eq]; refine ContinuousLinearMap.ext fun x => ?_
            simp only [mul_apply_eq_comp, zero_apply, rankOneOp_apply, inner_smul_right, hvmp,
              mul_zero, zero_smul],
          ?_, ?_⟩
  · rw [hPp_eq, hPm_eq]
    refine ContinuousLinearMap.ext fun x => ?_
    have hab' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
    simp only [add_apply, rankOneOp_apply, vp, vm, inner_add_left, inner_smul_left, map_neg,
      Complex.conj_ofReal]
    linear_combination (norm := module) (⟪stdVec i, x⟫_ℂ * hab') • stdVec i +
      (⟪stdVec j, x⟫_ℂ * hab') • stdVec j
  · rw [hPp_eq, hPm_eq, hcos, hsin]
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [add_apply, sub_apply, smul_apply, rankOneOp_apply, vp, vm, inner_add_left,
      inner_smul_left, map_neg, Complex.conj_ofReal]
    push_cast
    module

/-- Build a PVM on `EuclideanSpace ℂ (Fin d)` for a valid `LayerPartition d` with per-pair angle `θ_e`. -/
def layerAnglePVM {d : ℕ} (P : LayerPartition d) (θ : Fin d × Fin d → ℝ) :
    Fin d → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) := fun a =>
  match P.pairs.find? (fun e => a == e.1 || a == e.2) with
  | some e => if a = e.1 then pairAngleProj e.1 e.2 (θ e) 1 else pairAngleProj e.1 e.2 (θ e) (-1)
  | none => rankOneOp (stdVec a) (stdVec a)

lemma validLayerPartition_props {d : ℕ} {P : LayerPartition d} (hP : IsValidLayerPartition P) :
    (∀ e ∈ P.pairs, e.1 ≠ e.2) ∧
    (∀ e₁ ∈ P.pairs, ∀ e₂ ∈ P.pairs, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
    (∀ e ∈ P.pairs, ∀ i ∈ P.singletons, i ≠ e.1 ∧ i ≠ e.2) ∧
    P.pairs.Nodup ∧ P.singletons.Nodup ∧
    (∀ v : Fin d, (∃ e ∈ P.pairs, v = e.1 ∨ v = e.2) ∨ v ∈ P.singletons) := by
  unfold IsValidLayerPartition at hP
  rcases hP with ⟨hnodup, hcover⟩
  have hsplit := List.nodup_append.mp hnodup
  have hflat : (P.pairs.flatMap fun e => [e.1, e.2]).Nodup := hsplit.1
  have hsing : P.singletons.Nodup := hsplit.2.1
  have hdisj : ∀ x ∈ P.pairs.flatMap (fun e => [e.1, e.2]), x ∉ P.singletons :=
    fun x hx hs => hsplit.2.2 x hx x hs rfl
  have hflat_iff := List.nodup_flatMap.mp hflat
  have hpair_ne : ∀ e ∈ P.pairs, e.1 ≠ e.2 := by
    intro e he
    have hnd := hflat_iff.1 e he
    simpa [List.nodup_cons] using hnd
  have hpairs_nodup : P.pairs.Nodup := by
    have hp := hflat_iff.2
    refine hp.imp ?_
    intro e₁ e₂ hdisj heq
    subst heq
    exact hdisj (by simp : e₁.1 ∈ [e₁.1, e₁.2]) (by simp : e₁.1 ∈ [e₁.1, e₁.2])
  have hpairs_disj : ∀ e₁ ∈ P.pairs, ∀ e₂ ∈ P.pairs, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
    intro e₁ he₁ e₂ he₂ hne
    have hdisj_pair : List.Disjoint [e₁.1, e₁.2] [e₂.1, e₂.2] := by
      have hp := hflat_iff.2
      rw [List.pairwise_iff_getElem] at hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he₁
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he₂
      rcases lt_or_gt_of_ne (show i ≠ j from fun hij => hne (by subst hij; rfl)) with hlt | hgt
      · exact hp i j hi hj hlt
      · exact (hp j i hj hi hgt).symm
    refine ⟨fun h => hdisj_pair (show e₁.1 ∈ [e₁.1, e₁.2] by simp)
              (show e₁.1 ∈ [e₂.1, e₂.2] by simp [h]),
            fun h => hdisj_pair (show e₁.1 ∈ [e₁.1, e₁.2] by simp)
              (show e₁.1 ∈ [e₂.1, e₂.2] by simp [h]),
            fun h => hdisj_pair (show e₁.2 ∈ [e₁.1, e₁.2] by simp)
              (show e₁.2 ∈ [e₂.1, e₂.2] by simp [h]),
            fun h => hdisj_pair (show e₁.2 ∈ [e₁.1, e₁.2] by simp)
              (show e₁.2 ∈ [e₂.1, e₂.2] by simp [h])⟩
  have hps_disj : ∀ e ∈ P.pairs, ∀ i ∈ P.singletons, i ≠ e.1 ∧ i ≠ e.2 := by
    intro e he i hi
    refine ⟨fun h => hdisj i (List.mem_flatMap.mpr ⟨e, he, by simp [h]⟩) hi,
            fun h => hdisj i (List.mem_flatMap.mpr ⟨e, he, by simp [h]⟩) hi⟩
  have hcov : ∀ v : Fin d, (∃ e ∈ P.pairs, v = e.1 ∨ v = e.2) ∨ v ∈ P.singletons := by
    intro v
    rcases List.mem_append.mp (hcover v) with h1 | h2
    · obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp h1
      left; exact ⟨e, he, by simpa using hv⟩
    · right; exact h2
  exact ⟨hpair_ne, hpairs_disj, hps_disj, hpairs_nodup, hsing, hcov⟩

lemma layerAnglePVM_pair {d : ℕ} {P : LayerPartition d} (hP : IsValidLayerPartition P)
    (θ : Fin d × Fin d → ℝ) {e : Fin d × Fin d} (he : e ∈ P.pairs) :
    layerAnglePVM P θ e.1 = pairAngleProj e.1 e.2 (θ e) 1 ∧
    layerAnglePVM P θ e.2 = pairAngleProj e.1 e.2 (θ e) (-1) := by
  have hp := validLayerPartition_props hP
  have hne : e.1 ≠ e.2 := hp.1 e he
  have hfind : ∀ a : Fin d, (a = e.1 ∨ a = e.2) →
      P.pairs.find? (fun e' => a == e'.1 || a == e'.2) = some e := by
    intro a ha
    have hex : ∃ e' ∈ P.pairs, (a == e'.1 || a == e'.2) = true := by
      refine ⟨e, he, ?_⟩
      rcases ha with rfl | rfl <;> simp
    cases hf : P.pairs.find? (fun e' => a == e'.1 || a == e'.2) with
    | none =>
      rcases hex with ⟨e', he', hp'⟩
      exact absurd (List.find?_eq_none.mp hf e' he') (by simp [hp'])
    | some e' =>
      have he'_mem := List.mem_of_find?_eq_some hf
      have he'_pred := List.find?_some hf
      have ha' : a = e'.1 ∨ a = e'.2 := by simpa [Bool.or_eq_true, beq_iff_eq] using he'_pred
      by_cases heq : e' = e
      · rw [heq]
      · have hd := hp.2.1 e' he'_mem e he heq
        rcases ha with rfl | rfl <;> rcases ha' with h1 | h2 <;> simp_all
  constructor
  · unfold layerAnglePVM
    rw [hfind e.1 (Or.inl rfl)]
    exact ite_eq_left rfl
  · unfold layerAnglePVM
    rw [hfind e.2 (Or.inr rfl)]
    exact ite_eq_right hne.symm

lemma layerAnglePVM_singleton {d : ℕ} {P : LayerPartition d} (hP : IsValidLayerPartition P)
    (θ : Fin d × Fin d → ℝ) {i : Fin d} (hi : i ∈ P.singletons) :
    layerAnglePVM P θ i = rankOneOp (stdVec i) (stdVec i) := by
  have hp := validLayerPartition_props hP
  have hnone : P.pairs.find? (fun e => i == e.1 || i == e.2) = none := by
    rw [List.find?_eq_none]
    intro e he
    have hd := hp.2.2.1 e he i hi
    simp [hd.1, hd.2]
  unfold layerAnglePVM
  rw [hnone]

lemma pairAngleProj_mul_rankOne_zero {d : ℕ} {i j k : Fin d} (hki : k ≠ i) (hkj : k ≠ j)
    (θ sgn : ℝ) :
    pairAngleProj i j θ sgn * rankOneOp (stdVec k) (stdVec k) = 0 ∧
    rankOneOp (stdVec k) (stdVec k) * pairAngleProj i j θ sgn = 0 := by
  have hvk : ⟪pairAngleVec i j θ sgn, stdVec k⟫_ℂ = 0 := by
    unfold pairAngleVec
    split_ifs <;>
    simp only [inner_add_left, inner_smul_left, stdVec_inner_of_ne hki.symm,
      stdVec_inner_of_ne hkj.symm, mul_zero, add_zero]
  have hkv : ⟪stdVec k, pairAngleVec i j θ sgn⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hvk, map_zero]
  rw [pairAngleProj_eq_vec]
  constructor
  · rw [rankOneOp_mul_rankOneOp_eq, hvk, zero_smul]
  · rw [rankOneOp_mul_rankOneOp_eq, hkv, zero_smul]

lemma pairAngleProj_mul_pairAngleProj_zero {d : ℕ} {i₁ j₁ i₂ j₂ : Fin d}
    (h1 : i₁ ≠ i₂) (h2 : i₁ ≠ j₂) (h3 : j₁ ≠ i₂) (h4 : j₁ ≠ j₂)
    (θ₁ θ₂ s₁ s₂ : ℝ) :
    pairAngleProj i₁ j₁ θ₁ s₁ * pairAngleProj i₂ j₂ θ₂ s₂ = 0 := by
  have hv : ⟪pairAngleVec i₁ j₁ θ₁ s₁, pairAngleVec i₂ j₂ θ₂ s₂⟫_ℂ = 0 := by
    unfold pairAngleVec
    split_ifs <;>
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      stdVec_inner_of_ne h1, stdVec_inner_of_ne h2, stdVec_inner_of_ne h3,
      stdVec_inner_of_ne h4, mul_zero, add_zero]
  rw [pairAngleProj_eq_vec, pairAngleProj_eq_vec, rankOneOp_mul_rankOneOp_eq, hv, zero_smul]

lemma isPVM_stdBasis (d : ℕ) :
    IsPVM (fun i : Fin d => rankOneOp (stdVec i) (stdVec i)) := by
  refine ⟨fun i => rankOneOp_adjoint _ _,
          fun i => by rw [rankOneOp_mul_rankOneOp_eq, stdVec_inner_self, one_smul],
          fun i j hij => by rw [rankOneOp_mul_rankOneOp_eq, stdVec_inner_of_ne hij, zero_smul],
          ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  rw [sum_apply, one_apply_eq_self]
  simp only [rankOneOp_apply]
  have h := (EuclideanSpace.basisFun (Fin d) ℂ).sum_repr' x
  simp only [EuclideanSpace.basisFun_apply] at h
  exact h

lemma isPVM_layerAnglePVM {d : ℕ} {P : LayerPartition d} (hP : IsValidLayerPartition P)
    (θ : Fin d × Fin d → ℝ) :
    IsPVM (layerAnglePVM P θ) := by
  have hp := validLayerPartition_props hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    rcases hp.2.2.2.2.2 a with ⟨e, he, ha⟩ | ha
    · have hpr := layerAnglePVM_pair hP θ he
      have hprop := pairAngleProj_properties (hp.1 e he) (θ e)
      rcases ha with rfl | rfl
      · rw [hpr.1]; exact hprop.1
      · rw [hpr.2]; exact hprop.2.1
    · rw [layerAnglePVM_singleton hP θ ha]; exact rankOneOp_adjoint _ _
  · intro a
    rcases hp.2.2.2.2.2 a with ⟨e, he, ha⟩ | ha
    · have hpr := layerAnglePVM_pair hP θ he
      have hprop := pairAngleProj_properties (hp.1 e he) (θ e)
      rcases ha with rfl | rfl
      · rw [hpr.1]; exact hprop.2.2.1
      · rw [hpr.2]; exact hprop.2.2.2.1
    · rw [layerAnglePVM_singleton hP θ ha, rankOneOp_mul_rankOneOp_eq, stdVec_inner_self,
        one_smul]
  · intro a b hab
    rcases hp.2.2.2.2.2 a with ⟨ea, hea, ha⟩ | ha <;>
    rcases hp.2.2.2.2.2 b with ⟨eb, heb, hb⟩ | hb
    · have hpa := layerAnglePVM_pair hP θ hea
      have hpb := layerAnglePVM_pair hP θ heb
      by_cases heq : ea = eb
      · subst heq
        have hprop := pairAngleProj_properties (hp.1 ea hea) (θ ea)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rw [hpa.1, hpa.2]; exact hprop.2.2.2.2.1
        · rw [hpa.2, hpa.1]; exact hprop.2.2.2.2.2.1
        · exact absurd rfl hab
      · have hd := hp.2.1 ea hea eb heb heq
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rw [hpa.1, hpb.1]; exact pairAngleProj_mul_pairAngleProj_zero hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 _ _ _ _
        · rw [hpa.1, hpb.2]; exact pairAngleProj_mul_pairAngleProj_zero hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 _ _ _ _
        · rw [hpa.2, hpb.1]; exact pairAngleProj_mul_pairAngleProj_zero hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 _ _ _ _
        · rw [hpa.2, hpb.2]; exact pairAngleProj_mul_pairAngleProj_zero hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 _ _ _ _
    · have hpa := layerAnglePVM_pair hP θ hea
      have hd := hp.2.2.1 ea hea b hb
      rw [layerAnglePVM_singleton hP θ hb]
      rcases ha with rfl | rfl
      · rw [hpa.1]; exact (pairAngleProj_mul_rankOne_zero hd.1 hd.2 _ _).1
      · rw [hpa.2]; exact (pairAngleProj_mul_rankOne_zero hd.1 hd.2 _ _).1
    · have hpb := layerAnglePVM_pair hP θ heb
      have hd := hp.2.2.1 eb heb a ha
      rw [layerAnglePVM_singleton hP θ ha]
      rcases hb with rfl | rfl
      · rw [hpb.1]; exact (pairAngleProj_mul_rankOne_zero hd.1 hd.2 _ _).2
      · rw [hpb.2]; exact (pairAngleProj_mul_rankOne_zero hd.1 hd.2 _ _).2
    · rw [layerAnglePVM_singleton hP θ ha, layerAnglePVM_singleton hP θ hb]
      rw [rankOneOp_mul_rankOneOp_eq, stdVec_inner_of_ne hab, zero_smul]
  · -- Sum over all `a : Fin d` equals `∑ a, rankOneOp (stdVec a) (stdVec a) = 1`!
    rw [← (isPVM_stdBasis d).2.2.2]
    have hverts : ∀ f : Fin d → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)),
        (∑ a : Fin d, f a) =
          (P.pairs.map fun e => f e.1 + f e.2).sum + (P.singletons.map f).sum := by
      intro f
      unfold IsValidLayerPartition at hP
      have hnd := hP.1
      have hcov := hP.2
      have hset : (P.pairs.flatMap (fun e => [e.1, e.2]) ++ P.singletons).toFinset = Finset.univ := by
        exact Finset.eq_univ_of_forall fun v => List.mem_toFinset.mpr (hcov v)
      have h1 : ∑ a : Fin d, f a = ((P.pairs.flatMap (fun e => [e.1, e.2]) ++ P.singletons).map f).sum := by
        rw [← hset, List.sum_toFinset _ hnd]
      rw [h1, List.map_append, List.sum_append]
      congr 1
      clear h1 hset hnd hcov
      induction P.pairs with
      | nil => simp
      | cons e es ih => simp [ih, add_assoc]
    rw [hverts (layerAnglePVM P θ), hverts (fun a => rankOneOp (stdVec a) (stdVec a))]
    congr 1
    · congr 1
      refine List.map_congr_left fun e he => ?_
      have hpr := layerAnglePVM_pair hP θ he
      rw [hpr.1, hpr.2]
      exact (pairAngleProj_properties (hp.1 e he) (θ e)).2.2.2.2.2.2.1
    · congr 1
      refine List.map_congr_left fun i hi => layerAnglePVM_singleton hP θ hi

/-- General ideal strategy on `EuclideanSpace ℂ (Fin d)` for valid `layers`, diagonal weights `q`,
and per-layer, per-pair Bob angles `μ l e`. -/
def idealAngleStrategy {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l))
    {q : Fin d → ℝ} (hq : ∑ i : Fin d, (q i) ^ 2 = 1)
    (μ : Fin L → (Fin d × Fin d) → ℝ) :
    QuantumStrategy d L (EuclideanSpace ℂ (Fin d)) (EuclideanSpace ℂ (Fin d)) where
  psi := diagState q
  psi_unit := isUnitBipartiteState_diagState hq
  A x :=
    if hx : x.val = 0 then fun a => rankOneOp (stdVec a) (stdVec a)
    else layerAnglePVM (layers ⟨x.val - 1, by omega⟩) (fun _ => Real.pi / 2)
  B y :=
    layerAnglePVM (layers ⟨y.val / 2, by omega⟩)
      (fun e => if y.val % 2 = 0 then μ ⟨y.val / 2, by omega⟩ e else -μ ⟨y.val / 2, by omega⟩ e)
  A_pvm x := by
    split_ifs
    · exact isPVM_stdBasis d
    · exact isPVM_layerAnglePVM (hvalid _) _
  B_pvm y := isPVM_layerAnglePVM (hvalid _) _

set_option maxHeartbeats 1200000 in
/-- Exact `pairCHSH` score of `idealAngleStrategy` on any pair `e = (i, j) ∈ (layers l).pairs`:
`pairCHSH = 2 ((q i)² + (q j)²) cos(μ l e) + 4 q i q j sin(μ l e)`. -/
lemma pairCHSH_idealAngleStrategy {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l))
    {q : Fin d → ℝ} (hq : ∑ i : Fin d, (q i) ^ 2 = 1)
    (μ : Fin L → (Fin d × Fin d) → ℝ)
    (l : Fin L) {e : Fin d × Fin d} (he : e ∈ (layers l).pairs) :
    pairCHSH (idealAngleStrategy layers hvalid hq μ) l e =
      2 * ((q e.1) ^ 2 + (q e.2) ^ 2) * Real.cos (μ l e) +
      4 * q e.1 * q e.2 * Real.sin (μ l e) := by
  set S := idealAngleStrategy layers hvalid hq μ
  have hp := validLayerPartition_props (hvalid l)
  have hij : e.1 ≠ e.2 := hp.1 e he
  -- Reduce inner double sum over `a, b : Fin d` to `bornProb S.psi (A_diff) (B_diff)`!
  have hpair_exp : ∀ r s : Fin 2,
      (∑ a : Fin d, ∑ b : Fin d,
        pairSign e a * pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b) =
      bornProb S.psi
        (S.A (layerAliceQ l r) e.1 - S.A (layerAliceQ l r) e.2)
        (S.B (layerBobQ l s) e.1 - S.B (layerBobQ l s) e.2) := by
    intro r s
    have hsum_a : ∀ b : Fin d,
        (∑ a : Fin d, pairSign e a * stratProb S (layerAliceQ l r) (layerBobQ l s) a b) =
        stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
        stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b := by
      intro b
      have h1 : ∀ a : Fin d,
          pairSign e a * stratProb S (layerAliceQ l r) (layerBobQ l s) a b =
          (if a = e.1 then stratProb S (layerAliceQ l r) (layerBobQ l s) a b else 0) -
          (if a = e.2 then stratProb S (layerAliceQ l r) (layerBobQ l s) a b else 0) := by
        intro a; unfold pairSign; split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h1 : (∑ a : Fin d, ∑ b : Fin d,
        pairSign e a * pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b) =
        (stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 e.1 -
         stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 e.1) -
        (stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 e.2 -
         stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 e.2) := by
      rw [Finset.sum_comm]
      have h2 : ∀ b : Fin d,
          (∑ a : Fin d, pairSign e a * pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b) =
          pairSign e b * (stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
                          stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b) := by
        intro b
        rw [← hsum_a b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      simp_rw [h2]
      have h3 : ∀ b : Fin d,
          pairSign e b * (stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
                          stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b) =
          (if b = e.1 then stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
                           stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b else 0) -
          (if b = e.2 then stratProb S (layerAliceQ l r) (layerBobQ l s) e.1 b -
                           stratProb S (layerAliceQ l r) (layerBobQ l s) e.2 b else 0) := by
        intro b; unfold pairSign; split_ifs <;> ring
      simp_rw [h3, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1]
    have hsub_born : ∀ (A₁ A₂ : EuclideanSpace ℂ (Fin d) →L[ℂ] _) (B₁ B₂ : EuclideanSpace ℂ (Fin d) →L[ℂ] _),
        bornProb S.psi (A₁ - A₂) (B₁ - B₂) =
          (bornProb S.psi A₁ B₁ - bornProb S.psi A₂ B₁) -
          (bornProb S.psi A₁ B₂ - bornProb S.psi A₂ B₂) := by
      intro A₁ A₂ B₁ B₂
      have hL : ∀ X Y Z, bornProb S.psi (X - Y) Z = bornProb S.psi X Z - bornProb S.psi Y Z := by
        intro X Y Z; unfold bornProb
        have h1 : tensorAct (X - Y) Z S.psi = tensorAct X Z S.psi - tensorAct Y Z S.psi := by
          refine ContinuousLinearMap.ext fun φ => ?_; simp [tensorAct]
        rw [h1, hsInner_sub_right S.psi_unit.1 (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
          (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1), Complex.sub_re]
      have hR : ∀ X Y Z, bornProb S.psi X (Y - Z) = bornProb S.psi X Y - bornProb S.psi X Z := by
        intro X Y Z; unfold bornProb
        have h1 : tensorAct X (Y - Z) S.psi = tensorAct X Y S.psi - tensorAct X Z S.psi := by
          refine ContinuousLinearMap.ext fun φ => ?_; simp [tensorAct]
        rw [h1, hsInner_sub_right S.psi_unit.1 (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
          (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1), Complex.sub_re]
      rw [hR, hL, hL]
    rw [hsub_born]; rfl
  -- Evaluate the 4 operator differences `Z_e, X_e, B_{l,0}, B_{l,1}`!
  set Ze := rankOneOp (stdVec e.1) (stdVec e.1) - rankOneOp (stdVec e.2) (stdVec e.2)
  set Xe := rankOneOp (stdVec e.1) (stdVec e.2) + rankOneOp (stdVec e.2) (stdVec e.1)
  have hA0 : S.A (layerAliceQ l 0) e.1 - S.A (layerAliceQ l 0) e.2 = Ze := by
    simp [S, idealAngleStrategy, layerAliceQ, Ze]
  have hA1 : S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2 = Xe := by
    have hq1 : (layerAliceQ l 1).val = l.val + 1 := rfl
    have hne0 : (layerAliceQ l 1).val ≠ 0 := by omega
    have hl_eq : (⟨(layerAliceQ l 1).val - 1, by omega⟩ : Fin L) = l := by ext; simp [hq1]
    simp only [S, idealAngleStrategy, hne0, ↓reduceDIte, hl_eq]
    have hpr := layerAnglePVM_pair (hvalid l) (fun _ => Real.pi / 2) he
    rw [hpr.1, hpr.2, (pairAngleProj_properties hij (Real.pi / 2)).2.2.2.2.2.2.2,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [Xe]
  have hB : ∀ s : Fin 2, S.B (layerBobQ l s) e.1 - S.B (layerBobQ l s) e.2 =
      ((Real.cos (μ l e) : ℝ) : ℂ) • Ze + (((-1 : ℝ) ^ s.val * Real.sin (μ l e) : ℝ) : ℂ) • Xe := by
    intro s
    have hdiv : (layerBobQ l s).val / 2 = l.val := by
      change (2 * l.val + s.val) / 2 = l.val; omega
    have hmod : (layerBobQ l s).val % 2 = s.val := by
      change (2 * l.val + s.val) % 2 = s.val; omega
    have hl_eq : (⟨(layerBobQ l s).val / 2, by omega⟩ : Fin L) = l := Fin.ext hdiv
    simp only [S, idealAngleStrategy, hl_eq, hmod]
    have hpr := layerAnglePVM_pair (hvalid l)
      (fun e' => if s.val = 0 then μ l e' else -μ l e') he
    rw [hpr.1, hpr.2, (pairAngleProj_properties hij _).2.2.2.2.2.2.2]
    fin_cases s
    · simp [Ze, Xe]
    · simp [Ze, Xe, Real.cos_neg, Real.sin_neg]
  -- Compute the 4 Born expectations `ZZ, ZX, XZ, XX` on `diagState q`!
  have hZZ : bornProb (diagState q) Ze Ze = (q e.1) ^ 2 + (q e.2) ^ 2 := by
    rw [bornProb_diagState]
    have h1 : ∀ a b : Fin d,
        q a * q b * (⟪stdVec a, Ze (stdVec b)⟫_ℂ * ⟪stdVec a, Ze (stdVec b)⟫_ℂ).re =
        if a = b ∧ (a = e.1 ∨ a = e.2) then (q a) ^ 2 else 0 := by
      intro a b
      simp only [Ze, sub_apply, rankOneOp_apply, inner_sub_right, inner_smul_right, stdVec_inner]
      rcases show a = e.1 ∨ a = e.2 ∨ (a ≠ e.1 ∧ a ≠ e.2) by tauto with rfl | rfl | ⟨ha, ha'⟩ <;>
        rcases show b = e.1 ∨ b = e.2 ∨ (b ≠ e.1 ∧ b ≠ e.2) by tauto with rfl | rfl | ⟨hb, hb'⟩ <;>
        (try have hb1 := Ne.symm hb; have hb2 := Ne.symm hb') <;>
        (try have ha1 := Ne.symm ha; have ha2 := Ne.symm ha') <;>
        simp [hij.symm, sq, mul_comm, *]
    simp_rw [h1]
    have hsum_a : ∀ a : Fin d, (∑ b : Fin d, if a = b ∧ (a = e.1 ∨ a = e.2) then (q a) ^ 2 else 0) =
        (if a = e.1 then (q a) ^ 2 else 0) + (if a = e.2 then (q a) ^ 2 else 0) := by
      intro a
      by_cases h1 : a = e.1
      · subst h1; simp [hij]
      · by_cases h2 : a = e.2
        · subst h2; simp [hij.symm]
        · simp [h1, h2]
    simp_rw [hsum_a, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hXX : bornProb (diagState q) Xe Xe = 2 * q e.1 * q e.2 := by
    rw [bornProb_diagState]
    have h1 : ∀ a b : Fin d,
        q a * q b * (⟪stdVec a, Xe (stdVec b)⟫_ℂ * ⟪stdVec a, Xe (stdVec b)⟫_ℂ).re =
        if (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) then q e.1 * q e.2 else 0 := by
      intro a b
      simp only [Xe, add_apply, rankOneOp_apply, inner_add_right, inner_smul_right, stdVec_inner]
      rcases show a = e.1 ∨ a = e.2 ∨ (a ≠ e.1 ∧ a ≠ e.2) by tauto with rfl | rfl | ⟨ha, ha'⟩ <;>
        rcases show b = e.1 ∨ b = e.2 ∨ (b ≠ e.1 ∧ b ≠ e.2) by tauto with rfl | rfl | ⟨hb, hb'⟩ <;>
        (try have hb1 := Ne.symm hb; have hb2 := Ne.symm hb') <;>
        (try have ha1 := Ne.symm ha; have ha2 := Ne.symm ha') <;>
        simp [hij.symm, mul_comm, *]
    simp_rw [h1]
    have hsum_a : ∀ a : Fin d,
        (∑ b : Fin d, if (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) then q e.1 * q e.2 else 0) =
        (if a = e.1 then q e.1 * q e.2 else 0) + (if a = e.2 then q e.1 * q e.2 else 0) := by
      intro a
      by_cases h1 : a = e.1
      · subst h1; simp [hij]
      · by_cases h2 : a = e.2
        · subst h2; simp [hij.symm]
        · simp [h1, h2]
    simp_rw [hsum_a, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hZX : bornProb (diagState q) Ze Xe = 0 := by
    rw [bornProb_diagState]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp only [Ze, Xe, sub_apply, add_apply, rankOneOp_apply, inner_sub_right, inner_add_right,
      inner_smul_right, stdVec_inner]
    rcases show a = e.1 ∨ a = e.2 ∨ (a ≠ e.1 ∧ a ≠ e.2) by tauto with rfl | rfl | ⟨ha, ha'⟩ <;>
        rcases show b = e.1 ∨ b = e.2 ∨ (b ≠ e.1 ∧ b ≠ e.2) by tauto with rfl | rfl | ⟨hb, hb'⟩ <;>
        (try have hb1 := Ne.symm hb; have hb2 := Ne.symm hb') <;>
        (try have ha1 := Ne.symm ha; have ha2 := Ne.symm ha') <;>
        simp [hij.symm, mul_comm, *]
  have hXZ : bornProb (diagState q) Xe Ze = 0 := by
    rw [bornProb_diagState]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp only [Ze, Xe, sub_apply, add_apply, rankOneOp_apply, inner_sub_right, inner_add_right,
      inner_smul_right, stdVec_inner]
    rcases show a = e.1 ∨ a = e.2 ∨ (a ≠ e.1 ∧ a ≠ e.2) by tauto with rfl | rfl | ⟨ha, ha'⟩ <;>
        rcases show b = e.1 ∨ b = e.2 ∨ (b ≠ e.1 ∧ b ≠ e.2) by tauto with rfl | rfl | ⟨hb, hb'⟩ <;>
        (try have hb1 := Ne.symm hb; have hb2 := Ne.symm hb') <;>
        (try have ha1 := Ne.symm ha; have ha2 := Ne.symm ha') <;>
        simp [hij.symm, mul_comm, *]
  have hborn_lin : ∀ (A B₁ B₂ : EuclideanSpace ℂ (Fin d) →L[ℂ] _) (c₁ c₂ : ℝ),
      bornProb (diagState q) A ((c₁ : ℂ) • B₁ + (c₂ : ℂ) • B₂) =
        c₁ * bornProb (diagState q) A B₁ + c₂ * bornProb (diagState q) A B₂ := by
    intro A B₁ B₂ c₁ c₂
    unfold bornProb
    rw [tensorAct_add_right, tensorAct_smul_right, tensorAct_smul_right,
        hsInner_add_right (isHilbertSchmidt_diagState q)
          (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_diagState q)))
          (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_diagState q))),
        hsInner_smul_right, hsInner_smul_right, Complex.add_re,
        Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im]
    ring
  unfold pairCHSH
  simp_rw [hpair_exp]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_mul, pow_zero, pow_one,
    one_mul, neg_mul, hA0, hA1, hB 0, hB 1]
  change (bornProb (diagState q) Ze (((Real.cos (μ l e) : ℝ) : ℂ) • Ze + ((Real.sin (μ l e) : ℝ) : ℂ) • Xe) +
          bornProb (diagState q) Ze (((Real.cos (μ l e) : ℝ) : ℂ) • Ze + ((-Real.sin (μ l e) : ℝ) : ℂ) • Xe)) +
         (bornProb (diagState q) Xe (((Real.cos (μ l e) : ℝ) : ℂ) • Ze + ((Real.sin (μ l e) : ℝ) : ℂ) • Xe) +
          -(bornProb (diagState q) Xe (((Real.cos (μ l e) : ℝ) : ℂ) • Ze + ((-Real.sin (μ l e) : ℝ) : ℂ) • Xe))) = _
  rw [hborn_lin, hborn_lin, hborn_lin, hborn_lin, hZZ, hXX, hZX, hXZ]
  ring

lemma singletonDiag_idealAngleStrategy {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l))
    {q : Fin d → ℝ} (hq : ∑ i : Fin d, (q i) ^ 2 = 1)
    (μ : Fin L → (Fin d × Fin d) → ℝ)
    (l : Fin L) {i : Fin d} (hi : i ∈ (layers l).singletons) :
    singletonDiag (idealAngleStrategy layers hvalid hq μ) l i = (q i) ^ 2 := by
  set S := idealAngleStrategy layers hvalid hq μ
  have hprob : ∀ r s : Fin 2, stratProb S (layerAliceQ l r) (layerBobQ l s) i i = (q i) ^ 2 := by
    intro r s
    have hA : S.A (layerAliceQ l r) i = rankOneOp (stdVec i) (stdVec i) := by
      fin_cases r
      · simp [S, idealAngleStrategy, layerAliceQ]
      · change layerAnglePVM (layers l) (fun _ => Real.pi / 2) i = _
        exact layerAnglePVM_singleton (hvalid l) _ hi
    have hB : S.B (layerBobQ l s) i = rankOneOp (stdVec i) (stdVec i) := by
      have hdiv : (layerBobQ l s).val / 2 = l.val := by change (2 * l.val + s.val) / 2 = l.val; omega
      have hl_eq : (⟨(layerBobQ l s).val / 2, by omega⟩ : Fin L) = l := Fin.ext hdiv
      simp only [S, idealAngleStrategy, hl_eq]
      exact layerAnglePVM_singleton (hvalid l) _ hi
    unfold stratProb
    rw [hA, hB, show S.psi = diagState q from rfl, bornProb_diagState]
    have hterm : ∀ a b : Fin d,
        q a * q b * (⟪stdVec a, rankOneOp (stdVec i) (stdVec i) (stdVec b)⟫_ℂ *
          ⟪stdVec a, rankOneOp (stdVec i) (stdVec i) (stdVec b)⟫_ℂ).re =
        if a = i ∧ b = i then (q i) ^ 2 else 0 := by
      intro a b
      simp only [rankOneOp_apply, inner_smul_right, stdVec_inner]
      by_cases ha : a = i
      · subst a; by_cases hb : b = i
        · subst b; simp [sq]
        · simp [hb, Ne.symm hb]
      · simp [ha]
    simp_rw [hterm]
    have hsum : ∀ a : Fin d, (∑ b : Fin d, if a = i ∧ b = i then (q i) ^ 2 else 0) =
        if a = i then (q i) ^ 2 else 0 := fun a => by by_cases ha : a = i <;> simp [ha]
    simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold singletonDiag
  simp_rw [hprob]
  simp only [Fin.sum_univ_two]
  ring

lemma diffBlockProb_idealAngleStrategy {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l))
    {q : Fin d → ℝ} (hq : ∑ i : Fin d, (q i) ^ 2 = 1)
    (μ : Fin L → (Fin d × Fin d) → ℝ)
    (l : Fin L) (r s : Fin 2) :
    diffBlockProb layers (idealAngleStrategy layers hvalid hq μ) l r s = 0 := by
  set S := idealAngleStrategy layers hvalid hq μ
  have hp := validLayerPartition_props (hvalid l)
  unfold diffBlockProb
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with hsame
  · rfl
  · -- Direct proof on `(i, j)` entries in `bornProb_diagState`!
    unfold stratProb
    rw [show S.psi = diagState q from rfl, bornProb_diagState]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hzero : ⟪stdVec i, S.A (layerAliceQ l r) a (stdVec j)⟫_ℂ *
        ⟪stdVec i, S.B (layerBobQ l s) b (stdVec j)⟫_ℂ = 0 := by
      by_contra hn
      have hA := left_ne_zero_of_mul hn
      have hB := right_ne_zero_of_mul hn
      have hdiv : (layerBobQ l s).val / 2 = l.val := by
        change (2 * l.val + s.val) / 2 = l.val
        omega
      have hl : (⟨(layerBobQ l s).val / 2, by omega⟩ : Fin L) = l := Fin.ext hdiv
      simp only [S, idealAngleStrategy, hl] at hB
      have support (P : Fin d → Prop) (hi : P i)
          (closed : ∀ e ∈ (layers l).pairs, i = e.1 ∨ i = e.2 → P e.1 ∧ P e.2)
          (θ : Fin d × Fin d → ℝ) (x : Fin d)
          (hx : ⟪stdVec i, layerAnglePVM (layers l) θ x (stdVec j)⟫_ℂ ≠ 0) : P x := by
        rcases hp.2.2.2.2.2 x with ⟨e, he, hx'⟩ | hx'
        · by_cases hin : i = e.1 ∨ i = e.2
          · rcases hx' with rfl | rfl
            · exact (closed e he hin).1
            · exact (closed e he hin).2
          push Not at hin
          exfalso
          apply hx
          have hz (sign : ℝ) :
              ⟪stdVec i, pairAngleProj e.1 e.2 (θ e) sign (stdVec j)⟫_ℂ = 0 := by
            rw [pairAngleProj_eq_vec, rankOneOp_apply, inner_smul_right]
            unfold pairAngleVec
            split <;> simp [inner_add_right, inner_smul_right, stdVec_inner, hin.1, hin.2]
          have hpair := layerAnglePVM_pair (hvalid l) θ he
          rcases hx' with rfl | rfl
          · rw [hpair.1]; exact hz _
          · rw [hpair.2]; exact hz _
        · rw [layerAnglePVM_singleton (hvalid l) _ hx'] at hx
          by_cases h : i = x
          · exact h ▸ hi
          exact False.elim (hx (by rw [rankOneOp_apply, inner_smul_right, stdVec_inner_of_ne h, mul_zero]))
      have both (P : Fin d → Prop) (hi : P i)
          (closed : ∀ e ∈ (layers l).pairs, i = e.1 ∨ i = e.2 → P e.1 ∧ P e.2) : P a ∧ P b := by
        refine ⟨?_, support P hi closed _ _ hB⟩
        rcases show r = 0 ∨ r = 1 by omega with hr | hr
        · rw [hr] at hA
          change ⟪stdVec i, rankOneOp (stdVec a) (stdVec a) (stdVec j)⟫_ℂ ≠ 0 at hA
          by_cases h : i = a
          · exact h ▸ hi
          exact False.elim (hA (by rw [rankOneOp_apply, inner_smul_right, stdVec_inner_of_ne h, mul_zero]))
        · rw [hr] at hA
          change ⟪stdVec i, layerAnglePVM (layers l) (fun _ => Real.pi / 2) a (stdVec j)⟫_ℂ ≠ 0 at hA
          exact support P hi closed _ _ hA
      apply hsame
      unfold sameBlock
      rw [Bool.or_eq_true]
      rcases hp.2.2.2.2.2 i with ⟨e, he, hi⟩ | hi
      · have hab := both (fun x => x = e.1 ∨ x = e.2) hi (by
          intro f hf hif
          by_cases h : f = e
          · subst f; exact ⟨Or.inl rfl, Or.inr rfl⟩
          obtain ⟨h11, h12, h21, h22⟩ := hp.2.1 f hf e he h
          exfalso
          rcases hif with hif | hif <;> rcases hi with hi | hi
          · exact h11 (hif.symm.trans hi)
          · exact h12 (hif.symm.trans hi)
          · exact h21 (hif.symm.trans hi)
          · exact h22 (hif.symm.trans hi))
        left
        exact List.any_eq_true.mpr ⟨e, he, by
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
          exact hab⟩
      · have hab := both (fun x => x = i) rfl (by
          intro e he hie
          obtain ⟨h₁, h₂⟩ := hp.2.2.1 e he i hi
          exact False.elim (hie.elim h₁ h₂))
        right
        simp [hab.1, hab.2, List.any_eq_true, hi]
    rw [hzero, Complex.zero_re, mul_zero]

lemma stratMargA_idealAngleStrategy {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l))
    {q : Fin d → ℝ} (hq : ∑ i : Fin d, (q i) ^ 2 = 1)
    (μ : Fin L → (Fin d × Fin d) → ℝ) (i : Fin d) :
    stratMargA (idealAngleStrategy layers hvalid hq μ) i = (q i) ^ 2 := by
  unfold stratMargA
  change bornProb (diagState q) (rankOneOp (stdVec i) (stdVec i)) 1 = (q i) ^ 2
  rw [bornProb_diagState]
  have hterm : ∀ a b : Fin d,
      q a * q b * (⟪stdVec a, rankOneOp (stdVec i) (stdVec i) (stdVec b)⟫_ℂ *
        ⟪stdVec a, (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] _) (stdVec b)⟫_ℂ).re =
      if a = i ∧ b = i then (q i) ^ 2 else 0 := by
    intro a b
    simp only [rankOneOp_apply, inner_smul_right, one_apply_eq_self, stdVec_inner]
    by_cases ha : a = i
    · subst a; by_cases hb : b = i
      · subst b; simp [sq]
      · simp [hb, Ne.symm hb]
    · simp [ha]
  simp_rw [hterm]
  have hsum : ∀ a : Fin d, (∑ b : Fin d, if a = i ∧ b = i then (q i) ^ 2 else 0) =
      if a = i then (q i) ^ 2 else 0 := fun a => by by_cases ha : a = i <;> simp [ha]
  simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Ideal zero-penalty score for `idealAngleStrategy` at `μ = π / 4` and any normalized `q`:
`scoreG = L - (1 / 2) ∑_l ∑_{e ∈ (layers l).pairs} (q e.1 - q e.2)²`. -/
lemma scoreG_idealAngleStrategy_pi_div_four {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l))
    {q : Fin d → ℝ} (hq : ∑ i : Fin d, (q i) ^ 2 = 1) :
    scoreG layers (idealAngleStrategy layers hvalid hq (fun _ _ => Real.pi / 4)) =
      (L : ℝ) - (1 / 2 : ℝ) * ∑ l : Fin L,
        ((layers l).pairs.map fun e => (q e.1 - q e.2) ^ 2).sum := by
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hpair_val : ∀ l (e : Fin d × Fin d), e ∈ (layers l).pairs →
      pairCHSH (idealAngleStrategy layers hvalid hq (fun _ _ => Real.pi / 4)) l e / Real.sqrt 8 =
        ((q e.1) ^ 2 + (q e.2) ^ 2) - (1 / 2 : ℝ) * (q e.1 - q e.2) ^ 2 := by
    intro l e he
    rw [pairCHSH_idealAngleStrategy layers hvalid hq _ l he, hcos, hsin, hsqrt8]
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hs2]
    ring
  have hlayer_val : ∀ l : Fin L,
      (((layers l).pairs.map fun e =>
          pairCHSH (idealAngleStrategy layers hvalid hq (fun _ _ => Real.pi / 4)) l e / Real.sqrt 8).sum +
       ((layers l).singletons.map fun i =>
          singletonDiag (idealAngleStrategy layers hvalid hq (fun _ _ => Real.pi / 4)) l i).sum) =
      1 - (1 / 2 : ℝ) * ((layers l).pairs.map fun e => (q e.1 - q e.2) ^ 2).sum := by
    intro l
    have h1 : ((layers l).pairs.map fun e =>
          pairCHSH (idealAngleStrategy layers hvalid hq (fun _ _ => Real.pi / 4)) l e / Real.sqrt 8).sum =
        ((layers l).pairs.map fun e => (q e.1) ^ 2 + (q e.2) ^ 2).sum -
        (1 / 2 : ℝ) * ((layers l).pairs.map fun e => (q e.1 - q e.2) ^ 2).sum := by
      have hm : ((layers l).pairs.map fun e =>
            pairCHSH (idealAngleStrategy layers hvalid hq (fun _ _ => Real.pi / 4)) l e / Real.sqrt 8) =
          ((layers l).pairs.map fun e => ((q e.1) ^ 2 + (q e.2) ^ 2) - (1 / 2 : ℝ) * (q e.1 - q e.2) ^ 2) :=
        List.map_congr_left fun e he => hpair_val l e he
      rw [hm]
      clear hm hpair_val
      induction (layers l).pairs with
      | nil => simp
      | cons e es ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have h2 : ((layers l).singletons.map fun i =>
          singletonDiag (idealAngleStrategy layers hvalid hq (fun _ _ => Real.pi / 4)) l i).sum =
        ((layers l).singletons.map fun i => (q i) ^ 2).sum := by
      congr 1; exact List.map_congr_left fun i hi => singletonDiag_idealAngleStrategy layers hvalid hq _ l hi
    have hsum1 : ((layers l).pairs.map fun e => (q e.1) ^ 2 + (q e.2) ^ 2).sum +
        ((layers l).singletons.map fun i => (q i) ^ 2).sum = 1 := by
      rw [← hq]
      have hv := hvalid l
      unfold IsValidLayerPartition at hv
      have hset : ((layers l).pairs.flatMap (fun e => [e.1, e.2]) ++ (layers l).singletons).toFinset = Finset.univ := by
        exact Finset.eq_univ_of_forall fun v => List.mem_toFinset.mpr (hv.2 v)
      have htot : ∑ i : Fin d, (q i) ^ 2 =
          (((layers l).pairs.flatMap (fun e => [e.1, e.2]) ++ (layers l).singletons).map fun i => (q i) ^ 2).sum := by
        rw [← hset, List.sum_toFinset _ hv.1]
      rw [htot, List.map_append, List.sum_append]
      congr 1
      clear htot hset hv
      induction (layers l).pairs with
      | nil => simp
      | cons e es ih => simp [ih, add_assoc]
    rw [h1, h2]; linarith
  unfold scoreG
  simp_rw [hlayer_val, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]

end ColadangeloCHSHNoCross
