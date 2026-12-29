/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.OperatorSqrt
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

set_option autoImplicit false

/-!
# Hilbert–Schmidt Spectral Theory, Schmidt Decomposition, and Section-2 Inequalities (`Spectral.lean`)

Develops the complete spectral toolkit needed for Sections 1–2 on arbitrary complex
Hilbert spaces:
1. Hilbert–Schmidt operators `IsHSOp`, `hsOpNormSq`, `hsOpInner` on `H →L[ℂ] H`,
   basis independence, Bessel inequality, and `‖T‖ ≤ √(hsOpNormSq T)`;
2. Reduced density operator `rhoA Ψ`, `sqrtRhoA Ψ = sqrtOp (rhoA Ψ)`, and
   `hsNormSq (tensorAct M 1 Ψ) = hsOpNormSq (M * sqrtRhoA Ψ)`;
3. Positive HS spectral theorem via finite-rank HS approximation + Cantor diagonalization
   + inductive rank-1 deflation (`hsPosSpectral`);
4. Schmidt decomposition (`schmidtDecomp`) of any Hilbert–Schmidt bipartite state `Ψ`;
5. For Hilbert–Schmidt `Ψ` and self-adjoint `M, N`, commutator bound (1)
   `hsOpNormSq (sqrtRhoA Ψ * M - M * sqrtRhoA Ψ) ≤ 2 * hsNormSq (tensorAct M 1 Ψ - tensorAct 1 N Ψ)`;
6. Label-respecting spectral expansion of `D_0 = ∑_i P_i D P_i` on its support for a PVM
   and positive self-adjoint HS operator `D` with `d ≥ 1`. The Abel-summation trace inequality
   `∑' k, (s₁ k - s₂ k)² ≤ hsOpNormSq (D₁ - D₂)` compares the nonincreasing eigenvalue lists
   of positive self-adjoint HS operators, padded with zeros in finite rank.
-/

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace ENNReal

universe uA uB

/-! ### 1. Hilbert–Schmidt Operators on `H →L[ℂ] H` -/

section HSOp

variable {H : Type uA} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma inner_self_re_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) x
  exact h

def IsHSOp (T : H →L[ℂ] H) : Prop :=
  Summable fun i : (exists_hilbertBasis ℂ H).choose =>
    ‖T (chosenHilbertBasis H i)‖ ^ 2

def hsOpNormSq (T : H →L[ℂ] H) : ℝ :=
  ∑' i : (exists_hilbertBasis ℂ H).choose,
    ‖T (chosenHilbertBasis H i)‖ ^ 2

def hsOpInner (S T : H →L[ℂ] H) : ℂ :=
  ∑' i : (exists_hilbertBasis ℂ H).choose,
    ⟪S (chosenHilbertBasis H i), T (chosenHilbertBasis H i)⟫_ℂ

lemma tsum_ennreal_hsOp_eq_adjoint {ι₁ ι₂ : Type*}
    (e₁ : HilbertBasis ι₁ ℂ H) (e₂ : HilbertBasis ι₂ ℂ H) (T : H →L[ℂ] H) :
    (∑' j : ι₂, ENNReal.ofReal (‖T (e₂ j)‖ ^ 2)) =
      ∑' i : ι₁, ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (e₁ i)‖ ^ 2) := by
  calc (∑' j : ι₂, ENNReal.ofReal (‖T (e₂ j)‖ ^ 2))
      = ∑' j : ι₂, ∑' i : ι₁, ENNReal.ofReal (‖⟪e₁ i, T (e₂ j)⟫_ℂ‖ ^ 2) := by
          congr 1; ext j; exact (tsum_ennreal_norm_inner_sq e₁ _).symm
    _ = ∑' i : ι₁, ∑' j : ι₂, ENNReal.ofReal (‖⟪e₁ i, T (e₂ j)⟫_ℂ‖ ^ 2) :=
          ENNReal.tsum_comm
    _ = ∑' i : ι₁, ∑' j : ι₂,
          ENNReal.ofReal (‖⟪e₂ j, ContinuousLinearMap.adjoint T (e₁ i)⟫_ℂ‖ ^ 2) := by
          congr 1; ext i; congr 1; ext j
          rw [← ContinuousLinearMap.adjoint_inner_left T, ← inner_conj_symm, RCLike.norm_conj]
    _ = ∑' i : ι₁, ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (e₁ i)‖ ^ 2) := by
          congr 1; ext i; exact tsum_ennreal_norm_inner_sq e₂ _

lemma isHSOp_iff_summable_of_hilbertBasis {ι : Type*} (e : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) :
    IsHSOp T ↔ Summable fun j : ι => ‖T (e j)‖ ^ 2 := by
  have heq : (∑' j : (exists_hilbertBasis ℂ H).choose,
        ENNReal.ofReal (‖T (chosenHilbertBasis H j)‖ ^ 2)) =
      ∑' j : ι, ENNReal.ofReal (‖T (e j)‖ ^ 2) := by
    rw [tsum_ennreal_hsOp_eq_adjoint (chosenHilbertBasis H) (chosenHilbertBasis H) T,
        tsum_ennreal_hsOp_eq_adjoint (chosenHilbertBasis H) e T]
  unfold IsHSOp
  rw [summable_iff_tsum_ennreal_ofReal_ne_top (fun _ => sq_nonneg _),
      summable_iff_tsum_ennreal_ofReal_ne_top (fun _ => sq_nonneg _), heq]

lemma hsOpNormSq_eq_tsum_of_hilbertBasis {ι : Type*} (e : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) :
    hsOpNormSq T = ∑' j : ι, ‖T (e j)‖ ^ 2 := by
  by_cases h : IsHSOp T
  · have h' := (isHSOp_iff_summable_of_hilbertBasis e T).mp h
    have heq : (∑' j : (exists_hilbertBasis ℂ H).choose,
          ENNReal.ofReal (‖T (chosenHilbertBasis H j)‖ ^ 2)) =
        ∑' j : ι, ENNReal.ofReal (‖T (e j)‖ ^ 2) := by
      rw [tsum_ennreal_hsOp_eq_adjoint (chosenHilbertBasis H) (chosenHilbertBasis H) T,
          tsum_ennreal_hsOp_eq_adjoint (chosenHilbertBasis H) e T]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h'] at heq
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
      (tsum_nonneg fun _ => sq_nonneg _)).mp heq
  · have h' : ¬ Summable fun j : ι => ‖T (e j)‖ ^ 2 :=
      fun hs => h ((isHSOp_iff_summable_of_hilbertBasis e T).mpr hs)
    unfold hsOpNormSq
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable h']

lemma isHSOp_adjoint_iff (T : H →L[ℂ] H) :
    IsHSOp (ContinuousLinearMap.adjoint T) ↔ IsHSOp T := by
  have heq := tsum_ennreal_hsOp_eq_adjoint (chosenHilbertBasis H) (chosenHilbertBasis H) T
  unfold IsHSOp
  rw [summable_iff_tsum_ennreal_ofReal_ne_top (fun _ => sq_nonneg _),
      summable_iff_tsum_ennreal_ofReal_ne_top (fun _ => sq_nonneg _), heq]

lemma hsOpNormSq_adjoint (T : H →L[ℂ] H) :
    hsOpNormSq (ContinuousLinearMap.adjoint T) = hsOpNormSq T := by
  by_cases h : IsHSOp T
  · have h' := (isHSOp_adjoint_iff T).mpr h
    have heq := tsum_ennreal_hsOp_eq_adjoint (chosenHilbertBasis H) (chosenHilbertBasis H) T
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h'] at heq
    exact ((ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
      (tsum_nonneg fun _ => sq_nonneg _)).mp heq).symm
  · have h' : ¬ IsHSOp (ContinuousLinearMap.adjoint T) := fun hs => h ((isHSOp_adjoint_iff T).mp hs)
    unfold hsOpNormSq
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable h']

lemma hsOpNormSq_nonneg (T : H →L[ℂ] H) : 0 ≤ hsOpNormSq T :=
  tsum_nonneg fun _ => sq_nonneg _

lemma isHSOp_zero : IsHSOp (0 : H →L[ℂ] H) := by unfold IsHSOp; simp
lemma hsOpNormSq_zero : hsOpNormSq (0 : H →L[ℂ] H) = 0 := by unfold hsOpNormSq; simp

lemma isHSOp_smul (c : ℂ) {T : H →L[ℂ] H} (hT : IsHSOp T) : IsHSOp (c • T) := by
  unfold IsHSOp at hT ⊢; simpa [smul_apply, norm_smul, mul_pow] using hT.mul_left (‖c‖ ^ 2)

lemma hsOpNormSq_smul (c : ℂ) (T : H →L[ℂ] H) : hsOpNormSq (c • T) = ‖c‖ ^ 2 * hsOpNormSq T := by
  unfold hsOpNormSq; simp only [smul_apply, norm_smul, mul_pow, tsum_mul_left]

lemma isHSOp_add {S T : H →L[ℂ] H} (hS : IsHSOp S) (hT : IsHSOp T) : IsHSOp (S + T) := by
  unfold IsHSOp at hS hT ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) ((hS.add hT).mul_left 2)
  set u := S (chosenHilbertBasis H i)
  set v := T (chosenHilbertBasis H i)
  have hsq : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2) hsq

lemma isHSOp_neg {T : H →L[ℂ] H} (hT : IsHSOp T) : IsHSOp (-T) := by
  have : (-T : H →L[ℂ] H) = (-1 : ℂ) • T := by ext x; simp
  rw [this]; exact isHSOp_smul (-1 : ℂ) hT

lemma isHSOp_sub {S T : H →L[ℂ] H} (hS : IsHSOp S) (hT : IsHSOp T) : IsHSOp (S - T) := by
  have : S - T = S + (-T) := by ext x; simp [sub_eq_add_neg]
  rw [this]; exact isHSOp_add hS (isHSOp_neg hT)

lemma isHSOp_sum {ι : Type*} (s : Finset ι) (f : ι → (H →L[ℂ] H))
    (hf : ∀ i ∈ s, IsHSOp (f i)) : IsHSOp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHSOp_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isHSOp_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isHSOp_mul_left (A : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : IsHSOp T) : IsHSOp (A * T) := by
  unfold IsHSOp at hT ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (hT.mul_left (‖A‖ ^ 2))
  rw [mul_apply_eq_comp, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

lemma hsOpNormSq_mul_left_le (A : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : IsHSOp T) :
    hsOpNormSq (A * T) ≤ ‖A‖ ^ 2 * hsOpNormSq T := by
  unfold hsOpNormSq
  rw [← tsum_mul_left]
  refine (isHSOp_mul_left A hT).tsum_le_tsum (fun i => ?_) (hT.mul_left (‖A‖ ^ 2))
  rw [mul_apply_eq_comp, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

lemma isHSOp_mul_right {T : H →L[ℂ] H} (hT : IsHSOp T) (B : H →L[ℂ] H) : IsHSOp (T * B) := by
  rw [← isHSOp_adjoint_iff, adjoint_mul_eq]
  exact isHSOp_mul_left _ ((isHSOp_adjoint_iff T).mpr hT)

lemma hsOpNormSq_mul_right_le {T : H →L[ℂ] H} (hT : IsHSOp T) (B : H →L[ℂ] H) :
    hsOpNormSq (T * B) ≤ ‖B‖ ^ 2 * hsOpNormSq T := by
  rw [← hsOpNormSq_adjoint, adjoint_mul_eq]
  have h1 := hsOpNormSq_mul_left_le (ContinuousLinearMap.adjoint B) ((isHSOp_adjoint_iff T).mpr hT)
  rw [ContinuousLinearMap.adjoint.norm_map, hsOpNormSq_adjoint] at h1
  exact h1

lemma opNorm_le_hsOpNorm {T : H →L[ℂ] H} (hT : IsHSOp T) :
    ‖T‖ ≤ Real.sqrt (hsOpNormSq T) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  let b := chosenHilbertBasis H
  have hv_sum : HasSum (fun i => ⟪b i, v⟫_ℂ • b i) v := by
    simpa [HilbertBasis.repr_apply_apply] using b.hasSum_repr v
  have hT_sum : HasSum (fun i => ⟪b i, v⟫_ℂ • T (b i)) (T v) := by
    have hc := T.continuous.tendsto v |>.comp hv_sum
    refine hc.congr fun s => ?_
    simp [map_sum, map_smul]
  have hfin : ∀ s : Finset (exists_hilbertBasis ℂ H).choose,
      ‖∑ i ∈ s, ⟪b i, v⟫_ℂ • T (b i)‖ ≤ Real.sqrt (hsOpNormSq T) * ‖v‖ := by
    intro s
    calc ‖∑ i ∈ s, ⟪b i, v⟫_ℂ • T (b i)‖
        ≤ ∑ i ∈ s, ‖⟪b i, v⟫_ℂ • T (b i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, ‖T (b i)‖ * ‖⟪b i, v⟫_ℂ‖ := by
          congr 1; ext i; rw [norm_smul, mul_comm]
      _ ≤ Real.sqrt (∑ i ∈ s, ‖T (b i)‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖⟪b i, v⟫_ℂ‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ Real.sqrt (hsOpNormSq T) * Real.sqrt (‖v‖ ^ 2) := by
          gcongr
          · exact hT.sum_le_tsum s (fun _ _ => sq_nonneg _)
          · have hvsq := hilbertBasis_hasSum_sq_norm_inner b v
            exact hvsq.summable.sum_le_tsum s (fun _ _ => sq_nonneg _) |>.trans_eq hvsq.tsum_eq
      _ = Real.sqrt (hsOpNormSq T) * ‖v‖ := by rw [Real.sqrt_sq (norm_nonneg v)]
  exact le_of_tendsto (continuous_norm.tendsto _ |>.comp hT_sum) (Filter.Eventually.of_forall hfin)

/-- Rank-1 operator `|u⟩⟨v| : x ↦ ⟪v, x⟫ • u`. -/
def rankOneOp (u v : H) : H →L[ℂ] H :=
  (InnerProductSpace.toDual ℂ H v).smulRight u

lemma rankOneOp_apply (u v x : H) : rankOneOp u v x = ⟪v, x⟫_ℂ • u := rfl

lemma rankOneOp_adjoint (u v : H) :
    ContinuousLinearMap.adjoint (rankOneOp u v) = rankOneOp v u := by
  ext x; apply ext_inner_left ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [rankOneOp_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

lemma isHSOp_rankOneOp (u v : H) : IsHSOp (rankOneOp u v) := by
  unfold IsHSOp
  have hvsq := (hilbertBasis_hasSum_sq_norm_inner (chosenHilbertBasis H) v).summable
  have hfun : (fun i => ‖rankOneOp u v (chosenHilbertBasis H i)‖ ^ 2) =
      (fun i => ‖u‖ ^ 2 * ‖⟪chosenHilbertBasis H i, v⟫_ℂ‖ ^ 2) := by
    ext i
    simp only [rankOneOp_apply, norm_smul, mul_pow]
    rw [← inner_conj_symm, RCLike.norm_conj, mul_comm]
  rw [hfun]; exact hvsq.mul_left _

lemma hsOpNormSq_rankOneOp (u v : H) : hsOpNormSq (rankOneOp u v) = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  unfold hsOpNormSq
  have hvsq := hilbertBasis_hasSum_sq_norm_inner (chosenHilbertBasis H) v
  have hfun : (fun i => ‖rankOneOp u v (chosenHilbertBasis H i)‖ ^ 2) =
      (fun i => ‖u‖ ^ 2 * ‖⟪chosenHilbertBasis H i, v⟫_ℂ‖ ^ 2) := by
    ext i
    simp only [rankOneOp_apply, norm_smul, mul_pow]
    rw [← inner_conj_symm, RCLike.norm_conj, mul_comm]
  rw [hfun, tsum_mul_left, hvsq.tsum_eq]

lemma summable_hsOpInner_terms {S T : H →L[ℂ] H} (hS : IsHSOp S) (hT : IsHSOp T) :
    Summable fun i : (exists_hilbertBasis ℂ H).choose =>
      ⟪S (chosenHilbertBasis H i), T (chosenHilbertBasis H i)⟫_ℂ := by
  refine Summable.of_norm_bounded (g := fun i =>
      (‖S (chosenHilbertBasis H i)‖ ^ 2 + ‖T (chosenHilbertBasis H i)‖ ^ 2) / 2)
    ((hS.add hT).div_const 2) (fun i => ?_)
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (S (chosenHilbertBasis H i)) (T (chosenHilbertBasis H i))
  nlinarith [sq_nonneg (‖S (chosenHilbertBasis H i)‖ - ‖T (chosenHilbertBasis H i)‖)]

lemma hsOpNormSq_add {S T : H →L[ℂ] H} (hS : IsHSOp S) (hT : IsHSOp T) :
    hsOpNormSq (S + T) = hsOpNormSq S + 2 * (hsOpInner S T).re + hsOpNormSq T := by
  unfold hsOpNormSq hsOpInner
  have h1 := summable_hsOpInner_terms hS hT
  have hre : Summable fun i => (⟪S (chosenHilbertBasis H i), T (chosenHilbertBasis H i)⟫_ℂ).re :=
    Complex.reCLM.summable h1
  have hre_eq : (∑' i, ⟪S (chosenHilbertBasis H i), T (chosenHilbertBasis H i)⟫_ℂ).re =
      ∑' i, (⟪S (chosenHilbertBasis H i), T (chosenHilbertBasis H i)⟫_ℂ).re :=
    Complex.reCLM.map_tsum h1
  rw [hre_eq, ← tsum_mul_left, ← hS.tsum_add (hre.mul_left 2), ← (hS.add (hre.mul_left 2)).tsum_add hT]
  congr 1; ext i
  set u := S (chosenHilbertBasis H i)
  set v := T (chosenHilbertBasis H i)
  change ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2
  simpa [RCLike.re_to_complex] using norm_add_sq (𝕜 := ℂ) u v

lemma hsOpNormSq_sub {S T : H →L[ℂ] H} (hS : IsHSOp S) (hT : IsHSOp T) :
    hsOpNormSq (S - T) = hsOpNormSq S - 2 * (hsOpInner S T).re + hsOpNormSq T := by
  unfold hsOpNormSq hsOpInner
  have h1 := summable_hsOpInner_terms hS hT
  have hre : Summable fun i => (⟪S (chosenHilbertBasis H i), T (chosenHilbertBasis H i)⟫_ℂ).re :=
    Complex.reCLM.summable h1
  have hre_eq : (∑' i, ⟪S (chosenHilbertBasis H i), T (chosenHilbertBasis H i)⟫_ℂ).re =
      ∑' i, (⟪S (chosenHilbertBasis H i), T (chosenHilbertBasis H i)⟫_ℂ).re :=
    Complex.reCLM.map_tsum h1
  rw [hre_eq, ← tsum_mul_left, ← hS.tsum_sub (hre.mul_left 2), ← (hS.sub (hre.mul_left 2)).tsum_add hT]
  congr 1; ext i
  set u := S (chosenHilbertBasis H i)
  set v := T (chosenHilbertBasis H i)
  change ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2
  simpa [RCLike.re_to_complex] using norm_sub_sq (𝕜 := ℂ) u v

lemma hsOpInner_re_le {S T : H →L[ℂ] H} (hS : IsHSOp S) (hT : IsHSOp T) :
    |(hsOpInner S T).re| ≤ Real.sqrt (hsOpNormSq S) * Real.sqrt (hsOpNormSq T) := by
  have hquad : ∀ t : ℝ, 0 ≤ hsOpNormSq S + 2 * t * (hsOpInner S T).re + t ^ 2 * hsOpNormSq T := by
    intro t
    have hnn := hsOpNormSq_nonneg (S + (t : ℂ) • T)
    rw [hsOpNormSq_add hS (isHSOp_smul _ hT), hsOpNormSq_smul] at hnn
    have hsm : (hsOpInner S ((t : ℂ) • T)).re = t * (hsOpInner S T).re := by
      unfold hsOpInner
      simp only [smul_apply, inner_smul_right, tsum_mul_left, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [hsm, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hnn
    linarith
  have hsq : ((hsOpInner S T).re) ^ 2 ≤ hsOpNormSq S * hsOpNormSq T := by
    by_cases hT0 : hsOpNormSq T = 0
    · by_contra hgt
      push Not at hgt
      have hne : (hsOpInner S T).re ≠ 0 := by intro h0; rw [h0, hT0] at hgt; linarith [hsOpNormSq_nonneg S]
      have := hquad (-(hsOpNormSq S + 1) / (2 * (hsOpInner S T).re))
      rw [hT0, mul_zero, add_zero] at this
      have hc : 2 * (-(hsOpNormSq S + 1) / (2 * (hsOpInner S T).re)) * (hsOpInner S T).re =
          -(hsOpNormSq S + 1) := by field_simp [hne]
      linarith
    · have hTpos : 0 < hsOpNormSq T := lt_of_le_of_ne (hsOpNormSq_nonneg T) (Ne.symm hT0)
      have := hquad (-(hsOpInner S T).re / hsOpNormSq T)
      have hmul := mul_nonneg (le_of_lt hTpos) this
      have hsimp : hsOpNormSq T * (hsOpNormSq S + 2 * (-(hsOpInner S T).re / hsOpNormSq T) * (hsOpInner S T).re +
          (-(hsOpInner S T).re / hsOpNormSq T) ^ 2 * hsOpNormSq T) =
          hsOpNormSq S * hsOpNormSq T - ((hsOpInner S T).re) ^ 2 := by
        field_simp [ne_of_gt hTpos]; ring
      linarith
  calc |(hsOpInner S T).re| = Real.sqrt (((hsOpInner S T).re) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (hsOpNormSq S * hsOpNormSq T) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (hsOpNormSq S) * Real.sqrt (hsOpNormSq T) :=
        Real.sqrt_mul (hsOpNormSq_nonneg S) (hsOpNormSq T)

lemma hsOpNorm_add_le {S T : H →L[ℂ] H} (hS : IsHSOp S) (hT : IsHSOp T) :
    Real.sqrt (hsOpNormSq (S + T)) ≤ Real.sqrt (hsOpNormSq S) + Real.sqrt (hsOpNormSq T) := by
  have h1 := hsOpNormSq_add hS hT
  have h2 := (abs_le.mp (hsOpInner_re_le hS hT)).2
  have h3 : hsOpNormSq (S + T) ≤ (Real.sqrt (hsOpNormSq S) + Real.sqrt (hsOpNormSq T)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (hsOpNormSq_nonneg S), Real.sq_sqrt (hsOpNormSq_nonneg T)]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h3⟩

lemma hsOpNorm_sub_le {S T : H →L[ℂ] H} (hS : IsHSOp S) (hT : IsHSOp T) :
    Real.sqrt (hsOpNormSq (S - T)) ≤ Real.sqrt (hsOpNormSq S) + Real.sqrt (hsOpNormSq T) := by
  have hsub : S - T = S + (-T) := by ext x; simp [sub_eq_add_neg]
  have hneg_eq : (-T : H →L[ℂ] H) = (-1 : ℂ) • T := by ext x; simp
  have hneg : hsOpNormSq (-T) = hsOpNormSq T := by rw [hneg_eq, hsOpNormSq_smul]; simp
  rw [hsub]
  simpa [hneg] using hsOpNorm_add_le hS (isHSOp_neg hT)

/-- Finite orthogonal projection onto an orthonormal finite family `{e k | k ∈ F}` (with `‖e k‖ ≤ 1`
and `‖e k‖ ∈ {0, 1}`). -/
def finiteOrthoProj {ι : Type*} (F : Finset ι) (e : ι → H) : H →L[ℂ] H :=
  ∑ k ∈ F, rankOneOp (e k) (e k)

lemma finiteOrthoProj_apply {ι : Type*} (F : Finset ι) (e : ι → H) (x : H) :
    finiteOrthoProj F e x = ∑ k ∈ F, ⟪e k, x⟫_ℂ • e k := by
  unfold finiteOrthoProj
  rw [sum_apply]
  rfl

lemma finiteOrthoProj_selfAdjoint {ι : Type*} (F : Finset ι) (e : ι → H) :
    ContinuousLinearMap.adjoint (finiteOrthoProj F e) = finiteOrthoProj F e := by
  unfold finiteOrthoProj
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => rankOneOp_adjoint (e k) (e k)

lemma finiteOrthoProj_idem {ι : Type*} (F : Finset ι) (e : ι → H)
    (horth : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → ⟪e j, e k⟫_ℂ = 0)
    (hnorm : ∀ k ∈ F, ‖e k‖ = 1 ∨ e k = 0) :
    finiteOrthoProj F e * finiteOrthoProj F e = finiteOrthoProj F e := by
  ext x
  simp only [mul_apply_eq_comp, finiteOrthoProj_apply, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hinner : ∑ k ∈ F, ⟪e k, x⟫_ℂ * ⟪e j, e k⟫_ℂ = ⟪e j, x⟫_ℂ * ⟪e j, e j⟫_ℂ := by
    rw [Finset.sum_eq_single j]
    · intro k hk hkj; rw [horth j hj k hk hkj.symm, mul_zero]
    · intro h; exact absurd hj h
  rw [hinner]
  rcases hnorm j hj with h1 | h0
  · have hjj : ⟪e j, e j⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h1]; simp
    rw [hjj, mul_one]
  · simp [h0]

lemma norm_finiteOrthoProj_le_one {ι : Type*} (F : Finset ι) (e : ι → H)
    (horth : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → ⟪e j, e k⟫_ℂ = 0)
    (hnorm : ∀ k ∈ F, ‖e k‖ = 1 ∨ e k = 0) :
    ‖finiteOrthoProj F e‖ ≤ 1 := by
  set P := finiteOrthoProj F e
  have hPsa := finiteOrthoProj_selfAdjoint F e
  have hPid := finiteOrthoProj_idem F e horth hnorm
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 : ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 := by
      have horth_x : ⟪P x, x - P x⟫_ℂ = 0 := by
        rw [inner_sub_right]
        have hPP : ⟪P x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by
          calc ⟪P x, P x⟫_ℂ = ⟪(ContinuousLinearMap.adjoint P * P) x, x⟫_ℂ := by
                  rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left]
            _ = ⟪P x, x⟫_ℂ := by rw [hPsa, hPid]
        rw [hPP, sub_self]
      have hsum : P x + (x - P x) = x := by abel
      have := norm_add_sq (𝕜 := ℂ) (P x) (x - P x)
      rw [hsum, horth_x] at this
      simp at this
      linarith
    linarith [sq_nonneg ‖x - P x‖]
  nlinarith [norm_nonneg (P x), norm_nonneg x]

/-- For a finite orthogonal system of unit or zero vectors and a bounded operator `T`,
`∑ k ∈ F, ‖T (e k)‖² = hsOpNormSq (T * finiteOrthoProj F e)`. The next lemma bounds
this sum by `hsOpNormSq T` for Hilbert–Schmidt `T`. -/
lemma sum_sq_norm_apply_eq_hsOpNormSq_mul_proj {ι : Type*} (F : Finset ι) (e : ι → H)
    (horth : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → ⟪e j, e k⟫_ℂ = 0)
    (hnorm : ∀ k ∈ F, ‖e k‖ = 1 ∨ e k = 0)
    (T : H →L[ℂ] H) :
    hsOpNormSq (T * finiteOrthoProj F e) = ∑ k ∈ F, ‖T (e k)‖ ^ 2 := by
  rw [← hsOpNormSq_adjoint, adjoint_mul_eq, finiteOrthoProj_selfAdjoint]
  unfold hsOpNormSq
  have hstep : ∀ i : (exists_hilbertBasis ℂ H).choose,
      ‖(finiteOrthoProj F e * ContinuousLinearMap.adjoint T) (chosenHilbertBasis H i)‖ ^ 2 =
        ∑ k ∈ F, ‖⟪chosenHilbertBasis H i, T (e k)⟫_ℂ‖ ^ 2 := by
    intro i
    set v := ContinuousLinearMap.adjoint T (chosenHilbertBasis H i)
    change ‖finiteOrthoProj F e v‖ ^ 2 = _
    have hsq : ‖finiteOrthoProj F e v‖ ^ 2 = (⟪finiteOrthoProj F e v, finiteOrthoProj F e v⟫_ℂ).re :=
      (inner_self_re_eq_norm_sq _).symm
    rw [hsq]
    have hproj : ⟪finiteOrthoProj F e v, finiteOrthoProj F e v⟫_ℂ = ⟪v, finiteOrthoProj F e v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right (finiteOrthoProj F e) v (finiteOrthoProj F e v),
          finiteOrthoProj_selfAdjoint, ← mul_apply_eq_comp, finiteOrthoProj_idem F e horth hnorm]
    rw [hproj, finiteOrthoProj_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right]
    have h1 : (⟪e k, v⟫_ℂ * ⟪v, e k⟫_ℂ).re = ‖⟪e k, v⟫_ℂ‖ ^ 2 := by
      rw [← inner_conj_symm v (e k), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h1]
    have h2 : ⟪e k, v⟫_ℂ = ⟪T (e k), chosenHilbertBasis H i⟫_ℂ := by
      dsimp only [v]; rw [ContinuousLinearMap.adjoint_inner_right]
    rw [h2, ← inner_conj_symm, RCLike.norm_conj]
  simp_rw [hstep]
  have hsumm : ∀ k ∈ F, Summable fun i : (exists_hilbertBasis ℂ H).choose =>
      ‖⟪chosenHilbertBasis H i, T (e k)⟫_ℂ‖ ^ 2 := fun k _ =>
    (hilbertBasis_hasSum_sq_norm_inner (chosenHilbertBasis H) (T (e k))).summable
  rw [Summable.tsum_finsetSum hsumm]
  refine Finset.sum_congr rfl fun k _ =>
    (hilbertBasis_hasSum_sq_norm_inner (chosenHilbertBasis H) (T (e k))).tsum_eq

lemma sum_sq_norm_apply_le_hsOpNormSq {ι : Type*} (F : Finset ι) (e : ι → H)
    (horth : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → ⟪e j, e k⟫_ℂ = 0)
    (hnorm : ∀ k ∈ F, ‖e k‖ = 1 ∨ e k = 0)
    {T : H →L[ℂ] H} (hT : IsHSOp T) :
    ∑ k ∈ F, ‖T (e k)‖ ^ 2 ≤ hsOpNormSq T := by
  rw [← sum_sq_norm_apply_eq_hsOpNormSq_mul_proj F e horth hnorm T]
  calc hsOpNormSq (T * finiteOrthoProj F e)
      ≤ ‖finiteOrthoProj F e‖ ^ 2 * hsOpNormSq T := hsOpNormSq_mul_right_le hT _
    _ ≤ 1 ^ 2 * hsOpNormSq T :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_finiteOrthoProj_le_one F e horth hnorm) 2)
          (hsOpNormSq_nonneg T)
    _ = hsOpNormSq T := by ring

end HSOp

/-! ### 2. Reduced Density Operator `rhoA` and `sqrtRhoA` -/

section ReducedDensity

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-- Alice's reduced density operator `ρ_A = Ψ Ψ* : H_A →L[ℂ] H_A`, given by
`u ↦ Ψ (toDual (hsFlip Ψ (toDual u)))`. -/
def rhoA (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) : H_A →L[ℂ] H_A :=
  LinearMap.mkContinuous
    { toFun := fun u => Ψ (InnerProductSpace.toDual ℂ H_B (hsFlip Ψ (InnerProductSpace.toDual ℂ H_A u)))
      map_add' := fun u₁ u₂ => by simp [map_add]
      map_smul' := fun c u => by simp [map_smulₛₗ] }
    (‖Ψ‖ * ‖hsFlip Ψ‖)
    (fun u => by
      calc ‖Ψ (InnerProductSpace.toDual ℂ H_B (hsFlip Ψ (InnerProductSpace.toDual ℂ H_A u)))‖
          ≤ ‖Ψ‖ * ‖InnerProductSpace.toDual ℂ H_B (hsFlip Ψ (InnerProductSpace.toDual ℂ H_A u))‖ :=
            Ψ.le_opNorm _
        _ = ‖Ψ‖ * ‖hsFlip Ψ (InnerProductSpace.toDual ℂ H_A u)‖ := by
            rw [(InnerProductSpace.toDual ℂ H_B).norm_map]
        _ ≤ ‖Ψ‖ * (‖hsFlip Ψ‖ * ‖InnerProductSpace.toDual ℂ H_A u‖) := by
            gcongr; exact (hsFlip Ψ).le_opNorm _
        _ = ‖Ψ‖ * ‖hsFlip Ψ‖ * ‖u‖ := by
            rw [(InnerProductSpace.toDual ℂ H_A).norm_map]; ring)

lemma rhoA_apply (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) (u : H_A) :
    rhoA Ψ u = Ψ (InnerProductSpace.toDual ℂ H_B (hsFlip Ψ (InnerProductSpace.toDual ℂ H_A u))) := rfl

lemma inner_rhoA (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) (u v : H_A) :
    ⟪u, rhoA Ψ v⟫_ℂ =
      ⟪hsFlip Ψ (InnerProductSpace.toDual ℂ H_A v), hsFlip Ψ (InnerProductSpace.toDual ℂ H_A u)⟫_ℂ := by
  rw [rhoA_apply, ← inner_hsFlip_toDual]

lemma rhoA_selfAdjoint (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    ContinuousLinearMap.adjoint (rhoA Ψ) = rhoA Ψ := by
  ext v; apply ext_inner_left ℂ; intro u
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (rhoA Ψ u) v,
      inner_rhoA, inner_conj_symm, inner_rhoA]

lemma rhoA_pos (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) (u : H_A) :
    0 ≤ (⟪u, rhoA Ψ u⟫_ℂ).re := by
  rw [inner_rhoA, inner_self_re_eq_norm_sq]; exact sq_nonneg _

/-- Positive square root `D = √(ρ_A)` of Alice's reduced density operator. -/
def sqrtRhoA (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) : H_A →L[ℂ] H_A :=
  sqrtOp (rhoA Ψ)

lemma sqrtRhoA_sq (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    sqrtRhoA Ψ * sqrtRhoA Ψ = rhoA Ψ :=
  sqrtOp_mul_self (rhoA_selfAdjoint Ψ) (rhoA_pos Ψ)

lemma sqrtRhoA_selfAdjoint (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    ContinuousLinearMap.adjoint (sqrtRhoA Ψ) = sqrtRhoA Ψ :=
  sqrtOp_selfAdjoint (rhoA_selfAdjoint Ψ) (rhoA_pos Ψ)

lemma sqrtRhoA_pos (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) (u : H_A) :
    0 ≤ (⟪u, sqrtRhoA Ψ u⟫_ℂ).re :=
  sqrtOp_pos (rhoA_selfAdjoint Ψ) (rhoA_pos Ψ) u

lemma norm_sq_sqrtRhoA_apply (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) (u : H_A) :
    ‖sqrtRhoA Ψ u‖ ^ 2 = ‖hsFlip Ψ (InnerProductSpace.toDual ℂ H_A u)‖ ^ 2 := by
  have h1 : ⟪sqrtRhoA Ψ u, sqrtRhoA Ψ u⟫_ℂ = ⟪u, rhoA Ψ u⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, sqrtRhoA_selfAdjoint,
        ← mul_apply_eq_comp, sqrtRhoA_sq]
  rw [inner_rhoA] at h1
  have hre := congrArg Complex.re h1
  simpa only [inner_self_re_eq_norm_sq] using hre

lemma isHSOp_sqrtRhoA {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ) :
    IsHSOp (sqrtRhoA Ψ) := by
  unfold IsHSOp
  simp_rw [norm_sq_sqrtRhoA_apply]
  exact (isHilbertSchmidt_hsFlip_iff Ψ).mpr hΨ

lemma hsOpNormSq_sqrtRhoA (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsOpNormSq (sqrtRhoA Ψ) = hsNormSq Ψ := by
  rw [← hsNormSq_hsFlip]
  unfold hsOpNormSq hsNormSq
  simp_rw [norm_sq_sqrtRhoA_apply]

/-- Key Section-2 identity: `‖(M ⊗ I) Ψ‖_HS² = ‖M D‖_HS²` for every Alice operator `M`. -/
lemma hsNormSq_tensorAct_left_eq_hsOpNormSq (M : H_A →L[ℂ] H_A)
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsNormSq (tensorAct M (1 : H_B →L[ℂ] H_B) Ψ) = hsOpNormSq (M * sqrtRhoA Ψ) := by
  rw [← hsNormSq_hsFlip, hsFlip_tensorAct, ← hsOpNormSq_adjoint, adjoint_mul_eq, sqrtRhoA_selfAdjoint]
  unfold hsNormSq hsOpNormSq
  congr 1; ext i
  rw [mul_apply_eq_comp, norm_sq_sqrtRhoA_apply]
  have heq : tensorAct (1 : H_B →L[ℂ] H_B) M (hsFlip Ψ)
      (InnerProductSpace.toDual ℂ H_A (chosenHilbertBasis H_A i)) =
      hsFlip Ψ (InnerProductSpace.toDual ℂ H_A (ContinuousLinearMap.adjoint M (chosenHilbertBasis H_A i))) := by
    simp only [tensorAct, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, one_apply_eq_self, toDual_comp_eq_toDual_adjoint]
  rw [heq]

/-- Bipartite Bessel inequality for an orthogonal family on `H_B`. -/
lemma sum_sq_norm_state_apply_le_hsNormSq {ι : Type*} (F : Finset ι) (f : ι → H_B)
    (horth : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → ⟪f j, f k⟫_ℂ = 0)
    (hnorm : ∀ k ∈ F, ‖f k‖ = 1 ∨ f k = 0)
    {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ) :
    ∑ k ∈ F, ‖Ψ (InnerProductSpace.toDual ℂ H_B (f k))‖ ^ 2 ≤ hsNormSq Ψ := by
  set P := finiteOrthoProj F f
  have hPnorm := norm_finiteOrthoProj_le_one F f horth hnorm
  have hle : hsNormSq (tensorAct (1 : H_A →L[ℂ] H_A) P Ψ) ≤ hsNormSq Ψ := by
    have h1 : ‖(1 : H_A →L[ℂ] H_A)‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg (1 : H_A →L[ℂ] H_A))
        (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H_A)) 2
      simpa using this
    have hP2 : ‖P‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg P) hPnorm 2
      simpa using this
    have hprod : ‖(1 : H_A →L[ℂ] H_A)‖ ^ 2 * ‖P‖ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ‖(1 : H_A →L[ℂ] H_A)‖, sq_nonneg ‖P‖]
    calc hsNormSq (tensorAct (1 : H_A →L[ℂ] H_A) P Ψ)
        ≤ ‖(1 : H_A →L[ℂ] H_A)‖ ^ 2 * ‖P‖ ^ 2 * hsNormSq Ψ := hsNormSq_tensorAct_le _ _ hΨ
      _ ≤ 1 * hsNormSq Ψ := mul_le_mul_of_nonneg_right hprod (hsNormSq_nonneg Ψ)
      _ = hsNormSq Ψ := one_mul _
  have heq : hsNormSq (tensorAct (1 : H_A →L[ℂ] H_A) P Ψ) =
      ∑ k ∈ F, ‖Ψ (InnerProductSpace.toDual ℂ H_B (f k))‖ ^ 2 := by
    rw [← hsNormSq_hsFlip, hsFlip_tensorAct]
    unfold hsNormSq
    have hstep : ∀ i : (exists_hilbertBasis ℂ H_A).choose,
        ‖tensorAct P (1 : H_A →L[ℂ] H_A) (hsFlip Ψ)
          (InnerProductSpace.toDual ℂ H_A (chosenHilbertBasis H_A i))‖ ^ 2 =
        ∑ k ∈ F, ‖⟪chosenHilbertBasis H_A i, Ψ (InnerProductSpace.toDual ℂ H_B (f k))⟫_ℂ‖ ^ 2 := by
      intro i
      set v := hsFlip Ψ (InnerProductSpace.toDual ℂ H_A (chosenHilbertBasis H_A i))
      have hact : tensorAct P (1 : H_A →L[ℂ] H_A) (hsFlip Ψ)
          (InnerProductSpace.toDual ℂ H_A (chosenHilbertBasis H_A i)) = P v := rfl
      rw [hact]
      have hsq : ‖P v‖ ^ 2 = (⟪P v, P v⟫_ℂ).re := (inner_self_re_eq_norm_sq _).symm
      rw [hsq]
      have hproj : ⟪P v, P v⟫_ℂ = ⟪v, P v⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right P v (P v), finiteOrthoProj_selfAdjoint,
            ← mul_apply_eq_comp, finiteOrthoProj_idem F f horth hnorm]
      rw [hproj, finiteOrthoProj_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right]
      have h1 : (⟪f k, v⟫_ℂ * ⟪v, f k⟫_ℂ).re = ‖⟪f k, v⟫_ℂ‖ ^ 2 := by
        rw [← inner_conj_symm v (f k), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [h1]
      have h2 : ⟪f k, v⟫_ℂ = ⟪chosenHilbertBasis H_A i, Ψ (InnerProductSpace.toDual ℂ H_B (f k))⟫_ℂ :=
        inner_hsFlip_toDual Ψ (chosenHilbertBasis H_A i) (f k)
      rw [h2]
    simp_rw [hstep]
    have hsumm : ∀ k ∈ F, Summable fun i : (exists_hilbertBasis ℂ H_A).choose =>
        ‖⟪chosenHilbertBasis H_A i, Ψ (InnerProductSpace.toDual ℂ H_B (f k))⟫_ℂ‖ ^ 2 := fun k _ =>
      (hilbertBasis_hasSum_sq_norm_inner (chosenHilbertBasis H_A) _).summable
    rw [Summable.tsum_finsetSum hsumm]
    exact Finset.sum_congr rfl fun k _ =>
      (hilbertBasis_hasSum_sq_norm_inner (chosenHilbertBasis H_A) _).tsum_eq
  linarith

end ReducedDensity

/-! ### 3. Compact / Positive Hilbert–Schmidt Spectral Theorem -/

section PositiveHSSpectral

variable {H : Type uA} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every nonzero positive self-adjoint Hilbert–Schmidt operator attains its operator norm
at a unit eigenvector `T v = ‖T‖ • v`. -/
lemma exists_top_eigenvector_of_pos_hs {T : H →L[ℂ] H}
    (hTsa : ContinuousLinearMap.adjoint T = T)
    (hTpos : ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re)
    (hThs : IsHSOp T) (hTne : T ≠ 0) :
    ∃ v : H, ‖v‖ = 1 ∧ T v = (‖T‖ : ℂ) • v := by
  have hTnorm_pos : 0 < ‖T‖ := norm_pos_iff.mpr hTne
  -- Step 1: Almost-eigenvector sequence `u : ℕ → H` with `‖u n‖ = 1` and `⟪u n, T (u n)⟫.re → ‖T‖`.
  have hex_u : ∀ n : ℕ, ∃ x : H, ‖x‖ = 1 ∧ ‖T‖ - 1 / ((n : ℝ) + 1) < (⟪x, T x⟫_ℂ).re := by
    intro n
    by_contra hall
    push Not at hall
    set M := max (‖T‖ - 1 / ((n : ℝ) + 1)) 0
    have hquad : ∀ x : H, |(⟪x, T x⟫_ℂ).re| ≤ M * ‖x‖ ^ 2 := by
      intro x
      rw [abs_of_nonneg (hTpos x)]
      by_cases hx : x = 0
      · subst hx; simp
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set y := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hy : ‖y‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn),
            inv_mul_cancel₀ (ne_of_gt hxn)]
      have hle_y : (⟪y, T y⟫_ℂ).re ≤ M := le_trans (hall y hy) (le_max_left _ _)
      have hscale : (⟪y, T y⟫_ℂ).re = (‖x‖ ^ 2)⁻¹ * (⟪x, T x⟫_ℂ).re := by
        simp only [y, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, sq, mul_inv]
      rw [hscale] at hle_y
      have := mul_le_mul_of_nonneg_left hle_y (sq_nonneg ‖x‖)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos hxn)), one_mul] at this
      linarith
    have hnorm_le : ‖T‖ ≤ M := opNorm_le_of_selfAdjoint_quad hTsa (le_max_right _ _) hquad
    have hlt : M < ‖T‖ := max_lt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) hTnorm_pos
    linarith
  choose u hu_norm hu_ray using hex_u
  have hresid_sq : ∀ n : ℕ, ‖T (u n) - (‖T‖ : ℂ) • u n‖ ^ 2 ≤ 2 * ‖T‖ / ((n : ℝ) + 1) := by
    intro n
    have hexp : ‖T (u n) - (‖T‖ : ℂ) • u n‖ ^ 2 =
        ‖T (u n)‖ ^ 2 - 2 * ‖T‖ * (⟪u n, T (u n)⟫_ℂ).re + ‖T‖ ^ 2 := by
      have h1 := norm_sub_sq (𝕜 := ℂ) (T (u n)) ((‖T‖ : ℂ) • u n)
      have hsym : (⟪T (u n), (‖T‖ : ℂ) • u n⟫_ℂ).re = ‖T‖ * (⟪u n, T (u n)⟫_ℂ).re := by
        rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            ← inner_conj_symm, Complex.conj_re]
      have hn2 : ‖(‖T‖ : ℂ) • u n‖ = ‖T‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTnorm_pos, hu_norm n, mul_one]
      rw [h1, RCLike.re_to_complex, hsym, hn2]
      ring
    have hTu : ‖T (u n)‖ ^ 2 ≤ ‖T‖ ^ 2 := by
      have h1 := T.le_opNorm (u n)
      rw [hu_norm n, mul_one] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hray := hu_ray n
    rw [hexp]
    have hmul : 2 * ‖T‖ * (‖T‖ - 1 / ((n : ℝ) + 1)) ≤ 2 * ‖T‖ * (⟪u n, T (u n)⟫_ℂ).re :=
      mul_le_mul_of_nonneg_left (le_of_lt hray) (by positivity)
    linarith [show 2 * ‖T‖ * (‖T‖ - 1 / ((n : ℝ) + 1)) = 2 * ‖T‖ ^ 2 - 2 * ‖T‖ / ((n : ℝ) + 1) by ring]
  -- Step 2: Finite-rank projections `P_k` with `‖(1 - P_k) * T‖ < 1 / (k + 1)`.
  have hex_F : ∀ k : ℕ, ∃ F : Finset (exists_hilbertBasis ℂ H).choose,
      hsOpNormSq T - ∑ i ∈ F, ‖T (chosenHilbertBasis H i)‖ ^ 2 < (1 / ((k : ℝ) + 1)) ^ 2 := by
    intro k
    have hε : 0 < (1 / ((k : ℝ) + 1)) ^ 2 := by positivity
    by_contra hall
    push Not at hall
    have hle : hsOpNormSq T ≤ hsOpNormSq T - (1 / ((k : ℝ) + 1)) ^ 2 := by
      unfold hsOpNormSq at hall ⊢
      exact hThs.tsum_le_of_sum_le fun F => by linarith [hall F]
    linarith
  choose F hF_tail using hex_F
  let b := chosenHilbertBasis H
  let P : ℕ → (H →L[ℂ] H) := fun k => finiteOrthoProj (F k) b
  have hP_err : ∀ k : ℕ, ‖((1 : H →L[ℂ] H) - P k) * T‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    classical
    have hQsa : ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) - P k) = 1 - P k := by
      simp [P, map_sub, adjoint_one_eq, finiteOrthoProj_selfAdjoint]
    rw [← ContinuousLinearMap.adjoint.norm_map, adjoint_mul_eq, hTsa, hQsa]
    have hhs_Q : IsHSOp (T * ((1 : H →L[ℂ] H) - P k)) := isHSOp_mul_right hThs _
    have hhs_val : hsOpNormSq (T * ((1 : H →L[ℂ] H) - P k)) =
        hsOpNormSq T - ∑ i ∈ F k, ‖T (b i)‖ ^ 2 := by
      have hsplit : ∀ i : (exists_hilbertBasis ℂ H).choose,
          ‖(T * ((1 : H →L[ℂ] H) - P k)) (b i)‖ ^ 2 +
            (if i ∈ F k then ‖T (b i)‖ ^ 2 else 0) = ‖T (b i)‖ ^ 2 := by
        intro i
        by_cases hi : i ∈ F k
        · have hPi : P k (b i) = b i := by
            simp only [P, finiteOrthoProj_apply]
            rw [Finset.sum_eq_single i]
            · rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
            · intro j _ hji; rw [b.orthonormal.2 hji, zero_smul]
            · intro h; exact absurd hi h
          have h0 : (T * ((1 : H →L[ℂ] H) - P k)) (b i) = 0 := by
            rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, hPi, sub_self, map_zero]
          simp [hi, h0]
        · have hPi : P k (b i) = 0 := by
            simp only [P, finiteOrthoProj_apply]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            rw [b.orthonormal.2 hji, zero_smul]
          have hval : (T * ((1 : H →L[ℂ] H) - P k)) (b i) = T (b i) := by
            rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, hPi, sub_zero]
          simp [hi, hval]
      have hsum_F : Summable fun i : (exists_hilbertBasis ℂ H).choose =>
          if i ∈ F k then ‖T (b i)‖ ^ 2 else 0 :=
        summable_of_ne_finset_zero (s := F k) fun i hi => ite_eq_right hi
      have htsum_F : (∑' i : (exists_hilbertBasis ℂ H).choose,
          if i ∈ F k then ‖T (b i)‖ ^ 2 else 0) = ∑ i ∈ F k, ‖T (b i)‖ ^ 2 := by
        rw [tsum_eq_sum (s := F k) (fun i hi => ite_eq_right hi)]
        exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
      have hadd := hhs_Q.tsum_add hsum_F
      have hfun : (fun i => ‖(T * ((1 : H →L[ℂ] H) - P k)) (b i)‖ ^ 2 +
          if i ∈ F k then ‖T (b i)‖ ^ 2 else 0) = (fun i => ‖T (b i)‖ ^ 2) := funext hsplit
      rw [hfun] at hadd
      change (∑' i, ‖(T * ((1 : H →L[ℂ] H) - P k)) (b i)‖ ^ 2) =
          (∑' i, ‖T (b i)‖ ^ 2) - ∑ i ∈ F k, ‖T (b i)‖ ^ 2
      linarith [hadd, htsum_F]
    calc ‖T * ((1 : H →L[ℂ] H) - P k)‖
        ≤ Real.sqrt (hsOpNormSq (T * ((1 : H →L[ℂ] H) - P k))) := opNorm_le_hsOpNorm hhs_Q
      _ ≤ Real.sqrt ((1 / ((k : ℝ) + 1)) ^ 2) := Real.sqrt_le_sqrt (le_of_lt (by rw [hhs_val]; exact hF_tail k))
      _ = 1 / ((k : ℝ) + 1) := Real.sqrt_sq (by positivity)
  -- Step 3: Compactness of `P k (T (u n))` in the finite-dimensional span of `b '' F k`.
  have hex_sub : ∀ (k : ℕ) (α : ℕ → ℕ), StrictMono α →
      ∃ β : ℕ → ℕ, StrictMono β ∧ ∃ y : H,
        Filter.Tendsto (fun n => P k (T (u (α (β n))))) Filter.atTop (nhds y) := by
    intro k α _
    let V : Submodule ℂ H := Submodule.span ℂ (b '' (F k : Set _))
    have : FiniteDimensional ℂ V :=
      FiniteDimensional.span_of_finite ℂ ((F k).finite_toSet.image b)
    have hmem : ∀ n : ℕ, P k (T (u (α n))) ∈ V := fun n => by
      simp only [P, finiteOrthoProj_apply]
      exact Submodule.sum_mem V fun i hi =>
        Submodule.smul_mem V _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    let seqV : ℕ → V := fun n => ⟨P k (T (u (α n))), hmem n⟩
    have hball : ∀ n : ℕ, seqV n ∈ Metric.closedBall (0 : V) ‖T‖ := fun n => by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖P k (T (u (α n)))‖ ≤ ‖T‖
      have horth : ∀ j ∈ F k, ∀ l ∈ F k, j ≠ l → ⟪b j, b l⟫_ℂ = 0 := fun j _ l _ hjl =>
        b.orthonormal.2 hjl
      have hnorm : ∀ j ∈ F k, ‖b j‖ = 1 ∨ b j = 0 := fun j _ => Or.inl (b.orthonormal.1 j)
      calc ‖P k (T (u (α n)))‖ ≤ ‖P k‖ * ‖T (u (α n))‖ := (P k).le_opNorm _
        _ ≤ 1 * (‖T‖ * ‖u (α n)‖) := mul_le_mul (norm_finiteOrthoProj_le_one (F k) b horth hnorm)
            (T.le_opNorm _) (norm_nonneg _) zero_le_one
        _ = ‖T‖ := by rw [hu_norm (α n), mul_one, one_mul]
    obtain ⟨yV, _, β, hβ_mono, hβ_tend⟩ := (isCompact_closedBall (0 : V) ‖T‖).tendsto_subseq hball
    refine ⟨β, hβ_mono, yV.1, ?_⟩
    exact (continuous_subtype_val.tendsto yV).comp hβ_tend
  -- Step 4: Cantor diagonalization to get a single strictly increasing `diag` with `T (u (diag n))` Cauchy.
  let step : ∀ k : ℕ, { α : ℕ → ℕ // StrictMono α } → { α : ℕ → ℕ // StrictMono α } := fun k ⟨α, hα⟩ =>
    ⟨α ∘ (hex_sub k α hα).choose, hα.comp (hex_sub k α hα).choose_spec.1⟩
  let seq : ℕ → { α : ℕ → ℕ // StrictMono α } := Nat.rec ⟨id, strictMono_id⟩ step
  have hseq_tend : ∀ k : ℕ, ∃ y : H,
      Filter.Tendsto (fun n => P k (T (u ((seq (k + 1)).1 n)))) Filter.atTop (nhds y) := fun k =>
    (hex_sub k (seq k).1 (seq k).2).choose_spec.2
  have hseq_factor : ∀ k j : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ n, (seq (k + j)).1 n = (seq k).1 (φ n) := by
    intro k j
    induction j with
    | zero => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | succ j ih =>
      obtain ⟨φ, hφ_mono, hφ_eq⟩ := ih
      let β := (hex_sub (k + j) (seq (k + j)).1 (seq (k + j)).2).choose
      have hβ_mono := (hex_sub (k + j) (seq (k + j)).1 (seq (k + j)).2).choose_spec.1
      refine ⟨φ ∘ β, hφ_mono.comp hβ_mono, fun n => ?_⟩
      change (seq (k + j)).1 (β n) = (seq k).1 (φ (β n))
      exact hφ_eq (β n)
  let diag : ℕ → ℕ := fun m => (seq (m + 1)).1 m
  have hdiag_ge : ∀ m : ℕ, m ≤ diag m := fun m => (seq (m + 1)).2.id_le m
  have hcauchy : CauchySeq (fun m => T (u (diag m))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
    have hk_bound : 1 / ((k : ℝ) + 1) < ε / 3 := by
      have h1 : 3 / ε < (k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hε] at h1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      linarith
    obtain ⟨y, hy⟩ := hseq_tend k
    have hcauchy_k := hy.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy_k
    obtain ⟨N, hN⟩ := hcauchy_k (ε / 3) (by positivity)
    refine ⟨max k N, fun m hm n hn => ?_⟩
    have hm_k : k ≤ m := le_trans (le_max_left _ _) hm
    have hn_k : k ≤ n := le_trans (le_max_left _ _) hn
    have hm_N : N ≤ m := le_trans (le_max_right _ _) hm
    have hn_N : N ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨φm, hφm_mono, hφm_eq⟩ := hseq_factor (k + 1) (m - k)
    obtain ⟨φn, hφn_mono, hφn_eq⟩ := hseq_factor (k + 1) (n - k)
    have hdm : diag m = (seq (k + 1)).1 (φm m) := by
      have hidx : (k + 1) + (m - k) = m + 1 := by omega
      dsimp only [diag]; rw [← hidx, hφm_eq m]
    have hdn : diag n = (seq (k + 1)).1 (φn n) := by
      have hidx : (k + 1) + (n - k) = n + 1 := by omega
      dsimp only [diag]; rw [← hidx, hφn_eq n]
    have hmid : ‖P k (T (u (diag m))) - P k (T (u (diag n)))‖ < ε / 3 := by
      rw [hdm, hdn, ← dist_eq_norm]
      exact hN (φm m) (le_trans hm_N (hφm_mono.id_le m)) (φn n) (le_trans hn_N (hφn_mono.id_le n))
    have htail : ∀ j : ℕ, ‖T (u j) - P k (T (u j))‖ ≤ 1 / ((k : ℝ) + 1) := fun j => by
      have heq : T (u j) - P k (T (u j)) = (((1 : H →L[ℂ] H) - P k) * T) (u j) := by
        simp [mul_apply_eq_comp]
      rw [heq]
      calc ‖(((1 : H →L[ℂ] H) - P k) * T) (u j)‖
          ≤ ‖((1 : H →L[ℂ] H) - P k) * T‖ * ‖u j‖ := (((1 : H →L[ℂ] H) - P k) * T).le_opNorm _
        _ ≤ (1 / ((k : ℝ) + 1)) * 1 := by rw [hu_norm j]; gcongr; exact hP_err k
        _ = 1 / ((k : ℝ) + 1) := mul_one _
    rw [dist_eq_norm]
    have htri : T (u (diag m)) - T (u (diag n)) =
        (T (u (diag m)) - P k (T (u (diag m)))) +
        (P k (T (u (diag m))) - P k (T (u (diag n)))) -
        (T (u (diag n)) - P k (T (u (diag n)))) := by abel
    rw [htri]
    have h1 := norm_sub_le ((T (u (diag m)) - P k (T (u (diag m)))) +
      (P k (T (u (diag m))) - P k (T (u (diag n))))) (T (u (diag n)) - P k (T (u (diag n))))
    have h2 := norm_add_le (T (u (diag m)) - P k (T (u (diag m))))
      (P k (T (u (diag m))) - P k (T (u (diag n))))
    linarith [htail (diag m), htail (diag n)]
  -- Step 5: Limit `w = lim T (u (diag m))` gives unit top eigenvector `v = ‖T‖⁻¹ • w`!
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hresid_tend : Filter.Tendsto (fun m => T (u (diag m)) - (‖T‖ : ℂ) • u (diag m))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖T‖ / ε ^ 2)
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_zero_right]
    have h1 := hresid_sq (diag m)
    have hdm_ge : (N : ℝ) ≤ (diag m : ℝ) := by exact_mod_cast le_trans hm (hdiag_ge m)
    have hsq_lt : 2 * ‖T‖ / ((diag m : ℝ) + 1) < ε ^ 2 := by
      have hpos_den : 0 < (diag m : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos_den]
      have hgt : 2 * ‖T‖ < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN
      nlinarith [sq_pos_of_pos hε]
    have hsq_norm : ‖T (u (diag m)) - (‖T‖ : ℂ) • u (diag m)‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt h1 hsq_lt
    nlinarith [norm_nonneg (T (u (diag m)) - (‖T‖ : ℂ) • u (diag m))]
  have hu_tend : Filter.Tendsto (fun m => u (diag m)) Filter.atTop (nhds (((‖T‖⁻¹ : ℝ) : ℂ) • w)) := by
    have hsub := hw.sub hresid_tend
    have hsimp : (fun m => T (u (diag m)) - (T (u (diag m)) - (‖T‖ : ℂ) • u (diag m))) =
        (fun m => (‖T‖ : ℂ) • u (diag m)) := by ext m; abel
    rw [hsimp, sub_zero] at hsub
    have hsc := hsub.const_smul (((‖T‖⁻¹ : ℝ) : ℂ))
    have hsimp2 : (fun m => ((‖T‖⁻¹ : ℝ) : ℂ) • (‖T‖ : ℂ) • u (diag m)) = fun m => u (diag m) := by
      ext m
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hTnorm_pos), Complex.ofReal_one, one_smul]
    rwa [hsimp2] at hsc
  set v : H := ((‖T‖⁻¹ : ℝ) : ℂ) • w
  have hv_norm : ‖v‖ = 1 := by
    have h1 := hu_tend.norm
    have hfun : (fun m => ‖u (diag m)‖) = fun _ => (1 : ℝ) := funext fun m => hu_norm (diag m)
    rw [hfun] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hTv : T v = (‖T‖ : ℂ) • v := by
    have h1 : Filter.Tendsto (fun m => T (u (diag m))) Filter.atTop (nhds (T v)) :=
      (T.continuous.tendsto v).comp hu_tend
    have hTvw : T v = w := tendsto_nhds_unique h1 hw
    rw [hTvw]
    simp only [v, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hTnorm_pos),
      Complex.ofReal_one, one_smul]
  exact ⟨v, hv_norm, hTv⟩

/-- Spectral decomposition structure for a positive self-adjoint Hilbert–Schmidt operator `T`. -/
structure PosHSSpectral (T : H →L[ℂ] H) where
  s : ℕ → ℝ
  e : ℕ → H
  s_nonneg : ∀ k, 0 ≤ s k
  s_antitone : Antitone s
  e_zero_of_s_zero : ∀ k, s k = 0 → e k = 0
  e_norm_of_s_pos : ∀ k, 0 < s k → ‖e k‖ = 1
  e_orth : ∀ j k, j ≠ k → ⟪e j, e k⟫_ℂ = 0
  T_apply_e : ∀ k, T (e k) = (s k : ℂ) • e k
  T_ker_of_orth : ∀ x, (∀ k, ⟪e k, x⟫_ℂ = 0) → T x = 0
  s_sq_summable : Summable fun k => (s k) ^ 2
  hsOpNormSq_eq : hsOpNormSq T = ∑' k, (s k) ^ 2
  hasSum_apply : ∀ x, HasSum (fun k => ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) (T x)

/-- Inductive rank-1 deflation step state. -/
structure DeflationState (H : Type uA)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  R : H →L[ℂ] H
  hsa : ContinuousLinearMap.adjoint R = R
  hpos : ∀ x, 0 ≤ (⟪x, R x⟫_ℂ).re
  hhs : IsHSOp R

lemma deflate_step (st : DeflationState H) :
    ∃ (s : ℝ) (v : H) (st' : DeflationState H),
      s = ‖st.R‖ ∧
      (st.R = 0 → v = 0) ∧
      (st.R ≠ 0 → ‖v‖ = 1) ∧
      st.R v = (s : ℂ) • v ∧
      st'.R = st.R - (s : ℂ) • rankOneOp v v ∧
      ‖st'.R‖ ≤ ‖st.R‖ ∧
      st'.R v = 0 ∧
      (∀ u, ⟪v, u⟫_ℂ = 0 → st'.R u = st.R u) ∧
      (∀ u, st.R u = 0 → ⟪v, u⟫_ℂ = 0 ∧ st'.R u = 0) ∧
      hsOpNormSq st.R = s ^ 2 + hsOpNormSq st'.R := by
  by_cases h0 : st.R = 0
  · refine ⟨0, 0, st, by simp [h0], fun _ => rfl, fun h => absurd h0 h, by simp [h0],
      by simp [h0], le_rfl, by simp [h0], fun _ _ => rfl, fun _ _ => ⟨by simp, by simp [h0]⟩,
      by simp [h0, hsOpNormSq_zero]⟩
  · obtain ⟨v, hv_norm, hRv⟩ := exists_top_eigenvector_of_pos_hs st.hsa st.hpos st.hhs h0
    set s := ‖st.R‖
    have hs_pos : 0 < s := norm_pos_iff.mpr h0
    set P := rankOneOp v v
    have hPsa : ContinuousLinearMap.adjoint P = P := rankOneOp_adjoint v v
    have hPid : P * P = P := by
      ext x
      simp only [P, mul_apply_eq_comp, rankOneOp_apply, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hv_norm, RCLike.ofReal_one, one_pow, mul_one]
    have hRP : st.R * P = (s : ℂ) • P := by
      ext x
      simp only [P, mul_apply_eq_comp, smul_apply, rankOneOp_apply, map_smul, hRv, smul_smul,
        mul_comm]
    have hPR : P * st.R = (s : ℂ) • P := by
      have h := congrArg ContinuousLinearMap.adjoint hRP
      rw [adjoint_mul_eq, hPsa, st.hsa, map_smulₛₗ, Complex.conj_ofReal, hPsa] at h
      exact h
    set R' := st.R - (s : ℂ) • P
    have hR'eq : R' = st.R * ((1 : H →L[ℂ] H) - P) := by
      rw [mul_sub, mul_one, hRP]
    have hR'eq2 : R' = ((1 : H →L[ℂ] H) - P) * st.R * ((1 : H →L[ℂ] H) - P) := by
      rw [sub_mul, one_mul, hPR, mul_sub, mul_one, sub_mul, hRP, smul_mul_assoc, hPid]
      ext x; simp only [R', sub_apply, smul_apply]; abel
    have hR'sa : ContinuousLinearMap.adjoint R' = R' := by
      simp only [R', map_sub, map_smulₛₗ, Complex.conj_ofReal, st.hsa, hPsa]
    have hR'pos : ∀ x, 0 ≤ (⟪x, R' x⟫_ℂ).re := fun x => by
      have hQsa : ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) - P) = 1 - P := by
        simp [map_sub, adjoint_one_eq, hPsa]
      have h1 : ⟪x, R' x⟫_ℂ = ⟪((1 : H →L[ℂ] H) - P) x, st.R (((1 : H →L[ℂ] H) - P) x)⟫_ℂ := by
        rw [hR'eq2, mul_apply_eq_comp, mul_apply_eq_comp,
            ← ContinuousLinearMap.adjoint_inner_left ((1 : H →L[ℂ] H) - P), hQsa]
      rw [h1]; exact st.hpos _
    have hR'hs : IsHSOp R' := isHSOp_sub st.hhs (isHSOp_smul _ (isHSOp_rankOneOp v v))
    have hQnorm : ‖(1 : H →L[ℂ] H) - P‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x; rw [one_mul]
      have h1 : ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 := by
        have horth : ⟪P x, x - P x⟫_ℂ = 0 := by
          rw [inner_sub_right]
          have hPP : ⟪P x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by
            calc ⟪P x, P x⟫_ℂ = ⟪(ContinuousLinearMap.adjoint P * P) x, x⟫_ℂ := by
                    rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left]
              _ = ⟪P x, x⟫_ℂ := by rw [hPsa, hPid]
          rw [hPP, sub_self]
        have h := norm_add_sq (𝕜 := ℂ) (P x) (x - P x)
        rw [show P x + (x - P x) = x by abel, horth] at h
        simp at h; linarith
      have hsq : ‖((1 : H →L[ℂ] H) - P) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        change ‖x - P x‖ ^ 2 ≤ ‖x‖ ^ 2; linarith [sq_nonneg ‖P x‖]
      nlinarith [norm_nonneg (((1 : H →L[ℂ] H) - P) x), norm_nonneg x]
    have hR'norm : ‖R'‖ ≤ s := by
      rw [hR'eq]
      calc ‖st.R * ((1 : H →L[ℂ] H) - P)‖ ≤ ‖st.R‖ * ‖(1 : H →L[ℂ] H) - P‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ s * 1 := mul_le_mul_of_nonneg_left hQnorm (le_of_lt hs_pos)
        _ = s := mul_one _
    have hR'v : R' v = 0 := by
      simp only [R', P, sub_apply, smul_apply, rankOneOp_apply, hRv,
        inner_self_eq_norm_sq_to_K, hv_norm, RCLike.ofReal_one, one_pow, one_smul, sub_self]
    have hR'orth : ∀ u, ⟪v, u⟫_ℂ = 0 → R' u = st.R u := fun u hu => by
      simp [R', P, rankOneOp_apply, hu]
    have hR'ker : ∀ u, st.R u = 0 → ⟪v, u⟫_ℂ = 0 ∧ R' u = 0 := fun u hu => by
      have hvu : ⟪v, u⟫_ℂ = 0 := by
        have h1 : (s : ℂ) * ⟪v, u⟫_ℂ = 0 := by
          have : ⟪(s : ℂ) • v, u⟫_ℂ = 0 := by
            rw [← hRv, ← ContinuousLinearMap.adjoint_inner_right st.R v u, st.hsa, hu, inner_zero_right]
          rw [inner_smul_left, Complex.conj_ofReal] at this
          exact this
        exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos))
      exact ⟨hvu, by rw [hR'orth u hvu, hu]⟩
    have hhs_eq : hsOpNormSq st.R = s ^ 2 + hsOpNormSq R' := by
      have hadd : st.R = (s : ℂ) • P + R' := by simp [R']
      have horth_hs : hsOpInner ((s : ℂ) • P) R' = 0 := by
        unfold hsOpInner
        have hfun : (fun i : (exists_hilbertBasis ℂ H).choose =>
            ⟪((s : ℂ) • P) (chosenHilbertBasis H i), R' (chosenHilbertBasis H i)⟫_ℂ) = fun _ => 0 := by
          ext i
          have h0' : ⟪v, R' (chosenHilbertBasis H i)⟫_ℂ = 0 := by
            rw [← ContinuousLinearMap.adjoint_inner_left, hR'sa, hR'v, inner_zero_left]
          simp only [smul_apply, P, rankOneOp_apply, inner_smul_left, h0', mul_zero]
        rw [hfun, tsum_zero]
      rw [hadd, hsOpNormSq_add (isHSOp_smul _ (isHSOp_rankOneOp v v)) hR'hs, horth_hs]
      simp only [Complex.zero_re, mul_zero, add_zero, hsOpNormSq_smul, hsOpNormSq_rankOneOp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos, hv_norm, one_pow, mul_one]
    exact ⟨s, v, ⟨R', hR'sa, hR'pos, hR'hs⟩, rfl, fun h => absurd h h0, fun _ => hv_norm,
      hRv, rfl, hR'norm, hR'v, hR'orth, hR'ker, hhs_eq⟩

/-- Full positive Hilbert–Schmidt spectral decomposition by inductive deflation. -/
def hsPosSpectral {T : H →L[ℂ] H}
    (hTsa : ContinuousLinearMap.adjoint T = T)
    (hTpos : ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re)
    (hThs : IsHSOp T) : PosHSSpectral T := by
  let next : DeflationState H → DeflationState H := fun st =>
    (deflate_step st).choose_spec.choose_spec.choose
  let stSeq : ℕ → DeflationState H := Nat.rec ⟨T, hTsa, hTpos, hThs⟩ (fun _ st => next st)
  let s : ℕ → ℝ := fun k => (deflate_step (stSeq k)).choose
  let e : ℕ → H := fun k => (deflate_step (stSeq k)).choose_spec.choose
  have hspec : ∀ k,
      s k = ‖(stSeq k).R‖ ∧
      ((stSeq k).R = 0 → e k = 0) ∧
      ((stSeq k).R ≠ 0 → ‖e k‖ = 1) ∧
      (stSeq k).R (e k) = (s k : ℂ) • e k ∧
      (stSeq (k + 1)).R = (stSeq k).R - (s k : ℂ) • rankOneOp (e k) (e k) ∧
      ‖(stSeq (k + 1)).R‖ ≤ ‖(stSeq k).R‖ ∧
      (stSeq (k + 1)).R (e k) = 0 ∧
      (∀ u, ⟪e k, u⟫_ℂ = 0 → (stSeq (k + 1)).R u = (stSeq k).R u) ∧
      (∀ u, (stSeq k).R u = 0 → ⟪e k, u⟫_ℂ = 0 ∧ (stSeq (k + 1)).R u = 0) ∧
      hsOpNormSq (stSeq k).R = (s k) ^ 2 + hsOpNormSq (stSeq (k + 1)).R := fun k =>
    (deflate_step (stSeq k)).choose_spec.choose_spec.choose_spec
  have hs_nn : ∀ k, 0 ≤ s k := fun k => by rw [(hspec k).1]; exact norm_nonneg _
  have hs_anti : Antitone s := antitone_nat_of_succ_le fun k => by
    rw [(hspec k).1, (hspec (k + 1)).1]; exact (hspec k).2.2.2.2.2.1
  have he_zero : ∀ k, s k = 0 → e k = 0 := fun k hk => by
    rw [(hspec k).1, norm_eq_zero] at hk; exact (hspec k).2.1 hk
  have he_norm : ∀ k, 0 < s k → ‖e k‖ = 1 := fun k hk => by
    rw [(hspec k).1, norm_pos_iff] at hk; exact (hspec k).2.2.1 hk
  have hker_step : ∀ j k, j < k → ⟪e k, e j⟫_ℂ = 0 ∧ (stSeq k).R (e j) = 0 := by
    intro j k hjk
    have hR : ∀ m, j < m → (stSeq m).R (e j) = 0 := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro hm
        by_cases hjm : j = m
        · subst hjm; exact (hspec j).2.2.2.2.2.2.1
        · exact ((hspec m).2.2.2.2.2.2.2.2.1 (e j) (ih (by omega))).2
    exact ⟨((hspec k).2.2.2.2.2.2.2.2.1 (e j) (hR k hjk)).1, hR k hjk⟩
  have he_orth : ∀ j k, j ≠ k → ⟪e j, e k⟫_ℂ = 0 := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [← inner_conj_symm, (hker_step j k hlt).1, map_zero]
    · exact (hker_step k j hgt).1
  have hTe : ∀ k, T (e k) = (s k : ℂ) • e k := by
    intro k
    have hback : ∀ m, m ≤ k → (stSeq m).R (e k) = (stSeq k).R (e k) := by
      intro m hm
      induction m with
      | zero =>
        have hup : ∀ n, n ≤ k → (stSeq 0).R (e k) = (stSeq n).R (e k) := by
          intro n
          induction n with
          | zero => intro _; rfl
          | succ n ihn =>
            intro hn
            rw [ihn (by omega)]
            exact ((hspec n).2.2.2.2.2.2.2.1 (e k) (he_orth n k (by omega))).symm
        exact hup k le_rfl
      | succ m _ =>
        have hup : ∀ n, n ≤ k → (stSeq 0).R (e k) = (stSeq n).R (e k) := by
          intro n
          induction n with
          | zero => intro _; rfl
          | succ n ihn =>
            intro hn
            rw [ihn (by omega)]
            exact ((hspec n).2.2.2.2.2.2.2.1 (e k) (he_orth n k (by omega))).symm
        exact (hup (m + 1) hm).symm.trans (hup k le_rfl)
    exact (hback 0 (Nat.zero_le k)).trans (hspec k).2.2.2.1
  have hsum_tail : ∀ N : ℕ, hsOpNormSq T = (∑ k ∈ Finset.range N, (s k) ^ 2) + hsOpNormSq (stSeq N).R := by
    intro N
    induction N with
    | zero => simp [stSeq]
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc, ← (hspec N).2.2.2.2.2.2.2.2.2]
      exact ih
  have hs_summ : Summable fun k => (s k) ^ 2 := by
    refine summable_of_sum_range_le (fun _ => sq_nonneg _) (c := hsOpNormSq T) fun N => ?_
    linarith [hsum_tail N, hsOpNormSq_nonneg (stSeq N).R]
  have hs_tend0 : Filter.Tendsto s Filter.atTop (nhds 0) := by
    have hsq0 := hs_summ.tendsto_atTop_zero
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k => Real.sqrt_sq (hs_nn k)
  have hR_decomp : ∀ N : ℕ, T = (∑ k ∈ Finset.range N, (s k : ℂ) • rankOneOp (e k) (e k)) + (stSeq N).R := by
    intro N
    induction N with
    | zero => simp [stSeq]
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc, (hspec N).2.2.2.2.1]
      rw [show (s N : ℂ) • rankOneOp (e N) (e N) + ((stSeq N).R - (s N : ℂ) • rankOneOp (e N) (e N)) = (stSeq N).R by abel]
      exact ih
  have hT_ker : ∀ x, (∀ k, ⟪e k, x⟫_ℂ = 0) → T x = 0 := by
    intro x hx
    have hle : ∀ N : ℕ, ‖T x‖ ≤ s N * ‖x‖ := fun N => by
      have h1 : T x = (stSeq N).R x := by
        have hd := congrArg (fun A : H →L[ℂ] H => A x) (hR_decomp N)
        have hzero : (∑ k ∈ Finset.range N, (s k : ℂ) • rankOneOp (e k) (e k)) x = 0 := by
          rw [sum_apply]
          exact Finset.sum_eq_zero fun k _ => by simp [rankOneOp_apply, hx k]
        rw [add_apply, hzero, zero_add] at hd
        exact hd
      rw [h1, (hspec N).1]
      exact (stSeq N).R.le_opNorm x
    have h0 : ‖T x‖ ≤ 0 := by
      have hge := ge_of_tendsto (hs_tend0.mul_const ‖x‖) (Filter.Eventually.of_forall hle)
      rwa [zero_mul] at hge
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
  have hhasSum : ∀ x, HasSum (fun k => ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) (T x) := by
    intro x
    -- First show norm-convergence of partial sums over `Finset.range N`:
    have hrange : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k)
        Filter.atTop (nhds (T x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htend : Filter.Tendsto (fun N => s N * ‖x‖) Filter.atTop (nhds 0) := by
        simpa using hs_tend0.mul_const ‖x‖
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp htend ε hε
      refine ⟨N0, fun N hN => ?_⟩
      rw [dist_eq_norm]
      have hdiff : (∑ k ∈ Finset.range N, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) - T x = -((stSeq N).R x) := by
        have hd := congrArg (fun A : H →L[ℂ] H => A x) (hR_decomp N)
        simp only [add_apply, sum_apply, smul_apply, rankOneOp_apply,
          smul_smul] at hd
        rw [hd]; abel
      rw [hdiff, norm_neg]
      have h1 : ‖(stSeq N).R x‖ ≤ s N * ‖x‖ := by rw [(hspec N).1]; exact (stSeq N).R.le_opNorm x
      have h2 := hN0 N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hs_nn N) (norm_nonneg x))] at h2
      linarith
    -- Unconditional `HasSum` follows from unconditional summability of orthogonal terms!
    have hsq_summ : Summable fun k => ‖((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) (hs_summ.mul_right (‖x‖ ^ 2))
      by_cases hk : s k = 0
      · simp [hk]
      · have hkpos : 0 < s k := lt_of_le_of_ne (hs_nn k) (Ne.symm hk)
        have h1 : ‖((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k‖ ≤ s k * ‖x‖ := by
          rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkpos,
              he_norm k hkpos, mul_one]
          have hcs := norm_inner_le_norm (𝕜 := ℂ) (e k) x
          rw [he_norm k hkpos, one_mul] at hcs
          exact mul_le_mul_of_nonneg_left hcs (le_of_lt hkpos)
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    -- Prove unconditional `HasSum` directly from `hsq_summ` + orthogonality + `hrange`!
    have hUncond : Summable fun k => ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k := by
      -- Use `summable_iff_cauchySeq_finset`, `Metric.cauchySeq_iff` and Pythagoras for finite orthogonal sums.
      rw [summable_iff_cauchySeq_finset]
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hsq_c := summable_iff_cauchySeq_finset.mp hsq_summ
      rw [Metric.cauchySeq_iff] at hsq_c
      obtain ⟨F0, hF0⟩ := hsq_c (ε ^ 2 / 4) (by positivity)
      refine ⟨F0, fun A hA B hB => ?_⟩
      -- Orthogonal difference: `‖∑_A - ∑_B‖² = ∑_{A \ B} ‖·‖² + ∑_{B \ A} ‖·‖²`
      have horth_sum : ∀ (S : Finset ℕ),
          ‖∑ k ∈ S, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k‖ ^ 2 =
            ∑ k ∈ S, ‖((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k‖ ^ 2 := by
        intro S
        have h1 : ⟪∑ k ∈ S, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k,
            ∑ k ∈ S, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k⟫_ℂ =
            ∑ k ∈ S, ⟪((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k⟫_ℂ := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [inner_sum, Finset.sum_eq_single j]
          · intro k _ hkj; simp [inner_smul_left, inner_smul_right, he_orth j k hkj.symm]
          · intro h; exact absurd hj h
        have hre := congrArg Complex.re h1
        rw [Complex.re_sum] at hre
        simpa only [inner_self_re_eq_norm_sq] using hre
      have hA_split : (∑ k ∈ A, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) -
          (∑ k ∈ F0, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) =
          ∑ k ∈ A \ F0, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k := by
        rw [← Finset.sum_sdiff hA]; abel
      have hB_split : (∑ k ∈ B, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) -
          (∑ k ∈ F0, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) =
          ∑ k ∈ B \ F0, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k := by
        rw [← Finset.sum_sdiff hB]; abel
      have hAF : ‖(∑ k ∈ A, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) -
          (∑ k ∈ F0, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k)‖ < ε / 2 := by
        rw [hA_split]
        have hsq := horth_sum (A \ F0)
        have hlt := hF0 A hA F0 le_rfl
        rw [Real.dist_eq, ← Finset.sum_sdiff hA, add_sub_cancel_right,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hlt
        nlinarith [norm_nonneg (∑ k ∈ A \ F0, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k)]
      have hBF : ‖(∑ k ∈ B, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) -
          (∑ k ∈ F0, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k)‖ < ε / 2 := by
        rw [hB_split]
        have hsq := horth_sum (B \ F0)
        have hlt := hF0 B hB F0 le_rfl
        rw [Real.dist_eq, ← Finset.sum_sdiff hB, add_sub_cancel_right,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hlt
        nlinarith [norm_nonneg (∑ k ∈ B \ F0, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k)]
      calc dist (∑ k ∈ A, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) (∑ k ∈ B, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k)
          ≤ dist (∑ k ∈ A, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) (∑ k ∈ F0, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) +
            dist (∑ k ∈ F0, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) (∑ k ∈ B, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by rw [dist_comm (∑ k ∈ F0, _), dist_eq_norm, dist_eq_norm]; linarith
        _ = ε := by ring
    have heq_lim : (∑' k, ((s k : ℂ) * ⟪e k, x⟫_ℂ) • e k) = T x :=
      tendsto_nhds_unique hUncond.hasSum.tendsto_sum_nat hrange
    rw [← heq_lim]
    exact hUncond.hasSum
  have hhs_eq : hsOpNormSq T = ∑' k, (s k) ^ 2 := by
    -- Compute `hsOpNormSq T` via `‖T (b i)‖² = ∑' k, (s k)² ‖⟪e k, b i⟫‖²` + Tonelli!
    have hnorm_b : ∀ i : (exists_hilbertBasis ℂ H).choose,
        ENNReal.ofReal (‖T (chosenHilbertBasis H i)‖ ^ 2) =
          ∑' k : ℕ, ENNReal.ofReal ((s k) ^ 2 * ‖⟪e k, chosenHilbertBasis H i⟫_ℂ‖ ^ 2) := by
      intro i
      set x := chosenHilbertBasis H i
      have hhs_x := hhasSum x
      have hinner_x : HasSum (fun k => (s k) ^ 2 * ‖⟪e k, x⟫_ℂ‖ ^ 2) (‖T x‖ ^ 2) := by
        have hc := (Continuous.inner (𝕜 := ℂ) (continuous_const (y := T x)) continuous_id).tendsto (T x) |>.comp hhs_x
        have hre := Complex.continuous_re.tendsto _ |>.comp hc
        simp only [id_eq, inner_self_re_eq_norm_sq] at hre
        refine hre.congr fun F => ?_
        dsimp only [Function.comp_apply]
        rw [inner_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [inner_smul_right]
        have hTe_k : ⟪T x, e k⟫_ℂ = (s k : ℂ) * ⟪x, e k⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right T x (e k), hTsa, hTe k, inner_smul_right]
        rw [hTe_k]
        have hprod : ((s k : ℂ) * ⟪e k, x⟫_ℂ) * ((s k : ℂ) * ⟪x, e k⟫_ℂ) =
            (((s k) ^ 2 * ‖⟪e k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          have hconj : ⟪e k, x⟫_ℂ * ⟪x, e k⟫_ℂ = ((‖⟪e k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
            rw [← inner_conj_symm x (e k), Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc ((s k : ℂ) * ⟪e k, x⟫_ℂ) * ((s k : ℂ) * ⟪x, e k⟫_ℂ)
              = ((s k : ℂ) * (s k : ℂ)) * (⟪e k, x⟫_ℂ * ⟪x, e k⟫_ℂ) := by ring
            _ = (((s k) ^ 2 : ℝ) : ℂ) * ((‖⟪e k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
                rw [hconj]; push_cast; ring
            _ = _ := by rw [Complex.ofReal_mul]
        rw [hprod, Complex.ofReal_re]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hinner_x.summable, hinner_x.tsum_eq]
    have henn : ENNReal.ofReal (hsOpNormSq T) = ENNReal.ofReal (∑' k, (s k) ^ 2) := by
      calc ENNReal.ofReal (hsOpNormSq T)
          = ∑' i, ENNReal.ofReal (‖T (chosenHilbertBasis H i)‖ ^ 2) :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hThs
        _ = ∑' i, ∑' k : ℕ, ENNReal.ofReal ((s k) ^ 2 * ‖⟪e k, chosenHilbertBasis H i⟫_ℂ‖ ^ 2) := by
            congr 1; ext i; exact hnorm_b i
        _ = ∑' k : ℕ, ∑' i, ENNReal.ofReal ((s k) ^ 2 * ‖⟪e k, chosenHilbertBasis H i⟫_ℂ‖ ^ 2) :=
            ENNReal.tsum_comm
        _ = ∑' k : ℕ, ENNReal.ofReal ((s k) ^ 2) := by
            congr 1; ext k
            by_cases hk : s k = 0
            · simp [hk]
            · have hkpos : 0 < s k := lt_of_le_of_ne (hs_nn k) (Ne.symm hk)
              have hparse := hilbertBasis_hasSum_sq_norm_inner (chosenHilbertBasis H) (e k)
              have hmul : HasSum (fun i => (s k) ^ 2 * ‖⟪e k, chosenHilbertBasis H i⟫_ℂ‖ ^ 2) ((s k) ^ 2) := by
                have h1 := hparse.mul_left ((s k) ^ 2)
                rw [he_norm k hkpos, one_pow, mul_one] at h1
                refine h1.congr_fun fun i => ?_
                rw [← inner_conj_symm (chosenHilbertBasis H i) (e k), RCLike.norm_conj]
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hmul.summable, hmul.tsum_eq]
        _ = ENNReal.ofReal (∑' k, (s k) ^ 2) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs_summ).symm
    exact (ENNReal.ofReal_eq_ofReal_iff (hsOpNormSq_nonneg T) (tsum_nonneg fun _ => sq_nonneg _)).mp henn
  exact ⟨s, e, hs_nn, hs_anti, he_zero, he_norm, he_orth, hTe, hT_ker, hs_summ, hhs_eq, hhasSum⟩

end PositiveHSSpectral

/-! ### 4. Schmidt Decomposition and Commutator Bound (1) -/

section SchmidtAndCommutator

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-- Schmidt decomposition of a Hilbert–Schmidt bipartite state `Ψ : StrongDual ℂ H_B →L[ℂ] H_A`. -/
structure SchmidtDecomp (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) where
  s : ℕ → ℝ
  e : ℕ → H_A
  f : ℕ → H_B
  s_nonneg : ∀ k, 0 ≤ s k
  s_antitone : Antitone s
  e_zero_of_s_zero : ∀ k, s k = 0 → e k = 0
  f_zero_of_s_zero : ∀ k, s k = 0 → f k = 0
  e_norm_of_s_pos : ∀ k, 0 < s k → ‖e k‖ = 1
  f_norm_of_s_pos : ∀ k, 0 < s k → ‖f k‖ = 1
  e_orth : ∀ j k, j ≠ k → ⟪e j, e k⟫_ℂ = 0
  f_orth : ∀ j k, j ≠ k → ⟪f j, f k⟫_ℂ = 0
  D_apply_e : ∀ k, sqrtRhoA Ψ (e k) = (s k : ℂ) • e k
  D_ker_of_orth : ∀ x, (∀ k, ⟪e k, x⟫_ℂ = 0) → sqrtRhoA Ψ x = 0
  psi_apply_f : ∀ k, Ψ (InnerProductSpace.toDual ℂ H_B (f k)) = (s k : ℂ) • e k
  hsFlip_apply_e : ∀ k, hsFlip Ψ (InnerProductSpace.toDual ℂ H_A (e k)) = (s k : ℂ) • f k
  s_sq_summable : Summable fun k => (s k) ^ 2
  hsNormSq_eq : hsNormSq Ψ = ∑' k, (s k) ^ 2
  psi_inner_e_toDual : ∀ k (w : H_B),
    ⟪e k, Ψ (InnerProductSpace.toDual ℂ H_B w)⟫_ℂ = (s k : ℂ) * ⟪w, f k⟫_ℂ
  psi_orth_range : ∀ (x : H_A) (w : H_B),
    (∀ k, ⟪e k, x⟫_ℂ = 0) → ⟪x, Ψ (InnerProductSpace.toDual ℂ H_B w)⟫_ℂ = 0

/-- Construct the Schmidt decomposition of any Hilbert–Schmidt bipartite state `Ψ`. -/
def schmidtDecomp {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ) :
    SchmidtDecomp Ψ := by
  let sp := hsPosSpectral (sqrtRhoA_selfAdjoint Ψ) (sqrtRhoA_pos Ψ) (isHSOp_sqrtRhoA hΨ)
  let f : ℕ → H_B := fun k =>
    if sp.s k = 0 then 0 else (((sp.s k)⁻¹ : ℝ) : ℂ) • hsFlip Ψ (InnerProductSpace.toDual ℂ H_A (sp.e k))
  have hf_zero : ∀ k, sp.s k = 0 → f k = 0 := fun k hk => by simp [f, hk]
  have hf_inner : ∀ j k, ⟪f j, f k⟫_ℂ = if j = k ∧ 0 < sp.s k then 1 else 0 := by
    intro j k
    by_cases hj : sp.s j = 0
    · simp only [f, hj, ↓reduceIte, inner_zero_left]
      symm
      rw [ite_eq_right_iff]
      rintro ⟨rfl, hpos⟩
      exact absurd hj (ne_of_gt hpos)
    by_cases hk : sp.s k = 0
    · simp [f, hk]
    have hj_pos : 0 < sp.s j := lt_of_le_of_ne (sp.s_nonneg j) (Ne.symm hj)
    have hk_pos : 0 < sp.s k := lt_of_le_of_ne (sp.s_nonneg k) (Ne.symm hk)
    simp only [f, hj, hk, ↓reduceIte, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hflip_in : ⟪hsFlip Ψ (InnerProductSpace.toDual ℂ H_A (sp.e j)),
        hsFlip Ψ (InnerProductSpace.toDual ℂ H_A (sp.e k))⟫_ℂ =
        ⟪sp.e k, rhoA Ψ (sp.e j)⟫_ℂ := (inner_rhoA Ψ (sp.e k) (sp.e j)).symm
    have hrho_j : rhoA Ψ (sp.e j) = (((sp.s j) ^ 2 : ℝ) : ℂ) • sp.e j := by
      rw [← sqrtRhoA_sq Ψ, mul_apply_eq_comp, sp.T_apply_e j, map_smul, sp.T_apply_e j,
          smul_smul, ← Complex.ofReal_mul, ← sq]
    rw [hflip_in, hrho_j, inner_smul_right]
    by_cases hjk : j = k
    · subst hjk
      simp only [true_and, hk_pos, ↓reduceIte, inner_self_eq_norm_sq_to_K, sp.e_norm_of_s_pos j hj_pos,
        RCLike.ofReal_one, one_pow, mul_one]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have : (sp.s j)⁻¹ * (sp.s j)⁻¹ * (sp.s j) ^ 2 = 1 := by field_simp [ne_of_gt hj_pos]
      rw [this, Complex.ofReal_one]
    · simp only [hjk, false_and, ↓reduceIte, sp.e_orth k j (Ne.symm hjk), mul_zero]
  have hf_norm : ∀ k, 0 < sp.s k → ‖f k‖ = 1 := fun k hk => by
    have h1 := hf_inner k k
    simp only [true_and, hk, ↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_re_eq_norm_sq, Complex.one_re] at hre
    nlinarith [norm_nonneg (f k)]
  have hf_orth : ∀ j k, j ≠ k → ⟪f j, f k⟫_ℂ = 0 := fun j k hjk => by
    simpa [hjk] using hf_inner j k
  have hflip_e : ∀ k, hsFlip Ψ (InnerProductSpace.toDual ℂ H_A (sp.e k)) = (sp.s k : ℂ) • f k := by
    intro k
    by_cases hk : sp.s k = 0
    · simp [f, hk, sp.e_zero_of_s_zero k hk]
    · simp only [f, hk, ↓reduceIte, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hk,
        Complex.ofReal_one, one_smul]
  have hpsi_f : ∀ k, Ψ (InnerProductSpace.toDual ℂ H_B (f k)) = (sp.s k : ℂ) • sp.e k := by
    intro k
    by_cases hk : sp.s k = 0
    · simp [f, hk, sp.e_zero_of_s_zero k hk]
    · simp only [f, hk, ↓reduceIte, map_smulₛₗ, Complex.conj_ofReal]
      change (((sp.s k)⁻¹ : ℝ) : ℂ) • rhoA Ψ (sp.e k) = (sp.s k : ℂ) • sp.e k
      rw [← sqrtRhoA_sq Ψ, mul_apply_eq_comp, sp.T_apply_e k, map_smul, sp.T_apply_e k,
          smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have : (sp.s k)⁻¹ * sp.s k * sp.s k = sp.s k := by field_simp [hk]
      rw [this]
  have hpsi_in : ∀ k (w : H_B),
      ⟪sp.e k, Ψ (InnerProductSpace.toDual ℂ H_B w)⟫_ℂ = (sp.s k : ℂ) * ⟪w, f k⟫_ℂ := by
    intro k w
    rw [← inner_hsFlip_toDual, hflip_e k, inner_smul_right]
  have hpsi_orth : ∀ (x : H_A) (w : H_B),
      (∀ k, ⟪sp.e k, x⟫_ℂ = 0) → ⟪x, Ψ (InnerProductSpace.toDual ℂ H_B w)⟫_ℂ = 0 := by
    intro x w hx
    rw [← inner_hsFlip_toDual]
    have hD0 : sqrtRhoA Ψ x = 0 := sp.T_ker_of_orth x hx
    have hflip0 : hsFlip Ψ (InnerProductSpace.toDual ℂ H_A x) = 0 := by
      have hsq := norm_sq_sqrtRhoA_apply Ψ x
      rw [hD0, norm_zero, zero_pow two_ne_zero] at hsq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm)
    rw [hflip0, inner_zero_right]
  exact ⟨sp.s, sp.e, f, sp.s_nonneg, sp.s_antitone, sp.e_zero_of_s_zero, hf_zero,
    sp.e_norm_of_s_pos, hf_norm, sp.e_orth, hf_orth, sp.T_apply_e, sp.T_ker_of_orth,
    hpsi_f, hflip_e, sp.s_sq_summable, by rw [← hsOpNormSq_sqrtRhoA, sp.hsOpNormSq_eq],
    hpsi_in, hpsi_orth⟩

/-- Elementary complex 2-term commutator lower bound for Section 2 equation (1):
for `a, b ≥ 0` and `m, n ∈ ℂ`, `(a - b)² ‖m‖² ≤ ‖b m - a n‖² + ‖a m - b n‖²`. -/
lemma complex_comm_two_term_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m n : ℂ) :
    (a - b) ^ 2 * ‖m‖ ^ 2 ≤
      ‖(b : ℂ) * m - (a : ℂ) * n‖ ^ 2 + ‖(a : ℂ) * m - (b : ℂ) * n‖ ^ 2 := by
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    subst ha0 hb0; simp
  have hab_pos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  have hnorm_sub : ∀ (r t : ℝ) (u v : ℂ),
      ‖(r : ℂ) * u - (t : ℂ) * v‖ ^ 2 =
        r ^ 2 * ‖u‖ ^ 2 - 2 * r * t * (starRingEnd ℂ u * v).re + t ^ 2 * ‖v‖ ^ 2 := by
    intro r t u v
    have h1 := norm_sub_sq (𝕜 := ℂ) ((r : ℂ) * u) ((t : ℂ) * v)
    have h2 : (⟪(r : ℂ) * u, (t : ℂ) * v⟫_ℂ).re = r * t * (starRingEnd ℂ u * v).re := by
      have h3 : ⟪(r : ℂ) * u, (t : ℂ) * v⟫_ℂ = ((r * t : ℝ) : ℂ) * (starRingEnd ℂ u * v) := by
        rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
        push_cast; ring
      rw [h3, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h1, RCLike.re_to_complex, h2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hsq_id : (a ^ 2 + b ^ 2) * (‖(b : ℂ) * m - (a : ℂ) * n‖ ^ 2 + ‖(a : ℂ) * m - (b : ℂ) * n‖ ^ 2) =
      (a ^ 2 - b ^ 2) ^ 2 * ‖m‖ ^ 2 + ‖((a ^ 2 + b ^ 2 : ℝ) : ℂ) * n - ((2 * a * b : ℝ) : ℂ) * m‖ ^ 2 := by
    rw [hnorm_sub b a m n, hnorm_sub a b m n, hnorm_sub (a ^ 2 + b ^ 2) (2 * a * b) n m]
    have hsym : ((starRingEnd ℂ) n * m).re = ((starRingEnd ℂ) m * n).re := by
      have : (starRingEnd ℂ) ((starRingEnd ℂ) n * m) = (starRingEnd ℂ) m * n := by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      rw [← this, Complex.conj_re]
    rw [hsym]
    ring
  have hge1 : (a - b) ^ 2 * (a ^ 2 + b ^ 2) * ‖m‖ ^ 2 ≤ (a ^ 2 - b ^ 2) ^ 2 * ‖m‖ ^ 2 := by
    have hfac : (a ^ 2 - b ^ 2) ^ 2 = (a - b) ^ 2 * (a + b) ^ 2 := by ring
    rw [hfac]
    have h1 : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith
    have h2 : (a - b) ^ 2 * (a ^ 2 + b ^ 2) ≤ (a - b) ^ 2 * (a + b) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hge2 : (a ^ 2 + b ^ 2) * ((a - b) ^ 2 * ‖m‖ ^ 2) ≤
      (a ^ 2 + b ^ 2) * (‖(b : ℂ) * m - (a : ℂ) * n‖ ^ 2 + ‖(a : ℂ) * m - (b : ℂ) * n‖ ^ 2) := by
    rw [hsq_id]
    nlinarith [sq_nonneg ‖((a ^ 2 + b ^ 2 : ℝ) : ℂ) * n - ((2 * a * b : ℝ) : ℂ) * m‖]
  exact le_of_mul_le_mul_left hge2 hab_pos

/-- **Section 2 Equation (1):** For any Hilbert–Schmidt bipartite state `Ψ` and bounded
self-adjoint operators `M : H_A →L[ℂ] H_A`, `N : H_B →L[ℂ] H_B`:
`‖[D, M]‖_HS² ≤ 2 ‖(M ⊗ I - I ⊗ N) Ψ‖_HS²`, where `D = sqrtRhoA Ψ`. -/
lemma hsOpNormSq_comm_le_two_mul_diff {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ)
    {M : H_A →L[ℂ] H_A} {N : H_B →L[ℂ] H_B}
    (hMsa : ContinuousLinearMap.adjoint M = M)
    (hNsa : ContinuousLinearMap.adjoint N = N) :
    hsOpNormSq (sqrtRhoA Ψ * M - M * sqrtRhoA Ψ) ≤
      2 * hsNormSq (tensorAct M (1 : H_B →L[ℂ] H_B) Ψ - tensorAct (1 : H_A →L[ℂ] H_A) N Ψ) := by
  let sd := schmidtDecomp hΨ
  set D := sqrtRhoA Ψ
  have hDsa := sqrtRhoA_selfAdjoint Ψ
  have hDhs := isHSOp_sqrtRhoA hΨ
  set K : Submodule ℂ H_A := (Submodule.span ℂ (Set.range sd.e)).topologicalClosure
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  set PA : H_A →L[ℂ] H_A := K.subtypeL.comp K.orthogonalProjectionOnto
  set QA : H_A →L[ℂ] H_A := 1 - PA
  have hPA_mem : ∀ x : H_A, PA x ∈ K := fun x => (K.orthogonalProjectionOnto x).2
  have hPAsa : ContinuousLinearMap.adjoint PA = PA := by
    ext x; apply ext_inner_left ℂ; intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hx_orth : x - PA x ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hy_orth : y - PA y ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal y
    have h1 : ⟪PA y, x - PA x⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hx_orth (PA y) (hPA_mem y)
    have h2 : ⟪y - PA y, PA x⟫_ℂ = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hy_orth (PA x) (hPA_mem x),
          map_zero]
    calc ⟪PA y, x⟫_ℂ
        = ⟪PA y, PA x + (x - PA x)⟫_ℂ := by congr 1; abel
      _ = ⟪PA y, PA x⟫_ℂ := by rw [inner_add_right, h1, add_zero]
      _ = ⟪PA y + (y - PA y), PA x⟫_ℂ := by rw [inner_add_left, h2, add_zero]
      _ = ⟪y, PA x⟫_ℂ := by congr 1; abel
  have hPAid : PA * PA = PA := by
    ext x
    simp only [PA, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hQAsa : ContinuousLinearMap.adjoint QA = QA := by simp [QA, map_sub, adjoint_one_eq, hPAsa]
  have hQAid : QA * QA = QA := by
    simp only [QA, sub_mul, mul_sub, one_mul, mul_one, hPAid]; abel
  have hPA_QA : PA * QA = 0 := by simp only [QA, mul_sub, mul_one, hPAid, sub_self]
  have hQA_PA : QA * PA = 0 := by simp only [QA, sub_mul, one_mul, hPAid, sub_self]
  have hPA_e : ∀ k, PA (sd.e k) = sd.e k := fun k => by
    have hmem : sd.e k ∈ K := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
    simp only [PA, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨sd.e k, hmem⟩)
  have hQA_orth : ∀ x k, ⟪sd.e k, QA x⟫_ℂ = 0 := fun x k => by
    have hmem : sd.e k ∈ K := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
    have h1 : QA x ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
    exact (Submodule.mem_orthogonal K (QA x)).mp h1 (sd.e k) hmem
  have hD_QA : D * QA = 0 := by
    ext x; exact sd.D_ker_of_orth (QA x) (hQA_orth x)
  have hQA_D : QA * D = 0 := by
    have h := congrArg ContinuousLinearMap.adjoint hD_QA
    rwa [adjoint_mul_eq, hQAsa, hDsa, map_zero] at h
  have hD_PA : D * PA = D := by
    have : D * (1 - QA) = D := by rw [mul_sub, mul_one, hD_QA, sub_zero]
    simpa [QA] using this
  have hPA_D : PA * D = D := by
    have : (1 - QA) * D = D := by rw [sub_mul, one_mul, hQA_D, sub_zero]
    simpa [QA] using this
  -- In Parseval for `PA x`, only the `sd.e k` with `sd.s k > 0` form an orthonormal family. The rest are zero.
  have hPA_parseval : ∀ x : H_A, HasSum (fun k => ‖⟪sd.e k, x⟫_ℂ‖ ^ 2) (‖PA x‖ ^ 2) := by
    intro x
    -- `PA x` lies in `K = closure (span (range sd.e))`; finite projections `F_N = range N` approximate `PA x`!
    have hsum_le : ∀ F : Finset ℕ, ∑ k ∈ F, ‖⟪sd.e k, x⟫_ℂ‖ ^ 2 ≤ ‖PA x‖ ^ 2 := by
      intro F
      have horthF : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → ⟪sd.e j, sd.e k⟫_ℂ = 0 := fun j _ k _ h => sd.e_orth j k h
      have hnormF : ∀ k ∈ F, ‖sd.e k‖ = 1 ∨ sd.e k = 0 := fun k _ => by
        by_cases hk : sd.s k = 0; exact Or.inr (sd.e_zero_of_s_zero k hk)
        exact Or.inl (sd.e_norm_of_s_pos k (lt_of_le_of_ne (sd.s_nonneg k) (Ne.symm hk)))
      have hPF := norm_finiteOrthoProj_le_one F sd.e horthF hnormF
      have hsq_eq : ‖finiteOrthoProj F sd.e (PA x)‖ ^ 2 = ∑ k ∈ F, ‖⟪sd.e k, x⟫_ℂ‖ ^ 2 := by
        have h1 : ‖finiteOrthoProj F sd.e (PA x)‖ ^ 2 = (⟪PA x, finiteOrthoProj F sd.e (PA x)⟫_ℂ).re := by
          have h2 : ⟪finiteOrthoProj F sd.e (PA x), finiteOrthoProj F sd.e (PA x)⟫_ℂ =
              ⟪PA x, finiteOrthoProj F sd.e (PA x)⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right (finiteOrthoProj F sd.e) (PA x)
                  (finiteOrthoProj F sd.e (PA x)),
                finiteOrthoProj_selfAdjoint, ← mul_apply_eq_comp,
                finiteOrthoProj_idem F sd.e horthF hnormF]
          have hre := congrArg Complex.re h2
          rwa [inner_self_re_eq_norm_sq] at hre
        rw [h1, finiteOrthoProj_apply, inner_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [inner_smul_right]
        have hek : ⟪sd.e k, PA x⟫_ℂ = ⟪sd.e k, x⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, hPAsa, hPA_e k]
        rw [hek, ← inner_conj_symm (PA x) (sd.e k), hek, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [← hsq_eq]
      have hle := (finiteOrthoProj F sd.e).le_opNorm (PA x)
      calc ‖finiteOrthoProj F sd.e (PA x)‖ ^ 2 ≤ (‖finiteOrthoProj F sd.e‖ * ‖PA x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ ≤ (1 * ‖PA x‖) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hPF (norm_nonneg _)) 2
        _ = ‖PA x‖ ^ 2 := by ring
    have hsumm : Summable fun k => ‖⟪sd.e k, x⟫_ℂ‖ ^ 2 :=
      summable_of_sum_le (fun _ => sq_nonneg _) hsum_le
    -- Reverse inequality: `PA x ∈ closure (span (range sd.e))`, so `‖PA x‖² ≤ ∑' k, ‖⟪sd.e k, x⟫‖²`!
    have hge : ‖PA x‖ ^ 2 ≤ ∑' k, ‖⟪sd.e k, x⟫_ℂ‖ ^ 2 := by
      have hmemK : PA x ∈ K := hPA_mem x
      have heps : ∀ ε > 0, ‖PA x‖ ≤ Real.sqrt (∑' k, ‖⟪sd.e k, x⟫_ℂ‖ ^ 2) + ε := by
        intro ε hε
        obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hmemK ε hε
        -- `y ∈ span (range sd.e)`, so `y = finiteOrthoProj F sd.e y` for some finite `F`!
        change y ∈ Submodule.span ℂ (Set.range sd.e) at hy_span
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
        obtain ⟨c, hy_eq⟩ := hy_span
        let F := c.support
        have horthF : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → ⟪sd.e j, sd.e k⟫_ℂ = 0 := fun j _ k _ h => sd.e_orth j k h
        have hnormF : ∀ k ∈ F, ‖sd.e k‖ = 1 ∨ sd.e k = 0 := fun k _ => by
          by_cases hk : sd.s k = 0; exact Or.inr (sd.e_zero_of_s_zero k hk)
          exact Or.inl (sd.e_norm_of_s_pos k (lt_of_le_of_ne (sd.s_nonneg k) (Ne.symm hk)))
        have hy_fix : finiteOrthoProj F sd.e y = y := by
          rw [← hy_eq, Finsupp.sum]
          simp only [finiteOrthoProj_apply, inner_sum, inner_smul_right]
          refine Finset.sum_congr rfl fun j hj => ?_
          have h1 : ∑ k ∈ F, c k * ⟪sd.e j, sd.e k⟫_ℂ = c j * ⟪sd.e j, sd.e j⟫_ℂ := by
            rw [Finset.sum_eq_single j]
            · intro k _ hkj; rw [sd.e_orth j k hkj.symm, mul_zero]
            · intro h; exact absurd hj h
          rw [h1]
          rcases hnormF j hj with h1' | h0'
          · rw [inner_self_eq_norm_sq_to_K, h1']; simp
          · simp [h0']
        have hPF_le : ‖finiteOrthoProj F sd.e (PA x)‖ ≤ Real.sqrt (∑' k, ‖⟪sd.e k, x⟫_ℂ‖ ^ 2) := by
          have hsq_eq : ‖finiteOrthoProj F sd.e (PA x)‖ ^ 2 = ∑ k ∈ F, ‖⟪sd.e k, x⟫_ℂ‖ ^ 2 := by
            have h1 : ‖finiteOrthoProj F sd.e (PA x)‖ ^ 2 = (⟪PA x, finiteOrthoProj F sd.e (PA x)⟫_ℂ).re := by
              have h2 : ⟪finiteOrthoProj F sd.e (PA x), finiteOrthoProj F sd.e (PA x)⟫_ℂ =
                  ⟪PA x, finiteOrthoProj F sd.e (PA x)⟫_ℂ := by
                rw [← ContinuousLinearMap.adjoint_inner_right (finiteOrthoProj F sd.e) (PA x)
                      (finiteOrthoProj F sd.e (PA x)),
                    finiteOrthoProj_selfAdjoint, ← mul_apply_eq_comp,
                    finiteOrthoProj_idem F sd.e horthF hnormF]
              have hre := congrArg Complex.re h2
              rwa [inner_self_re_eq_norm_sq] at hre
            rw [h1, finiteOrthoProj_apply, inner_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [inner_smul_right]
            have hek : ⟪sd.e k, PA x⟫_ℂ = ⟪sd.e k, x⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left, hPAsa, hPA_e k]
            rw [hek, ← inner_conj_symm (PA x) (sd.e k), hek, Complex.mul_conj,
                Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          rw [← Real.sqrt_sq (norm_nonneg _), hsq_eq]
          exact Real.sqrt_le_sqrt (hsumm.sum_le_tsum F fun _ _ => sq_nonneg _)
        have h1PF : ‖PA x - finiteOrthoProj F sd.e (PA x)‖ < ε := by
          have hdiff : PA x - finiteOrthoProj F sd.e (PA x) =
              ((1 : H_A →L[ℂ] H_A) - finiteOrthoProj F sd.e) (PA x - y) := by
            simp only [sub_apply, one_apply_eq_self, map_sub, hy_fix]; abel
          rw [hdiff]
          have hQnorm : ‖((1 : H_A →L[ℂ] H_A) - finiteOrthoProj F sd.e) (PA x - y)‖ ≤ ‖PA x - y‖ := by
            have horth_d : ⟪finiteOrthoProj F sd.e (PA x - y), (PA x - y) - finiteOrthoProj F sd.e (PA x - y)⟫_ℂ = 0 := by
              have hPP : ⟪finiteOrthoProj F sd.e (PA x - y), finiteOrthoProj F sd.e (PA x - y)⟫_ℂ =
                  ⟪PA x - y, finiteOrthoProj F sd.e (PA x - y)⟫_ℂ := by
                rw [← ContinuousLinearMap.adjoint_inner_right (finiteOrthoProj F sd.e) (PA x - y)
                      (finiteOrthoProj F sd.e (PA x - y)),
                    finiteOrthoProj_selfAdjoint, ← mul_apply_eq_comp,
                    finiteOrthoProj_idem F sd.e horthF hnormF]
              have hsym : ⟪finiteOrthoProj F sd.e (PA x - y), PA x - y⟫_ℂ =
                  ⟪PA x - y, finiteOrthoProj F sd.e (PA x - y)⟫_ℂ := by
                rw [← ContinuousLinearMap.adjoint_inner_left (finiteOrthoProj F sd.e) (PA x - y)
                      (PA x - y), finiteOrthoProj_selfAdjoint]
              rw [inner_sub_right, hPP, hsym, sub_self]
            have h := norm_add_sq (𝕜 := ℂ) (finiteOrthoProj F sd.e (PA x - y))
              ((PA x - y) - finiteOrthoProj F sd.e (PA x - y))
            rw [show finiteOrthoProj F sd.e (PA x - y) + ((PA x - y) - finiteOrthoProj F sd.e (PA x - y)) = PA x - y by abel,
                horth_d] at h
            simp only [RCLike.re_to_complex, Complex.zero_re, mul_zero, add_zero] at h
            have hsq : ‖((1 : H_A →L[ℂ] H_A) - finiteOrthoProj F sd.e) (PA x - y)‖ ^ 2 ≤ ‖PA x - y‖ ^ 2 := by
              change ‖(PA x - y) - finiteOrthoProj F sd.e (PA x - y)‖ ^ 2 ≤ ‖PA x - y‖ ^ 2
              linarith [sq_nonneg ‖finiteOrthoProj F sd.e (PA x - y)‖]
            nlinarith [norm_nonneg (((1 : H_A →L[ℂ] H_A) - finiteOrthoProj F sd.e) (PA x - y)), norm_nonneg (PA x - y)]
          rw [dist_eq_norm] at hy_dist
          linarith
        have htri2 := norm_add_le (PA x - finiteOrthoProj F sd.e (PA x)) (finiteOrthoProj F sd.e (PA x))
        simp only [sub_add_cancel] at htri2
        linarith
      have hle_sqrt : ‖PA x‖ ≤ Real.sqrt (∑' k, ‖⟪sd.e k, x⟫_ℂ‖ ^ 2) :=
        le_of_forall_pos_le_add fun ε hε => heps ε hε
      calc ‖PA x‖ ^ 2 ≤ (Real.sqrt (∑' k, ‖⟪sd.e k, x⟫_ℂ‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle_sqrt 2
        _ = ∑' k, ‖⟪sd.e k, x⟫_ℂ‖ ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
    have heq_tsum : ∑' k, ‖⟪sd.e k, x⟫_ℂ‖ ^ 2 = ‖PA x‖ ^ 2 :=
      le_antisymm (hsumm.tsum_le_of_sum_le hsum_le) hge
    rw [← heq_tsum]
    exact hsumm.hasSum
  -- Step 1: Decompose `hsOpNormSq (D * M - M * D)` into `PA * · * PA`, `QA * · * PA`, `PA * · * QA`.
  set C := D * M - M * D
  have hChs : IsHSOp C := isHSOp_sub (isHSOp_mul_right hDhs M) (isHSOp_mul_left M hDhs)
  have hCsa : ContinuousLinearMap.adjoint C = -C := by
    have hDsa' : ContinuousLinearMap.adjoint D = D := hDsa
    ext x
    simp only [C, map_sub, adjoint_mul_eq, hDsa', hMsa, sub_apply, neg_apply]
    abel
  -- Pythagoras helper for `PA + QA = 1` on the left of any HS operator `T`:
  have hpyth_left : ∀ T : H_A →L[ℂ] H_A, IsHSOp T →
      hsOpNormSq T = hsOpNormSq (PA * T) + hsOpNormSq (QA * T) := by
    intro T hT
    have hsplit : T = PA * T + QA * T := by
      rw [← add_mul, show PA + QA = 1 by simp [QA], one_mul]
    have hin : hsOpInner (PA * T) (QA * T) = 0 := by
      unfold hsOpInner
      have hfun : (fun i : (exists_hilbertBasis ℂ H_A).choose =>
          ⟪(PA * T) (chosenHilbertBasis H_A i), (QA * T) (chosenHilbertBasis H_A i)⟫_ℂ) = fun _ => 0 := by
        ext i
        rw [mul_apply_eq_comp, mul_apply_eq_comp,
            ← ContinuousLinearMap.adjoint_inner_right PA, hPAsa, ← mul_apply_eq_comp,
            hPA_QA, zero_apply, inner_zero_right]
      rw [hfun, tsum_zero]
    conv_lhs => rw [hsplit]
    rw [hsOpNormSq_add (isHSOp_mul_left PA hT) (isHSOp_mul_left QA hT), hin]
    simp
  have hpyth_right : ∀ T : H_A →L[ℂ] H_A, IsHSOp T →
      hsOpNormSq T = hsOpNormSq (T * PA) + hsOpNormSq (T * QA) := by
    intro T hT
    rw [← hsOpNormSq_adjoint T, hpyth_left _ ((isHSOp_adjoint_iff T).mpr hT)]
    rw [← hsOpNormSq_adjoint (T * PA), ← hsOpNormSq_adjoint (T * QA),
        adjoint_mul_eq, adjoint_mul_eq, hPAsa, hQAsa]
  have hQA_C_QA : QA * C * QA = 0 := by
    simp only [C, mul_sub, sub_mul, mul_assoc, hD_QA, mul_zero, sub_zero]
    rw [← mul_assoc QA D, hQA_D, zero_mul]
  have hPA_C_QA_eq : hsOpNormSq (PA * C * QA) = hsOpNormSq (QA * C * PA) := by
    rw [← hsOpNormSq_adjoint (PA * C * QA), adjoint_mul_eq, adjoint_mul_eq,
        hQAsa, hPAsa, hCsa, neg_mul, mul_neg, ← mul_assoc]
    have hneg : hsOpNormSq (-(QA * C * PA)) = hsOpNormSq (QA * C * PA) := by
      have : -(QA * C * PA) = (-1 : ℂ) • (QA * C * PA) := by ext x; simp
      rw [this, hsOpNormSq_smul]; simp
    exact hneg
  have hC_split : hsOpNormSq C = hsOpNormSq (PA * C * PA) + 2 * hsOpNormSq (QA * C * PA) := by
    rw [hpyth_left C hChs, hpyth_right (PA * C) (isHSOp_mul_left PA hChs),
        hpyth_right (QA * C) (isHSOp_mul_left QA hChs), hQA_C_QA, hsOpNormSq_zero, add_zero,
        hPA_C_QA_eq]
    ring
  -- Express `hsOpNormSq (T * PA)` in terms of `sd.e`:
  have hhs_mul_PA : ∀ T : H_A →L[ℂ] H_A, IsHSOp T →
      hsOpNormSq (T * PA) = ∑' j : ℕ, ‖T (sd.e j)‖ ^ 2 := by
    intro T hT
    have henn : ENNReal.ofReal (hsOpNormSq (T * PA)) =
        ∑' j : ℕ, ENNReal.ofReal (‖T (sd.e j)‖ ^ 2) := by
      rw [← hsOpNormSq_adjoint (T * PA), adjoint_mul_eq, hPAsa]
      have hTadj := (isHSOp_adjoint_iff T).mpr hT
      calc ENNReal.ofReal (hsOpNormSq (PA * ContinuousLinearMap.adjoint T))
          = ∑' i, ENNReal.ofReal (‖PA (ContinuousLinearMap.adjoint T (chosenHilbertBasis H_A i))‖ ^ 2) :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (isHSOp_mul_left PA hTadj)
        _ = ∑' i, ∑' j : ℕ, ENNReal.ofReal (‖⟪sd.e j, ContinuousLinearMap.adjoint T (chosenHilbertBasis H_A i)⟫_ℂ‖ ^ 2) := by
            congr 1; ext i
            have hp := hPA_parseval (ContinuousLinearMap.adjoint T (chosenHilbertBasis H_A i))
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable, hp.tsum_eq]
        _ = ∑' j : ℕ, ∑' i, ENNReal.ofReal (‖⟪chosenHilbertBasis H_A i, T (sd.e j)⟫_ℂ‖ ^ 2) := by
            rw [ENNReal.tsum_comm]
            congr 1; ext j; congr 1; ext i
            rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
        _ = ∑' j : ℕ, ENNReal.ofReal (‖T (sd.e j)‖ ^ 2) := by
            congr 1; ext j; exact tsum_ennreal_norm_inner_sq (chosenHilbertBasis H_A) (T (sd.e j))
    have hsumm : Summable fun j : ℕ => ‖T (sd.e j)‖ ^ 2 := by
      rw [summable_iff_tsum_ennreal_ofReal_ne_top (fun _ => sq_nonneg _), ← henn]
      exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumm] at henn
    exact (ENNReal.ofReal_eq_ofReal_iff (hsOpNormSq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)).mp henn
  -- Evaluate `hsOpNormSq (PA * C * PA)` and `hsOpNormSq (QA * C * PA)`!
  have hD_e : ∀ k : ℕ, D (sd.e k) = (sd.s k : ℂ) • sd.e k := sd.D_apply_e
  have hQAC_eval : ∀ j : ℕ, ‖(QA * C) (sd.e j)‖ ^ 2 = (sd.s j) ^ 2 * ‖QA (M (sd.e j))‖ ^ 2 := by
    intro j
    have heq : (QA * C) (sd.e j) = -(sd.s j : ℂ) • QA (M (sd.e j)) := by
      have h1 : QA * C = -(QA * M * D) := by
        simp only [C, mul_sub, ← mul_assoc, hQA_D, zero_mul, zero_sub]
      rw [h1]
      simp only [neg_apply, mul_apply_eq_comp, hD_e j, map_smul, neg_smul]
    rw [heq, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hPAC_eval : ∀ j : ℕ,
      HasSum (fun i : ℕ => (sd.s i - sd.s j) ^ 2 * ‖⟪sd.e i, M (sd.e j)⟫_ℂ‖ ^ 2)
        (‖(PA * C) (sd.e j)‖ ^ 2) := by
    intro j
    have hp := hPA_parseval (C (sd.e j))
    refine hp.congr_fun fun i => ?_
    have hin : ⟪sd.e i, C (sd.e j)⟫_ℂ = ((sd.s i - sd.s j : ℝ) : ℂ) * ⟪sd.e i, M (sd.e j)⟫_ℂ := by
      simp only [C, sub_apply, mul_apply_eq_comp, inner_sub_right, hD_e j, map_smul, inner_smul_right]
      have h1 : ⟪sd.e i, D (M (sd.e j))⟫_ℂ = (sd.s i : ℂ) * ⟪sd.e i, M (sd.e j)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hDsa, hD_e i, inner_smul_left,
            Complex.conj_ofReal]
      rw [h1]; push_cast; ring
    rw [hin, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  -- Step 2: Lower-bound `2 * hsNormSq (M ⊗ I - I ⊗ N) Ψ` via Bessel on `sd.f`!
  set Φ := tensorAct M (1 : H_B →L[ℂ] H_B) Ψ - tensorAct (1 : H_A →L[ℂ] H_A) N Ψ
  have hΦhs : IsHilbertSchmidt Φ :=
    isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ hΨ) (isHilbertSchmidt_tensorAct _ _ hΨ)
  have hΦ_apply : ∀ j : ℕ,
      (∀ i : ℕ, ⟪sd.e i, Φ (InnerProductSpace.toDual ℂ H_B (sd.f j))⟫_ℂ =
        (sd.s j : ℂ) * ⟪sd.e i, M (sd.e j)⟫_ℂ - (sd.s i : ℂ) * ⟪sd.f j, N (sd.f i)⟫_ℂ) ∧
      QA (Φ (InnerProductSpace.toDual ℂ H_B (sd.f j))) = (sd.s j : ℂ) • QA (M (sd.e j)) := by
    intro j
    have h1 : Φ (InnerProductSpace.toDual ℂ H_B (sd.f j)) =
        (sd.s j : ℂ) • M (sd.e j) - Ψ (InnerProductSpace.toDual ℂ H_B (N (sd.f j))) := by
      simp only [Φ, sub_apply, tensorAct, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, one_apply_eq_self]
      have hc1 : (InnerProductSpace.toDual ℂ H_B (sd.f j)).comp (1 : H_B →L[ℂ] H_B) =
          InnerProductSpace.toDual ℂ H_B (sd.f j) := by ext v; rfl
      rw [hc1, sd.psi_apply_f j, map_smul, toDual_comp_eq_toDual_adjoint, hNsa]
    constructor
    · intro i
      rw [h1, inner_sub_right, inner_smul_right, sd.psi_inner_e_toDual i (N (sd.f j)),
          ← ContinuousLinearMap.adjoint_inner_right N, hNsa]
    · rw [h1, map_sub, map_smul]
      have hQA0 : QA (Ψ (InnerProductSpace.toDual ℂ H_B (N (sd.f j)))) = 0 := by
        apply ext_inner_left ℂ; intro x
        rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left, hQAsa]
        exact sd.psi_orth_range (QA x) (N (sd.f j)) (hQA_orth x)
      rw [hQA0, sub_zero]
  -- Compare finite sums over `Finset.range K0` and take `K0 → ∞`!
  have hfin_bound : ∀ K0 : ℕ,
      (∑ j ∈ Finset.range K0, ∑ i ∈ Finset.range K0, (sd.s i - sd.s j) ^ 2 * ‖⟪sd.e i, M (sd.e j)⟫_ℂ‖ ^ 2) +
      2 * (∑ j ∈ Finset.range K0, (sd.s j) ^ 2 * ‖QA (M (sd.e j))‖ ^ 2) ≤
      2 * hsNormSq Φ := by
    intro K0
    have horthF : ∀ j ∈ Finset.range K0, ∀ k ∈ Finset.range K0, j ≠ k → ⟪sd.f j, sd.f k⟫_ℂ = 0 :=
      fun j _ k _ h => sd.f_orth j k h
    have hnormF : ∀ k ∈ Finset.range K0, ‖sd.f k‖ = 1 ∨ sd.f k = 0 := fun k _ => by
      by_cases hk : sd.s k = 0; exact Or.inr (sd.f_zero_of_s_zero k hk)
      exact Or.inl (sd.f_norm_of_s_pos k (lt_of_le_of_ne (sd.s_nonneg k) (Ne.symm hk)))
    have hbessel := sum_sq_norm_state_apply_le_hsNormSq (Finset.range K0) sd.f horthF hnormF hΦhs
    have hpyth_j : ∀ j : ℕ,
        (∑ i ∈ Finset.range K0, ‖(sd.s j : ℂ) * ⟪sd.e i, M (sd.e j)⟫_ℂ -
          (sd.s i : ℂ) * ⟪sd.f j, N (sd.f i)⟫_ℂ‖ ^ 2) +
        (sd.s j) ^ 2 * ‖QA (M (sd.e j))‖ ^ 2 ≤
        ‖Φ (InnerProductSpace.toDual ℂ H_B (sd.f j))‖ ^ 2 := by
      intro j
      set w := Φ (InnerProductSpace.toDual ℂ H_B (sd.f j))
      have hPQ : ‖PA w‖ ^ 2 + ‖QA w‖ ^ 2 = ‖w‖ ^ 2 := by
        have horth : ⟪PA w, QA w⟫_ℂ = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_right PA, hPAsa, ← mul_apply_eq_comp,
              hPA_QA, zero_apply, inner_zero_right]
        have h := norm_add_sq (𝕜 := ℂ) (PA w) (QA w)
        rw [show PA w + QA w = w by simp [QA], horth] at h
        simp only [RCLike.re_to_complex, Complex.zero_re, mul_zero, add_zero] at h
        linarith
      have hPA_ge : ∑ i ∈ Finset.range K0, ‖⟪sd.e i, w⟫_ℂ‖ ^ 2 ≤ ‖PA w‖ ^ 2 :=
        (hPA_parseval w).summable.sum_le_tsum (Finset.range K0) (fun _ _ => sq_nonneg _) |>.trans_eq
          (hPA_parseval w).tsum_eq
      have hQA_eq : ‖QA w‖ ^ 2 = (sd.s j) ^ 2 * ‖QA (M (sd.e j))‖ ^ 2 := by
        rw [(hΦ_apply j).2, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [← (hΦ_apply j).1]
      linarith
    have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.range K0) => hpyth_j j
    rw [Finset.sum_add_distrib] at hsum_j
    -- Symmetrize the double sum over `(i, j) ∈ range K0 × range K0`!
    have hsym :
        ∑ j ∈ Finset.range K0, ∑ i ∈ Finset.range K0, (sd.s i - sd.s j) ^ 2 * ‖⟪sd.e i, M (sd.e j)⟫_ℂ‖ ^ 2 ≤
        2 * ∑ j ∈ Finset.range K0, ∑ i ∈ Finset.range K0,
          ‖(sd.s j : ℂ) * ⟪sd.e i, M (sd.e j)⟫_ℂ - (sd.s i : ℂ) * ⟪sd.f j, N (sd.f i)⟫_ℂ‖ ^ 2 := by
      have hswap :
          (∑ j ∈ Finset.range K0, ∑ i ∈ Finset.range K0,
            ‖(sd.s j : ℂ) * ⟪sd.e i, M (sd.e j)⟫_ℂ - (sd.s i : ℂ) * ⟪sd.f j, N (sd.f i)⟫_ℂ‖ ^ 2) =
          ∑ j ∈ Finset.range K0, ∑ i ∈ Finset.range K0,
            ‖(sd.s i : ℂ) * ⟪sd.e i, M (sd.e j)⟫_ℂ - (sd.s j : ℂ) * ⟪sd.f j, N (sd.f i)⟫_ℂ‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hM : ⟪sd.e j, M (sd.e i)⟫_ℂ = starRingEnd ℂ ⟪sd.e i, M (sd.e j)⟫_ℂ := by
          rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hMsa]
        have hN : ⟪sd.f i, N (sd.f j)⟫_ℂ = starRingEnd ℂ ⟪sd.f j, N (sd.f i)⟫_ℂ := by
          rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hNsa]
        rw [hM, hN]
        have hconj : (sd.s i : ℂ) * (starRingEnd ℂ) ⟪sd.e i, M (sd.e j)⟫_ℂ -
            (sd.s j : ℂ) * (starRingEnd ℂ) ⟪sd.f j, N (sd.f i)⟫_ℂ =
            starRingEnd ℂ ((sd.s i : ℂ) * ⟪sd.e i, M (sd.e j)⟫_ℂ -
              (sd.s j : ℂ) * ⟪sd.f j, N (sd.f i)⟫_ℂ) := by
          simp [map_sub, map_mul, Complex.conj_ofReal]
        rw [hconj, RCLike.norm_conj]
      rw [two_mul]
      conv_rhs => rhs; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ =>
        complex_comm_two_term_le (sd.s_nonneg i) (sd.s_nonneg j) ⟪sd.e i, M (sd.e j)⟫_ℂ ⟪sd.f j, N (sd.f i)⟫_ℂ
    linarith
  -- Pass `K0 → ∞`!
  rw [hC_split, hhs_mul_PA (PA * C) (isHSOp_mul_left PA hChs),
      hhs_mul_PA (QA * C) (isHSOp_mul_left QA hChs)]
  simp_rw [hQAC_eval]
  -- Prove `(∑' j, ‖(PA * C) (sd.e j)‖²) + 2 * (∑' j, (sd.s j)² * ‖QA (M (sd.e j))‖²) ≤ 2 * hsNormSq Φ`!
  have hPAC_summ : Summable fun j : ℕ => ‖(PA * C) (sd.e j)‖ ^ 2 := by
    have h1 := hhs_mul_PA (PA * C) (isHSOp_mul_left PA hChs)
    -- Use `sum_sq_norm_apply_le_hsOpNormSq` for `PA * C`!
    refine summable_of_sum_le (fun _ => sq_nonneg _) (c := hsOpNormSq (PA * C)) fun F =>
      sum_sq_norm_apply_le_hsOpNormSq F sd.e (fun j _ k _ h => sd.e_orth j k h)
        (fun k _ => by
          by_cases hk : sd.s k = 0; exact Or.inr (sd.e_zero_of_s_zero k hk)
          exact Or.inl (sd.e_norm_of_s_pos k (lt_of_le_of_ne (sd.s_nonneg k) (Ne.symm hk))))
        (isHSOp_mul_left PA hChs)
  have hQAC_summ : Summable fun j : ℕ => (sd.s j) ^ 2 * ‖QA (M (sd.e j))‖ ^ 2 := by
    have h1 : Summable fun j : ℕ => ‖(QA * C) (sd.e j)‖ ^ 2 :=
      summable_of_sum_le (fun _ => sq_nonneg _) (c := hsOpNormSq (QA * C)) fun F =>
        sum_sq_norm_apply_le_hsOpNormSq F sd.e (fun j _ k _ h => sd.e_orth j k h)
          (fun k _ => by
            by_cases hk : sd.s k = 0; exact Or.inr (sd.e_zero_of_s_zero k hk)
            exact Or.inl (sd.e_norm_of_s_pos k (lt_of_le_of_ne (sd.s_nonneg k) (Ne.symm hk))))
          (isHSOp_mul_left QA hChs)
    simp_rw [hQAC_eval] at h1
    exact h1
  -- For any fixed `J0`, let `K0 ≥ J0` tend to `∞` in `hfin_bound K0`:
  have hJ0_bound : ∀ J0 : ℕ,
      (∑ j ∈ Finset.range J0, ‖(PA * C) (sd.e j)‖ ^ 2) +
      2 * (∑ j ∈ Finset.range J0, (sd.s j) ^ 2 * ‖QA (M (sd.e j))‖ ^ 2) ≤ 2 * hsNormSq Φ := by
    intro J0
    have htend_in : Filter.Tendsto (fun K0 : ℕ =>
        (∑ j ∈ Finset.range J0, ∑ i ∈ Finset.range K0,
          (sd.s i - sd.s j) ^ 2 * ‖⟪sd.e i, M (sd.e j)⟫_ℂ‖ ^ 2) +
        2 * (∑ j ∈ Finset.range J0, (sd.s j) ^ 2 * ‖QA (M (sd.e j))‖ ^ 2))
        Filter.atTop
        (nhds ((∑ j ∈ Finset.range J0, ‖(PA * C) (sd.e j)‖ ^ 2) +
          2 * (∑ j ∈ Finset.range J0, (sd.s j) ^ 2 * ‖QA (M (sd.e j))‖ ^ 2))) := by
      refine (tendsto_finsetSum _ fun j _ => (hPAC_eval j).tendsto_sum_nat).add tendsto_const_nhds
    refine le_of_tendsto htend_in ?_
    filter_upwards [Filter.eventually_ge_atTop J0] with K0 hK0
    have h1 : ∑ j ∈ Finset.range J0, ∑ i ∈ Finset.range K0,
        (sd.s i - sd.s j) ^ 2 * ‖⟪sd.e i, M (sd.e j)⟫_ℂ‖ ^ 2 ≤
        ∑ j ∈ Finset.range K0, ∑ i ∈ Finset.range K0,
          (sd.s i - sd.s j) ^ 2 * ‖⟪sd.e i, M (sd.e j)⟫_ℂ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK0)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have h2 : ∑ j ∈ Finset.range J0, (sd.s j) ^ 2 * ‖QA (M (sd.e j))‖ ^ 2 ≤
        ∑ j ∈ Finset.range K0, (sd.s j) ^ 2 * ‖QA (M (sd.e j))‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK0) fun _ _ _ => by positivity
    linarith [hfin_bound K0]
  have htend_full : Filter.Tendsto (fun J0 : ℕ =>
      (∑ j ∈ Finset.range J0, ‖(PA * C) (sd.e j)‖ ^ 2) +
      2 * (∑ j ∈ Finset.range J0, (sd.s j) ^ 2 * ‖QA (M (sd.e j))‖ ^ 2))
      Filter.atTop
      (nhds ((∑' j, ‖(PA * C) (sd.e j)‖ ^ 2) +
        2 * (∑' j, (sd.s j) ^ 2 * ‖QA (M (sd.e j))‖ ^ 2))) :=
    hPAC_summ.hasSum.tendsto_sum_nat.add (hQAC_summ.hasSum.tendsto_sum_nat.const_mul 2)
  exact le_of_tendsto htend_full (Filter.Eventually.of_forall hJ0_bound)

end SchmidtAndCommutator

/-! ### 5. Label-Respecting Spectral Expansion of `D_0` and Abel-Summation Trace Inequality -/

section LabelEigenAndTrace

variable {H : Type uA} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Label-respecting spectral expansion of `D_0 = ∑ i : Fin d, P i * D * P i` for a PVM `P`
and positive self-adjoint HS operator `D`, with zero vectors at zero eigenvalues. -/
structure LabelEigenDecomp {d : ℕ} (P : Fin d → (H →L[ℂ] H)) (D : H →L[ℂ] H) where
  s : ℕ → ℝ
  lab : ℕ → Fin d
  u : ℕ → H
  s_nonneg : ∀ k, 0 ≤ s k
  s_antitone : Antitone s
  u_zero_of_s_zero : ∀ k, s k = 0 → u k = 0
  u_norm_of_s_pos : ∀ k, 0 < s k → ‖u k‖ = 1
  u_orth : ∀ j k, j ≠ k → ⟪u j, u k⟫_ℂ = 0
  u_label : ∀ k, P (lab k) (u k) = u k
  D0_apply_u : ∀ k, (∑ i : Fin d, P i * D * P i) (u k) = (s k : ℂ) • u k
  s_sq_summable : Summable fun k => (s k) ^ 2
  hsOpNormSq_D0_eq : hsOpNormSq (∑ i : Fin d, P i * D * P i) = ∑' k, (s k) ^ 2
  hasSum_D0 : ∀ x, HasSum (fun k => ((s k : ℂ) * ⟪u k, x⟫_ℂ) • u k)
    ((∑ i : Fin d, P i * D * P i) x)

/-- Merge the `d` block decompositions of `P_i D P_i` (`d ≥ 1`) into a label-respecting
spectral expansion of `D_0` in nonincreasing eigenvalue order, with zero padding. -/
def labelEigenDecomp {d : ℕ} (hd : 0 < d) {P : Fin d → (H →L[ℂ] H)} (hP : IsPVM P)
    {D : H →L[ℂ] H} (hDsa : ContinuousLinearMap.adjoint D = D)
    (hDpos : ∀ x : H, 0 ≤ (⟪x, D x⟫_ℂ).re) (hDhs : IsHSOp D) :
    LabelEigenDecomp P D := by
  have hblock_sa : ∀ i : Fin d, ContinuousLinearMap.adjoint (P i * D * P i) = P i * D * P i := fun i => by
    rw [adjoint_mul_eq, adjoint_mul_eq, hP.1 i, hDsa, mul_assoc]
  have hblock_pos : ∀ (i : Fin d) (x : H), 0 ≤ (⟪x, (P i * D * P i) x⟫_ℂ).re := fun i x => by
    have h1 : ⟪x, (P i * D * P i) x⟫_ℂ = ⟪P i x, D (P i x)⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_left (P i), hP.1 i]
    rw [h1]; exact hDpos (P i x)
  have hblock_hs : ∀ i : Fin d, IsHSOp (P i * D * P i) := fun i =>
    isHSOp_mul_right (isHSOp_mul_left (P i) hDhs) (P i)
  let sp : ∀ i : Fin d, PosHSSpectral (P i * D * P i) := fun i =>
    hsPosSpectral (hblock_sa i) (hblock_pos i) (hblock_hs i)
  have hP_eig : ∀ (i : Fin d) (n : ℕ), P i ((sp i).e n) = (sp i).e n := fun i n => by
    by_cases h0 : (sp i).s n = 0
    · rw [(sp i).e_zero_of_s_zero n h0, map_zero]
    · have h1 := (sp i).T_apply_e n
      have h2 := congrArg (P i) h1
      simp only [map_smul] at h2
      have h3 : P i ((P i * D * P i) ((sp i).e n)) = (P i * D * P i) ((sp i).e n) := by
        change (P i * (P i * D * P i)) ((sp i).e n) = _
        rw [← mul_assoc, ← mul_assoc, hP.2.1 i]
      rw [h3, h1] at h2
      exact smul_right_injective H (Complex.ofReal_ne_zero.mpr h0) h2.symm
  -- Greedy merge state: `cnt : Fin d → ℕ` tracks the next unused index in each block!
  let pick : (Fin d → ℕ) → Fin d := fun cnt =>
    (Finset.univ.exists_max_image (fun i : Fin d => (sp i).s (cnt i))
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩).choose
  have hpick_max : ∀ (cnt : Fin d → ℕ) (i : Fin d), (sp i).s (cnt i) ≤ (sp (pick cnt)).s (cnt (pick cnt)) :=
    fun cnt i => (Finset.univ.exists_max_image (fun j : Fin d => (sp j).s (cnt j))
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩).choose_spec.2 i (Finset.mem_univ i)
  let stepCnt : (Fin d → ℕ) → (Fin d → ℕ) := fun cnt j => if j = pick cnt then cnt j + 1 else cnt j
  let cntSeq : ℕ → (Fin d → ℕ) := Nat.rec (fun _ => 0) (fun _ c => stepCnt c)
  let lab : ℕ → Fin d := fun k => pick (cntSeq k)
  let idx : ℕ → ℕ := fun k => cntSeq k (lab k)
  let s : ℕ → ℝ := fun k => (sp (lab k)).s (idx k)
  let u : ℕ → H := fun k => (sp (lab k)).e (idx k)
  have hcnt_mono : ∀ (i : Fin d), Monotone (fun k => cntSeq k i) := fun i =>
    monotone_nat_of_le_succ fun k => by
      change cntSeq k i ≤ if i = pick (cntSeq k) then cntSeq k i + 1 else cntSeq k i
      split_ifs <;> omega
  have hs_anti : Antitone s := antitone_nat_of_succ_le fun k => by
    dsimp only [s, idx, lab]
    calc (sp (pick (cntSeq (k + 1)))).s (cntSeq (k + 1) (pick (cntSeq (k + 1))))
        ≤ (sp (pick (cntSeq (k + 1)))).s (cntSeq k (pick (cntSeq (k + 1)))) :=
          (sp _).s_antitone (hcnt_mono _ (Nat.le_succ k))
      _ ≤ (sp (pick (cntSeq k))).s (cntSeq k (pick (cntSeq k))) := hpick_max (cntSeq k) _
  have hpair_inj : ∀ j k, (lab j, idx j) = (lab k, idx k) → j = k := by
    intro j k heq
    have hlab : lab j = lab k := congrArg Prod.fst heq
    have hidx : idx j = idx k := congrArg Prod.snd heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : cntSeq j (lab j) + 1 ≤ cntSeq (j + 1) (lab j) := by
        change cntSeq j (lab j) + 1 ≤ if lab j = lab j then cntSeq j (lab j) + 1 else cntSeq j (lab j)
        simp
      have h2 : cntSeq (j + 1) (lab j) ≤ cntSeq k (lab j) := hcnt_mono (lab j) hlt
      dsimp only [idx] at hidx; rw [← hlab] at hidx; omega
    · have h1 : cntSeq k (lab k) + 1 ≤ cntSeq (k + 1) (lab k) := by
        change cntSeq k (lab k) + 1 ≤ if lab k = lab k then cntSeq k (lab k) + 1 else cntSeq k (lab k)
        simp
      have h2 : cntSeq (k + 1) (lab k) ≤ cntSeq j (lab k) := hcnt_mono (lab k) hgt
      dsimp only [idx] at hidx; rw [hlab] at hidx; omega
  have hu_orth : ∀ j k, j ≠ k → ⟪u j, u k⟫_ℂ = 0 := by
    intro j k hjk
    by_cases hlab : lab j = lab k
    · have hidx_ne : idx j ≠ idx k := fun hi => hjk (hpair_inj j k (Prod.ext hlab hi))
      dsimp only [u]; rw [hlab]
      exact (sp (lab k)).e_orth _ _ hidx_ne
    · dsimp only [u]
      rw [← hP_eig (lab j) (idx j), ← hP_eig (lab k) (idx k),
          ← ContinuousLinearMap.adjoint_inner_right (P (lab j)), hP.1 (lab j),
          ← mul_apply_eq_comp, hP.2.2.1 (lab j) (lab k) hlab,
          zero_apply, inner_zero_right]
  have hD0_apply : ∀ k, (∑ i : Fin d, P i * D * P i) (u k) = (s k : ℂ) • u k := by
    intro k
    rw [sum_apply, Finset.sum_eq_single (lab k)]
    · exact (sp (lab k)).T_apply_e (idx k)
    · intro i _ hil
      dsimp only [u]
      rw [← hP_eig (lab k) (idx k)]
      change (P i * D * (P i * P (lab k))) ((sp (lab k)).e (idx k)) = 0
      rw [hP.2.2.1 i (lab k) hil, mul_zero, zero_apply]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Every positive-eigenvalue pair `(i, n)` is visited at some step `k`!
  have hhit_pos : ∀ (i : Fin d) (n : ℕ), 0 < (sp i).s n → ∃ k, lab k = i ∧ idx k = n := by
    intro i n hpos
    -- Since each `(sp j).s m → 0`, only finitely many `(j, m)` have `(sp j).s m ≥ (sp i).s n`!
    have hex_M : ∀ j : Fin d, ∃ M : ℕ, (sp j).s M < (sp i).s n := fun j => by
      have ht0 : Filter.Tendsto (sp j).s Filter.atTop (nhds 0) := by
        have h1 := (Real.continuous_sqrt.tendsto 0).comp (sp j).s_sq_summable.tendsto_atTop_zero
        rw [Real.sqrt_zero] at h1
        exact h1.congr fun m => Real.sqrt_sq ((sp j).s_nonneg m)
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp ht0) ((sp i).s n) hpos
      refine ⟨M, ?_⟩
      have hd := hM M le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ((sp j).s_nonneg M)] at hd
      exact hd
    choose M hM using hex_M
    -- Before `cntSeq k i` exceeds `n`, we can have at most `∑ j, M j` steps!
    have hreach : ∃ k, n < cntSeq k i := by
      by_contra hle
      push Not at hle
      set K := (∑ j : Fin d, M j) + 1
      have hsum_cnt : ∀ m, ∑ j : Fin d, cntSeq m j = m := by
        intro m
        induction m with
        | zero => simp [cntSeq]
        | succ m ih =>
          have h1 : ∑ j : Fin d, stepCnt (cntSeq m) j = (∑ j : Fin d, cntSeq m j) + 1 := by
            simp only [stepCnt]
            have hite : ∀ j : Fin d, (if j = pick (cntSeq m) then cntSeq m j + 1 else cntSeq m j) =
                cntSeq m j + if j = pick (cntSeq m) then 1 else 0 := fun j => by split_ifs <;> rfl
            simp only [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact h1.trans (by rw [ih])
      have hbound_all : ∀ m, ∀ j : Fin d, cntSeq m j ≤ M j := by
        intro m
        induction m with
        | zero => intro j; exact Nat.zero_le _
        | succ m ih =>
          intro j
          change (if j = pick (cntSeq m) then cntSeq m j + 1 else cntSeq m j) ≤ M j
          split_ifs with hjp
          · subst hjp
            by_contra hgt
            have heqM : cntSeq m (pick (cntSeq m)) = M (pick (cntSeq m)) := by
              have := ih (pick (cntSeq m)); omega
            have h1 := hpick_max (cntSeq m) i
            rw [heqM] at h1
            have h2 : (sp i).s n ≤ (sp i).s (cntSeq m i) := (sp i).s_antitone (hle m)
            linarith [hM (pick (cntSeq m))]
          · exact ih j
      have hK_le : K ≤ ∑ j : Fin d, M j := by
        rw [← hsum_cnt K]; exact Finset.sum_le_sum fun j _ => hbound_all K j
      omega
    let k0 := @Nat.find (fun m => n < cntSeq m i) (Classical.decPred _) hreach
    have hk0_gt : n < cntSeq k0 i := @Nat.find_spec (fun m => n < cntSeq m i) (Classical.decPred _) hreach
    have hk0_ne : k0 ≠ 0 := by intro h0; simp [h0, cntSeq] at hk0_gt
    let k := k0 - 1
    have hk_le : cntSeq k i ≤ n :=
      not_lt.mp (@Nat.find_min (fun m => n < cntSeq m i) (Classical.decPred _) hreach k (by omega))
    have hk_step : cntSeq (k + 1) i = if i = lab k then cntSeq k i + 1 else cntSeq k i := rfl
    rw [show k + 1 = k0 by omega] at hk_step
    have hlab_k : lab k = i := by
      by_contra hne
      rw [ite_eq_right (Ne.symm hne)] at hk_step; omega
    have hidx_k : idx k = n := by
      dsimp only [idx]; rw [hlab_k]
      rw [ite_eq_left hlab_k.symm] at hk_step; omega
    exact ⟨k, hlab_k, hidx_k⟩
  -- Summability and exact `hsOpNormSq` and `HasSum`!
  set D0 := ∑ i : Fin d, P i * D * P i
  have hD0_hs : IsHSOp D0 := isHSOp_sum Finset.univ _ fun i _ => hblock_hs i
  have hD0_orth : hsOpNormSq D0 = ∑ i : Fin d, hsOpNormSq (P i * D * P i) := by
    unfold D0 hsOpNormSq
    rw [← Summable.tsum_finsetSum (fun i _ => hblock_hs i)]
    congr 1; ext m
    set x := chosenHilbertBasis H m
    have h1 : ⟪(∑ i : Fin d, P i * D * P i) x, (∑ i : Fin d, P i * D * P i) x⟫_ℂ =
        ∑ i : Fin d, ⟪(P i * D * P i) x, (P i * D * P i) x⟫_ℂ := by
      rw [sum_apply, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · intro j _ hji
        rw [mul_assoc (P i) D (P i), mul_apply_eq_comp,
            ← ContinuousLinearMap.adjoint_inner_right (P i), hP.1 i,
            ← mul_apply_eq_comp, ← mul_assoc (P i) (P j * D) (P j),
            ← mul_assoc (P i) (P j) D, hP.2.2.1 i j hji.symm,
            zero_mul, zero_mul, zero_apply, inner_zero_right]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum] at hre
    simpa only [inner_self_re_eq_norm_sq] using hre
  -- Sum of `(s k)²` equals `∑ i, ∑' n, ((sp i).s n)² = hsOpNormSq D0`!
  have hs_sq_summ : Summable fun k => (s k) ^ 2 := by
    refine summable_of_sum_le (fun _ => sq_nonneg _) (c := hsOpNormSq D0) fun F => ?_
    have h1 := sum_sq_norm_apply_le_hsOpNormSq F u (fun j _ k _ h => hu_orth j k h)
      (fun k _ => by
        by_cases hk : s k = 0; exact Or.inr ((sp (lab k)).e_zero_of_s_zero (idx k) hk)
        exact Or.inl ((sp (lab k)).e_norm_of_s_pos (idx k) (lt_of_le_of_ne ((sp _).s_nonneg _) (Ne.symm hk))))
      hD0_hs
    have heqF : ∑ k ∈ F, ‖D0 (u k)‖ ^ 2 = ∑ k ∈ F, (s k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hD0_apply k]
      by_cases hk : s k = 0
      · simp [hk]
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            (sp (lab k)).e_norm_of_s_pos (idx k) (lt_of_le_of_ne ((sp _).s_nonneg _) (Ne.symm hk)),
            mul_one, sq_abs]
    linarith
  have hhs_eq : hsOpNormSq D0 = ∑' k, (s k) ^ 2 := by
    apply le_antisymm
    · rw [hD0_orth]
      simp_rw [fun i => (sp i).hsOpNormSq_eq]
      -- Bound any finite sum `∑ i, ∑ n ∈ Finset.range N, ((sp i).s n)²` by `∑' k, (s k)²`!
      have hfin : ∀ N : ℕ, ∑ i : Fin d, ∑ n ∈ Finset.range N, ((sp i).s n) ^ 2 ≤ ∑' k, (s k) ^ 2 := by
        intro N
        -- Collect all `k` hitting positive `(sp i).s n` for `n < N`
        let S := (Finset.univ ×ˢ Finset.range N).filter fun p : Fin d × ℕ => 0 < (sp p.1).s p.2
        let f : (Fin d × ℕ) → ℕ := fun p =>
          if h : 0 < (sp p.1).s p.2 then (hhit_pos p.1 p.2 h).choose else 0
        have hf_inj : Set.InjOn f S := by
          intro p hp q hq heq
          have hp_pos : 0 < (sp p.1).s p.2 := (Finset.mem_filter.mp hp).2
          have hq_pos : 0 < (sp q.1).s q.2 := (Finset.mem_filter.mp hq).2
          have hfp := (hhit_pos p.1 p.2 hp_pos).choose_spec
          have hfq := (hhit_pos q.1 q.2 hq_pos).choose_spec
          simp only [f, hp_pos, hq_pos, ↓reduceDIte] at heq
          exact Prod.ext
            (hfp.1.symm.trans (by rw [heq]; exact hfq.1))
            (hfp.2.symm.trans (by rw [heq]; exact hfq.2))
        have hsum_eq : ∑ i : Fin d, ∑ n ∈ Finset.range N, ((sp i).s n) ^ 2 =
            ∑ k ∈ S.image f, (s k) ^ 2 := by
          rw [← Finset.sum_product']
          have hfilt : ∑ p ∈ (Finset.univ : Finset (Fin d)) ×ˢ Finset.range N, ((sp p.1).s p.2) ^ 2 =
              ∑ p ∈ S, ((sp p.1).s p.2) ^ 2 := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hpS => ?_
            have hle0 : (sp p.1).s p.2 ≤ 0 := not_lt.mp (fun h => hpS (Finset.mem_filter.mpr ⟨‹_›, h⟩))
            have h0 : (sp p.1).s p.2 = 0 := le_antisymm hle0 ((sp p.1).s_nonneg p.2)
            simp [h0]
          rw [hfilt, Finset.sum_image hf_inj]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp_pos : 0 < (sp p.1).s p.2 := (Finset.mem_filter.mp hp).2
          have hfp := (hhit_pos p.1 p.2 hp_pos).choose_spec
          simp only [f, hp_pos, ↓reduceDIte, s]
          rw [hfp.1, hfp.2]
        rw [hsum_eq]
        exact hs_sq_summ.sum_le_tsum (S.image f) fun _ _ => sq_nonneg _
      have htend : Filter.Tendsto (fun N => ∑ i : Fin d, ∑ n ∈ Finset.range N, ((sp i).s n) ^ 2)
          Filter.atTop (nhds (∑ i : Fin d, ∑' n, ((sp i).s n) ^ 2)) :=
        tendsto_finsetSum _ fun i _ => (sp i).s_sq_summable.hasSum.tendsto_sum_nat
      exact le_of_tendsto htend (Filter.Eventually.of_forall hfin)
    · exact hs_sq_summ.tsum_le_of_sum_le fun F => by
        have h1 := sum_sq_norm_apply_le_hsOpNormSq F u (fun j _ k _ h => hu_orth j k h)
          (fun k _ => by
            by_cases hk : s k = 0; exact Or.inr ((sp (lab k)).e_zero_of_s_zero (idx k) hk)
            exact Or.inl ((sp (lab k)).e_norm_of_s_pos (idx k) (lt_of_le_of_ne ((sp _).s_nonneg _) (Ne.symm hk))))
          hD0_hs
        have heqF : ∑ k ∈ F, ‖D0 (u k)‖ ^ 2 = ∑ k ∈ F, (s k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hD0_apply k]
          by_cases hk : s k = 0
          · simp [hk]
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
                (sp (lab k)).e_norm_of_s_pos (idx k) (lt_of_le_of_ne ((sp _).s_nonneg _) (Ne.symm hk)),
                mul_one, sq_abs]
        linarith
  -- `HasSum` for `D0 x`!
  have hhasSum_D0 : ∀ x, HasSum (fun k => ((s k : ℂ) * ⟪u k, x⟫_ℂ) • u k) (D0 x) := by
    intro x
    -- Combine the `d` block `HasSum`s via the bijection onto positive `(i, n)`!
    have hD0x : D0 x = ∑ i : Fin d, (P i * D * P i) x := sum_apply _ _ x
    have hsum_blocks : HasSum (fun p : Fin d × ℕ => (((sp p.1).s p.2 : ℂ) * ⟪(sp p.1).e p.2, x⟫_ℂ) • (sp p.1).e p.2) (D0 x) := by
      rw [hD0x]
      have hG : ∀ i : Fin d, HasSum
          (fun p : Fin d × ℕ => if p.1 = i then (((sp i).s p.2 : ℂ) * ⟪(sp i).e p.2, x⟫_ℂ) • (sp i).e p.2 else 0)
          ((P i * D * P i) x) := by
        intro i
        have hinj : Function.Injective (fun n : ℕ => (i, n)) := fun _ _ h => (Prod.mk.inj h).2
        refine (hinj.hasSum_iff fun p hp => ?_).mp ?_
        · have hne : p.1 ≠ i := fun h => hp ⟨p.2, Prod.ext h.symm rfl⟩
          simp [hne]
        · exact ((sp i).hasSum_apply x).congr_fun fun n => by simp
      have htot := hasSum_sum fun i (_ : i ∈ Finset.univ) => hG i
      refine htot.congr_fun fun p => ?_
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro i _ hip; simp [hip.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Match positive-eigenvalue terms via injection `k ↦ (lab k, idx k)`!
    have hbij : HasSum (fun k => ((s k : ℂ) * ⟪u k, x⟫_ℂ) • u k) (D0 x) := by
      -- Map `g : ℕ → Fin d × ℕ := fun k => (lab k, idx k)` is injective and covers all nonzero terms!
      have hg_inj : Function.Injective (fun k => (lab k, idx k)) := fun j k h => hpair_inj j k h
      have hzero_out : ∀ p : Fin d × ℕ, p ∉ Set.range (fun k => (lab k, idx k)) →
          (((sp p.1).s p.2 : ℂ) * ⟪(sp p.1).e p.2, x⟫_ℂ) • (sp p.1).e p.2 = 0 := by
        intro p hp
        have h0 : (sp p.1).s p.2 = 0 := by
          by_contra hne
          obtain ⟨k, hk1, hk2⟩ := hhit_pos p.1 p.2 (lt_of_le_of_ne ((sp p.1).s_nonneg p.2) (Ne.symm hne))
          exact hp ⟨k, Prod.ext hk1 hk2⟩
        simp [h0]
      exact (hg_inj.hasSum_iff hzero_out).mpr hsum_blocks
    exact hbij
  exact ⟨s, lab, u, fun k => (sp (lab k)).s_nonneg (idx k), hs_anti,
    fun k hk => (sp (lab k)).e_zero_of_s_zero (idx k) hk,
    fun k hk => (sp (lab k)).e_norm_of_s_pos (idx k) hk,
    hu_orth, fun k => hP_eig (lab k) (idx k), hD0_apply, hs_sq_summ, hhs_eq, hhasSum_D0⟩

/-- Finite Abel-summation substochastic trace inequality:
for antitone nonnegative `a, b : ℕ → ℝ` and `M : ℕ → ℕ → ℝ` with `M ≥ 0`, row sums `≤ 1`, col sums `≤ 1`:
`∑ j ∈ range N, ∑ k ∈ range N, a j * b k * M j k ≤ ∑ k ∈ range N, a k * b k`. -/
lemma finite_substochastic_trace_le (N : ℕ) {a b : ℕ → ℝ}
    (ha_nn : ∀ j, 0 ≤ a j) (hb_nn : ∀ k, 0 ≤ b k)
    (ha_anti : Antitone a) (hb_anti : Antitone b)
    {M : ℕ → ℕ → ℝ} (hM_nn : ∀ j k, 0 ≤ M j k)
    (hrow : ∀ j < N, ∑ k ∈ Finset.range N, M j k ≤ 1)
    (hcol : ∀ k < N, ∑ j ∈ Finset.range N, M j k ≤ 1) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, a j * b k * M j k ≤
      ∑ k ∈ Finset.range N, a k * b k := by
  let Δa : ℕ → ℝ := fun p => if p + 1 < N then a p - a (p + 1) else a p
  let Δb : ℕ → ℝ := fun q => if q + 1 < N then b q - b (q + 1) else b q
  have hΔa_nn : ∀ p, 0 ≤ Δa p := fun p => by
    dsimp only [Δa]; split_ifs
    · exact sub_nonneg.mpr (ha_anti (Nat.le_succ p))
    · exact ha_nn p
  have hΔb_nn : ∀ q, 0 ≤ Δb q := fun q => by
    dsimp only [Δb]; split_ifs
    · exact sub_nonneg.mpr (hb_anti (Nat.le_succ q))
    · exact hb_nn q
  have ha_tel : ∀ j < N, a j = ∑ p ∈ Finset.Ico j N, Δa p := by
    intro j hj
    -- Induction downward from `N` via `k = N - 1 - j`!
    have hind : ∀ t : ℕ, t < N → a (N - 1 - t) = ∑ p ∈ Finset.Ico (N - 1 - t) N, Δa p := by
      intro t
      induction t with
      | zero =>
        intro ht
        have hIco : Finset.Ico (N - 1) N = {N - 1} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [Nat.sub_zero, hIco, Finset.sum_singleton]
        dsimp only [Δa]; rw [ite_eq_right (by omega)]
      | succ t ih =>
        intro ht
        have hidx : N - 1 - (t + 1) + 1 = N - 1 - t := by omega
        have hsplit : Finset.Ico (N - 1 - (t + 1)) N =
            insert (N - 1 - (t + 1)) (Finset.Ico (N - 1 - t) N) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : (N - 1 - (t + 1)) ∉ Finset.Ico (N - 1 - t) N := by
          simp only [Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert hnot, ← ih (by omega)]
        dsimp only [Δa]
        rw [ite_eq_left (by omega), hidx]; ring
    have h1 := hind (N - 1 - j) (by omega)
    rwa [show N - 1 - (N - 1 - j) = j by omega] at h1
  have hb_tel : ∀ k < N, b k = ∑ q ∈ Finset.Ico k N, Δb q := by
    intro k hk
    have hind : ∀ t : ℕ, t < N → b (N - 1 - t) = ∑ q ∈ Finset.Ico (N - 1 - t) N, Δb q := by
      intro t
      induction t with
      | zero =>
        intro ht
        have hIco : Finset.Ico (N - 1) N = {N - 1} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [Nat.sub_zero, hIco, Finset.sum_singleton]
        dsimp only [Δb]; rw [ite_eq_right (by omega)]
      | succ t ih =>
        intro ht
        have hidx : N - 1 - (t + 1) + 1 = N - 1 - t := by omega
        have hsplit : Finset.Ico (N - 1 - (t + 1)) N =
            insert (N - 1 - (t + 1)) (Finset.Ico (N - 1 - t) N) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : (N - 1 - (t + 1)) ∉ Finset.Ico (N - 1 - t) N := by
          simp only [Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert hnot, ← ih (by omega)]
        dsimp only [Δb]
        rw [ite_eq_left (by omega), hidx]; ring
    have h1 := hind (N - 1 - k) (by omega)
    rwa [show N - 1 - (N - 1 - k) = k by omega] at h1
  -- Rewrite BOTH sides as sums over `p, q ∈ range N` with weights `Δa p * Δb q`!
  have hgeneral : ∀ (W : ℕ → ℕ → ℝ),
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, a j * b k * W j k) =
        ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
          Δa p * Δb q * (∑ j ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (q + 1), W j k) := by
    intro W
    have h1 : ∀ j ∈ Finset.range N, ∀ k ∈ Finset.range N,
        a j * b k * W j k =
          ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
            if j ≤ p ∧ k ≤ q then Δa p * Δb q * W j k else 0 := by
      intro j hj k hk
      rw [ha_tel j (Finset.mem_range.mp hj), hb_tel k (Finset.mem_range.mp hk)]
      have hIco_a : ∑ p ∈ Finset.Ico j N, Δa p = ∑ p ∈ Finset.range N, if j ≤ p then Δa p else 0 := by
        rw [← Finset.sum_filter]
        congr 1; ext p; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      have hIco_b : ∑ q ∈ Finset.Ico k N, Δb q = ∑ q ∈ Finset.range N, if k ≤ q then Δb q else 0 := by
        rw [← Finset.sum_filter]
        congr 1; ext q; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [hIco_a, hIco_b, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hjp : j ≤ p <;> by_cases hkq : k ≤ q <;> simp [hjp, hkq]
    calc ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, a j * b k * W j k
        = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
              if j ≤ p ∧ k ≤ q then Δa p * Δb q * W j k else 0 :=
          Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => h1 j hj k hk
      _ = ∑ j ∈ Finset.range N, ∑ p ∈ Finset.range N,
            ∑ k ∈ Finset.range N, ∑ q ∈ Finset.range N,
              if j ≤ p ∧ k ≤ q then Δa p * Δb q * W j k else 0 :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ p ∈ Finset.range N, ∑ j ∈ Finset.range N,
            ∑ k ∈ Finset.range N, ∑ q ∈ Finset.range N,
              if j ≤ p ∧ k ≤ q then Δa p * Δb q * W j k else 0 := Finset.sum_comm
      _ = ∑ p ∈ Finset.range N, ∑ j ∈ Finset.range N,
            ∑ q ∈ Finset.range N, ∑ k ∈ Finset.range N,
              if j ≤ p ∧ k ≤ q then Δa p * Δb q * W j k else 0 :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
            ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
              if j ≤ p ∧ k ≤ q then Δa p * Δb q * W j k else 0 :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
            Δa p * Δb q * (∑ j ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (q + 1), W j k) := by
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
          have hpN : p < N := Finset.mem_range.mp hp
          have hqN : q < N := Finset.mem_range.mp hq
          rw [Finset.mul_sum]
          have hfilter_j : ∀ j ∈ Finset.range N,
              (∑ k ∈ Finset.range N, if j ≤ p ∧ k ≤ q then Δa p * Δb q * W j k else 0) =
                if j ≤ p then Δa p * Δb q * ∑ k ∈ Finset.range (q + 1), W j k else 0 := by
            intro j _
            by_cases hjp : j ≤ p
            · simp only [hjp, true_and, ↓reduceIte, Finset.mul_sum]
              rw [← Finset.sum_filter]
              congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
            · simp [hjp]
          rw [Finset.sum_congr rfl hfilter_j, ← Finset.sum_filter]
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hgeneral M]
  have hdiag : ∑ k ∈ Finset.range N, a k * b k =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, a j * b k * (if j = k then 1 else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro h; exact absurd hj h
  rw [hdiag, hgeneral (fun j k => if j = k then 1 else 0)]
  refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hΔa_nn p) (hΔb_nn q))
  have hpN : p < N := Finset.mem_range.mp hp
  have hqN : q < N := Finset.mem_range.mp hq
  -- RHS sum of Kronecker delta is `min (p + 1) (q + 1)`!
  have hrhs : ∑ j ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (q + 1), (if j = k then (1 : ℝ) else 0) =
      (min (p + 1) (q + 1) : ℝ) := by
    have h1 : ∀ j ∈ Finset.range (p + 1),
        (∑ k ∈ Finset.range (q + 1), if j = k then (1 : ℝ) else 0) =
          if j < q + 1 then 1 else 0 := by
      intro j _
      by_cases hj : j < q + 1
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hjk : j ≠ k := by have := Finset.mem_range.mp hk; omega
        simp [hjk]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.range (p + 1)).filter (fun j => j < q + 1) = Finset.range (min (p + 1) (q + 1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    rw [hfilt, Finset.card_range, Nat.cast_min, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  rw [hrhs]
  apply le_min
  · calc ∑ j ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (q + 1), M j k
        ≤ ∑ j ∈ Finset.range (p + 1), ∑ k ∈ Finset.range N, M j k :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ => hM_nn _ _
      _ ≤ ∑ _j ∈ Finset.range (p + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun j hj => hrow j (by have := Finset.mem_range.mp hj; omega)
      _ = (p + 1 : ℝ) := by simp
  · rw [Finset.sum_comm]
    calc ∑ k ∈ Finset.range (q + 1), ∑ j ∈ Finset.range (p + 1), M j k
        ≤ ∑ k ∈ Finset.range (q + 1), ∑ j ∈ Finset.range N, M j k :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ => hM_nn _ _
      _ ≤ ∑ _k ∈ Finset.range (q + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun k hk => hcol k (by have := Finset.mem_range.mp hk; omega)
      _ = (q + 1 : ℝ) := by simp

/-- **Section 2 Decreasing-Eigenvalue Trace Inequality:**
For any two positive self-adjoint HS operators `D₁, D₂` with decreasing spectral lists
`(s₁, e₁)` and `(s₂, u₂)`:
`∑' k, (s₁ k - s₂ k)² ≤ hsOpNormSq (D₁ - D₂)`. -/
lemma tsum_sq_sub_le_hsOpNormSq_sub {D₁ D₂ : H →L[ℂ] H}
    (_hD₁sa : ContinuousLinearMap.adjoint D₁ = D₁)
    (_hD₂sa : ContinuousLinearMap.adjoint D₂ = D₂)
    (hD₁hs : IsHSOp D₁) (hD₂hs : IsHSOp D₂)
    {s₁ s₂ : ℕ → ℝ} {e₁ e₂ : ℕ → H}
    (hs₁_nn : ∀ k, 0 ≤ s₁ k) (hs₂_nn : ∀ k, 0 ≤ s₂ k)
    (hs₁_anti : Antitone s₁) (hs₂_anti : Antitone s₂)
    (he₁_norm : ∀ k, 0 < s₁ k → ‖e₁ k‖ = 1) (he₁_zero : ∀ k, s₁ k = 0 → e₁ k = 0)
    (he₂_norm : ∀ k, 0 < s₂ k → ‖e₂ k‖ = 1) (he₂_zero : ∀ k, s₂ k = 0 → e₂ k = 0)
    (he₁_orth : ∀ j k, j ≠ k → ⟪e₁ j, e₁ k⟫_ℂ = 0)
    (he₂_orth : ∀ j k, j ≠ k → ⟪e₂ j, e₂ k⟫_ℂ = 0)
    (hD₁_e : ∀ k, D₁ (e₁ k) = (s₁ k : ℂ) • e₁ k)
    (hD₂_e : ∀ k, D₂ (e₂ k) = (s₂ k : ℂ) • e₂ k)
    (hs₁_summ : Summable fun k => (s₁ k) ^ 2)
    (hs₂_summ : Summable fun k => (s₂ k) ^ 2)
    (hD₁_norm : hsOpNormSq D₁ = ∑' k, (s₁ k) ^ 2)
    (hD₂_norm : hsOpNormSq D₂ = ∑' k, (s₂ k) ^ 2)
    (_hD₁_sum : ∀ x, HasSum (fun k => ((s₁ k : ℂ) * ⟪e₁ k, x⟫_ℂ) • e₁ k) (D₁ x))
    (_hD₂_sum : ∀ x, HasSum (fun k => ((s₂ k : ℂ) * ⟪e₂ k, x⟫_ℂ) • e₂ k) (D₂ x)) :
    Summable (fun k => (s₁ k - s₂ k) ^ 2) ∧
    (∑' k, (s₁ k - s₂ k) ^ 2) ≤ hsOpNormSq (D₁ - D₂) := by
  have hprod_summ : Summable fun k => s₁ k * s₂ k := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hs₁_nn k) (hs₂_nn k)) (fun k => ?_)
      ((hs₁_summ.add hs₂_summ).div_const 2)
    nlinarith [sq_nonneg (s₁ k - s₂ k)]
  have hdiff_summ : Summable fun k => (s₁ k - s₂ k) ^ 2 := by
    have hfun : (fun k => (s₁ k - s₂ k) ^ 2) = fun k => (s₁ k) ^ 2 - 2 * (s₁ k * s₂ k) + (s₂ k) ^ 2 := by
      ext k; ring
    rw [hfun]
    exact (hs₁_summ.sub (hprod_summ.mul_left 2)).add hs₂_summ
  refine ⟨hdiff_summ, ?_⟩
  have hdiff_eq : ∑' k, (s₁ k - s₂ k) ^ 2 = (∑' k, (s₁ k) ^ 2) - 2 * (∑' k, s₁ k * s₂ k) + (∑' k, (s₂ k) ^ 2) := by
    have hfun : (fun k => (s₁ k - s₂ k) ^ 2) = fun k => (s₁ k) ^ 2 - 2 * (s₁ k * s₂ k) + (s₂ k) ^ 2 := by
      ext k; ring
    rw [hfun, (hs₁_summ.sub (hprod_summ.mul_left 2)).tsum_add hs₂_summ,
        hs₁_summ.tsum_sub (hprod_summ.mul_left 2), tsum_mul_left]
  rw [hdiff_eq, hsOpNormSq_sub hD₁hs hD₂hs, hD₁_norm, hD₂_norm]
  -- It suffices to prove `(hsOpInner D₁ D₂).re ≤ ∑' k, s₁ k * s₂ k`!
  suffices htr : (hsOpInner D₁ D₂).re ≤ ∑' k, s₁ k * s₂ k by linarith
  -- Form the squared-overlap matrix and bound the real inner product using finite-rank truncations.
  let M : ℕ → ℕ → ℝ := fun j k => ‖⟪e₁ j, e₂ k⟫_ℂ‖ ^ 2
  have hM_nn : ∀ j k, 0 ≤ M j k := fun _ _ => sq_nonneg _
  have hrow_le : ∀ N j, ∑ k ∈ Finset.range N, M j k ≤ 1 := by
    intro N j
    by_cases hj : s₁ j = 0
    · simp [M, he₁_zero j hj]
    have hnormF : ∀ k ∈ Finset.range N, ‖e₂ k‖ = 1 ∨ e₂ k = 0 := fun k _ => by
      by_cases hk : s₂ k = 0; exact Or.inr (he₂_zero k hk)
      exact Or.inl (he₂_norm k (lt_of_le_of_ne (hs₂_nn k) (Ne.symm hk)))
    have hP := norm_finiteOrthoProj_le_one (Finset.range N) e₂ (fun a _ b _ h => he₂_orth a b h) hnormF
    have hsq : ‖finiteOrthoProj (Finset.range N) e₂ (e₁ j)‖ ^ 2 = ∑ k ∈ Finset.range N, M j k := by
      have h1 : ‖finiteOrthoProj (Finset.range N) e₂ (e₁ j)‖ ^ 2 =
          (⟪e₁ j, finiteOrthoProj (Finset.range N) e₂ (e₁ j)⟫_ℂ).re := by
        have h2 : ⟪finiteOrthoProj (Finset.range N) e₂ (e₁ j), finiteOrthoProj (Finset.range N) e₂ (e₁ j)⟫_ℂ =
            ⟪e₁ j, finiteOrthoProj (Finset.range N) e₂ (e₁ j)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right (finiteOrthoProj (Finset.range N) e₂) (e₁ j)
                (finiteOrthoProj (Finset.range N) e₂ (e₁ j)),
              finiteOrthoProj_selfAdjoint, ← mul_apply_eq_comp,
              finiteOrthoProj_idem (Finset.range N) e₂ (fun a _ b _ h => he₂_orth a b h) hnormF]
        have hre := congrArg Complex.re h2
        rwa [inner_self_re_eq_norm_sq] at hre
      rw [h1, finiteOrthoProj_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right, ← inner_conj_symm (e₁ j) (e₂ k), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re, ← inner_conj_symm (e₂ k) (e₁ j), RCLike.norm_conj]
    rw [← hsq]
    have h1 := (finiteOrthoProj (Finset.range N) e₂).le_opNorm (e₁ j)
    rw [he₁_norm j (lt_of_le_of_ne (hs₁_nn j) (Ne.symm hj)), mul_one] at h1
    calc ‖finiteOrthoProj (Finset.range N) e₂ (e₁ j)‖ ^ 2
        ≤ ‖finiteOrthoProj (Finset.range N) e₂‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP 2
      _ = 1 := one_pow 2
  have hcol_le : ∀ N k, ∑ j ∈ Finset.range N, M j k ≤ 1 := by
    intro N k
    by_cases hk : s₂ k = 0
    · simp [M, he₂_zero k hk]
    have hnormF : ∀ j ∈ Finset.range N, ‖e₁ j‖ = 1 ∨ e₁ j = 0 := fun j _ => by
      by_cases hj : s₁ j = 0; exact Or.inr (he₁_zero j hj)
      exact Or.inl (he₁_norm j (lt_of_le_of_ne (hs₁_nn j) (Ne.symm hj)))
    have hP := norm_finiteOrthoProj_le_one (Finset.range N) e₁ (fun a _ b _ h => he₁_orth a b h) hnormF
    have hsq : ‖finiteOrthoProj (Finset.range N) e₁ (e₂ k)‖ ^ 2 = ∑ j ∈ Finset.range N, M j k := by
      have h1 : ‖finiteOrthoProj (Finset.range N) e₁ (e₂ k)‖ ^ 2 =
          (⟪e₂ k, finiteOrthoProj (Finset.range N) e₁ (e₂ k)⟫_ℂ).re := by
        have h2 : ⟪finiteOrthoProj (Finset.range N) e₁ (e₂ k), finiteOrthoProj (Finset.range N) e₁ (e₂ k)⟫_ℂ =
            ⟪e₂ k, finiteOrthoProj (Finset.range N) e₁ (e₂ k)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right (finiteOrthoProj (Finset.range N) e₁) (e₂ k)
                (finiteOrthoProj (Finset.range N) e₁ (e₂ k)),
              finiteOrthoProj_selfAdjoint, ← mul_apply_eq_comp,
              finiteOrthoProj_idem (Finset.range N) e₁ (fun a _ b _ h => he₁_orth a b h) hnormF]
        have hre := congrArg Complex.re h2
        rwa [inner_self_re_eq_norm_sq] at hre
      rw [h1, finiteOrthoProj_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, ← inner_conj_symm (e₂ k) (e₁ j), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [← hsq]
    have h1 := (finiteOrthoProj (Finset.range N) e₁).le_opNorm (e₂ k)
    rw [he₂_norm k (lt_of_le_of_ne (hs₂_nn k) (Ne.symm hk)), mul_one] at h1
    calc ‖finiteOrthoProj (Finset.range N) e₁ (e₂ k)‖ ^ 2
        ≤ ‖finiteOrthoProj (Finset.range N) e₁‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP 2
      _ = 1 := one_pow 2
  -- Finite-rank truncation `D₁_N, D₂_N`: `hsOpInner (rankOneOp u u) T = ⟪u, T u⟫`!
  have hhsOpInner_rankOne : ∀ (u : H) (T : H →L[ℂ] H),
      hsOpInner (rankOneOp u u) T = ⟪u, T u⟫_ℂ := by
    intro u T
    unfold hsOpInner
    have hfun : (fun i : (exists_hilbertBasis ℂ H).choose =>
        ⟪rankOneOp u u (chosenHilbertBasis H i), T (chosenHilbertBasis H i)⟫_ℂ) =
        (fun i => ⟪ContinuousLinearMap.adjoint T u, chosenHilbertBasis H i⟫_ℂ *
          ⟪chosenHilbertBasis H i, u⟫_ℂ) := by
      ext i
      rw [rankOneOp_apply, inner_smul_left, inner_conj_symm,
          ← ContinuousLinearMap.adjoint_inner_left T, mul_comm]
    rw [hfun]
    have hrepr : HasSum (fun i => ⟪chosenHilbertBasis H i, u⟫_ℂ • chosenHilbertBasis H i) u := by
      simpa [HilbertBasis.repr_apply_apply] using (chosenHilbertBasis H).hasSum_repr u
    have hc := (Continuous.inner (𝕜 := ℂ) (continuous_const (y := ContinuousLinearMap.adjoint T u)) continuous_id).tendsto u |>.comp hrepr
    have hhas : HasSum (fun i => ⟪ContinuousLinearMap.adjoint T u, chosenHilbertBasis H i⟫_ℂ *
        ⟪chosenHilbertBasis H i, u⟫_ℂ) ⟪ContinuousLinearMap.adjoint T u, u⟫_ℂ := by
      refine hc.congr fun F => ?_
      simp [inner_sum, inner_smul_right, mul_comm]
    rw [hhas.tsum_eq, ContinuousLinearMap.adjoint_inner_left]
  have hhsOpInner_add_left : ∀ {A B C : H →L[ℂ] H}, IsHSOp A → IsHSOp B → IsHSOp C →
      hsOpInner (A + B) C = hsOpInner A C + hsOpInner B C := by
    intro A B C hA hB hC
    unfold hsOpInner
    simp only [add_apply, inner_add_left]
    exact (summable_hsOpInner_terms hA hC).tsum_add (summable_hsOpInner_terms hB hC)
  have hhsOpInner_sub_left : ∀ {A B C : H →L[ℂ] H}, IsHSOp A → IsHSOp B → IsHSOp C →
      hsOpInner (A - B) C = hsOpInner A C - hsOpInner B C := by
    intro A B C hA hB hC
    unfold hsOpInner
    simp only [sub_apply, inner_sub_left]
    exact (summable_hsOpInner_terms hA hC).tsum_sub (summable_hsOpInner_terms hB hC)
  have hhsOpInner_sub_right : ∀ {A B C : H →L[ℂ] H}, IsHSOp A → IsHSOp B → IsHSOp C →
      hsOpInner A (B - C) = hsOpInner A B - hsOpInner A C := by
    intro A B C hA hB hC
    unfold hsOpInner
    simp only [sub_apply, inner_sub_right]
    exact (summable_hsOpInner_terms hA hB).tsum_sub (summable_hsOpInner_terms hA hC)
  have hhsOpInner_sum_left : ∀ (F : Finset ℕ) (f : ℕ → (H →L[ℂ] H)) (C : H →L[ℂ] H),
      (∀ k ∈ F, IsHSOp (f k)) → IsHSOp C →
      hsOpInner (∑ k ∈ F, f k) C = ∑ k ∈ F, hsOpInner (f k) C := by
    intro F f C hf hC
    classical
    induction F using Finset.induction_on with
    | empty => unfold hsOpInner; simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha,
          hhsOpInner_add_left (hf a (Finset.mem_insert_self a t))
            (isHSOp_sum t f fun k hk => hf k (Finset.mem_insert_of_mem hk)) hC,
          Finset.sum_insert ha, ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]
  have hhsOpInner_smul_left : ∀ (c : ℂ) (A B : H →L[ℂ] H),
      hsOpInner (c • A) B = starRingEnd ℂ c * hsOpInner A B := by
    intro c A B; unfold hsOpInner; simp [smul_apply, inner_smul_left, tsum_mul_left]
  let D₁N : ℕ → (H →L[ℂ] H) := fun N => ∑ j ∈ Finset.range N, (s₁ j : ℂ) • rankOneOp (e₁ j) (e₁ j)
  let D₂N : ℕ → (H →L[ℂ] H) := fun N => ∑ k ∈ Finset.range N, (s₂ k : ℂ) • rankOneOp (e₂ k) (e₂ k)
  have hD₁N_hs : ∀ N, IsHSOp (D₁N N) := fun N =>
    isHSOp_sum _ _ fun j _ => isHSOp_smul _ (isHSOp_rankOneOp _ _)
  have hD₂N_hs : ∀ N, IsHSOp (D₂N N) := fun N =>
    isHSOp_sum _ _ fun k _ => isHSOp_smul _ (isHSOp_rankOneOp _ _)
  have hD₁N_apply : ∀ N j, j < N → D₁N N (e₁ j) = (s₁ j : ℂ) • e₁ j := by
    intro N j hj
    dsimp only [D₁N]
    rw [sum_apply, Finset.sum_eq_single j]
    · by_cases h0 : s₁ j = 0
      · simp [h0]
      · simp only [smul_apply, rankOneOp_apply, inner_self_eq_norm_sq_to_K,
          he₁_norm j (lt_of_le_of_ne (hs₁_nn j) (Ne.symm h0)), RCLike.ofReal_one, one_pow, one_smul]
    · intro i _ hij; simp [rankOneOp_apply, he₁_orth i j hij]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  have hD₂N_apply : ∀ N k, k < N → D₂N N (e₂ k) = (s₂ k : ℂ) • e₂ k := by
    intro N k hk
    dsimp only [D₂N]
    rw [sum_apply, Finset.sum_eq_single k]
    · by_cases h0 : s₂ k = 0
      · simp [h0]
      · simp only [smul_apply, rankOneOp_apply, inner_self_eq_norm_sq_to_K,
          he₂_norm k (lt_of_le_of_ne (hs₂_nn k) (Ne.symm h0)), RCLike.ofReal_one, one_pow, one_smul]
    · intro i _ hik; simp [rankOneOp_apply, he₂_orth i k hik]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  have hD₁_tail : ∀ N, hsOpNormSq (D₁ - D₁N N) = hsOpNormSq D₁ - ∑ j ∈ Finset.range N, (s₁ j) ^ 2 := by
    intro N
    have horth : hsOpInner (D₁N N) (D₁ - D₁N N) = 0 := by
      rw [hhsOpInner_sum_left _ _ _ (fun j _ => isHSOp_smul _ (isHSOp_rankOneOp _ _)) (isHSOp_sub hD₁hs (hD₁N_hs N))]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hhsOpInner_smul_left, hhsOpInner_rankOne, sub_apply, hD₁_e j,
          hD₁N_apply N j (Finset.mem_range.mp hj), sub_self, inner_zero_right, mul_zero]
    have hnormN : hsOpNormSq (D₁N N) = ∑ j ∈ Finset.range N, (s₁ j) ^ 2 := by
      have hself : hsOpInner (D₁N N) (D₁N N) = (hsOpNormSq (D₁N N) : ℂ) := by
        unfold hsOpInner hsOpNormSq
        rw [Complex.ofReal_tsum]
        congr 1; ext i; rw [inner_self_eq_norm_sq_to_K]; exact (Complex.ofReal_pow _ 2).symm
      have hval : hsOpInner (D₁N N) (D₁N N) = ((∑ j ∈ Finset.range N, (s₁ j) ^ 2 : ℝ) : ℂ) := by
        rw [hhsOpInner_sum_left _ _ _ (fun j _ => isHSOp_smul _ (isHSOp_rankOneOp _ _)) (hD₁N_hs N),
            Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hhsOpInner_smul_left, Complex.conj_ofReal, hhsOpInner_rankOne,
            hD₁N_apply N j (Finset.mem_range.mp hj), inner_smul_right]
        by_cases h0 : s₁ j = 0
        · simp [h0]
        · rw [inner_self_eq_norm_sq_to_K, he₁_norm j (lt_of_le_of_ne (hs₁_nn j) (Ne.symm h0)),
              RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_pow, sq]
      exact Complex.ofReal_injective (hself.symm.trans hval)
    have hadd : D₁ = D₁N N + (D₁ - D₁N N) := by abel
    have hpyth := hsOpNormSq_add (hD₁N_hs N) (isHSOp_sub hD₁hs (hD₁N_hs N))
    rw [← hadd, horth, hnormN] at hpyth
    simp only [Complex.zero_re, mul_zero, add_zero] at hpyth
    linarith
  have hD₂_tail : ∀ N, hsOpNormSq (D₂ - D₂N N) = hsOpNormSq D₂ - ∑ k ∈ Finset.range N, (s₂ k) ^ 2 := by
    intro N
    have horth : hsOpInner (D₂N N) (D₂ - D₂N N) = 0 := by
      rw [hhsOpInner_sum_left _ _ _ (fun k _ => isHSOp_smul _ (isHSOp_rankOneOp _ _)) (isHSOp_sub hD₂hs (hD₂N_hs N))]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hhsOpInner_smul_left, hhsOpInner_rankOne, sub_apply, hD₂_e k,
          hD₂N_apply N k (Finset.mem_range.mp hk), sub_self, inner_zero_right, mul_zero]
    have hnormN : hsOpNormSq (D₂N N) = ∑ k ∈ Finset.range N, (s₂ k) ^ 2 := by
      have hself : hsOpInner (D₂N N) (D₂N N) = (hsOpNormSq (D₂N N) : ℂ) := by
        unfold hsOpInner hsOpNormSq
        rw [Complex.ofReal_tsum]
        congr 1; ext i; rw [inner_self_eq_norm_sq_to_K]; exact (Complex.ofReal_pow _ 2).symm
      have hval : hsOpInner (D₂N N) (D₂N N) = ((∑ k ∈ Finset.range N, (s₂ k) ^ 2 : ℝ) : ℂ) := by
        rw [hhsOpInner_sum_left _ _ _ (fun k _ => isHSOp_smul _ (isHSOp_rankOneOp _ _)) (hD₂N_hs N),
            Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hhsOpInner_smul_left, Complex.conj_ofReal, hhsOpInner_rankOne,
            hD₂N_apply N k (Finset.mem_range.mp hk), inner_smul_right]
        by_cases h0 : s₂ k = 0
        · simp [h0]
        · rw [inner_self_eq_norm_sq_to_K, he₂_norm k (lt_of_le_of_ne (hs₂_nn k) (Ne.symm h0)),
              RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_pow, sq]
      exact Complex.ofReal_injective (hself.symm.trans hval)
    have hadd : D₂ = D₂N N + (D₂ - D₂N N) := by abel
    have hpyth := hsOpNormSq_add (hD₂N_hs N) (isHSOp_sub hD₂hs (hD₂N_hs N))
    rw [← hadd, horth, hnormN] at hpyth
    simp only [Complex.zero_re, mul_zero, add_zero] at hpyth
    linarith
  have hinnerN_le : ∀ N, (hsOpInner (D₁N N) (D₂N N)).re ≤ ∑' k, s₁ k * s₂ k := by
    intro N
    have hval : (hsOpInner (D₁N N) (D₂N N)).re =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, s₁ j * s₂ k * M j k := by
      rw [hhsOpInner_sum_left _ _ _ (fun j _ => isHSOp_smul _ (isHSOp_rankOneOp _ _)) (hD₂N_hs N),
          Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hhsOpInner_smul_left, Complex.conj_ofReal, hhsOpInner_rankOne]
      dsimp only [D₂N]
      rw [sum_apply, inner_sum, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [smul_apply, rankOneOp_apply, inner_smul_right]
      have hprod : (s₁ j : ℂ) * ((s₂ k : ℂ) * (⟪e₂ k, e₁ j⟫_ℂ * ⟪e₁ j, e₂ k⟫_ℂ)) =
          ((s₁ j * s₂ k * M j k : ℝ) : ℂ) := by
        have h1 : ⟪e₂ k, e₁ j⟫_ℂ * ⟪e₁ j, e₂ k⟫_ℂ = ((M j k : ℝ) : ℂ) := by
          rw [mul_comm, ← inner_conj_symm (e₂ k) (e₁ j), Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1]; push_cast; ring
      rw [hprod, Complex.ofReal_re]
    rw [hval]
    calc ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, s₁ j * s₂ k * M j k
        ≤ ∑ k ∈ Finset.range N, s₁ k * s₂ k :=
          finite_substochastic_trace_le N hs₁_nn hs₂_nn hs₁_anti hs₂_anti hM_nn
            (fun j _ => hrow_le N j) (fun k _ => hcol_le N k)
      _ ≤ ∑' k, s₁ k * s₂ k :=
          hprod_summ.sum_le_tsum (Finset.range N) fun k _ => mul_nonneg (hs₁_nn k) (hs₂_nn k)
  -- Show `(hsOpInner (D₁N N) (D₂N N)).re → (hsOpInner D₁ D₂).re`!
  have htend1 : Filter.Tendsto (fun N => Real.sqrt (hsOpNormSq (D₁ - D₁N N))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N => hsOpNormSq D₁ - ∑ j ∈ Finset.range N, (s₁ j) ^ 2)
        Filter.atTop (nhds 0) := by
      have ht := tendsto_const_nhds (x := ∑' k, (s₁ k) ^ 2).sub hs₁_summ.hasSum.tendsto_sum_nat
      rw [sub_self] at ht
      simpa only [hD₁_norm] using ht
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    exact h2.congr fun N => by dsimp only [Function.comp_apply]; rw [hD₁_tail N]
  have htend2 : Filter.Tendsto (fun N => Real.sqrt (hsOpNormSq (D₂ - D₂N N))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N => hsOpNormSq D₂ - ∑ k ∈ Finset.range N, (s₂ k) ^ 2)
        Filter.atTop (nhds 0) := by
      have ht := tendsto_const_nhds (x := ∑' k, (s₂ k) ^ 2).sub hs₂_summ.hasSum.tendsto_sum_nat
      rw [sub_self] at ht
      simpa only [hD₂_norm] using ht
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    exact h2.congr fun N => by dsimp only [Function.comp_apply]; rw [hD₂_tail N]
  have hdiff_le : ∀ N, (hsOpInner D₁ D₂).re - (hsOpInner (D₁N N) (D₂N N)).re ≤
      Real.sqrt (hsOpNormSq (D₁ - D₁N N)) * Real.sqrt (hsOpNormSq D₂) +
      Real.sqrt (hsOpNormSq D₁) * Real.sqrt (hsOpNormSq (D₂ - D₂N N)) := by
    intro N
    have hdec : hsOpInner D₁ D₂ - hsOpInner (D₁N N) (D₂N N) =
        hsOpInner (D₁ - D₁N N) D₂ + hsOpInner (D₁N N) (D₂ - D₂N N) := by
      rw [hhsOpInner_sub_left hD₁hs (hD₁N_hs N) hD₂hs,
          hhsOpInner_sub_right (hD₁N_hs N) hD₂hs (hD₂N_hs N)]
      ring
    have hre := congrArg Complex.re hdec
    simp only [Complex.sub_re, Complex.add_re] at hre
    rw [hre]
    have h1 := (abs_le.mp (hsOpInner_re_le (isHSOp_sub hD₁hs (hD₁N_hs N)) hD₂hs)).2
    have h2 := (abs_le.mp (hsOpInner_re_le (hD₁N_hs N) (isHSOp_sub hD₂hs (hD₂N_hs N)))).2
    have hNle : Real.sqrt (hsOpNormSq (D₁N N)) ≤ Real.sqrt (hsOpNormSq D₁) := by
      apply Real.sqrt_le_sqrt
      have h1' := hD₁_tail N
      have hnn := hsOpNormSq_nonneg (D₁ - D₁N N)
      have hnormN : hsOpNormSq (D₁N N) = ∑ j ∈ Finset.range N, (s₁ j) ^ 2 := by
        have hself : hsOpInner (D₁N N) (D₁N N) = (hsOpNormSq (D₁N N) : ℂ) := by
          unfold hsOpInner hsOpNormSq
          rw [Complex.ofReal_tsum]
          congr 1; ext i; rw [inner_self_eq_norm_sq_to_K]; exact (Complex.ofReal_pow _ 2).symm
        have hval : hsOpInner (D₁N N) (D₁N N) = ((∑ j ∈ Finset.range N, (s₁ j) ^ 2 : ℝ) : ℂ) := by
          rw [hhsOpInner_sum_left _ _ _ (fun j _ => isHSOp_smul _ (isHSOp_rankOneOp _ _)) (hD₁N_hs N),
              Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hhsOpInner_smul_left, Complex.conj_ofReal, hhsOpInner_rankOne,
              hD₁N_apply N j (Finset.mem_range.mp hj), inner_smul_right]
          by_cases h0 : s₁ j = 0
          · simp [h0]
          · rw [inner_self_eq_norm_sq_to_K, he₁_norm j (lt_of_le_of_ne (hs₁_nn j) (Ne.symm h0)),
                RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_pow, sq]
        exact Complex.ofReal_injective (hself.symm.trans hval)
      linarith
    have h2' : Real.sqrt (hsOpNormSq (D₁N N)) * Real.sqrt (hsOpNormSq (D₂ - D₂N N)) ≤
        Real.sqrt (hsOpNormSq D₁) * Real.sqrt (hsOpNormSq (D₂ - D₂N N)) :=
      mul_le_mul_of_nonneg_right hNle (Real.sqrt_nonneg _)
    linarith
  have htend_rhs : Filter.Tendsto (fun N =>
      (∑' k, s₁ k * s₂ k) +
      (Real.sqrt (hsOpNormSq (D₁ - D₁N N)) * Real.sqrt (hsOpNormSq D₂) +
       Real.sqrt (hsOpNormSq D₁) * Real.sqrt (hsOpNormSq (D₂ - D₂N N))))
      Filter.atTop (nhds (∑' k, s₁ k * s₂ k)) := by
    have h0 : Filter.Tendsto (fun N =>
        Real.sqrt (hsOpNormSq (D₁ - D₁N N)) * Real.sqrt (hsOpNormSq D₂) +
        Real.sqrt (hsOpNormSq D₁) * Real.sqrt (hsOpNormSq (D₂ - D₂N N)))
        Filter.atTop (nhds 0) := by
      simpa using (htend1.mul_const (Real.sqrt (hsOpNormSq D₂))).add
        (htend2.const_mul (Real.sqrt (hsOpNormSq D₁)))
    simpa using tendsto_const_nhds.add h0
  exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall fun N => by linarith [hdiff_le N, hinnerN_le N])

end LabelEigenAndTrace

end ColadangeloCHSHNoCross
