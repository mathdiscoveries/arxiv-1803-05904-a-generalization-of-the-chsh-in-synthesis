/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Defs
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false

/-!
# Hilbert–Schmidt Bipartite Tensor Product (`HilbertTensor.lean`)

Develops the complete basis-independent theory of `IsHilbertSchmidt`, `hsNormSq`,
`hsInner`, `hsFlip`, `pureTensor`, `tensorAct`, `bornProb`, `IsPVM`, and `extractionError`
on arbitrary complex Hilbert spaces `H_A : Type uA`, `H_B : Type uB`.
-/

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace ENNReal

universe uA uB uA' uB'

/-! ### 0. Parseval and ENNReal Summability Helpers -/

lemma hilbertBasis_hasSum_sq_norm_inner {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i : ι => ‖⟪e i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have hrepr : HasSum (fun i : ι => ⟪e i, x⟫_ℂ • e i) x := by
    simpa [HilbertBasis.repr_apply_apply] using e.hasSum_repr x
  have hc : Filter.Tendsto
      (fun s : Finset ι => ⟪∑ i ∈ s, ⟪e i, x⟫_ℂ • e i, x⟫_ℂ) Filter.atTop (nhds ⟪x, x⟫_ℂ) :=
    (Continuous.inner (𝕜 := ℂ) continuous_id continuous_const).tendsto x |>.comp hrepr
  have hre : Filter.Tendsto
      (fun s : Finset ι => (⟪∑ i ∈ s, ⟪e i, x⟫_ℂ • e i, x⟫_ℂ).re) Filter.atTop (nhds (⟪x, x⟫_ℂ).re) :=
    Complex.continuous_re.tendsto _ |>.comp hc
  have hnorm : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, sq, sq]; simp
  rw [hnorm] at hre
  refine hre.congr fun s => ?_
  rw [sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left]
  have h1 : starRingEnd ℂ ⟪e i, x⟫_ℂ * ⟪e i, x⟫_ℂ = ((‖⟪e i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, Complex.ofReal_re]

lemma summable_iff_tsum_ennreal_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    Summable f ↔ (∑' i : ι, ENNReal.ofReal (f i)) ≠ ⊤ := by
  constructor
  · intro h
    rw [← ENNReal.ofReal_tsum_of_nonneg hf h]
    exact ENNReal.ofReal_ne_top
  · intro h
    have hsum := ENNReal.summable_toReal h
    exact hsum.congr fun i => ENNReal.toReal_ofReal (hf i)

lemma tsum_ennreal_norm_inner_sq {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ι ℂ H) (x : H) :
    (∑' i : ι, ENNReal.ofReal (‖⟪e i, x⟫_ℂ‖ ^ 2)) = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hsum := hilbertBasis_hasSum_sq_norm_inner e x
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum.summable, hsum.tsum_eq]

section BasisHelper

variable {H_A : Type uA} {H_B : Type uB} {H'_A : Type uA'} {H'_B : Type uB'}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
  [NormedAddCommGroup H'_A] [InnerProductSpace ℂ H'_A] [CompleteSpace H'_A]
  [NormedAddCommGroup H'_B] [InnerProductSpace ℂ H'_B] [CompleteSpace H'_B]

/-- Dual composition identity: `(toDual b).comp B = toDual (B† b)`. -/
lemma toDual_comp_eq_toDual_adjoint (B : H_B →L[ℂ] H'_B) (b : H'_B) :
    (InnerProductSpace.toDual ℂ H'_B b).comp B =
      InnerProductSpace.toDual ℂ H_B (ContinuousLinearMap.adjoint B b) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- Flip/transpose of a bounded map `Ψ : StrongDual ℂ H_B →L[ℂ] H_A`, characterized by
`⟪b, hsFlip Ψ (toDual a)⟫ = ⟪a, Ψ (toDual b)⟫`. -/
def hsFlip (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) : StrongDual ℂ H_A →L[ℂ] H_B :=
  LinearMap.mkContinuous
    { toFun := fun φ =>
        (InnerProductSpace.toDual ℂ H_B).symm
          (LinearMap.mkContinuous
            { toFun := fun v =>
                ⟪Ψ (InnerProductSpace.toDual ℂ H_B v), (InnerProductSpace.toDual ℂ H_A).symm φ⟫_ℂ
              map_add' := fun v₁ v₂ => by simp [inner_add_left]
              map_smul' := fun c v => by
                rw [map_smulₛₗ, map_smul, inner_smul_left]
                simp }
            (‖Ψ‖ * ‖φ‖)
            (fun v => by
              calc ‖⟪Ψ (InnerProductSpace.toDual ℂ H_B v),
                      (InnerProductSpace.toDual ℂ H_A).symm φ⟫_ℂ‖
                  ≤ ‖Ψ (InnerProductSpace.toDual ℂ H_B v)‖ *
                      ‖(InnerProductSpace.toDual ℂ H_A).symm φ‖ :=
                      norm_inner_le_norm (𝕜 := ℂ) _ _
                _ ≤ (‖Ψ‖ * ‖InnerProductSpace.toDual ℂ H_B v‖) * ‖φ‖ := by
                      gcongr
                      · exact Ψ.le_opNorm _
                      · exact le_of_eq ((InnerProductSpace.toDual ℂ H_A).symm.norm_map φ)
                _ = ‖Ψ‖ * ‖φ‖ * ‖v‖ := by
                      rw [(InnerProductSpace.toDual ℂ H_B).norm_map v]; ring))
      map_add' := fun φ₁ φ₂ => by
        apply (InnerProductSpace.toDual ℂ H_B).injective
        ext v
        simp [inner_add_right]
      map_smul' := fun c φ => by
        apply (InnerProductSpace.toDual ℂ H_B).injective
        ext v
        simp only [LinearIsometryEquiv.apply_symm_apply, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, map_smulₛₗ, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul, inner_smul_right, RingHom.id_apply] }
    ‖Ψ‖
    (fun φ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg Ψ) (norm_nonneg φ))
      intro v
      calc ‖⟪Ψ (InnerProductSpace.toDual ℂ H_B v),
              (InnerProductSpace.toDual ℂ H_A).symm φ⟫_ℂ‖
          ≤ ‖Ψ (InnerProductSpace.toDual ℂ H_B v)‖ *
              ‖(InnerProductSpace.toDual ℂ H_A).symm φ‖ :=
              norm_inner_le_norm (𝕜 := ℂ) _ _
        _ ≤ (‖Ψ‖ * ‖InnerProductSpace.toDual ℂ H_B v‖) * ‖φ‖ := by
              gcongr
              · exact Ψ.le_opNorm _
              · exact le_of_eq ((InnerProductSpace.toDual ℂ H_A).symm.norm_map φ)
        _ = ‖Ψ‖ * ‖φ‖ * ‖v‖ := by
              rw [(InnerProductSpace.toDual ℂ H_B).norm_map v]; ring)

lemma inner_hsFlip_toDual (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) (a : H_A) (b : H_B) :
    ⟪b, hsFlip Ψ (InnerProductSpace.toDual ℂ H_A a)⟫_ℂ =
      ⟪a, Ψ (InnerProductSpace.toDual ℂ H_B b)⟫_ℂ := by
  have h1 : ⟪hsFlip Ψ (InnerProductSpace.toDual ℂ H_A a), b⟫_ℂ =
      ⟪Ψ (InnerProductSpace.toDual ℂ H_B b), a⟫_ℂ := by
    unfold hsFlip
    simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      InnerProductSpace.toDual_symm_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [← inner_conj_symm, h1, inner_conj_symm]

lemma hsFlip_hsFlip (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) : hsFlip (hsFlip Ψ) = Ψ := by
  ext φ
  obtain ⟨b, rfl⟩ := (InnerProductSpace.toDual ℂ H_B).surjective φ
  apply ext_inner_left ℂ
  intro a
  rw [inner_hsFlip_toDual, inner_hsFlip_toDual]

lemma hsFlip_add (Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsFlip (Ψ + Φ) = hsFlip Ψ + hsFlip Φ := by
  ext φ
  obtain ⟨a, rfl⟩ := (InnerProductSpace.toDual ℂ H_A).surjective φ
  apply ext_inner_left ℂ
  intro b
  simp only [add_apply, inner_add_right, inner_hsFlip_toDual]

lemma hsFlip_smul (c : ℂ) (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsFlip (c • Ψ) = c • hsFlip Ψ := by
  ext φ
  obtain ⟨a, rfl⟩ := (InnerProductSpace.toDual ℂ H_A).surjective φ
  apply ext_inner_left ℂ
  intro b
  simp only [smul_apply, inner_smul_right, inner_hsFlip_toDual]

lemma hsFlip_sub (Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsFlip (Ψ - Φ) = hsFlip Ψ - hsFlip Φ := by
  ext φ
  obtain ⟨a, rfl⟩ := (InnerProductSpace.toDual ℂ H_A).surjective φ
  apply ext_inner_left ℂ
  intro b
  simp only [sub_apply, inner_sub_right, inner_hsFlip_toDual]

lemma hsFlip_tensorAct (A : H_A →L[ℂ] H'_A) (B : H_B →L[ℂ] H'_B)
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsFlip (tensorAct A B Ψ) = tensorAct B A (hsFlip Ψ) := by
  ext φ
  obtain ⟨a, rfl⟩ := (InnerProductSpace.toDual ℂ H'_A).surjective φ
  apply ext_inner_left ℂ
  intro b
  rw [inner_hsFlip_toDual]
  simp only [tensorAct, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  rw [toDual_comp_eq_toDual_adjoint B b, toDual_comp_eq_toDual_adjoint A a,
    ← ContinuousLinearMap.adjoint_inner_left A, ← inner_hsFlip_toDual,
    ContinuousLinearMap.adjoint_inner_left B]

/-- Basis-independent `ENNReal` Hilbert–Schmidt squared norm via double Parseval + Tonelli. -/
lemma tsum_ennreal_hs_eq_hsFlip {ιA ιB : Type*}
    (eA : HilbertBasis ιA ℂ H_A) (eB : HilbertBasis ιB ℂ H_B)
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    (∑' j : ιB, ENNReal.ofReal (‖Ψ (InnerProductSpace.toDual ℂ H_B (eB j))‖ ^ 2)) =
      ∑' i : ιA, ENNReal.ofReal (‖hsFlip Ψ (InnerProductSpace.toDual ℂ H_A (eA i))‖ ^ 2) := by
  calc (∑' j : ιB, ENNReal.ofReal (‖Ψ (InnerProductSpace.toDual ℂ H_B (eB j))‖ ^ 2))
      = ∑' j : ιB, ∑' i : ιA,
          ENNReal.ofReal (‖⟪eA i, Ψ (InnerProductSpace.toDual ℂ H_B (eB j))⟫_ℂ‖ ^ 2) := by
            congr 1; ext j; exact (tsum_ennreal_norm_inner_sq eA _).symm
    _ = ∑' i : ιA, ∑' j : ιB,
          ENNReal.ofReal (‖⟪eA i, Ψ (InnerProductSpace.toDual ℂ H_B (eB j))⟫_ℂ‖ ^ 2) :=
            ENNReal.tsum_comm
    _ = ∑' i : ιA, ∑' j : ιB,
          ENNReal.ofReal (‖⟪eB j, hsFlip Ψ (InnerProductSpace.toDual ℂ H_A (eA i))⟫_ℂ‖ ^ 2) := by
            congr 1; ext i; congr 1; ext j; rw [inner_hsFlip_toDual]
    _ = ∑' i : ιA, ENNReal.ofReal (‖hsFlip Ψ (InnerProductSpace.toDual ℂ H_A (eA i))‖ ^ 2) := by
            congr 1; ext i; exact tsum_ennreal_norm_inner_sq eB _

/-- `IsHilbertSchmidt` is independent of the choice of Hilbert basis of `H_B`. -/
lemma isHilbertSchmidt_iff_summable_of_hilbertBasis {ιB : Type*}
    (eB : HilbertBasis ιB ℂ H_B) (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    IsHilbertSchmidt Ψ ↔
      Summable fun j : ιB => ‖Ψ (InnerProductSpace.toDual ℂ H_B (eB j))‖ ^ 2 := by
  have heq : (∑' j : (exists_hilbertBasis ℂ H_B).choose,
        ENNReal.ofReal (‖Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B j))‖ ^ 2)) =
      ∑' j : ιB, ENNReal.ofReal (‖Ψ (InnerProductSpace.toDual ℂ H_B (eB j))‖ ^ 2) := by
    rw [tsum_ennreal_hs_eq_hsFlip (chosenHilbertBasis H_A) (chosenHilbertBasis H_B) Ψ,
        tsum_ennreal_hs_eq_hsFlip (chosenHilbertBasis H_A) eB Ψ]
  unfold IsHilbertSchmidt
  rw [summable_iff_tsum_ennreal_ofReal_ne_top (fun _ => sq_nonneg _),
      summable_iff_tsum_ennreal_ofReal_ne_top (fun _ => sq_nonneg _), heq]

/-- `hsNormSq` is independent of the choice of Hilbert basis of `H_B`. -/
lemma hsNormSq_eq_tsum_of_hilbertBasis {ιB : Type*}
    (eB : HilbertBasis ιB ℂ H_B) (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsNormSq Ψ = ∑' j : ιB, ‖Ψ (InnerProductSpace.toDual ℂ H_B (eB j))‖ ^ 2 := by
  by_cases h : IsHilbertSchmidt Ψ
  · have h' := (isHilbertSchmidt_iff_summable_of_hilbertBasis eB Ψ).mp h
    have heq : (∑' j : (exists_hilbertBasis ℂ H_B).choose,
          ENNReal.ofReal (‖Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B j))‖ ^ 2)) =
        ∑' j : ιB, ENNReal.ofReal (‖Ψ (InnerProductSpace.toDual ℂ H_B (eB j))‖ ^ 2) := by
      rw [tsum_ennreal_hs_eq_hsFlip (chosenHilbertBasis H_A) (chosenHilbertBasis H_B) Ψ,
          tsum_ennreal_hs_eq_hsFlip (chosenHilbertBasis H_A) eB Ψ]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h'] at heq
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
      (tsum_nonneg fun _ => sq_nonneg _)).mp heq
  · have h' : ¬ Summable fun j : ιB => ‖Ψ (InnerProductSpace.toDual ℂ H_B (eB j))‖ ^ 2 :=
      fun hs => h ((isHilbertSchmidt_iff_summable_of_hilbertBasis eB Ψ).mpr hs)
    unfold hsNormSq
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable h']

lemma isHilbertSchmidt_hsFlip_iff (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    IsHilbertSchmidt (hsFlip Ψ) ↔ IsHilbertSchmidt Ψ := by
  have heq := tsum_ennreal_hs_eq_hsFlip (chosenHilbertBasis H_A) (chosenHilbertBasis H_B) Ψ
  unfold IsHilbertSchmidt
  rw [summable_iff_tsum_ennreal_ofReal_ne_top (fun _ => sq_nonneg _),
      summable_iff_tsum_ennreal_ofReal_ne_top (fun _ => sq_nonneg _), heq]

lemma hsNormSq_hsFlip (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsNormSq (hsFlip Ψ) = hsNormSq Ψ := by
  by_cases h : IsHilbertSchmidt Ψ
  · have h' := (isHilbertSchmidt_hsFlip_iff Ψ).mpr h
    have heq := tsum_ennreal_hs_eq_hsFlip (chosenHilbertBasis H_A) (chosenHilbertBasis H_B) Ψ
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h'] at heq
    exact ((ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
      (tsum_nonneg fun _ => sq_nonneg _)).mp heq).symm
  · have h' : ¬ IsHilbertSchmidt (hsFlip Ψ) := fun hs => h ((isHilbertSchmidt_hsFlip_iff Ψ).mp hs)
    unfold hsNormSq
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable h']

lemma hsNormSq_nonneg (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) : 0 ≤ hsNormSq Ψ :=
  tsum_nonneg fun _ => sq_nonneg _

lemma isHilbertSchmidt_zero : IsHilbertSchmidt (0 : StrongDual ℂ H_B →L[ℂ] H_A) := by
  unfold IsHilbertSchmidt; simp

lemma hsNormSq_zero : hsNormSq (0 : StrongDual ℂ H_B →L[ℂ] H_A) = 0 := by
  unfold hsNormSq; simp

lemma isHilbertSchmidt_smul (c : ℂ) {Ψ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) : IsHilbertSchmidt (c • Ψ) := by
  unfold IsHilbertSchmidt at hΨ ⊢
  simpa [norm_smul, mul_pow] using hΨ.mul_left (‖c‖ ^ 2)

lemma hsNormSq_smul (c : ℂ) (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsNormSq (c • Ψ) = ‖c‖ ^ 2 * hsNormSq Ψ := by
  unfold hsNormSq
  simp only [smul_apply, norm_smul, mul_pow, tsum_mul_left]

lemma isHilbertSchmidt_add {Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    IsHilbertSchmidt (Ψ + Φ) := by
  unfold IsHilbertSchmidt at hΨ hΦ ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) ((hΨ.add hΦ).mul_left 2)
  set u := Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i))
  set v := Φ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i))
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hsq : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hsq

lemma isHilbertSchmidt_neg {Ψ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) : IsHilbertSchmidt (-Ψ) := by
  have heq : (-Ψ : StrongDual ℂ H_B →L[ℂ] H_A) = (-1 : ℂ) • Ψ := by ext φ; simp
  rw [heq]; exact isHilbertSchmidt_smul (-1 : ℂ) hΨ

lemma isHilbertSchmidt_sub {Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    IsHilbertSchmidt (Ψ - Φ) := by
  have heq : Ψ - Φ = Ψ + (-Φ) := by ext φ; simp [sub_eq_add_neg]
  rw [heq]; exact isHilbertSchmidt_add hΨ (isHilbertSchmidt_neg hΦ)

lemma isHilbertSchmidt_sum {ι : Type*} (s : Finset ι)
    (f : ι → (StrongDual ℂ H_B →L[ℂ] H_A))
    (hf : ∀ i ∈ s, IsHilbertSchmidt (f i)) :
    IsHilbertSchmidt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHilbertSchmidt_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isHilbertSchmidt_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma summable_hsInner_terms {ιB : Type*} (eB : HilbertBasis ιB ℂ H_B)
    {Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    Summable fun j : ιB =>
      ⟪Ψ (InnerProductSpace.toDual ℂ H_B (eB j)), Φ (InnerProductSpace.toDual ℂ H_B (eB j))⟫_ℂ := by
  have hΨ' := (isHilbertSchmidt_iff_summable_of_hilbertBasis eB Ψ).mp hΨ
  have hΦ' := (isHilbertSchmidt_iff_summable_of_hilbertBasis eB Φ).mp hΦ
  refine Summable.of_norm_bounded (g := fun j =>
      (‖Ψ (InnerProductSpace.toDual ℂ H_B (eB j))‖ ^ 2 +
       ‖Φ (InnerProductSpace.toDual ℂ H_B (eB j))‖ ^ 2) / 2)
    ((hΨ'.add hΦ').div_const 2) (fun j => ?_)
  have h1 := norm_inner_le_norm (𝕜 := ℂ)
    (Ψ (InnerProductSpace.toDual ℂ H_B (eB j))) (Φ (InnerProductSpace.toDual ℂ H_B (eB j)))
  nlinarith [sq_nonneg (‖Ψ (InnerProductSpace.toDual ℂ H_B (eB j))‖ -
    ‖Φ (InnerProductSpace.toDual ℂ H_B (eB j))‖)]

/-- Polarization formula for `∑' j, ⟪Ψ (toDual (e j)), Φ (toDual (e j))⟫` in any Hilbert basis `e`. -/
lemma hsInner_tsum_polarization {ι : Type*} (e : HilbertBasis ι ℂ H_B)
    {Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    (4 : ℂ) * (∑' j : ι, ⟪Ψ (InnerProductSpace.toDual ℂ H_B (e j)),
        Φ (InnerProductSpace.toDual ℂ H_B (e j))⟫_ℂ) =
      ((hsNormSq (Ψ + Φ) : ℂ) - (hsNormSq (Ψ - Φ) : ℂ)) -
      Complex.I * ((hsNormSq (Ψ + Complex.I • Φ) : ℂ) - (hsNormSq (Ψ - Complex.I • Φ) : ℂ)) := by
  have h1 := (isHilbertSchmidt_iff_summable_of_hilbertBasis e (Ψ + Φ)).mp (isHilbertSchmidt_add hΨ hΦ)
  have h2 := (isHilbertSchmidt_iff_summable_of_hilbertBasis e (Ψ - Φ)).mp (isHilbertSchmidt_sub hΨ hΦ)
  have h3 := (isHilbertSchmidt_iff_summable_of_hilbertBasis e (Ψ + Complex.I • Φ)).mp
    (isHilbertSchmidt_add hΨ (isHilbertSchmidt_smul Complex.I hΦ))
  have h4 := (isHilbertSchmidt_iff_summable_of_hilbertBasis e (Ψ - Complex.I • Φ)).mp
    (isHilbertSchmidt_sub hΨ (isHilbertSchmidt_smul Complex.I hΦ))
  have h1c : Summable fun j : ι => ((‖(Ψ + Φ) (InnerProductSpace.toDual ℂ H_B (e j))‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.summable h1
  have h2c : Summable fun j : ι => ((‖(Ψ - Φ) (InnerProductSpace.toDual ℂ H_B (e j))‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.summable h2
  have h3c : Summable fun j : ι => ((‖(Ψ + Complex.I • Φ) (InnerProductSpace.toDual ℂ H_B (e j))‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.summable h3
  have h4c : Summable fun j : ι => ((‖(Ψ - Complex.I • Φ) (InnerProductSpace.toDual ℂ H_B (e j))‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.summable h4
  rw [hsNormSq_eq_tsum_of_hilbertBasis e (Ψ + Φ),
      hsNormSq_eq_tsum_of_hilbertBasis e (Ψ - Φ),
      hsNormSq_eq_tsum_of_hilbertBasis e (Ψ + Complex.I • Φ),
      hsNormSq_eq_tsum_of_hilbertBasis e (Ψ - Complex.I • Φ),
      Complex.ofReal_tsum, Complex.ofReal_tsum, Complex.ofReal_tsum, Complex.ofReal_tsum,
      ← tsum_mul_left, ← h1c.tsum_sub h2c, ← h3c.tsum_sub h4c, ← tsum_mul_left,
      ← (h1c.sub h2c).tsum_sub ((h3c.sub h4c).mul_left Complex.I)]
  congr 1; ext j
  set u := Ψ (InnerProductSpace.toDual ℂ H_B (e j))
  set v := Φ (InnerProductSpace.toDual ℂ H_B (e j))
  have ha : (‖u + v‖ ^ 2 : ℂ) = ⟪u + v, u + v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hb : (‖u - v‖ ^ 2 : ℂ) = ⟪u - v, u - v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hc : (‖u + Complex.I • v‖ ^ 2 : ℂ) = ⟪u + Complex.I • v, u + Complex.I • v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hd : (‖u - Complex.I • v‖ ^ 2 : ℂ) = ⟪u - Complex.I • v, u - Complex.I • v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  simp only [add_apply, sub_apply, smul_apply]
  change (4 : ℂ) * ⟪u, v⟫_ℂ =
    (((‖u + v‖ ^ 2 : ℝ) : ℂ) - ((‖u - v‖ ^ 2 : ℝ) : ℂ)) -
    Complex.I * (((‖u + Complex.I • v‖ ^ 2 : ℝ) : ℂ) - ((‖u - Complex.I • v‖ ^ 2 : ℝ) : ℂ))
  simp only [Complex.ofReal_pow]
  rw [ha, hb, hc, hd]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Basis-independence of `hsInner`. -/
lemma hsInner_eq_tsum_of_hilbertBasis {ιB : Type*} (eB : HilbertBasis ιB ℂ H_B)
    {Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    hsInner Ψ Φ = ∑' j : ιB,
      ⟪Ψ (InnerProductSpace.toDual ℂ H_B (eB j)), Φ (InnerProductSpace.toDual ℂ H_B (eB j))⟫_ℂ := by
  have hL := hsInner_tsum_polarization (chosenHilbertBasis H_B) hΨ hΦ
  have hR := hsInner_tsum_polarization eB hΨ hΦ
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (hL.trans hR.symm)

lemma hsInner_self (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsInner Ψ Ψ = (hsNormSq Ψ : ℂ) := by
  unfold hsInner hsNormSq
  rw [Complex.ofReal_tsum]
  congr 1; ext i
  rw [inner_self_eq_norm_sq_to_K]
  simp

lemma hsInner_conj_symm (Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A) :
    starRingEnd ℂ (hsInner Ψ Φ) = hsInner Φ Ψ := by
  unfold hsInner
  change Complex.conjCLE (∑' i, ⟪Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i)),
    Φ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i))⟫_ℂ) = _
  rw [Complex.conjCLE.map_tsum]
  congr 1; ext i
  exact inner_conj_symm _ _

lemma hsInner_add_right {Ψ Φ₁ Φ₂ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (h₁ : IsHilbertSchmidt Φ₁) (h₂ : IsHilbertSchmidt Φ₂) :
    hsInner Ψ (Φ₁ + Φ₂) = hsInner Ψ Φ₁ + hsInner Ψ Φ₂ := by
  unfold hsInner
  simp only [add_apply, inner_add_right]
  exact (summable_hsInner_terms (chosenHilbertBasis H_B) hΨ h₁).tsum_add
    (summable_hsInner_terms (chosenHilbertBasis H_B) hΨ h₂)

lemma hsInner_add_left {Ψ₁ Ψ₂ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (h₁ : IsHilbertSchmidt Ψ₁) (h₂ : IsHilbertSchmidt Ψ₂) (hΦ : IsHilbertSchmidt Φ) :
    hsInner (Ψ₁ + Ψ₂) Φ = hsInner Ψ₁ Φ + hsInner Ψ₂ Φ := by
  unfold hsInner
  simp only [add_apply, inner_add_left]
  exact (summable_hsInner_terms (chosenHilbertBasis H_B) h₁ hΦ).tsum_add
    (summable_hsInner_terms (chosenHilbertBasis H_B) h₂ hΦ)

lemma hsInner_sub_right {Ψ Φ₁ Φ₂ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (h₁ : IsHilbertSchmidt Φ₁) (h₂ : IsHilbertSchmidt Φ₂) :
    hsInner Ψ (Φ₁ - Φ₂) = hsInner Ψ Φ₁ - hsInner Ψ Φ₂ := by
  unfold hsInner
  simp only [sub_apply, inner_sub_right]
  exact (summable_hsInner_terms (chosenHilbertBasis H_B) hΨ h₁).tsum_sub
    (summable_hsInner_terms (chosenHilbertBasis H_B) hΨ h₂)

lemma hsInner_sub_left {Ψ₁ Ψ₂ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (h₁ : IsHilbertSchmidt Ψ₁) (h₂ : IsHilbertSchmidt Ψ₂) (hΦ : IsHilbertSchmidt Φ) :
    hsInner (Ψ₁ - Ψ₂) Φ = hsInner Ψ₁ Φ - hsInner Ψ₂ Φ := by
  unfold hsInner
  simp only [sub_apply, inner_sub_left]
  exact (summable_hsInner_terms (chosenHilbertBasis H_B) h₁ hΦ).tsum_sub
    (summable_hsInner_terms (chosenHilbertBasis H_B) h₂ hΦ)

lemma hsInner_smul_right (c : ℂ) (Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsInner Ψ (c • Φ) = c * hsInner Ψ Φ := by
  unfold hsInner
  simp only [smul_apply, inner_smul_right, tsum_mul_left]

lemma hsInner_smul_left (c : ℂ) (Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsInner (c • Ψ) Φ = starRingEnd ℂ c * hsInner Ψ Φ := by
  unfold hsInner
  simp only [smul_apply, inner_smul_left, tsum_mul_left]

lemma hsInner_zero_right (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) : hsInner Ψ 0 = 0 := by
  unfold hsInner; simp

lemma hsInner_zero_left (Φ : StrongDual ℂ H_B →L[ℂ] H_A) : hsInner 0 Φ = 0 := by
  unfold hsInner; simp

lemma hsNormSq_add {Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    hsNormSq (Ψ + Φ) = hsNormSq Ψ + 2 * (hsInner Ψ Φ).re + hsNormSq Φ := by
  have h := hsInner_self (Ψ + Φ)
  rw [hsInner_add_left hΨ hΦ (isHilbertSchmidt_add hΨ hΦ),
      hsInner_add_right hΨ hΨ hΦ, hsInner_add_right hΦ hΨ hΦ,
      hsInner_self, hsInner_self, ← hsInner_conj_symm Ψ Φ] at h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re] at hre
  linarith

lemma hsNormSq_sub {Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    hsNormSq (Ψ - Φ) = hsNormSq Ψ - 2 * (hsInner Ψ Φ).re + hsNormSq Φ := by
  have hsub : Ψ - Φ = Ψ + (-Φ) := by ext φ; simp [sub_eq_add_neg]
  rw [hsub]
  have h := hsNormSq_add hΨ (isHilbertSchmidt_neg hΦ)
  have hneg_eq : (-Φ : StrongDual ℂ H_B →L[ℂ] H_A) = (-1 : ℂ) • Φ := by ext φ; simp
  have hneg : hsNormSq (-Φ) = hsNormSq Φ := by
    rw [hneg_eq, hsNormSq_smul]; simp
  have hin : hsInner Ψ (-Φ) = -hsInner Ψ Φ := by
    rw [hneg_eq, hsInner_smul_right]; simp
  rw [hneg, hin] at h
  simp only [Complex.neg_re] at h
  linarith

/-- Cauchy–Schwarz for `hsInner`: `‖hsInner Ψ Φ‖ ≤ √(hsNormSq Ψ) * √(hsNormSq Φ)`. -/
lemma norm_hsInner_le {Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    ‖hsInner Ψ Φ‖ ≤ Real.sqrt (hsNormSq Ψ) * Real.sqrt (hsNormSq Φ) := by
  by_cases h0 : hsInner Ψ Φ = 0
  · rw [h0, norm_zero]; positivity
  · let u : ℂ := hsInner Ψ Φ / (‖hsInner Ψ Φ‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, Complex.norm_real, div_self (ne_of_gt (norm_pos_iff.mpr h0))]
    have hre : (hsInner Ψ (u⁻¹ • Φ)).re = ‖hsInner Ψ Φ‖ := by
      rw [hsInner_smul_right]
      have : u⁻¹ * hsInner Ψ Φ = (‖hsInner Ψ Φ‖ : ℂ) := by
        simp only [u, inv_div]
        field_simp [h0]
      rw [this, Complex.ofReal_re]
    have hdisc : ∀ t : ℝ, 0 ≤ hsNormSq Ψ + 2 * t * ‖hsInner Ψ Φ‖ + t ^ 2 * hsNormSq Φ := by
      intro t
      have hnn := hsNormSq_nonneg (Ψ + (t : ℂ) • (u⁻¹ • Φ))
      rw [hsNormSq_add hΨ (isHilbertSchmidt_smul _ (isHilbertSchmidt_smul _ hΦ)),
          hsInner_smul_right, hsNormSq_smul, hsNormSq_smul] at hnn
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hre, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_inv, hu_norm, inv_one, one_pow,
        one_mul] at hnn
      linarith
    have hquad : ‖hsInner Ψ Φ‖ ^ 2 ≤ hsNormSq Ψ * hsNormSq Φ := by
      by_cases hΦ0 : hsNormSq Φ = 0
      · by_contra hgt
        push Not at hgt
        have hpos : 0 < ‖hsInner Ψ Φ‖ := norm_pos_iff.mpr h0
        have := hdisc (-(hsNormSq Ψ + 1) / (2 * ‖hsInner Ψ Φ‖))
        rw [hΦ0, mul_zero, add_zero] at this
        have hcalc : 2 * (-(hsNormSq Ψ + 1) / (2 * ‖hsInner Ψ Φ‖)) * ‖hsInner Ψ Φ‖ =
            -(hsNormSq Ψ + 1) := by field_simp [ne_of_gt hpos]
        linarith
      · have hΦpos : 0 < hsNormSq Φ := lt_of_le_of_ne (hsNormSq_nonneg Φ) (Ne.symm hΦ0)
        have := hdisc (-‖hsInner Ψ Φ‖ / hsNormSq Φ)
        have hmul : hsNormSq Φ * (hsNormSq Ψ + 2 * (-‖hsInner Ψ Φ‖ / hsNormSq Φ) * ‖hsInner Ψ Φ‖ +
            (-‖hsInner Ψ Φ‖ / hsNormSq Φ) ^ 2 * hsNormSq Φ) ≥ 0 :=
          mul_nonneg (le_of_lt hΦpos) this
        have hsimp : hsNormSq Φ * (hsNormSq Ψ + 2 * (-‖hsInner Ψ Φ‖ / hsNormSq Φ) * ‖hsInner Ψ Φ‖ +
            (-‖hsInner Ψ Φ‖ / hsNormSq Φ) ^ 2 * hsNormSq Φ) =
            hsNormSq Ψ * hsNormSq Φ - ‖hsInner Ψ Φ‖ ^ 2 := by
          field_simp [ne_of_gt hΦpos]; ring
        linarith
    calc ‖hsInner Ψ Φ‖ = Real.sqrt (‖hsInner Ψ Φ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (hsNormSq Ψ * hsNormSq Φ) := Real.sqrt_le_sqrt hquad
      _ = Real.sqrt (hsNormSq Ψ) * Real.sqrt (hsNormSq Φ) :=
          Real.sqrt_mul (hsNormSq_nonneg Ψ) (hsNormSq Φ)

lemma hsNorm_add_le {Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    Real.sqrt (hsNormSq (Ψ + Φ)) ≤ Real.sqrt (hsNormSq Ψ) + Real.sqrt (hsNormSq Φ) := by
  have h1 := hsNormSq_add hΨ hΦ
  have h2 : (hsInner Ψ Φ).re ≤ Real.sqrt (hsNormSq Ψ) * Real.sqrt (hsNormSq Φ) :=
    le_trans (Complex.re_le_norm _) (norm_hsInner_le hΨ hΦ)
  have h3 : hsNormSq (Ψ + Φ) ≤ (Real.sqrt (hsNormSq Ψ) + Real.sqrt (hsNormSq Φ)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (hsNormSq_nonneg Ψ), Real.sq_sqrt (hsNormSq_nonneg Φ)]
    linarith
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, h3⟩

lemma hsNorm_sub_le {Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    Real.sqrt (hsNormSq (Ψ - Φ)) ≤ Real.sqrt (hsNormSq Ψ) + Real.sqrt (hsNormSq Φ) := by
  have hsub : Ψ - Φ = Ψ + (-Φ) := by ext φ; simp [sub_eq_add_neg]
  have hneg_eq : (-Φ : StrongDual ℂ H_B →L[ℂ] H_A) = (-1 : ℂ) • Φ := by ext φ; simp
  have hneg : hsNormSq (-Φ) = hsNormSq Φ := by rw [hneg_eq, hsNormSq_smul]; simp
  rw [hsub]
  simpa [hneg] using hsNorm_add_le hΨ (isHilbertSchmidt_neg hΦ)

/-- Operator norm is bounded by Hilbert–Schmidt norm: `‖Ψ‖ ≤ √(hsNormSq Ψ)`. -/
lemma opNorm_le_hsNorm {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ) :
    ‖Ψ‖ ≤ Real.sqrt (hsNormSq Ψ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro φ
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℂ H_B).surjective φ
  rw [(InnerProductSpace.toDual ℂ H_B).norm_map v]
  let b := chosenHilbertBasis H_B
  have hv_sum : HasSum (fun i => ⟪b i, v⟫_ℂ • b i) v := by
    simpa [HilbertBasis.repr_apply_apply] using b.hasSum_repr v
  have hdual : HasSum (fun i => (starRingEnd ℂ ⟪b i, v⟫_ℂ) •
      InnerProductSpace.toDual ℂ H_B (b i)) (InnerProductSpace.toDual ℂ H_B v) := by
    have hc := (InnerProductSpace.toDual ℂ H_B).continuous.tendsto v |>.comp hv_sum
    refine hc.congr fun s => ?_
    simp [map_sum, map_smulₛₗ]
  have hΨ_sum : HasSum (fun i => (starRingEnd ℂ ⟪b i, v⟫_ℂ) •
      Ψ (InnerProductSpace.toDual ℂ H_B (b i))) (Ψ (InnerProductSpace.toDual ℂ H_B v)) := by
    have hcomp := Ψ.continuous.tendsto _ |>.comp hdual
    refine hcomp.congr fun s => ?_
    simp [map_sum, map_smul]
  have hfin : ∀ s : Finset (exists_hilbertBasis ℂ H_B).choose,
      ‖∑ i ∈ s, (starRingEnd ℂ ⟪b i, v⟫_ℂ) • Ψ (InnerProductSpace.toDual ℂ H_B (b i))‖ ≤
        Real.sqrt (hsNormSq Ψ) * ‖v‖ := by
    intro s
    calc ‖∑ i ∈ s, (starRingEnd ℂ ⟪b i, v⟫_ℂ) • Ψ (InnerProductSpace.toDual ℂ H_B (b i))‖
        ≤ ∑ i ∈ s, ‖(starRingEnd ℂ ⟪b i, v⟫_ℂ) • Ψ (InnerProductSpace.toDual ℂ H_B (b i))‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ s, ‖Ψ (InnerProductSpace.toDual ℂ H_B (b i))‖ * ‖⟪b i, v⟫_ℂ‖ := by
          congr 1; ext i; rw [norm_smul, RCLike.norm_conj, mul_comm]
      _ ≤ Real.sqrt (∑ i ∈ s, ‖Ψ (InnerProductSpace.toDual ℂ H_B (b i))‖ ^ 2) *
          Real.sqrt (∑ i ∈ s, ‖⟪b i, v⟫_ℂ‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ Real.sqrt (hsNormSq Ψ) * Real.sqrt (‖v‖ ^ 2) := by
          gcongr
          · exact hΨ.sum_le_tsum s (fun _ _ => sq_nonneg _)
          · have hvsq := hilbertBasis_hasSum_sq_norm_inner b v
            exact hvsq.summable.sum_le_tsum s (fun _ _ => sq_nonneg _) |>.trans_eq hvsq.tsum_eq
      _ = Real.sqrt (hsNormSq Ψ) * ‖v‖ := by rw [Real.sqrt_sq (norm_nonneg v)]
  exact le_of_tendsto (continuous_norm.tendsto _ |>.comp hΨ_sum)
    (Filter.Eventually.of_forall hfin)

lemma hsNormSq_eq_zero_iff {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ) :
    hsNormSq Ψ = 0 ↔ Ψ = 0 := by
  constructor
  · intro h0
    have hle := opNorm_le_hsNorm hΨ
    rw [h0, Real.sqrt_zero] at hle
    ext φ
    have hφ := Ψ.le_opNorm φ
    have h0' : ‖Ψ φ‖ ≤ 0 := le_trans hφ (by nlinarith [norm_nonneg φ])
    exact norm_eq_zero.mp (le_antisymm h0' (norm_nonneg _))
  · rintro rfl; exact hsNormSq_zero

/-! ### `tensorAct` and `pureTensor` properties -/

/-- Pure rank-1 tensor `u ⊗ v : StrongDual ℂ H_B →L[ℂ] H_A`, mapping `φ ↦ φ v • u`. -/
def pureTensor (u : H_A) (v : H_B) : StrongDual ℂ H_B →L[ℂ] H_A :=
  (ContinuousLinearMap.apply ℂ ℂ v).smulRight u

omit [CompleteSpace H_A] [CompleteSpace H_B] in
lemma pureTensor_apply (u : H_A) (v : H_B) (φ : StrongDual ℂ H_B) :
    pureTensor u v φ = φ v • u := rfl

lemma isHilbertSchmidt_pureTensor (u : H_A) (v : H_B) :
    IsHilbertSchmidt (pureTensor u v) := by
  unfold IsHilbertSchmidt
  have hvsq := (hilbertBasis_hasSum_sq_norm_inner (chosenHilbertBasis H_B) v).summable
  simpa [pureTensor_apply, InnerProductSpace.toDual_apply_apply, norm_smul, mul_pow] using
    hvsq.mul_right (‖u‖ ^ 2)

lemma hsNormSq_pureTensor (u : H_A) (v : H_B) :
    hsNormSq (pureTensor u v) = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  unfold hsNormSq
  have hvsq := hilbertBasis_hasSum_sq_norm_inner (chosenHilbertBasis H_B) v
  have hfun : (fun i : (exists_hilbertBasis ℂ H_B).choose =>
      ‖pureTensor u v (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i))‖ ^ 2) =
      (fun i => ‖u‖ ^ 2 * ‖⟪chosenHilbertBasis H_B i, v⟫_ℂ‖ ^ 2) := by
    ext i
    simp only [pureTensor_apply, InnerProductSpace.toDual_apply_apply, norm_smul, mul_pow, mul_comm]
  rw [hfun, tsum_mul_left, hvsq.tsum_eq]

lemma hsInner_pureTensor (u₁ u₂ : H_A) (v₁ v₂ : H_B) :
    hsInner (pureTensor u₁ v₁) (pureTensor u₂ v₂) = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  unfold hsInner
  have hv : HasSum (fun i : (exists_hilbertBasis ℂ H_B).choose =>
      ⟪v₁, chosenHilbertBasis H_B i⟫_ℂ * ⟪chosenHilbertBasis H_B i, v₂⟫_ℂ) ⟪v₁, v₂⟫_ℂ := by
    have hrepr : HasSum (fun i => ⟪chosenHilbertBasis H_B i, v₂⟫_ℂ • chosenHilbertBasis H_B i) v₂ := by
      simpa [HilbertBasis.repr_apply_apply] using (chosenHilbertBasis H_B).hasSum_repr v₂
    have hc := (Continuous.inner (𝕜 := ℂ) (continuous_const (y := v₁)) continuous_id).tendsto v₂ |>.comp hrepr
    refine hc.congr fun s => ?_
    simp [inner_sum, inner_smul_right, mul_comm]
  have hfun : (fun i : (exists_hilbertBasis ℂ H_B).choose =>
      ⟪pureTensor u₁ v₁ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i)),
       pureTensor u₂ v₂ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i))⟫_ℂ) =
      (fun i => ⟪u₁, u₂⟫_ℂ * (⟪v₁, chosenHilbertBasis H_B i⟫_ℂ * ⟪chosenHilbertBasis H_B i, v₂⟫_ℂ)) := by
    ext i
    simp only [pureTensor_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
      inner_smul_right, inner_conj_symm]
    ring
  rw [hfun, tsum_mul_left, hv.tsum_eq]

lemma tensorAct_pureTensor (A : H_A →L[ℂ] H'_A) (B : H_B →L[ℂ] H'_B) (u : H_A) (v : H_B) :
    tensorAct A B (pureTensor u v) = pureTensor (A u) (B v) := by
  ext φ
  simp [tensorAct, pureTensor_apply]

lemma tensorAct_id_id (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct (ContinuousLinearMap.id ℂ H_A) (ContinuousLinearMap.id ℂ H_B) Ψ = Ψ := by
  ext φ; rfl

lemma tensorAct_one_one (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct (1 : H_A →L[ℂ] H_A) (1 : H_B →L[ℂ] H_B) Ψ = Ψ := by
  ext φ; rfl

lemma tensorAct_comp {H''_A : Type*} {H''_B : Type*}
    [NormedAddCommGroup H''_A] [InnerProductSpace ℂ H''_A] [CompleteSpace H''_A]
    [NormedAddCommGroup H''_B] [InnerProductSpace ℂ H''_B] [CompleteSpace H''_B]
    (A₂ : H'_A →L[ℂ] H''_A) (A₁ : H_A →L[ℂ] H'_A)
    (B₂ : H'_B →L[ℂ] H''_B) (B₁ : H_B →L[ℂ] H'_B)
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct (A₂.comp A₁) (B₂.comp B₁) Ψ = tensorAct A₂ B₂ (tensorAct A₁ B₁ Ψ) := by
  ext φ; rfl

lemma tensorAct_mul (A₂ A₁ : H_A →L[ℂ] H_A) (B₂ B₁ : H_B →L[ℂ] H_B)
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct (A₂ * A₁) (B₂ * B₁) Ψ = tensorAct A₂ B₂ (tensorAct A₁ B₁ Ψ) :=
  tensorAct_comp A₂ A₁ B₂ B₁ Ψ

lemma tensorAct_add_left (A₁ A₂ : H_A →L[ℂ] H'_A) (B : H_B →L[ℂ] H'_B)
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct (A₁ + A₂) B Ψ = tensorAct A₁ B Ψ + tensorAct A₂ B Ψ := by
  ext φ; simp [tensorAct]

lemma tensorAct_add_right (A : H_A →L[ℂ] H'_A) (B₁ B₂ : H_B →L[ℂ] H'_B)
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct A (B₁ + B₂) Ψ = tensorAct A B₁ Ψ + tensorAct A B₂ Ψ := by
  ext φ; simp [tensorAct]

lemma tensorAct_smul_left (c : ℂ) (A : H_A →L[ℂ] H'_A) (B : H_B →L[ℂ] H'_B)
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct (c • A) B Ψ = c • tensorAct A B Ψ := by
  ext φ; simp [tensorAct]

lemma tensorAct_smul_right (c : ℂ) (A : H_A →L[ℂ] H'_A) (B : H_B →L[ℂ] H'_B)
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct A (c • B) Ψ = c • tensorAct A B Ψ := by
  ext φ; simp [tensorAct]

lemma tensorAct_add_state (A : H_A →L[ℂ] H'_A) (B : H_B →L[ℂ] H'_B)
    (Ψ₁ Ψ₂ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct A B (Ψ₁ + Ψ₂) = tensorAct A B Ψ₁ + tensorAct A B Ψ₂ := by
  ext φ; simp [tensorAct]

lemma tensorAct_smul_state (c : ℂ) (A : H_A →L[ℂ] H'_A) (B : H_B →L[ℂ] H'_B)
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct A B (c • Ψ) = c • tensorAct A B Ψ := by
  ext φ; simp [tensorAct]

lemma tensorAct_zero_left (B : H_B →L[ℂ] H'_B) (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct (0 : H_A →L[ℂ] H'_A) B Ψ = 0 := by
  ext φ; simp [tensorAct]

lemma tensorAct_zero_right (A : H_A →L[ℂ] H'_A) (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct A (0 : H_B →L[ℂ] H'_B) Ψ = 0 := by
  ext φ; simp [tensorAct]

lemma isHilbertSchmidt_tensorAct_left (A : H_A →L[ℂ] H'_A)
    {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ) :
    IsHilbertSchmidt (tensorAct A (1 : H_B →L[ℂ] H_B) Ψ) := by
  unfold IsHilbertSchmidt at hΨ ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (hΨ.mul_left (‖A‖ ^ 2))
  have h1 : tensorAct A (1 : H_B →L[ℂ] H_B) Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i)) =
      A (Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i))) := rfl
  rw [h1, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

lemma hsNormSq_tensorAct_left_le (A : H_A →L[ℂ] H'_A)
    {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ) :
    hsNormSq (tensorAct A (1 : H_B →L[ℂ] H_B) Ψ) ≤ ‖A‖ ^ 2 * hsNormSq Ψ := by
  unfold hsNormSq
  rw [← tsum_mul_left]
  refine (isHilbertSchmidt_tensorAct_left A hΨ).tsum_le_tsum (fun i => ?_) (hΨ.mul_left (‖A‖ ^ 2))
  have h1 : tensorAct A (1 : H_B →L[ℂ] H_B) Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i)) =
      A (Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i))) := rfl
  rw [h1, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

lemma isHilbertSchmidt_tensorAct (A : H_A →L[ℂ] H'_A) (B : H_B →L[ℂ] H'_B)
    {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ) :
    IsHilbertSchmidt (tensorAct A B Ψ) := by
  have h1 : tensorAct A B Ψ =
      tensorAct A (1 : H'_B →L[ℂ] H'_B) (tensorAct (1 : H_A →L[ℂ] H_A) B Ψ) := by
    rw [← tensorAct_comp]; rfl
  rw [h1]
  apply isHilbertSchmidt_tensorAct_left A
  rw [← isHilbertSchmidt_hsFlip_iff, hsFlip_tensorAct]
  exact isHilbertSchmidt_tensorAct_left B ((isHilbertSchmidt_hsFlip_iff Ψ).mpr hΨ)

lemma hsNormSq_tensorAct_le (A : H_A →L[ℂ] H'_A) (B : H_B →L[ℂ] H'_B)
    {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ) :
    hsNormSq (tensorAct A B Ψ) ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 * hsNormSq Ψ := by
  have h1 : tensorAct A B Ψ =
      tensorAct A (1 : H'_B →L[ℂ] H'_B) (tensorAct (1 : H_A →L[ℂ] H_A) B Ψ) := by
    rw [← tensorAct_comp]; rfl
  have hB : IsHilbertSchmidt (tensorAct (1 : H_A →L[ℂ] H_A) B Ψ) := by
    rw [← isHilbertSchmidt_hsFlip_iff, hsFlip_tensorAct]
    exact isHilbertSchmidt_tensorAct_left B ((isHilbertSchmidt_hsFlip_iff Ψ).mpr hΨ)
  have hBle : hsNormSq (tensorAct (1 : H_A →L[ℂ] H_A) B Ψ) ≤ ‖B‖ ^ 2 * hsNormSq Ψ := by
    rw [← hsNormSq_hsFlip, hsFlip_tensorAct]
    calc hsNormSq (tensorAct B (1 : H_A →L[ℂ] H_A) (hsFlip Ψ))
        ≤ ‖B‖ ^ 2 * hsNormSq (hsFlip Ψ) :=
          hsNormSq_tensorAct_left_le B ((isHilbertSchmidt_hsFlip_iff Ψ).mpr hΨ)
      _ = ‖B‖ ^ 2 * hsNormSq Ψ := by rw [hsNormSq_hsFlip]
  rw [h1]
  calc hsNormSq (tensorAct A (1 : H'_B →L[ℂ] H'_B) (tensorAct (1 : H_A →L[ℂ] H_A) B Ψ))
      ≤ ‖A‖ ^ 2 * hsNormSq (tensorAct (1 : H_A →L[ℂ] H_A) B Ψ) :=
        hsNormSq_tensorAct_left_le A hB
    _ ≤ ‖A‖ ^ 2 * (‖B‖ ^ 2 * hsNormSq Ψ) := mul_le_mul_of_nonneg_left hBle (sq_nonneg _)
    _ = ‖A‖ ^ 2 * ‖B‖ ^ 2 * hsNormSq Ψ := by ring

lemma hsInner_hsFlip {Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    hsInner (hsFlip Ψ) (hsFlip Φ) = hsInner Ψ Φ := by
  have hL := hsInner_tsum_polarization (chosenHilbertBasis H_A)
    ((isHilbertSchmidt_hsFlip_iff Ψ).mpr hΨ) ((isHilbertSchmidt_hsFlip_iff Φ).mpr hΦ)
  have hR := hsInner_tsum_polarization (chosenHilbertBasis H_B) hΨ hΦ
  change (4 : ℂ) * hsInner (hsFlip Ψ) (hsFlip Φ) = _ at hL
  change (4 : ℂ) * hsInner Ψ Φ = _ at hR
  rw [← hsFlip_add, hsNormSq_hsFlip, ← hsFlip_sub, hsNormSq_hsFlip,
      ← hsFlip_smul, ← hsFlip_add, hsNormSq_hsFlip, ← hsFlip_sub, hsNormSq_hsFlip] at hL
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (hL.trans hR.symm)

lemma hsInner_tensorAct_left (A : H_A →L[ℂ] H'_A)
    (Ψ : StrongDual ℂ H_B →L[ℂ] H'_A) (Φ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsInner Ψ (tensorAct A (1 : H_B →L[ℂ] H_B) Φ) =
      hsInner (tensorAct (ContinuousLinearMap.adjoint A) (1 : H_B →L[ℂ] H_B) Ψ) Φ := by
  unfold hsInner
  congr 1; ext i
  exact (ContinuousLinearMap.adjoint_inner_left A _ _).symm

/-- Adjoint identity for `tensorAct`: `⟪Ψ, (A ⊗ B) Φ⟫_HS = ⟪(A† ⊗ B†) Ψ, Φ⟫_HS`. -/
lemma hsInner_tensorAct (A : H_A →L[ℂ] H'_A) (B : H_B →L[ℂ] H'_B)
    {Ψ : StrongDual ℂ H'_B →L[ℂ] H'_A} {Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    hsInner Ψ (tensorAct A B Φ) =
      hsInner (tensorAct (ContinuousLinearMap.adjoint A) (ContinuousLinearMap.adjoint B) Ψ) Φ := by
  have hstep1 : tensorAct A B Φ =
      tensorAct A (1 : H'_B →L[ℂ] H'_B) (tensorAct (1 : H_A →L[ℂ] H_A) B Φ) := by
    rw [← tensorAct_comp]; rfl
  have hstep2 : tensorAct (ContinuousLinearMap.adjoint A) (ContinuousLinearMap.adjoint B) Ψ =
      tensorAct (1 : H_A →L[ℂ] H_A) (ContinuousLinearMap.adjoint B)
        (tensorAct (ContinuousLinearMap.adjoint A) (1 : H'_B →L[ℂ] H'_B) Ψ) := by
    rw [← tensorAct_comp]; rfl
  rw [hstep1, hsInner_tensorAct_left, hstep2]
  have hΨ' : IsHilbertSchmidt (tensorAct (ContinuousLinearMap.adjoint A) (1 : H'_B →L[ℂ] H'_B) Ψ) :=
    isHilbertSchmidt_tensorAct_left _ hΨ
  have hΦ' : IsHilbertSchmidt (tensorAct (1 : H_A →L[ℂ] H_A) B Φ) :=
    isHilbertSchmidt_tensorAct _ _ hΦ
  rw [← hsInner_hsFlip hΨ' hΦ', hsFlip_tensorAct, hsFlip_tensorAct,
      hsInner_tensorAct_left, ← hsFlip_tensorAct, ← hsFlip_tensorAct,
      hsInner_hsFlip (isHilbertSchmidt_tensorAct _ _ hΨ') hΦ]

lemma isometry_adjoint_comp_self (V : H_A →ₗᵢ[ℂ] H'_A) :
    (ContinuousLinearMap.adjoint V.toContinuousLinearMap).comp V.toContinuousLinearMap = 1 := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact V.inner_map_map y x

lemma hsNormSq_tensorAct_isometry (V_A : H_A →ₗᵢ[ℂ] H'_A) (V_B : H_B →ₗᵢ[ℂ] H'_B)
    {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ) :
    hsNormSq (tensorAct V_A.toContinuousLinearMap V_B.toContinuousLinearMap Ψ) = hsNormSq Ψ := by
  have h := hsInner_self (tensorAct V_A.toContinuousLinearMap V_B.toContinuousLinearMap Ψ)
  rw [hsInner_tensorAct _ _ (isHilbertSchmidt_tensorAct _ _ hΨ) hΨ,
      ← tensorAct_comp, isometry_adjoint_comp_self V_A, isometry_adjoint_comp_self V_B,
      tensorAct_one_one, hsInner_self] at h
  exact_mod_cast h.symm

lemma hsInner_tensorAct_isometry (V_A : H_A →ₗᵢ[ℂ] H'_A) (V_B : H_B →ₗᵢ[ℂ] H'_B)
    {Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A}
    (hΨ : IsHilbertSchmidt Ψ) (hΦ : IsHilbertSchmidt Φ) :
    hsInner (tensorAct V_A.toContinuousLinearMap V_B.toContinuousLinearMap Ψ)
            (tensorAct V_A.toContinuousLinearMap V_B.toContinuousLinearMap Φ) =
      hsInner Ψ Φ := by
  rw [hsInner_tensorAct _ _ (isHilbertSchmidt_tensorAct _ _ hΨ) hΦ,
      ← tensorAct_comp, isometry_adjoint_comp_self V_A, isometry_adjoint_comp_self V_B,
      tensorAct_one_one]

/-! ### Born probabilities and PVM identities -/

lemma bornProb_eq_hsNormSq_of_proj {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ)
    {P : H_A →L[ℂ] H_A} {Q : H_B →L[ℂ] H_B}
    (hPsa : ContinuousLinearMap.adjoint P = P) (hPid : P * P = P)
    (hQsa : ContinuousLinearMap.adjoint Q = Q) (hQid : Q * Q = Q) :
    bornProb Ψ P Q = hsNormSq (tensorAct P Q Ψ) := by
  unfold bornProb
  have h : hsInner Ψ (tensorAct P Q Ψ) = (hsNormSq (tensorAct P Q Ψ) : ℂ) := by
    calc hsInner Ψ (tensorAct P Q Ψ)
        = hsInner Ψ (tensorAct (P * P) (Q * Q) Ψ) := by rw [hPid, hQid]
      _ = hsInner Ψ (tensorAct P Q (tensorAct P Q Ψ)) := by rw [tensorAct_mul]
      _ = hsInner (tensorAct (ContinuousLinearMap.adjoint P) (ContinuousLinearMap.adjoint Q) Ψ)
            (tensorAct P Q Ψ) :=
          hsInner_tensorAct P Q hΨ (isHilbertSchmidt_tensorAct P Q hΨ)
      _ = hsInner (tensorAct P Q Ψ) (tensorAct P Q Ψ) := by rw [hPsa, hQsa]
      _ = (hsNormSq (tensorAct P Q Ψ) : ℂ) := hsInner_self _
  rw [h, Complex.ofReal_re]

lemma bornProb_nonneg_of_proj {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ)
    {P : H_A →L[ℂ] H_A} {Q : H_B →L[ℂ] H_B}
    (hPsa : ContinuousLinearMap.adjoint P = P) (hPid : P * P = P)
    (hQsa : ContinuousLinearMap.adjoint Q = Q) (hQid : Q * Q = Q) :
    0 ≤ bornProb Ψ P Q := by
  rw [bornProb_eq_hsNormSq_of_proj hΨ hPsa hPid hQsa hQid]
  exact hsNormSq_nonneg _

lemma stratProb_nonneg {d L : ℕ} (S : QuantumStrategy d L H_A H_B)
    (x : Fin (L + 1)) (y : Fin (2 * L)) (a b : Fin d) :
    0 ≤ stratProb S x y a b :=
  bornProb_nonneg_of_proj S.psi_unit.1
    ((S.A_pvm x).1 a) ((S.A_pvm x).2.1 a) ((S.B_pvm y).1 b) ((S.B_pvm y).2.1 b)

lemma stratMargA_nonneg {d L : ℕ} (S : QuantumStrategy d L H_A H_B) (i : Fin d) :
    0 ≤ stratMargA S i :=
  bornProb_nonneg_of_proj S.psi_unit.1
    ((S.A_pvm 0).1 i) ((S.A_pvm 0).2.1 i)
    (by ext x; apply ext_inner_left ℂ; intro y; simp [ContinuousLinearMap.adjoint_inner_right])
    (one_mul 1)

lemma tensorAct_sum_left {ι : Type*} (s : Finset ι) (f : ι → (H_A →L[ℂ] H'_A))
    (B : H_B →L[ℂ] H'_B) (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct (∑ i ∈ s, f i) B Ψ = ∑ i ∈ s, tensorAct (f i) B Ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorAct_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, tensorAct_add_left, ih]

lemma tensorAct_sum_right {ι : Type*} (s : Finset ι) (A : H_A →L[ℂ] H'_A)
    (g : ι → (H_B →L[ℂ] H'_B)) (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct A (∑ i ∈ s, g i) Ψ = ∑ i ∈ s, tensorAct A (g i) Ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorAct_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, tensorAct_add_right, ih]

lemma hsInner_sum_right {ι : Type*} (s : Finset ι)
    {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ)
    (f : ι → (StrongDual ℂ H_B →L[ℂ] H_A)) (hf : ∀ i ∈ s, IsHilbertSchmidt (f i)) :
    hsInner Ψ (∑ i ∈ s, f i) = ∑ i ∈ s, hsInner Ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsInner_zero_right]
  | insert a t ha ih =>
    have hsum : IsHilbertSchmidt (∑ i ∈ t, f i) :=
      isHilbertSchmidt_sum t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, hsInner_add_right hΨ (hf a (Finset.mem_insert_self a t)) hsum,
        Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma bornProb_sum_left {ι : Type*} (s : Finset ι)
    {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ)
    (f : ι → (H_A →L[ℂ] H_A)) (B : H_B →L[ℂ] H_B) :
    bornProb Ψ (∑ i ∈ s, f i) B = ∑ i ∈ s, bornProb Ψ (f i) B := by
  unfold bornProb
  rw [tensorAct_sum_left,
      hsInner_sum_right s hΨ _ (fun i _ => isHilbertSchmidt_tensorAct _ _ hΨ),
      Complex.re_sum]

lemma bornProb_sum_right {ι : Type*} (s : Finset ι)
    {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ)
    (A : H_A →L[ℂ] H_A) (g : ι → (H_B →L[ℂ] H_B)) :
    bornProb Ψ A (∑ i ∈ s, g i) = ∑ i ∈ s, bornProb Ψ A (g i) := by
  unfold bornProb
  rw [tensorAct_sum_right,
      hsInner_sum_right s hΨ _ (fun i _ => isHilbertSchmidt_tensorAct _ _ hΨ),
      Complex.re_sum]

lemma sum_stratProb_right {d L : ℕ} (S : QuantumStrategy d L H_A H_B)
    (x : Fin (L + 1)) (y : Fin (2 * L)) (a : Fin d) :
    ∑ b : Fin d, stratProb S x y a b = bornProb S.psi (S.A x a) 1 := by
  unfold stratProb
  rw [← bornProb_sum_right Finset.univ S.psi_unit.1 (S.A x a) (S.B y), (S.B_pvm y).2.2.2]

lemma sum_stratProb_left {d L : ℕ} (S : QuantumStrategy d L H_A H_B)
    (x : Fin (L + 1)) (y : Fin (2 * L)) (b : Fin d) :
    ∑ a : Fin d, stratProb S x y a b = bornProb S.psi 1 (S.B y b) := by
  unfold stratProb
  rw [← bornProb_sum_left Finset.univ S.psi_unit.1 (S.A x) (S.B y b), (S.A_pvm x).2.2.2]

lemma sum_stratMargA {d L : ℕ} (S : QuantumStrategy d L H_A H_B) :
    ∑ i : Fin d, stratMargA S i = 1 := by
  unfold stratMargA
  rw [← bornProb_sum_left Finset.univ S.psi_unit.1 (S.A 0) 1, (S.A_pvm 0).2.2.2]
  unfold bornProb
  rw [tensorAct_one_one, hsInner_self, Complex.ofReal_re, S.psi_unit.2]

lemma stratMargA_eq_sum_stratProb {d L : ℕ} (S : QuantumStrategy d L H_A H_B)
    (y : Fin (2 * L)) (i : Fin d) :
    stratMargA S i = ∑ b : Fin d, stratProb S 0 y i b :=
  (sum_stratProb_right S 0 y i).symm

/-! ### Regrouping & `extractionError` identities -/

/-- Helper: summing `hsNormSq` over `PiLp 2` coordinate projections on the left side. -/
lemma sum_hsNormSq_piLp_left {d : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (Φ : StrongDual ℂ Y →L[ℂ] PiLp 2 (fun _ : Fin d => X))
    (hΦ : IsHilbertSchmidt Φ) :
    ∑ i : Fin d, hsNormSq (tensorAct (piLpCoordProj i) (1 : Y →L[ℂ] Y) Φ) = hsNormSq Φ := by
  have hcomp1 : ∀ k : (exists_hilbertBasis ℂ Y).choose,
      (InnerProductSpace.toDual ℂ Y (chosenHilbertBasis Y k)).comp (1 : Y →L[ℂ] Y) =
      InnerProductSpace.toDual ℂ Y (chosenHilbertBasis Y k) := fun _ => by ext v; rfl
  have hcoord : ∀ (i : Fin d) (k : (exists_hilbertBasis ℂ Y).choose),
      tensorAct (piLpCoordProj i) (1 : Y →L[ℂ] Y) Φ
        (InnerProductSpace.toDual ℂ Y (chosenHilbertBasis Y k)) =
      (Φ (InnerProductSpace.toDual ℂ Y (chosenHilbertBasis Y k))).ofLp i := fun i k => by
    simp only [tensorAct, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, hcomp1 k, piLpCoordProj]
    rfl
  have hsumm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Summable fun k : (exists_hilbertBasis ℂ Y).choose =>
        ‖(Φ (InnerProductSpace.toDual ℂ Y (chosenHilbertBasis Y k))).ofLp i‖ ^ 2 := by
    intro i _
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) hΦ
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum
      (f := fun j : Fin d => ‖(Φ (InnerProductSpace.toDual ℂ Y (chosenHilbertBasis Y k))).ofLp j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  unfold hsNormSq
  simp_rw [hcoord]
  rw [← Summable.tsum_finsetSum hsumm]
  congr 1; ext k
  rw [PiLp.norm_sq_eq_of_L2]

/-- Sum of squared norms over coordinate blocks equals `hsNormSq` under local isometries. -/
lemma sum_hsNormSq_piLp_blocks {d : ℕ}
    (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
    (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
    {Ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hΨ : IsHilbertSchmidt Ψ) :
    ∑ i : Fin d, ∑ j : Fin d,
      hsNormSq (tensorAct ((piLpCoordProj i).comp V_A.toContinuousLinearMap)
                          ((piLpCoordProj j).comp V_B.toContinuousLinearMap) Ψ) =
      hsNormSq Ψ := by
  let Φ := tensorAct V_A.toContinuousLinearMap V_B.toContinuousLinearMap Ψ
  have hΦ : IsHilbertSchmidt Φ := isHilbertSchmidt_tensorAct _ _ hΨ
  have hsum_i : ∀ j : Fin d,
      ∑ i : Fin d, hsNormSq (tensorAct ((piLpCoordProj i).comp V_A.toContinuousLinearMap)
          ((piLpCoordProj j).comp V_B.toContinuousLinearMap) Ψ) =
        hsNormSq (tensorAct V_A.toContinuousLinearMap
          ((piLpCoordProj j).comp V_B.toContinuousLinearMap) Ψ) := by
    intro j
    let Ψj := tensorAct V_A.toContinuousLinearMap ((piLpCoordProj j).comp V_B.toContinuousLinearMap) Ψ
    have heq : ∀ i : Fin d,
        tensorAct ((piLpCoordProj i).comp V_A.toContinuousLinearMap)
          ((piLpCoordProj j).comp V_B.toContinuousLinearMap) Ψ =
        tensorAct (piLpCoordProj i) (1 : H'_B →L[ℂ] H'_B) Ψj := fun i => by
      rw [← tensorAct_comp]; rfl
    simp_rw [heq]
    exact sum_hsNormSq_piLp_left Ψj (isHilbertSchmidt_tensorAct _ _ hΨ)
  rw [Finset.sum_comm]
  simp_rw [hsum_i]
  have hflip : ∀ j : Fin d,
      hsNormSq (tensorAct V_A.toContinuousLinearMap
        ((piLpCoordProj j).comp V_B.toContinuousLinearMap) Ψ) =
      hsNormSq (tensorAct (piLpCoordProj j)
        (1 : PiLp 2 (fun _ : Fin d => H'_A) →L[ℂ] PiLp 2 (fun _ : Fin d => H'_A)) (hsFlip Φ)) := by
    intro j
    rw [← hsNormSq_hsFlip, hsFlip_tensorAct]
    have hcomp : tensorAct ((piLpCoordProj j).comp V_B.toContinuousLinearMap) V_A.toContinuousLinearMap (hsFlip Ψ) =
        tensorAct (piLpCoordProj j)
          (1 : PiLp 2 (fun _ : Fin d => H'_A) →L[ℂ] PiLp 2 (fun _ : Fin d => H'_A)) (hsFlip Φ) := by
      rw [hsFlip_tensorAct, ← tensorAct_comp]; rfl
    rw [hcomp]
  simp_rw [hflip]
  rw [sum_hsNormSq_piLp_left (hsFlip Φ) ((isHilbertSchmidt_hsFlip_iff Φ).mpr hΦ),
      hsNormSq_hsFlip, hsNormSq_tensorAct_isometry V_A V_B hΨ]

/-- Exact squared expansion of `extractionError` when `ψ`, `ξ` are unit states and `∑ c_i² = 1`:
`extractionError² = 2 - 2 Re ∑_i c_i ⟪ξ, (V_{A,i} ⊗ V_{B,i}) ψ⟫_HS`. -/
lemma extractionError_sq_eq {d : ℕ} {c : Fin d → ℝ} (hc : ∑ i : Fin d, (c i) ^ 2 = 1)
    {ψ : StrongDual ℂ H_B →L[ℂ] H_A} (hψ : IsUnitBipartiteState ψ)
    (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
    (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
    {ξ : StrongDual ℂ H'_B →L[ℂ] H'_A} (hξ : IsUnitBipartiteState ξ) :
    extractionError c ψ V_A V_B ξ ^ 2 =
      2 - 2 * ∑ i : Fin d, c i *
        (hsInner ξ (tensorAct ((piLpCoordProj i).comp V_A.toContinuousLinearMap)
                              ((piLpCoordProj i).comp V_B.toContinuousLinearMap) ψ)).re := by
  unfold extractionError
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _)]
  have hexp : ∀ i j : Fin d,
      hsNormSq (tensorAct ((piLpCoordProj i).comp V_A.toContinuousLinearMap)
                          ((piLpCoordProj j).comp V_B.toContinuousLinearMap) ψ -
                if i = j then (c i : ℂ) • ξ else 0) =
      hsNormSq (tensorAct ((piLpCoordProj i).comp V_A.toContinuousLinearMap)
                          ((piLpCoordProj j).comp V_B.toContinuousLinearMap) ψ) +
      (if i = j then (c i) ^ 2 - 2 * c i *
        (hsInner ξ (tensorAct ((piLpCoordProj i).comp V_A.toContinuousLinearMap)
                              ((piLpCoordProj i).comp V_B.toContinuousLinearMap) ψ)).re else 0) := by
    intro i j
    split_ifs with hij
    · subst hij
      have h1 := isHilbertSchmidt_tensorAct ((piLpCoordProj i).comp V_A.toContinuousLinearMap)
        ((piLpCoordProj i).comp V_B.toContinuousLinearMap) hψ.1
      have h2 := isHilbertSchmidt_smul (c i : ℂ) hξ.1
      rw [hsNormSq_sub h1 h2, hsNormSq_smul, hξ.2, mul_one, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, hsInner_smul_right]
      have hconj : (hsInner (tensorAct ((piLpCoordProj i).comp V_A.toContinuousLinearMap)
          ((piLpCoordProj i).comp V_B.toContinuousLinearMap) ψ) ξ).re =
        (hsInner ξ (tensorAct ((piLpCoordProj i).comp V_A.toContinuousLinearMap)
          ((piLpCoordProj i).comp V_B.toContinuousLinearMap) ψ)).re := by
        rw [← hsInner_conj_symm, Complex.conj_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hconj]
      ring
    · have hsub0 : ∀ T : StrongDual ℂ H'_B →L[ℂ] H'_A, T - 0 = T := fun T => by ext φ; simp
      rw [hsub0, add_zero]
  simp_rw [hexp, Finset.sum_add_distrib]
  rw [sum_hsNormSq_piLp_blocks V_A V_B hψ.1, hψ.2]
  have hdiag : (∑ i : Fin d, ∑ j : Fin d,
      if i = j then (c i) ^ 2 - 2 * c i *
        (hsInner ξ (tensorAct ((piLpCoordProj i).comp V_A.toContinuousLinearMap)
                              ((piLpCoordProj i).comp V_B.toContinuousLinearMap) ψ)).re else 0) =
      (∑ i : Fin d, (c i) ^ 2) - 2 * ∑ i : Fin d, c i *
        (hsInner ξ (tensorAct ((piLpCoordProj i).comp V_A.toContinuousLinearMap)
                              ((piLpCoordProj i).comp V_B.toContinuousLinearMap) ψ)).re := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_sub_distrib,
      ← Finset.mul_sum, mul_assoc]
  rw [hdiag, hc]
  ring

end BasisHelper

end ColadangeloCHSHNoCross
