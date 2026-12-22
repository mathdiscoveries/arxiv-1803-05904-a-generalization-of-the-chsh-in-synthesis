/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross

set_option autoImplicit false

/-!
# Calibration Tests and Hypothesis-Satisfiability Witnesses (`Sanity.lean`)

Affirmative and negative calibration tests for every surface definition in
`Challenge.lean` (Hilbert–Schmidt tensor model, PVMs, strategies, layer partitions,
CHSH-type scores, the even-cycle tilted score `F`, the simplex objective `W`, and the
printed tilt parameters), together with the canonical hypothesis-satisfiability
witnesses (`∃ binders, True`) for the five compared theorems.
Each witness supplies the outer parameters and satisfies their stated premises.
For example, the fourth checks an even dimension at least four. It does not
construct strategies or discharge hypotheses under the nested quantifiers.
-/

@[expose] public section

namespace ColadangeloCHSHNoCross.Sanity

open ColadangeloCHSHNoCross
open scoped BigOperators InnerProductSpace

variable {H_A H_B : Type*}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-! ### 1. Hilbert–Schmidt tensor model -/

lemma sanity_chosenHilbertBasis_pos (i : (exists_hilbertBasis ℂ H_B).choose) :
    ‖chosenHilbertBasis H_B i‖ = 1 :=
  (chosenHilbertBasis H_B).orthonormal.1 i

lemma sanity_chosenHilbertBasis_neg (i : (exists_hilbertBasis ℂ H_B).choose) :
    chosenHilbertBasis H_B i ≠ 0 :=
  (chosenHilbertBasis H_B).orthonormal.ne_zero i

lemma sanity_IsHilbertSchmidt_pos (u : H_A) (v : H_B) :
    IsHilbertSchmidt (pureTensor u v) :=
  isHilbertSchmidt_pureTensor u v

/-- A nonzero Hilbert–Schmidt operator cannot have zero Hilbert–Schmidt norm. -/
lemma sanity_IsHilbertSchmidt_neg (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) (hne : Ψ ≠ 0)
    (h0 : hsNormSq Ψ = 0) (hΨ : IsHilbertSchmidt Ψ) : False :=
  hne ((hsNormSq_eq_zero_iff hΨ).1 h0)

lemma sanity_hsNormSq_pos (u : H_A) (v : H_B) :
    hsNormSq (pureTensor u v) = ‖u‖ ^ 2 * ‖v‖ ^ 2 :=
  hsNormSq_pureTensor u v

lemma sanity_hsNormSq_neg (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) : ¬ hsNormSq Ψ < 0 :=
  not_lt.2 (hsNormSq_nonneg Ψ)

lemma sanity_hsInner_pos (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    hsInner Ψ Ψ = (hsNormSq Ψ : ℂ) :=
  hsInner_self Ψ

lemma sanity_hsInner_neg (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) : ¬ (hsInner Ψ Ψ).re < 0 := by
  rw [hsInner_self, Complex.ofReal_re]
  exact not_lt.2 (hsNormSq_nonneg Ψ)

lemma sanity_IsUnitBipartiteState_pos (u : H_A) (v : H_B) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    IsUnitBipartiteState (pureTensor u v) :=
  ⟨isHilbertSchmidt_pureTensor u v, by rw [hsNormSq_pureTensor, hu, hv]; norm_num⟩

lemma sanity_IsUnitBipartiteState_neg :
    ¬ IsUnitBipartiteState (0 : StrongDual ℂ H_B →L[ℂ] H_A) := by
  intro h
  have h1 := h.2
  rw [hsNormSq_zero] at h1
  exact zero_ne_one h1

lemma sanity_tensorAct_pos (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
    tensorAct (1 : H_A →L[ℂ] H_A) (1 : H_B →L[ℂ] H_B) Ψ = Ψ :=
  tensorAct_one_one Ψ

lemma sanity_tensorAct_neg (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) (hΨ : Ψ ≠ 0) :
    tensorAct (0 : H_A →L[ℂ] H_A) (1 : H_B →L[ℂ] H_B) Ψ ≠ Ψ := by
  rw [tensorAct_zero_left]
  exact hΨ.symm

lemma sanity_bornProb_pos (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) (hΨ : IsUnitBipartiteState Ψ) :
    bornProb Ψ 1 1 = 1 := by
  unfold bornProb
  rw [tensorAct_one_one, hsInner_self, Complex.ofReal_re]
  exact hΨ.2

lemma sanity_bornProb_neg (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) : bornProb Ψ 0 1 ≠ 1 := by
  unfold bornProb
  rw [tensorAct_zero_left, hsInner_zero_right]
  norm_num

lemma sanity_piLpCoordProj_pos :
    piLpCoordProj (1 : Fin 2)
      (WithLp.toLp 2 (fun j : Fin 2 => if j = 0 then (1 : ℂ) else 0)) = 0 := by
  change (if (1 : Fin 2) = 0 then (1 : ℂ) else 0) = 0
  simp

lemma sanity_piLpCoordProj_neg :
    piLpCoordProj (0 : Fin 2)
      (WithLp.toLp 2 (fun j : Fin 2 => if j = 0 then (1 : ℂ) else 0)) ≠ 0 := by
  change (if (0 : Fin 2) = 0 then (1 : ℂ) else 0) ≠ 0
  simp

lemma sanity_extractionError_pos {d : ℕ} {H'_A H'_B : Type*}
    [NormedAddCommGroup H'_A] [InnerProductSpace ℂ H'_A] [CompleteSpace H'_A]
    [NormedAddCommGroup H'_B] [InnerProductSpace ℂ H'_B] [CompleteSpace H'_B]
    (c : Fin d → ℝ) (ψ : StrongDual ℂ H_B →L[ℂ] H_A)
    (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
    (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
    (ξ : StrongDual ℂ H'_B →L[ℂ] H'_A) :
    0 ≤ extractionError c ψ V_A V_B ξ :=
  Real.sqrt_nonneg _

/-- A one-dimensional local system cannot hold `Φ_2` exactly: the extraction error of
`Φ_2` from any unit state on `ℂ¹ ⊗ ℂ¹` is nonzero. -/
lemma sanity_extractionError_neg
    {ψ : StrongDual ℂ (EuclideanSpace ℂ (Fin 1)) →L[ℂ] EuclideanSpace ℂ (Fin 1)}
    (hψ : IsUnitBipartiteState ψ)
    (V_A : EuclideanSpace ℂ (Fin 1) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 2 => H_A))
    (V_B : EuclideanSpace ℂ (Fin 1) →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 2 => H_B))
    {ξ : StrongDual ℂ H_B →L[ℂ] H_A} (hξ : IsUnitBipartiteState ξ) :
    extractionError (maxEntCoeff 2) ψ V_A V_B ξ ≠ 0 :=
  extractionError_ne_zero_of_lt_dim (by norm_num) hψ V_A V_B hξ

lemma sanity_maxEntCoeff_pos : maxEntCoeff 4 0 = 1 / 2 := by
  unfold maxEntCoeff
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

lemma sanity_maxEntCoeff_neg : maxEntCoeff 4 0 ≠ 1 := by
  rw [sanity_maxEntCoeff_pos]
  norm_num

/-! ### 2. Projective measurements and strategies -/

lemma sanity_IsPVM_pos : IsPVM (fun i : Fin 3 => rankOneOp (stdVec i) (stdVec i)) :=
  isPVM_stdBasis 3

/-- Two copies of the identity are not orthogonal, so they do not form a PVM. -/
lemma sanity_IsPVM_neg : ¬ IsPVM (fun _ : Fin 2 => (1 : ℂ →L[ℂ] ℂ)) := by
  intro h
  have h01 := h.2.2.1 0 1 (by decide)
  have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) h01
  simp at h1

lemma sanity_QuantumStrategy_pos {d L : ℕ} (S : QuantumStrategy d L H_A H_B) :
    IsUnitBipartiteState S.psi :=
  S.psi_unit

lemma sanity_QuantumStrategy_neg {d L : ℕ} (S : QuantumStrategy d L H_A H_B) :
    hsNormSq S.psi ≠ 0 := by
  rw [S.psi_unit.2]
  norm_num

lemma sanity_stratProb_pos {d L : ℕ} (S : QuantumStrategy d L H_A H_B)
    (x : Fin (L + 1)) (y : Fin (2 * L)) (a : Fin d) :
    ∑ b : Fin d, stratProb S x y a b = bornProb S.psi (S.A x a) 1 :=
  sum_stratProb_right S x y a

lemma sanity_stratProb_neg {d L : ℕ} (S : QuantumStrategy d L H_A H_B)
    (x : Fin (L + 1)) (y : Fin (2 * L)) (a b : Fin d) : ¬ stratProb S x y a b < 0 :=
  not_lt.2 (stratProb_nonneg S x y a b)

lemma sanity_stratMargA_pos {d L : ℕ} (S : QuantumStrategy d L H_A H_B) :
    ∑ i : Fin d, stratMargA S i = 1 :=
  sum_stratMargA S

lemma sanity_stratMargA_neg {d L : ℕ} (S : QuantumStrategy d L H_A H_B) (i : Fin d) :
    ¬ stratMargA S i < 0 :=
  not_lt.2 (stratMargA_nonneg S i)

/-! ### 3. Layer partitions and the layer graph -/

lemma sanity_LayerPartition_pos :
    (⟨[(0, 1)], []⟩ : LayerPartition 2).pairs = [(0, 1)] :=
  rfl

lemma sanity_LayerPartition_neg :
    (⟨[(0, 1)], []⟩ : LayerPartition 2).singletons ≠ [0] := by
  decide

lemma sanity_IsValidLayerPartition_pos :
    IsValidLayerPartition (⟨[(0, 1)], []⟩ : LayerPartition 2) := by
  show List.Nodup ([0, 1] : List (Fin 2)) ∧ ∀ v : Fin 2, v ∈ ([0, 1] : List (Fin 2))
  decide

lemma sanity_IsValidLayerPartition_singleton :
    IsValidLayerPartition (⟨[], [0]⟩ : LayerPartition 1) := by
  show List.Nodup ([0] : List (Fin 1)) ∧ ∀ v : Fin 1, v ∈ ([0] : List (Fin 1))
  decide

/-- A degenerate pair `(0, 0)` repeats a label and misses label `1`. -/
lemma sanity_IsValidLayerPartition_neg :
    ¬ IsValidLayerPartition (⟨[(0, 0)], []⟩ : LayerPartition 2) := by
  show ¬ (List.Nodup ([0, 0] : List (Fin 2)) ∧ ∀ v : Fin 2, v ∈ ([0, 0] : List (Fin 2)))
  decide

lemma sanity_layerAdj_pos :
    layerAdj (fun _ : Fin 1 => (⟨[(0, 1)], []⟩ : LayerPartition 2)) 1 0 :=
  ⟨0, Or.inr (List.mem_singleton.2 rfl)⟩

lemma sanity_layerAdj_neg :
    ¬ layerAdj (fun _ : Fin 1 => (⟨[(0, 1)], []⟩ : LayerPartition 3)) 0 2 := by
  unfold layerAdj
  decide

lemma sanity_IsConnectedLayerGraph_pos : IsConnectedLayerGraph (evenTwoLayers 4 le_rfl) :=
  isConnectedLayerGraph_evenTwoLayers ⟨2, rfl⟩ le_rfl

/-- Singleton-only layers have no edges, so labels `0` and `1` are disconnected. -/
lemma sanity_IsConnectedLayerGraph_neg :
    ¬ IsConnectedLayerGraph (fun _ : Fin 1 => (⟨[], [0, 1]⟩ : LayerPartition 2)) := by
  intro h
  have hnone : ∀ c : Fin 2,
      ¬ layerAdj (fun _ : Fin 1 => (⟨[], [0, 1]⟩ : LayerPartition 2)) 0 c := by
    unfold layerAdj
    decide
  rcases Relation.ReflTransGen.cases_head (h 0 1) with h01 | ⟨c, hc, -⟩
  · exact absurd h01 (by decide)
  · exact hnone c hc

lemma sanity_layerAliceQ_pos : layerAliceQ (0 : Fin 2) 1 = 1 := by
  decide

lemma sanity_layerAliceQ_neg : layerAliceQ (1 : Fin 2) 1 ≠ 1 := by
  decide

lemma sanity_layerBobQ_pos : layerBobQ (1 : Fin 2) 1 = ⟨3, by decide⟩ := by
  decide

lemma sanity_layerBobQ_neg : layerBobQ (1 : Fin 2) 0 ≠ ⟨3, by decide⟩ := by
  decide

/-! ### 4. Pair signs, CHSH scores, singleton scores and the score `G` -/

lemma sanity_pairSign_pos : pairSign ((0 : Fin 2), (1 : Fin 2)) 0 = 1 := by
  simp [pairSign]

lemma sanity_pairSign_neg : pairSign ((0 : Fin 2), (1 : Fin 2)) 1 ≠ 1 := by
  norm_num [pairSign]

/-- A degenerate pair `(i, i)` has identically zero signed indicator, hence zero score. -/
lemma sanity_pairCHSH_pos {d L : ℕ} (S : QuantumStrategy d L H_A H_B) (l : Fin L)
    (i : Fin d) : pairCHSH S l (i, i) = 0 := by
  simp [pairCHSH, pairSign]

/-- The product state `|00⟩` with angle `0` scores `H_e = 2` on the pair `(0, 1)`. -/
lemma sanity_pairCHSH_neg :
    pairCHSH (idealAngleStrategy (fun _ : Fin 1 => (⟨[(0, 1)], []⟩ : LayerPartition 2))
      (fun _ => sanity_IsValidLayerPartition_pos)
      (q := fun i : Fin 2 => if i = 0 then 1 else 0) (by simp [Fin.sum_univ_two])
      (fun _ _ => 0)) 0 ((0 : Fin 2), (1 : Fin 2)) ≠ 0 := by
  rw [pairCHSH_idealAngleStrategy (fun _ : Fin 1 => (⟨[(0, 1)], []⟩ : LayerPartition 2))
    (fun _ => sanity_IsValidLayerPartition_pos) _ (fun _ _ => 0) 0
    (e := ((0 : Fin 2), (1 : Fin 2))) (List.mem_singleton.2 rfl)]
  norm_num

lemma sanity_singletonDiag_pos :
    singletonDiag (idealAngleStrategy (fun _ : Fin 1 => (⟨[], [0]⟩ : LayerPartition 1))
      (fun _ => sanity_IsValidLayerPartition_singleton)
      (q := fun _ : Fin 1 => 1) (by simp) (fun _ _ => 0)) 0 0 = 1 := by
  rw [singletonDiag_idealAngleStrategy (fun _ : Fin 1 => (⟨[], [0]⟩ : LayerPartition 1))
    (fun _ => sanity_IsValidLayerPartition_singleton) _ (fun _ _ => 0) 0
    (i := 0) (List.mem_singleton.2 rfl)]
  norm_num

lemma sanity_singletonDiag_neg {d L : ℕ} (S : QuantumStrategy d L H_A H_B) (l : Fin L)
    (i : Fin d) : ¬ singletonDiag S l i < 0 := by
  unfold singletonDiag
  exact not_lt.2 (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => stratProb_nonneg S _ _ i i))

/-- The product state `|00⟩` at angle `π/4` on one pair layer scores `G = 1 - 1/2`. -/
lemma sanity_scoreG_pos :
    scoreG (fun _ : Fin 1 => (⟨[(0, 1)], []⟩ : LayerPartition 2))
      (idealAngleStrategy (fun _ : Fin 1 => (⟨[(0, 1)], []⟩ : LayerPartition 2))
        (fun _ => sanity_IsValidLayerPartition_pos)
        (q := fun i : Fin 2 => if i = 0 then 1 else 0) (by simp [Fin.sum_univ_two])
        (fun _ _ => Real.pi / 4)) = 1 / 2 := by
  rw [scoreG_idealAngleStrategy_pi_div_four]
  norm_num

lemma sanity_scoreG_neg {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l)) (S : QuantumStrategy d L H_A H_B) :
    ¬ (L : ℝ) < scoreG layers S :=
  not_lt.2 (scoreG_le_L layers hvalid S)

lemma sanity_sameBlock_pos : sameBlock (⟨[(0, 1)], []⟩ : LayerPartition 2) 0 1 = true := by
  decide

lemma sanity_sameBlock_neg : sameBlock (⟨[(0, 1)], []⟩ : LayerPartition 3) 0 2 ≠ true := by
  decide

lemma sanity_diffBlockProb_pos {d L : ℕ} (layers : Fin L → LayerPartition d)
    (hvalid : ∀ l, IsValidLayerPartition (layers l)) {q : Fin d → ℝ}
    (hq : ∑ i : Fin d, (q i) ^ 2 = 1) (μ : Fin L → (Fin d × Fin d) → ℝ) (l : Fin L)
    (r s : Fin 2) :
    diffBlockProb layers (idealAngleStrategy layers hvalid hq μ) l r s = 0 :=
  diffBlockProb_idealAngleStrategy layers hvalid hq μ l r s

lemma sanity_diffBlockProb_neg {d L : ℕ} (layers : Fin L → LayerPartition d)
    (S : QuantumStrategy d L H_A H_B) (l : Fin L) (r s : Fin 2) :
    ¬ diffBlockProb layers S l r s < 0 := by
  unfold diffBlockProb
  refine not_lt.2 (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_)
  split_ifs
  exacts [le_rfl, stratProb_nonneg S _ _ a b]

/-! ### 5. The paper's layers and the even cycle -/

lemma sanity_paperLayerCount_pos : paperLayerCount 3 = 2 := by
  decide

lemma sanity_paperLayerCount_neg : paperLayerCount 2 ≠ 2 := by
  decide

lemma sanity_paperLayers_pos :
    IsValidLayerPartition (paperLayers 3 (by norm_num) ⟨0, by decide⟩) :=
  isValidLayerPartition_paperLayers _ _

/-- For odd `d = 3`, layer `0` leaves label `2` (not `0`) as its singleton. -/
lemma sanity_paperLayers_neg :
    (paperLayers 3 (by norm_num) ⟨0, by decide⟩).singletons ≠ [0] := by
  decide

lemma sanity_cycleEdge_pos : cycleEdge (3 : Fin 4) = (3, 0) := by
  decide

lemma sanity_cycleEdge_neg : (cycleEdge (3 : Fin 4)).2 ≠ 3 := by
  decide

lemma sanity_evenTwoLayers_pos : IsValidLayerPartition (evenTwoLayers 4 le_rfl 1) :=
  isValidLayerPartition_evenTwoLayers ⟨2, rfl⟩ le_rfl 1

/-- Layer `1` of the even cycle on `Fin 4` holds the odd edges `(1, 2), (3, 0)`. -/
lemma sanity_evenTwoLayers_neg : (evenTwoLayers 4 le_rfl 1).pairs ≠ [(0, 1), (2, 3)] := by
  decide

lemma sanity_IsProbSimplex_pos : IsProbSimplex (fun _ : Fin 4 => (1 / 4 : ℝ)) :=
  ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_four]⟩

lemma sanity_IsProbSimplex_neg : ¬ IsProbSimplex (fun _ : Fin 4 => (0 : ℝ)) := by
  intro h
  have h2 := h.2
  simp at h2

lemma sanity_crossPenalty_pos {d : ℕ} (hd : 4 ≤ d) (S : QuantumStrategy d 2 H_A H_B) :
    0 ≤ crossPenalty hd S :=
  crossPenalty_nonneg hd S

/-- Some strategy on `ℂ⁴ ⊗ ℂ⁴` has zero cross penalty. -/
lemma sanity_crossPenalty_neg :
    ¬ ∀ S : QuantumStrategy 4 2 (EuclideanSpace ℂ (Fin 4)) (EuclideanSpace ℂ (Fin 4)),
      0 < crossPenalty (le_refl 4) S := by
  intro h
  obtain ⟨S, -, hS⟩ := exists_strategy_scoreF_eq_objW (d := 4) ⟨2, rfl⟩ le_rfl
    (fun _ => 0) 0 sanity_IsProbSimplex_pos (fun _ => by norm_num)
  exact (h S).ne' hS

/-! ### 6. The tilted score `F`, the simplex objective `W`, and printed tilts -/

lemma sanity_tiltJ_pos : tiltJ 0 = Real.sqrt 8 := by
  simp [tiltJ]

lemma sanity_tiltJ_neg : tiltJ 2 ≠ Real.sqrt 8 := by
  unfold tiltJ
  exact (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).ne'

lemma sanity_scoreF_pos {d : ℕ} (heven : Even d) (hd : 4 ≤ d) (u δ : ℝ)
    (S : QuantumStrategy d 2 H_A H_B) :
    scoreF hd (fun _ => u) δ S =
      (Real.sqrt 8 / tiltJ u) * scoreG (evenTwoLayers d hd) S - δ * crossPenalty hd S :=
  scoreF_const_tilt heven hd u δ S

/-- Some strategy attains `F = W(z)` at the uniform simplex point. -/
lemma sanity_scoreF_neg :
    ¬ ∀ S : QuantumStrategy 4 2 (EuclideanSpace ℂ (Fin 4)) (EuclideanSpace ℂ (Fin 4)),
      scoreF (le_refl 4) (fun _ => 0) 0 S < objW (fun _ : Fin 4 => 0) (fun _ => 1 / 4) := by
  intro h
  obtain ⟨S, hS, -⟩ := exists_strategy_scoreF_eq_objW (d := 4) ⟨2, rfl⟩ le_rfl
    (fun _ => 0) 0 sanity_IsProbSimplex_pos (fun _ => by norm_num)
  exact (h S).ne hS

lemma sanity_objW_pos {d : ℕ} (u : Fin d → ℝ) {z : Fin d → ℝ} (hz : IsProbSimplex z) :
    objW u z ≤ 2 :=
  objW_le_two u hz

lemma sanity_objW_neg : objW (fun _ : Fin 4 => (0 : ℝ)) (fun _ => 0) ≠ 2 := by
  norm_num [objW]

lemma sanity_printedT_pos : printedT (fun _ : Fin 4 => (1 : ℝ)) 0 = 0 := by
  simp [printedT]

/-- Unequal amplitudes `c = (2, 1, 1, 1)` give `t_0 = 3/5 ≠ 0`. -/
lemma sanity_printedT_neg :
    printedT (fun i : Fin 4 => if i = 0 then (2 : ℝ) else 1) 0 ≠ 0 := by
  have h : cycleEdge (0 : Fin 4) = (0, 1) := by decide
  simp only [printedT, h]
  norm_num

lemma sanity_printedU_pos : printedU (fun _ : Fin 4 => (1 : ℝ)) 0 = 0 := by
  simp [printedU, printedT]

lemma sanity_printedU_neg {d : ℕ} {c : Fin d → ℝ} (hc : ∀ i, 0 < c i) (k : Fin d) :
    ¬ 2 ≤ |printedU c k| :=
  not_le.2 (printedU_lt_two_and_sin_arctan hc k).1

lemma sanity_alternatingCoeff_pos : alternatingCoeff 2 1 0 = 1 / Real.sqrt 2 := by
  norm_num [alternatingCoeff]

/-- For `r = 2`, odd and even positions carry different amplitudes. -/
lemma sanity_alternatingCoeff_neg : alternatingCoeff 4 2 1 ≠ alternatingCoeff 4 2 0 := by
  unfold alternatingCoeff
  have hs : Real.sqrt (((4 : ℕ) : ℝ) / 2 * (1 + 2 ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [Ne, div_left_inj' hs]
  norm_num

/-! ### 7. Hypothesis-satisfiability witnesses (`∃ binders, True`) -/

/-- Outer hypothesis-satisfiability witness (`∃ binders, True`) for
`theorem1_max_and_robust_selftesting`. -/
theorem sanity_witness_theorem1 :
    ∃ (d : ℕ) (L : ℕ) (_ : 2 ≤ d) (_ : 1 ≤ L)
      (layers : Fin L → ColadangeloCHSHNoCross.LayerPartition d)
      (_ : ∀ (l : Fin L), ColadangeloCHSHNoCross.IsValidLayerPartition (layers l)), True :=
  ⟨2, 1, le_rfl, le_rfl, fun _ => ⟨[(0, 1)], []⟩,
    fun _ => sanity_IsValidLayerPartition_pos, trivial⟩

/-- Outer hypothesis-satisfiability witness (`∃ binders, True`) for
`theorem2_optimal_scaling_rate`. -/
theorem sanity_witness_theorem2 : ∃ (d : ℕ) (_ : 3 ≤ d) (ε₀ : ℝ) (_ : 0 < ε₀), True :=
  ⟨3, le_rfl, 1, one_pos, trivial⟩

/-- Outer hypothesis-satisfiability witness (`∃ binders, True`) for
`theorem3_maximizing_correlation_nonuniqueness`. -/
theorem sanity_witness_theorem3 : ∃ (d : ℕ) (_ : 4 ≤ d), True :=
  ⟨4, le_rfl, trivial⟩

/-- Outer hypothesis-satisfiability witness (`∃ binders, True`) for
`theorem4_common_tilt_and_alternating_refutation`. -/
theorem sanity_witness_theorem4 : ∃ (d : ℕ) (_ : Even d) (_ : 4 ≤ d), True :=
  ⟨4, ⟨2, rfl⟩, le_rfl, trivial⟩

/-- Outer hypothesis-satisfiability witness (`∃ binders, True`) for
`theorem5_arbitrary_tilt_robust_selftesting_and_uniqueness`. -/
theorem sanity_witness_theorem5 :
    ∃ (d : ℕ) (_ : Even d) (_ : 4 ≤ d) (u : Fin d → ℝ) (_ : ∀ (k : Fin d), |u k| < 2), True :=
  ⟨4, ⟨2, rfl⟩, le_rfl, fun _ => 0, fun _ => by norm_num, trivial⟩

end ColadangeloCHSHNoCross.Sanity
