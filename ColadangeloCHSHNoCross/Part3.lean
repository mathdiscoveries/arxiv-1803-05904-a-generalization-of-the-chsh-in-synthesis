/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Part2

set_option autoImplicit false

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

universe uA uB uA' uB'

/-! ### 3. Part 3: Non-Uniqueness of Maximizing Correlations (`theorem3_maximizing_correlation_nonuniqueness`) -/

section Part3

/-- Helper: `bornProb (diagState (maxEntCoeff d)) (rankOneOp u u) (rankOneOp v v) = (1/d) * (⟪u, v⟫.re)²`
for real-coordinate vectors `u, v ∈ EuclideanSpace ℂ (Fin d)`. -/
private lemma bornProb_maxEnt_rankOne_real {d : ℕ} (hd : 0 < d)
    {u v : EuclideanSpace ℂ (Fin d)}
    (hu : ∀ i, (u.ofLp i).im = 0) (hv : ∀ i, (v.ofLp i).im = 0) :
    bornProb (diagState (maxEntCoeff d)) (rankOneOp u u) (rankOneOp v v) =
      (1 / (d : ℝ)) * ((⟪u, v⟫_ℂ).re) ^ 2 := by
  rw [bornProb_diagState]
  have hreal_in : ∀ (x : EuclideanSpace ℂ (Fin d)) (hx : ∀ i, (x.ofLp i).im = 0) (a : Fin d),
      ⟪stdVec a, x⟫_ℂ = ((x.ofLp a).re : ℂ) ∧ ⟪x, stdVec a⟫_ℂ = ((x.ofLp a).re : ℂ) := by
    intro x hx a
    have h1 : ⟪stdVec a, x⟫_ℂ = x.ofLp a := by
      rw [PiLp.inner_apply, Finset.sum_eq_single a]
      · simp [stdVec]
      · intro b _ hba; simp [stdVec, hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    have h2 : x.ofLp a = ((x.ofLp a).re : ℂ) := Complex.ext rfl (by simp [hx a])
    constructor
    · exact h1.trans h2
    · rw [← inner_conj_symm, h1, h2, Complex.conj_ofReal, Complex.ofReal_re]
  have huv_eq : (⟪u, v⟫_ℂ).re = ∑ a : Fin d, (u.ofLp a).re * (v.ofLp a).re := by
    rw [PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Complex.mul_re, hu a, hv a, mul_comm]
  have hterm : ∀ a b : Fin d,
      maxEntCoeff d a * maxEntCoeff d b *
        (⟪stdVec a, rankOneOp u u (stdVec b)⟫_ℂ * ⟪stdVec a, rankOneOp v v (stdVec b)⟫_ℂ).re =
      (1 / (d : ℝ)) * ((u.ofLp a).re * (v.ofLp a).re) * ((u.ofLp b).re * (v.ofLp b).re) := by
    intro a b
    have hq : maxEntCoeff d a * maxEntCoeff d b = 1 / (d : ℝ) := by
      unfold maxEntCoeff; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    rw [hq, rankOneOp_apply, rankOneOp_apply, inner_smul_right, inner_smul_right,
        (hreal_in u hu a).1, (hreal_in u hu b).2, (hreal_in v hv a).1, (hreal_in v hv b).2]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul_sum, ← Finset.mul_sum, ← huv_eq, sq, mul_assoc]

/-- Helper: `bornProb` of `rankOneOp u u - rankOneOp u' u'` against `rankOneOp v v - rankOneOp v' v'`
for real-coordinate vectors on `Φ_d`. -/
private lemma bornProb_maxEnt_diff_real {d : ℕ} (hd : 0 < d)
    {u₁ u₂ v₁ v₂ : EuclideanSpace ℂ (Fin d)}
    (hu₁ : ∀ i, (u₁.ofLp i).im = 0) (hu₂ : ∀ i, (u₂.ofLp i).im = 0)
    (hv₁ : ∀ i, (v₁.ofLp i).im = 0) (hv₂ : ∀ i, (v₂.ofLp i).im = 0) :
    bornProb (diagState (maxEntCoeff d))
      (rankOneOp u₁ u₁ - rankOneOp u₂ u₂) (rankOneOp v₁ v₁ - rankOneOp v₂ v₂) =
      (1 / (d : ℝ)) * (((⟪u₁, v₁⟫_ℂ).re) ^ 2 - ((⟪u₂, v₁⟫_ℂ).re) ^ 2 -
                       ((⟪u₁, v₂⟫_ℂ).re) ^ 2 + ((⟪u₂, v₂⟫_ℂ).re) ^ 2) := by
  have hsub_born : ∀ (A₁ A₂ B₁ B₂ : EuclideanSpace ℂ (Fin d) →L[ℂ] _),
      bornProb (diagState (maxEntCoeff d)) (A₁ - A₂) (B₁ - B₂) =
        (bornProb (diagState (maxEntCoeff d)) A₁ B₁ - bornProb (diagState (maxEntCoeff d)) A₂ B₁) -
        (bornProb (diagState (maxEntCoeff d)) A₁ B₂ - bornProb (diagState (maxEntCoeff d)) A₂ B₂) := by
    intro A₁ A₂ B₁ B₂
    have hL : ∀ X Y Z, bornProb (diagState (maxEntCoeff d)) (X - Y) Z =
        bornProb (diagState (maxEntCoeff d)) X Z - bornProb (diagState (maxEntCoeff d)) Y Z := by
      intro X Y Z; unfold bornProb
      have h1 : tensorAct (X - Y) Z (diagState (maxEntCoeff d)) =
          tensorAct X Z (diagState (maxEntCoeff d)) - tensorAct Y Z (diagState (maxEntCoeff d)) := by
        ext φ; simp [tensorAct]
      rw [h1, hsInner_sub_right (isHilbertSchmidt_diagState _)
        (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_diagState _))
        (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_diagState _)), Complex.sub_re]
    have hR : ∀ X Y Z, bornProb (diagState (maxEntCoeff d)) X (Y - Z) =
        bornProb (diagState (maxEntCoeff d)) X Y - bornProb (diagState (maxEntCoeff d)) X Z := by
      intro X Y Z; unfold bornProb
      have h1 : tensorAct X (Y - Z) (diagState (maxEntCoeff d)) =
          tensorAct X Y (diagState (maxEntCoeff d)) - tensorAct X Z (diagState (maxEntCoeff d)) := by
        ext φ; simp [tensorAct]
      rw [h1, hsInner_sub_right (isHilbertSchmidt_diagState _)
        (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_diagState _))
        (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_diagState _)), Complex.sub_re]
    rw [hR, hL, hL]
  rw [hsub_born, bornProb_maxEnt_rankOne_real hd hu₁ hv₁, bornProb_maxEnt_rankOne_real hd hu₂ hv₁,
      bornProb_maxEnt_rankOne_real hd hu₁ hv₂, bornProb_maxEnt_rankOne_real hd hu₂ hv₂]
  ring

/-- Helper: 4 orthonormal vectors in `span{stdVec 0, stdVec 1, stdVec 2, stdVec 3}` have
rank-1 projectors summing to `∑_{i < 4} rankOneOp (stdVec i) (stdVec i)`. -/
private lemma sum_four_rankOne_eq {d : ℕ} (hd : 4 ≤ d)
    (w : Fin 4 → EuclideanSpace ℂ (Fin d))
    (hw_norm : ∀ k : Fin 4, ‖w k‖ = 1)
    (hw_orth : ∀ j k : Fin 4, j ≠ k → ⟪w j, w k⟫_ℂ = 0)
    (hw_supp : ∀ (k : Fin 4) (i : Fin d), 4 ≤ i.val → ⟪stdVec i, w k⟫_ℂ = 0) :
    ∑ k : Fin 4, rankOneOp (w k) (w k) =
      ∑ k : Fin 4, rankOneOp (stdVec ⟨k.val, by omega⟩) (stdVec ⟨k.val, by omega⟩) := by
  let P4 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
    ∑ k : Fin 4, rankOneOp (stdVec ⟨k.val, by omega⟩) (stdVec ⟨k.val, by omega⟩)
  let Q4 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
    ∑ k : Fin 4, rankOneOp (w k) (w k)
  -- Show `P4 (w k) = w k` and `‖Q4 - P4‖_HS² = 0` via trace!
  have hPw : ∀ k : Fin 4, P4 (w k) = w k := by
    intro k
    apply ext_inner_left ℂ; intro x
    have h1 : ∀ j : Fin d, ⟪stdVec j, P4 (w k)⟫_ℂ = ⟪stdVec j, w k⟫_ℂ := by
      intro j
      simp only [P4, sum_apply, inner_sum, rankOneOp_apply, inner_smul_right,
        stdVec_inner]
      by_cases hj : j.val < 4
      · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
        · simp [Fin.ext_iff]
        · intro r _ hr
          have hne : j ≠ ⟨r.val, by omega⟩ := fun h => hr (Fin.ext (congrArg Fin.val h).symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hw_supp k j (by omega)]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : j ≠ ⟨r.val, by omega⟩ := fun h => hj (by rw [h]; exact r.isLt)
        simp [hne]
    have hx_exp : x = ∑ j : Fin d, ⟪stdVec j, x⟫_ℂ • stdVec j := by
      ext j; simp [stdVec, PiLp.inner_apply, Pi.single_apply]
    rw [hx_exp, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ => by simp [inner_smul_left, h1 j]
  -- Compute `hsOpNormSq (P4 - Q4) = 0`!
  have hnorm_PQ : hsOpNormSq (P4 - Q4) = 0 := by
    have hP4_sa : ContinuousLinearMap.adjoint P4 = P4 := by
      simp [P4, map_sum, rankOneOp_adjoint]
    have hQ4_sa : ContinuousLinearMap.adjoint Q4 = Q4 := by
      simp [Q4, map_sum, rankOneOp_adjoint]
    have hQ4_idem : Q4 * Q4 = Q4 := by
      dsimp only [Q4]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · ext x; simp only [mul_apply_eq_comp, rankOneOp_apply, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hw_norm j]; simp
      · intro k _ hkj
        ext x; simp only [mul_apply_eq_comp, rankOneOp_apply, inner_smul_right,
          hw_orth j k hkj.symm, mul_zero, zero_smul, zero_apply]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hP4_idem : P4 * P4 = P4 := by
      dsimp only [P4]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · ext x; simp only [mul_apply_eq_comp, rankOneOp_apply, inner_smul_right, stdVec_inner,
          ↓reduceIte, mul_one]
      · intro k _ hkj
        have hne : (⟨j.val, by omega⟩ : Fin d) ≠ ⟨k.val, by omega⟩ := fun h =>
          hkj (Fin.ext (congrArg Fin.val h).symm)
        ext x; simp only [mul_apply_eq_comp, rankOneOp_apply, inner_smul_right, stdVec_inner,
          ite_eq_right hne, mul_zero, zero_smul, zero_apply]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hPQ : P4 * Q4 = Q4 := by
      ext x
      rw [mul_apply_eq_comp]
      simp only [Q4, sum_apply, map_sum, rankOneOp_apply, map_smul, hPw]
    -- Use the finite Hilbert basis `EuclideanSpace.basisFun (Fin d) ℂ`!
    let b := (EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis
    rw [hsOpNormSq_eq_tsum_of_hilbertBasis b, tsum_fintype]
    have hP4_sq : ∑ i : Fin d, ‖P4 (b i)‖ ^ 2 = 4 := by
      have hterm : ∀ i : Fin d, ‖P4 (b i)‖ ^ 2 = if i.val < 4 then 1 else 0 := by
        intro i
        have hbi : b i = stdVec i := by simp only [b, OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_apply, stdVec]
        rw [hbi]
        by_cases hi : i.val < 4
        · have hPi : P4 (stdVec i) = stdVec i := by
            simp only [P4, sum_apply, rankOneOp_apply]
            rw [Finset.sum_eq_single ⟨i.val, hi⟩]
            · simp [stdVec_norm, stdVec_inner]
            · intro r _ hr
              have hne : (⟨r.val, by omega⟩ : Fin d) ≠ i := fun h => hr (Fin.ext (congrArg (@Fin.val d) h))
              simp [stdVec_inner, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hPi, stdVec_norm, one_pow, ite_eq_left hi]
        · have hPi : P4 (stdVec i) = 0 := by
            simp only [P4, sum_apply, rankOneOp_apply]
            refine Finset.sum_eq_zero fun r _ => ?_
            have hne : (⟨r.val, by omega⟩ : Fin d) ≠ i := fun h => hi (by rw [← h]; exact r.isLt)
            simp [stdVec_inner, hne]
          rw [hPi, norm_zero, zero_pow two_ne_zero, ite_eq_right hi]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.univ : Finset (Fin d)).filter (fun i => i.val < 4)).card = 4 := by
        have hbij : ((Finset.univ : Finset (Fin d)).filter (fun i => i.val < 4)) =
            Finset.univ.image (fun k : Fin 4 => (⟨k.val, by omega⟩ : Fin d)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
          · rintro ⟨k, rfl⟩; exact k.isLt
        have hinj : Function.Injective (fun k : Fin 4 => (⟨k.val, by omega⟩ : Fin d)) :=
          fun _ _ h => Fin.ext (congrArg (@Fin.val d) h)
        rw [hbij, Finset.card_image_of_injective _ hinj]
        simp
      rw [hcard]; norm_num
    have hQ4_sq : ∑ i : Fin d, ‖Q4 (b i)‖ ^ 2 = 4 := by
      have hQ4_norm : hsOpNormSq Q4 = 4 := by
        -- Expand `hsOpNormSq (∑ k : Fin 4, rankOneOp (w k) (w k)) = 4` by orthogonality!
        have hgen : ∀ s : Finset (Fin 4),
            hsOpNormSq (∑ k ∈ s, rankOneOp (w k) (w k)) = (s.card : ℝ) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [hsOpNormSq_zero]
          | insert a t ha ih =>
            rw [Finset.sum_insert ha,
                hsOpNormSq_add (isHSOp_rankOneOp _ _) (isHSOp_sum t _ fun _ _ => isHSOp_rankOneOp _ _),
                ih, hsOpNormSq_rankOneOp, hw_norm a]
            have hin0 : hsOpInner (rankOneOp (w a) (w a)) (∑ k ∈ t, rankOneOp (w k) (w k)) = 0 := by
              unfold hsOpInner
              have hfun : (fun i : (exists_hilbertBasis ℂ (EuclideanSpace ℂ (Fin d))).choose =>
                  ⟪rankOneOp (w a) (w a) (chosenHilbertBasis (EuclideanSpace ℂ (Fin d)) i),
                    (∑ k ∈ t, rankOneOp (w k) (w k)) (chosenHilbertBasis (EuclideanSpace ℂ (Fin d)) i)⟫_ℂ) =
                  fun _ => 0 := by
                ext i
                rw [sum_apply, inner_sum]
                refine Finset.sum_eq_zero fun k hk => ?_
                have hak : a ≠ k := fun h => ha (h ▸ hk)
                simp [rankOneOp_apply, inner_smul_left, inner_smul_right, hw_orth a k hak]
              rw [hfun, tsum_zero]
            rw [hin0, Complex.zero_re, mul_zero, add_zero, Finset.card_insert_of_notMem ha]
            push_cast; ring
        simpa [Q4] using hgen Finset.univ
      rw [hsOpNormSq_eq_tsum_of_hilbertBasis b, tsum_fintype] at hQ4_norm
      exact hQ4_norm
    have hpyth : ∀ i : Fin d, ‖(P4 - Q4) (b i)‖ ^ 2 = ‖P4 (b i)‖ ^ 2 - ‖Q4 (b i)‖ ^ 2 := by
      intro i
      have h1 : ⟪(P4 - Q4) (b i), (P4 - Q4) (b i)⟫_ℂ = ⟪P4 (b i), P4 (b i)⟫_ℂ - ⟪Q4 (b i), Q4 (b i)⟫_ℂ := by
        have hcross : ⟪P4 (b i), Q4 (b i)⟫_ℂ = ⟪Q4 (b i), Q4 (b i)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right P4, hP4_sa, ← mul_apply_eq_comp, hPQ]
          conv_rhs => rw [← ContinuousLinearMap.adjoint_inner_right Q4, hQ4_sa, ← mul_apply_eq_comp, hQ4_idem]
        have hcross2 : ⟪Q4 (b i), P4 (b i)⟫_ℂ = ⟪Q4 (b i), Q4 (b i)⟫_ℂ := by
          rw [← inner_conj_symm, hcross, inner_conj_symm]
        simp only [sub_apply, inner_sub_left, inner_sub_right, hcross, hcross2]
        ring
      have hre := congrArg Complex.re h1
      have hself : ∀ v : EuclideanSpace ℂ (Fin d), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
        rw [inner_self_eq_norm_sq_to_K, sq, sq]; simp
      simpa only [Complex.sub_re, hself] using hre
    simp_rw [hpyth, Finset.sum_sub_distrib, hP4_sq, hQ4_sq, sub_self]
  have hzero : P4 - Q4 = 0 := by
    have hhs : IsHSOp (P4 - Q4) := by
      apply isHSOp_sub
      · unfold P4
        exact isHSOp_sum _ _ fun _ _ => isHSOp_rankOneOp _ _
      · unfold Q4
        exact isHSOp_sum _ _ fun _ _ => isHSOp_rankOneOp _ _
    have h1 := opNorm_le_hsOpNorm hhs
    rw [hnorm_PQ, Real.sqrt_zero] at h1
    exact norm_le_zero_iff.mp h1
  exact (sub_eq_zero.mp hzero).symm

set_option maxHeartbeats 5000000 in
/-- **Part 3 (Non-Uniqueness of Maximizing Correlations at Zero Penalty).** -/
theorem theorem3_maximizing_correlation_nonuniqueness
    (d : ℕ) (hd : 4 ≤ d) :
    ∃ (H_A1 H_B1 : Type)
      (_ : NormedAddCommGroup H_A1) (_ : InnerProductSpace ℂ H_A1) (_ : CompleteSpace H_A1)
      (_ : NormedAddCommGroup H_B1) (_ : InnerProductSpace ℂ H_B1) (_ : CompleteSpace H_B1)
      (S₁ : QuantumStrategy d (paperLayerCount d) H_A1 H_B1)
      (H_A2 H_B2 : Type)
      (_ : NormedAddCommGroup H_A2) (_ : InnerProductSpace ℂ H_A2) (_ : CompleteSpace H_A2)
      (_ : NormedAddCommGroup H_B2) (_ : InnerProductSpace ℂ H_B2) (_ : CompleteSpace H_B2)
      (S₂ : QuantumStrategy d (paperLayerCount d) H_A2 H_B2),
      scoreG (paperLayers d (Nat.le_trans (Nat.le_succ 2) (Nat.le_of_succ_le hd))) S₁ = 2 ∧
      scoreG (paperLayers d (Nat.le_trans (Nat.le_succ 2) (Nat.le_of_succ_le hd))) S₂ = 2 ∧
      diffBlockProb (paperLayers d (Nat.le_trans (Nat.le_succ 2) (Nat.le_of_succ_le hd))) S₁
        ⟨0, Nat.succ_pos _⟩ 0 0 = 0 ∧
      diffBlockProb (paperLayers d (Nat.le_trans (Nat.le_succ 2) (Nat.le_of_succ_le hd))) S₂
        ⟨0, Nat.succ_pos _⟩ 0 0 = 1 / (d : ℝ) := by
  have hd2 : 2 ≤ d := Nat.le_trans (Nat.le_succ 2) (Nat.le_of_succ_le hd)
  have hd0 : 0 < d := by omega
  have hcount : paperLayerCount d = 2 := by unfold paperLayerCount; split_ifs <;> omega
  letI : NeZero (2 * paperLayerCount d) := ⟨by omega⟩
  have hvalid := isValidLayerPartition_paperLayers hd2
  have hq : ∑ i : Fin d, (maxEntCoeff d i) ^ 2 = 1 := by
    unfold maxEntCoeff
    simp only [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (by positivity)
  let S₁ := idealAngleStrategy (paperLayers d hd2) hvalid hq (fun _ _ => Real.pi / 4)
  have hS₁_score : scoreG (paperLayers d hd2) S₁ = 2 := by
    rw [scoreG_idealAngleStrategy_pi_div_four (paperLayers d hd2) hvalid hq]
    have hzero : ∑ l : Fin (paperLayerCount d),
        ((paperLayers d hd2 l).pairs.map fun e => (maxEntCoeff d e.1 - maxEntCoeff d e.2) ^ 2).sum = 0 := by
      refine Finset.sum_eq_zero fun l _ => List.sum_eq_zero fun r hr => ?_
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr; simp [maxEntCoeff]
    rw [hzero, mul_zero, sub_zero, hcount]; norm_num
  have hS₁_diff : diffBlockProb (paperLayers d hd2) S₁ ⟨0, Nat.succ_pos _⟩ 0 0 = 0 :=
    diffBlockProb_idealAngleStrategy (paperLayers d hd2) hvalid hq (fun _ _ => Real.pi / 4) _ 0 0
  -- Build the real orthonormal vectors `a, b, c, f` on `{0, 1, 2, 3}`!
  let e0 : EuclideanSpace ℂ (Fin d) := stdVec ⟨0, by omega⟩
  let e1 : EuclideanSpace ℂ (Fin d) := stdVec ⟨1, by omega⟩
  let e2 : EuclideanSpace ℂ (Fin d) := stdVec ⟨2, by omega⟩
  let e3 : EuclideanSpace ℂ (Fin d) := stdVec ⟨3, by omega⟩
  let invs : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let a : EuclideanSpace ℂ (Fin d) := invs • (e0 + e1)
  let b : EuclideanSpace ℂ (Fin d) := invs • (e0 - e1)
  let c : EuclideanSpace ℂ (Fin d) := invs • (e2 + e3)
  let f : EuclideanSpace ℂ (Fin d) := invs • (e2 - e3)
  have hinvs2 : invs * invs = ((1 / 2 : ℝ) : ℂ) := by
    dsimp only [invs]; rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hreal_std : ∀ (k : Fin d) (i : Fin d), ((stdVec k).ofLp i).im = 0 := fun k i => by
    simp only [stdVec, WithLp.ofLp_toLp]; by_cases h : i = k <;> simp [Pi.single_apply, h]
  have hreal_lin : ∀ (α : ℝ) (u v : EuclideanSpace ℂ (Fin d)),
      (∀ i, (u.ofLp i).im = 0) → (∀ i, (v.ofLp i).im = 0) →
      (∀ i, (((α : ℂ) • (u + v)).ofLp i).im = 0) ∧ (∀ i, (((α : ℂ) • (u - v)).ofLp i).im = 0) := by
    intro α u v hu hv
    constructor <;> intro i <;> simp [hu i, hv i]
  have ha_real : ∀ i, (a.ofLp i).im = 0 := (hreal_lin _ _ _ (hreal_std _) (hreal_std _)).1
  have hb_real : ∀ i, (b.ofLp i).im = 0 := (hreal_lin _ _ _ (hreal_std _) (hreal_std _)).2
  have hc_real : ∀ i, (c.ofLp i).im = 0 := (hreal_lin _ _ _ (hreal_std _) (hreal_std _)).1
  have hf_real : ∀ i, (f.ofLp i).im = 0 := (hreal_lin _ _ _ (hreal_std _) (hreal_std _)).2
  -- Inner products among `{a, b, c, f}`: orthonormal!
  have habcf_in :
      ⟪a, a⟫_ℂ = 1 ∧ ⟪b, b⟫_ℂ = 1 ∧ ⟪c, c⟫_ℂ = 1 ∧ ⟪f, f⟫_ℂ = 1 ∧
      ⟪a, b⟫_ℂ = 0 ∧ ⟪a, c⟫_ℂ = 0 ∧ ⟪a, f⟫_ℂ = 0 ∧
      ⟪b, c⟫_ℂ = 0 ∧ ⟪b, f⟫_ℂ = 0 ∧ ⟪c, f⟫_ℂ = 0 := by
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
    have h02 : (⟨0, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp
    have h03 : (⟨0, by omega⟩ : Fin d) ≠ ⟨3, by omega⟩ := by simp
    have h12 : (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp
    have h13 : (⟨1, by omega⟩ : Fin d) ≠ ⟨3, by omega⟩ := by simp
    have h23 : (⟨2, by omega⟩ : Fin d) ≠ ⟨3, by omega⟩ := by simp
    have hnorm_half : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [a, b, c, f, e0, e1, e2, e3, invs, inner_smul_left, inner_smul_right,
        inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, Complex.conj_ofReal,
        stdVec_inner, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
        h12.symm, h13.symm, h23.symm, ↓reduceIte]
      all_goals simp only [zero_add, add_zero, sub_zero, sub_self, mul_zero, mul_one, zero_mul,
        mul_add, mul_sub, ← Complex.ofReal_mul, hnorm_half, ← Complex.ofReal_add, ← Complex.ofReal_sub] <;>
        norm_num <;> ring_nf <;> norm_num [← Complex.ofReal_pow, Real.sq_sqrt]
  have hsym_in : ∀ u v : EuclideanSpace ℂ (Fin d), ⟪u, v⟫_ℂ = 0 → ⟪v, u⟫_ℂ = 0 := fun u v h => by
    rw [← inner_conj_symm, h, map_zero]
  -- Alice layer-0 question 1 modified basis `{x0, x1, x2, x3}`
  let xVec : Fin 4 → EuclideanSpace ℂ (Fin d) := fun k =>
    match k.val with
    | 0 => invs • (a + c)
    | 1 => invs • (a - c)
    | 2 => invs • (b - f)
    | _ => invs • (b + f)
  -- Bob layer-0 question `s ∈ {0, 1}` modified basis `{yVec s 0, ..., yVec s 3}`
  let v1 : Fin 2 → EuclideanSpace ℂ (Fin d) := fun s =>
    if s.val = 0 then invs • (b + c) else invs • (b - c)
  let v2 : Fin 2 → EuclideanSpace ℂ (Fin d) := fun s =>
    if s.val = 0 then invs • (c - b) else invs • (c + b)
  let yVec : Fin 2 → Fin 4 → EuclideanSpace ℂ (Fin d) := fun s k =>
    match k.val with
    | 0 => invs • (a + v1 s)
    | 1 => invs • (a - v1 s)
    | 2 => invs • (f + v2 s)
    | _ => invs • (f - v2 s)
  -- Helper: check orthonormality and `{0,1,2,3}` support for `xVec` and `yVec s`!
  have hx_real : ∀ k : Fin 4, ∀ i, ((xVec k).ofLp i).im = 0 := fun k => by
    fin_cases k <;> simp [xVec, invs, ha_real, hb_real, hc_real, hf_real]
  have hv1_real : ∀ s : Fin 2, ∀ i, ((v1 s).ofLp i).im = 0 := fun s => by
    fin_cases s <;> simp [v1, invs, hb_real, hc_real]
  have hv2_real : ∀ s : Fin 2, ∀ i, ((v2 s).ofLp i).im = 0 := fun s => by
    fin_cases s <;> simp [v2, invs, hb_real, hc_real]
  have hy_real : ∀ (s : Fin 2) (k : Fin 4), ∀ i, ((yVec s k).ofLp i).im = 0 := fun s k => by
    fin_cases k <;> simp [yVec, invs, ha_real, hf_real, hv1_real, hv2_real]
  have habcf_supp : ∀ i : Fin d, 4 ≤ i.val →
      ⟪stdVec i, a⟫_ℂ = 0 ∧ ⟪stdVec i, b⟫_ℂ = 0 ∧ ⟪stdVec i, c⟫_ℂ = 0 ∧ ⟪stdVec i, f⟫_ℂ = 0 := by
    intro i hi
    have h0 : i ≠ ⟨0, by omega⟩ := fun h => by
      have hv : i.val = 0 := congrArg Fin.val h
      omega
    have h1 : i ≠ ⟨1, by omega⟩ := fun h => by
      have hv : i.val = 1 := congrArg Fin.val h
      omega
    have h2 : i ≠ ⟨2, by omega⟩ := fun h => by
      have hv : i.val = 2 := congrArg Fin.val h
      omega
    have h3 : i ≠ ⟨3, by omega⟩ := fun h => by
      have hv : i.val = 3 := congrArg Fin.val h
      omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [a, b, c, f, e0, e1, e2, e3, inner_smul_right, inner_add_right, inner_sub_right,
        stdVec_inner, h0, h1, h2, h3]
  have hx_supp : ∀ (k : Fin 4) (i : Fin d), 4 ≤ i.val → ⟪stdVec i, xVec k⟫_ℂ = 0 := fun k i hi => by
    have hs := habcf_supp i hi
    fin_cases k <;> simp [xVec, inner_smul_right, inner_add_right, inner_sub_right, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
  have hy_supp : ∀ (s : Fin 2) (k : Fin 4) (i : Fin d), 4 ≤ i.val → ⟪stdVec i, yVec s k⟫_ℂ = 0 := fun s k i hi => by
    have hs := habcf_supp i hi
    fin_cases s <;> fin_cases k <;>
      simp [yVec, v1, v2, inner_smul_right, inner_add_right, inner_sub_right, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
  have hnorm_half : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hx_inner : ∀ j k : Fin 4, ⟪xVec j, xVec k⟫_ℂ = if j = k then 1 else 0 := by
    intro j k
    have hba := hsym_in _ _ habcf_in.2.2.2.2.1
    have hca := hsym_in _ _ habcf_in.2.2.2.2.2.1
    have hfa := hsym_in _ _ habcf_in.2.2.2.2.2.2.1
    have hcb := hsym_in _ _ habcf_in.2.2.2.2.2.2.2.1
    have hfb := hsym_in _ _ habcf_in.2.2.2.2.2.2.2.2.1
    have hfc := hsym_in _ _ habcf_in.2.2.2.2.2.2.2.2.2
    fin_cases j <;> fin_cases k <;>
      (simp only [xVec, invs, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, Complex.conj_ofReal,
        habcf_in.1, habcf_in.2.1, habcf_in.2.2.1, habcf_in.2.2.2.1,
        habcf_in.2.2.2.2.1, habcf_in.2.2.2.2.2.1, habcf_in.2.2.2.2.2.2.1,
        habcf_in.2.2.2.2.2.2.2.1, habcf_in.2.2.2.2.2.2.2.2.1, habcf_in.2.2.2.2.2.2.2.2.2,
        hba, hca, hfa, hcb, hfb, hfc, ↓reduceIte]
       all_goals simp only [mul_add, mul_sub, mul_one, zero_mul, mul_zero, zero_add, add_zero,
          sub_zero, sub_self, ← Complex.ofReal_mul, hnorm_half, ← Complex.ofReal_add,
          ← Complex.ofReal_sub] <;> norm_num)
  have hv_inner : ∀ s : Fin 2,
      ⟪v1 s, v1 s⟫_ℂ = 1 ∧ ⟪v2 s, v2 s⟫_ℂ = 1 ∧ ⟪v1 s, v2 s⟫_ℂ = 0 ∧
      ⟪a, v1 s⟫_ℂ = 0 ∧ ⟪a, v2 s⟫_ℂ = 0 ∧ ⟪f, v1 s⟫_ℂ = 0 ∧ ⟪f, v2 s⟫_ℂ = 0 := by
    intro s
    have hba := hsym_in _ _ habcf_in.2.2.2.2.1
    have hca := hsym_in _ _ habcf_in.2.2.2.2.2.1
    have hfa := hsym_in _ _ habcf_in.2.2.2.2.2.2.1
    have hcb := hsym_in _ _ habcf_in.2.2.2.2.2.2.2.1
    have hfb := hsym_in _ _ habcf_in.2.2.2.2.2.2.2.2.1
    have hfc := hsym_in _ _ habcf_in.2.2.2.2.2.2.2.2.2
    fin_cases s <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [v1, v2, invs, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
        inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, Complex.conj_ofReal,
        habcf_in.1, habcf_in.2.1, habcf_in.2.2.1, habcf_in.2.2.2.1,
        habcf_in.2.2.2.2.1, habcf_in.2.2.2.2.2.1, habcf_in.2.2.2.2.2.2.1,
        habcf_in.2.2.2.2.2.2.2.1, habcf_in.2.2.2.2.2.2.2.2.1, habcf_in.2.2.2.2.2.2.2.2.2,
        hba, hca, hfa, hcb, hfb, hfc]
       all_goals simp only [mul_add, mul_sub, mul_one, zero_mul, mul_zero, zero_add, add_zero,
          sub_zero, sub_self, ← Complex.ofReal_mul, hnorm_half, ← Complex.ofReal_add,
          ← Complex.ofReal_sub] <;> norm_num)
  have hy_inner : ∀ (s : Fin 2) (j k : Fin 4), ⟪yVec s j, yVec s k⟫_ℂ = if j = k then 1 else 0 := by
    intro s j k
    have hv := hv_inner s
    have hfa := hsym_in _ _ habcf_in.2.2.2.2.2.2.1
    have hv1a := hsym_in _ _ hv.2.2.2.1
    have hv2a := hsym_in _ _ hv.2.2.2.2.1
    have hv1f := hsym_in _ _ hv.2.2.2.2.2.1
    have hv2f := hsym_in _ _ hv.2.2.2.2.2.2
    have hv21 := hsym_in _ _ hv.2.2.1
    fin_cases j <;> fin_cases k <;>
      (simp only [yVec, invs, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, Complex.conj_ofReal,
        habcf_in.1, habcf_in.2.2.2.1, habcf_in.2.2.2.2.2.2.1, hfa,
        hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2,
        hv1a, hv2a, hv1f, hv2f, hv21, ↓reduceIte]
       all_goals simp only [mul_add, mul_sub, mul_one, zero_mul, mul_zero, zero_add, add_zero,
          sub_zero, sub_self, ← Complex.ofReal_mul, hnorm_half, ← Complex.ofReal_add,
          ← Complex.ofReal_sub] <;> norm_num)
  -- Build modified PVM helper replacing labels `0, 1, 2, 3` of a `layerAnglePVM` on layer 0!
  have hS₁_layer0_sum4 : ∀ (M : Fin d → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))),
      (M = S₁.A 1 ∨ M = S₁.B 0 ∨ M = S₁.B 1) →
      ∑ k : Fin 4, M ⟨k.val, by omega⟩ =
        ∑ k : Fin 4, rankOneOp (stdVec ⟨k.val, by omega⟩) (stdVec ⟨k.val, by omega⟩) := by
    intro M hM
    have he01 : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ (paperLayers d hd2 ⟨0, by omega⟩).pairs := by
      unfold paperLayers; simp only [List.mem_map, List.mem_range]
      refine ⟨0, by omega, ?_⟩; ext <;> simp [Nat.mod_eq_of_lt (by omega : 1 < d)]
    have he23 : (⟨2, by omega⟩, ⟨3, by omega⟩) ∈ (paperLayers d hd2 ⟨0, by omega⟩).pairs := by
      unfold paperLayers; simp only [List.mem_map, List.mem_range]
      refine ⟨1, by omega, ?_⟩
      ext <;> simp [Nat.mod_eq_of_lt (by omega : 2 < d), Nat.mod_eq_of_lt (by omega : 3 < d)]
    have hangle : ∀ θ : Fin d × Fin d → ℝ,
        ∑ k : Fin 4, layerAnglePVM (paperLayers d hd2 ⟨0, by omega⟩) θ ⟨k.val, by omega⟩ =
        ∑ k : Fin 4, rankOneOp (stdVec ⟨k.val, by omega⟩) (stdVec ⟨k.val, by omega⟩) := by
      intro θ
      have hpr01 := layerAnglePVM_pair (hvalid ⟨0, by omega⟩) θ he01
      have hpr23 := layerAnglePVM_pair (hvalid ⟨0, by omega⟩) θ he23
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      change layerAnglePVM (paperLayers d hd2 ⟨0, by omega⟩) θ ⟨0, by omega⟩ +
          layerAnglePVM (paperLayers d hd2 ⟨0, by omega⟩) θ ⟨1, by omega⟩ +
          layerAnglePVM (paperLayers d hd2 ⟨0, by omega⟩) θ ⟨2, by omega⟩ +
          layerAnglePVM (paperLayers d hd2 ⟨0, by omega⟩) θ ⟨3, by omega⟩ = _
      rw [hpr01.1, hpr01.2, hpr23.1, hpr23.2,
          (pairAngleProj_properties (by simp : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩) _).2.2.2.2.2.2.1,
          add_assoc,
          (pairAngleProj_properties (by simp : (⟨2, by omega⟩ : Fin d) ≠ ⟨3, by omega⟩) _).2.2.2.2.2.2.1]
      abel
    rcases hM with rfl | rfl | rfl
    · have h1 : S₁.A 1 = layerAnglePVM (paperLayers d hd2 ⟨0, by omega⟩) (fun _ => Real.pi / 2) := by
        simp [S₁, idealAngleStrategy, show paperLayerCount d ≠ 0 by omega, Nat.mod_eq_of_lt (by omega : 1 < paperLayerCount d + 1), Nat.mod_eq_of_lt (by omega : 1 < 2 * paperLayerCount d)]
      rw [h1]; exact hangle _
    · have h1 : S₁.B 0 = layerAnglePVM (paperLayers d hd2 ⟨0, by omega⟩) (fun _ => Real.pi / 4) := by
        simp [S₁, idealAngleStrategy]
      rw [h1]; exact hangle _
    · have h1 : S₁.B 1 = layerAnglePVM (paperLayers d hd2 ⟨0, by omega⟩) (fun _ => -(Real.pi / 4)) := by
        simp [S₁, idealAngleStrategy, show paperLayerCount d ≠ 0 by omega, Nat.mod_eq_of_lt (by omega : 1 < paperLayerCount d + 1), Nat.mod_eq_of_lt (by omega : 1 < 2 * paperLayerCount d)]
      rw [h1]; exact hangle _
  have hS₁_layer0_orth4 : ∀ (M : Fin d → (EuclideanSpace ℂ (Fin d) →L[ℂ] _)),
      (M = S₁.A 1 ∨ M = S₁.B 0 ∨ M = S₁.B 1) →
      ∀ (i : Fin d), 4 ≤ i.val → ∀ (k : Fin 4), M i (stdVec ⟨k.val, by omega⟩) = 0 := by
    intro M hM i hi k
    have hP := (by rcases hM with rfl | rfl | rfl <;> [exact S₁.A_pvm 1; exact S₁.B_pvm 0; exact S₁.B_pvm 1] : IsPVM M)
    have hsum4 := hS₁_layer0_sum4 M hM
    have hMsum0 : M i * (∑ j : Fin 4, M ⟨j.val, by omega⟩) = 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun j _ => ?_
      have hne : i ≠ ⟨j.val, by omega⟩ := fun h => by
        have hv : i.val = j.val := congrArg Fin.val h
        omega
      exact hP.2.2.1 i _ hne
    rw [hsum4] at hMsum0
    have happly := congrArg (fun T : EuclideanSpace ℂ (Fin d) →L[ℂ] _ => T (stdVec ⟨k.val, by omega⟩)) hMsum0
    rw [mul_apply_eq_comp, zero_apply] at happly
    have hP4k : (∑ j : Fin 4, rankOneOp (stdVec (⟨j.val, by omega⟩ : Fin d)) (stdVec (⟨j.val, by omega⟩ : Fin d)))
        (stdVec ⟨k.val, by omega⟩) = stdVec ⟨k.val, by omega⟩ := by
      rw [sum_apply, Finset.sum_eq_single k]
      · simp [rankOneOp_apply, stdVec_norm, stdVec_inner]
      · intro j _ hjk
        have hne : (⟨j.val, by omega⟩ : Fin d) ≠ ⟨k.val, by omega⟩ := fun h => hjk (Fin.ext (congrArg (@Fin.val d) h))
        simp only [rankOneOp_apply, stdVec_inner, ite_eq_right hne, zero_smul]
      · intro h; exact absurd (Finset.mem_univ k) h
    rwa [hP4k] at happly
  have hmod_pvm : ∀ (M : Fin d → (EuclideanSpace ℂ (Fin d) →L[ℂ] _))
      (hM : M = S₁.A 1 ∨ M = S₁.B 0 ∨ M = S₁.B 1)
      (w : Fin 4 → EuclideanSpace ℂ (Fin d))
      (hw_in : ∀ j k : Fin 4, ⟪w j, w k⟫_ℂ = if j = k then 1 else 0)
      (hw_supp : ∀ (k : Fin 4) (i : Fin d), 4 ≤ i.val → ⟪stdVec i, w k⟫_ℂ = 0),
      IsPVM (fun i : Fin d => if hi : i.val < 4 then rankOneOp (w ⟨i.val, hi⟩) (w ⟨i.val, hi⟩) else M i) := by
    intro M hM w hw_in hw_supp
    have hP := (by rcases hM with rfl | rfl | rfl <;> [exact S₁.A_pvm 1; exact S₁.B_pvm 0; exact S₁.B_pvm 1] : IsPVM M)
    have hw_norm : ∀ k : Fin 4, ‖w k‖ = 1 := fun k => by
      have h := hw_in k k; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h
      have hre : ‖w k‖ ^ 2 = 1 := by simpa [sq] using congrArg Complex.re h
      nlinarith [norm_nonneg (w k)]
    have hw_orth : ∀ j k : Fin 4, j ≠ k → ⟪w j, w k⟫_ℂ = 0 := fun j k hjk => by
      simpa [hjk] using hw_in j k
    have hMw0 : ∀ (i : Fin d) (hi : 4 ≤ i.val) (k : Fin 4), M i (w k) = 0 := by
      intro i hi k
      have hw_exp : w k = ∑ j : Fin 4, ⟪stdVec ⟨j.val, by omega⟩, w k⟫_ℂ • stdVec ⟨j.val, by omega⟩ := by
        ext r
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hr : r.val < 4
        · rw [Finset.sum_eq_single ⟨r.val, hr⟩]
          · have h1 : ⟪stdVec r, w k⟫_ℂ = (w k).ofLp r := by
              rw [PiLp.inner_apply, Finset.sum_eq_single r]
              · simp [stdVec, Pi.single_eq_same]
              · intro b _ hbr; simp [stdVec, hbr]
              · intro h; exact absurd (Finset.mem_univ r) h
            have h2 : (stdVec (⟨r.val, by omega⟩ : Fin d)).ofLp r = 1 := by
              simp [stdVec, Pi.single_eq_same]
            have h3 : (⟨r.val, by omega⟩ : Fin d) = r := Fin.ext rfl
            rw [h3, h1]; simp [stdVec, Pi.single_eq_same]
          · intro j _ hne
            have hne' : r ≠ ⟨j.val, by omega⟩ := fun h => hne (Fin.ext (congrArg (@Fin.val d) h).symm)
            simp [stdVec, hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hw0 : (w k).ofLp r = 0 := by
            have h1 : ⟪stdVec r, w k⟫_ℂ = (w k).ofLp r := by
              rw [PiLp.inner_apply, Finset.sum_eq_single r]
              · simp [stdVec, Pi.single_eq_same]
              · intro b _ hbr; simp [stdVec, hbr]
              · intro h; exact absurd (Finset.mem_univ r) h
            rw [← h1]; exact hw_supp k r (by omega)
          rw [hw0]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne' : r ≠ ⟨j.val, by omega⟩ := fun h => hr (by rw [h]; exact j.isLt)
          simp [stdVec, hne']
      rw [hw_exp, map_sum]
      refine Finset.sum_eq_zero fun j _ => by rw [map_smul, hS₁_layer0_orth4 M hM i hi j, smul_zero]
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
    · dsimp only; split_ifs; exact rankOneOp_adjoint _ _; exact hP.1 i
    · dsimp only; split_ifs with hi
      · ext x; simp only [mul_apply_eq_comp, rankOneOp_apply, inner_smul_right,
          hw_in ⟨i.val, hi⟩ ⟨i.val, hi⟩, ↓reduceIte, mul_one]
      · exact hP.2.1 i
    · dsimp only; split_ifs with hi hj
      · have hne : (⟨i.val, hi⟩ : Fin 4) ≠ ⟨j.val, hj⟩ := fun h => hij (Fin.ext (congrArg (@Fin.val 4) h))
        ext x; simp only [mul_apply_eq_comp, rankOneOp_apply, inner_smul_right,
          hw_orth _ _ hne, mul_zero, zero_smul, zero_apply]
      · ext x; rw [mul_apply_eq_comp, zero_apply, rankOneOp_apply,
          ← ContinuousLinearMap.adjoint_inner_left (M j), hP.1 j, hMw0 j (by omega),
          inner_zero_left, zero_smul]
      · ext x; rw [mul_apply_eq_comp, zero_apply, rankOneOp_apply, map_smul, hMw0 i (by omega), smul_zero]
      · exact hP.2.2.1 i j hij
    · have hsplit : ∀ f : Fin d → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)),
          ∑ i : Fin d, f i = (∑ k : Fin 4, f ⟨k.val, by omega⟩) +
            ∑ i ∈ (Finset.univ : Finset (Fin d)).filter (fun i => ¬ i.val < 4), f i := by
        intro f
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.val < 4) f]
        congr 1
        have hbij : (Finset.univ : Finset (Fin d)).filter (fun i => i.val < 4) =
            Finset.univ.image (fun k : Fin 4 => (⟨k.val, by omega⟩ : Fin d)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨i.val, h⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
        rw [hbij, Finset.sum_image]
        intro a _ b _ h
        exact Fin.ext (congrArg (@Fin.val d) h)
      rw [hsplit]
      have h1 : ∑ k : Fin 4, (if hi : k.val < 4 then rankOneOp (w ⟨k.val, hi⟩) (w ⟨k.val, hi⟩) else M ⟨k.val, by omega⟩) =
          ∑ k : Fin 4, M ⟨k.val, by omega⟩ := by
        have hrew : (∑ k : Fin 4, (if hi : k.val < 4 then rankOneOp (w ⟨k.val, hi⟩) (w ⟨k.val, hi⟩) else M ⟨k.val, by omega⟩)) =
            ∑ k : Fin 4, rankOneOp (w k) (w k) := Finset.sum_congr rfl fun k _ => by simp [k.isLt]
        rw [hrew, sum_four_rankOne_eq hd w hw_norm hw_orth hw_supp, ← hS₁_layer0_sum4 M hM]
      have h2 : ∑ i ∈ (Finset.univ : Finset (Fin d)).filter (fun i => ¬ i.val < 4),
          (if hi : i.val < 4 then rankOneOp (w ⟨i.val, hi⟩) (w ⟨i.val, hi⟩) else M i) =
          ∑ i ∈ (Finset.univ : Finset (Fin d)).filter (fun i => ¬ i.val < 4), M i :=
        Finset.sum_congr rfl fun i hi => dite_eq_right (Finset.mem_filter.mp hi).2
      rw [h1, h2, ← hsplit M, hP.2.2.2]
  -- Define `S₂`!
  let S₂ : QuantumStrategy d (paperLayerCount d) (EuclideanSpace ℂ (Fin d)) (EuclideanSpace ℂ (Fin d)) :=
    { psi := S₁.psi
      psi_unit := S₁.psi_unit
      A := fun x =>
        if x.val = 1 then
          fun i => if hi : i.val < 4 then rankOneOp (xVec ⟨i.val, hi⟩) (xVec ⟨i.val, hi⟩) else S₁.A 1 i
        else S₁.A x
      B := fun y =>
        if hy : y.val < 2 then
          fun i => if hi : i.val < 4 then rankOneOp (yVec ⟨y.val, hy⟩ ⟨i.val, hi⟩) (yVec ⟨y.val, hy⟩ ⟨i.val, hi⟩)
                   else S₁.B y i
        else S₁.B y
      A_pvm := fun x => by
        split_ifs with hx
        · exact hmod_pvm (S₁.A 1) (Or.inl rfl) xVec hx_inner hx_supp
        · exact S₁.A_pvm x
      B_pvm := fun y => by
        split_ifs with hy
        · have hyM : S₁.B y = S₁.B 0 ∨ S₁.B y = S₁.B 1 := by
            rcases (show y.val = 0 ∨ y.val = 1 by omega) with h0 | h1
            · left; congr 1; exact Fin.ext h0
            · right; congr 1; exact Fin.ext h1
          exact hmod_pvm (S₁.B y) (hyM.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))
            (yVec ⟨y.val, hy⟩) (hy_inner _) (hy_supp _)
        · exact S₁.B_pvm y }
  -- Verify `pairCHSH S₂ 0 (0, 1) = 2 * √8 / d` and `pairCHSH S₂ 0 (2, 3) = 2 * √8 / d`!
  have hpair_diff_eq : ∀ (l : Fin (paperLayerCount d)) (e : Fin d × Fin d) (r s : Fin 2),
      (∑ a : Fin d, ∑ b : Fin d, pairSign e a * pairSign e b * stratProb S₂ (layerAliceQ l r) (layerBobQ l s) a b) =
      bornProb S₂.psi (S₂.A (layerAliceQ l r) e.1 - S₂.A (layerAliceQ l r) e.2)
                      (S₂.B (layerBobQ l s) e.1 - S₂.B (layerBobQ l s) e.2) := by
    intro l e r s
    have hsum_a : ∀ b : Fin d,
        (∑ a : Fin d, pairSign e a * stratProb S₂ (layerAliceQ l r) (layerBobQ l s) a b) =
        stratProb S₂ (layerAliceQ l r) (layerBobQ l s) e.1 b -
        stratProb S₂ (layerAliceQ l r) (layerBobQ l s) e.2 b := fun b => by
      have h1 : ∀ a : Fin d, pairSign e a * stratProb S₂ (layerAliceQ l r) (layerBobQ l s) a b =
          (if a = e.1 then stratProb S₂ (layerAliceQ l r) (layerBobQ l s) a b else 0) -
          (if a = e.2 then stratProb S₂ (layerAliceQ l r) (layerBobQ l s) a b else 0) :=
        fun a => by unfold pairSign; split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    have h2 : ∀ b : Fin d,
        (∑ a : Fin d, pairSign e a * pairSign e b * stratProb S₂ (layerAliceQ l r) (layerBobQ l s) a b) =
        pairSign e b * (stratProb S₂ (layerAliceQ l r) (layerBobQ l s) e.1 b -
                        stratProb S₂ (layerAliceQ l r) (layerBobQ l s) e.2 b) := fun b => by
      rw [← hsum_a b, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [h2]
    have h3 : ∀ b : Fin d, pairSign e b * (stratProb S₂ (layerAliceQ l r) (layerBobQ l s) e.1 b -
        stratProb S₂ (layerAliceQ l r) (layerBobQ l s) e.2 b) =
        (if b = e.1 then stratProb S₂ (layerAliceQ l r) (layerBobQ l s) e.1 b -
                         stratProb S₂ (layerAliceQ l r) (layerBobQ l s) e.2 b else 0) -
        (if b = e.2 then stratProb S₂ (layerAliceQ l r) (layerBobQ l s) e.1 b -
                         stratProb S₂ (layerAliceQ l r) (layerBobQ l s) e.2 b else 0) :=
      fun b => by unfold pairSign; split_ifs <;> ring
    simp_rw [h3, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsub_born : ∀ (A₁ A₂ B₁ B₂ : EuclideanSpace ℂ (Fin d) →L[ℂ] _),
        bornProb S₂.psi (A₁ - A₂) (B₁ - B₂) =
          (bornProb S₂.psi A₁ B₁ - bornProb S₂.psi A₂ B₁) -
          (bornProb S₂.psi A₁ B₂ - bornProb S₂.psi A₂ B₂) := by
      intro A₁ A₂ B₁ B₂
      have hL : ∀ X Y Z, bornProb S₂.psi (X - Y) Z = bornProb S₂.psi X Z - bornProb S₂.psi Y Z := by
        intro X Y Z; unfold bornProb
        have h1 : tensorAct (X - Y) Z S₂.psi = tensorAct X Z S₂.psi - tensorAct Y Z S₂.psi := by ext φ; simp [tensorAct]
        rw [h1, hsInner_sub_right S₂.psi_unit.1 (isHilbertSchmidt_tensorAct _ _ S₂.psi_unit.1)
          (isHilbertSchmidt_tensorAct _ _ S₂.psi_unit.1), Complex.sub_re]
      have hR : ∀ X Y Z, bornProb S₂.psi X (Y - Z) = bornProb S₂.psi X Y - bornProb S₂.psi X Z := by
        intro X Y Z; unfold bornProb
        have h1 : tensorAct X (Y - Z) S₂.psi = tensorAct X Y S₂.psi - tensorAct X Z S₂.psi := by ext φ; simp [tensorAct]
        rw [h1, hsInner_sub_right S₂.psi_unit.1 (isHilbertSchmidt_tensorAct _ _ S₂.psi_unit.1)
          (isHilbertSchmidt_tensorAct _ _ S₂.psi_unit.1), Complex.sub_re]
      rw [hR, hL, hL]
    rw [hsub_born]; rfl
  -- Evaluate the exact inner products `⟨e0/e1/e2/e3, yVec s k⟩` and `⟨xVec j, yVec s k⟩`!
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hinv_re : ∀ (α β : ℝ), ((invs * ((α : ℂ) + (β : ℂ))).re) = (α + β) / Real.sqrt 2 := by
    intro α β; rw [← Complex.ofReal_add]; dsimp only [invs]; rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring
  -- Evaluate `pairCHSH S₂ 0 (0, 1)` and `pairCHSH S₂ 0 (2, 3)` cleanly via `bornProb_maxEnt_diff_real`!
  have hba := hsym_in _ _ habcf_in.2.2.2.2.1
  have hca := hsym_in _ _ habcf_in.2.2.2.2.2.1
  have hfa := hsym_in _ _ habcf_in.2.2.2.2.2.2.1
  have hcb := hsym_in _ _ habcf_in.2.2.2.2.2.2.2.1
  have hfb := hsym_in _ _ habcf_in.2.2.2.2.2.2.2.2.1
  have hfc := hsym_in _ _ habcf_in.2.2.2.2.2.2.2.2.2
  have he_abcf :
      ⟪e0, a⟫_ℂ = invs ∧ ⟪e0, b⟫_ℂ = invs ∧ ⟪e0, c⟫_ℂ = 0 ∧ ⟪e0, f⟫_ℂ = 0 ∧
      ⟪e1, a⟫_ℂ = invs ∧ ⟪e1, b⟫_ℂ = -invs ∧ ⟪e1, c⟫_ℂ = 0 ∧ ⟪e1, f⟫_ℂ = 0 ∧
      ⟪e2, a⟫_ℂ = 0 ∧ ⟪e2, b⟫_ℂ = 0 ∧ ⟪e2, c⟫_ℂ = invs ∧ ⟪e2, f⟫_ℂ = invs ∧
      ⟪e3, a⟫_ℂ = 0 ∧ ⟪e3, b⟫_ℂ = 0 ∧ ⟪e3, c⟫_ℂ = invs ∧ ⟪e3, f⟫_ℂ = -invs := by
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
    have h02 : (⟨0, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp
    have h03 : (⟨0, by omega⟩ : Fin d) ≠ ⟨3, by omega⟩ := by simp
    have h12 : (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp
    have h13 : (⟨1, by omega⟩ : Fin d) ≠ ⟨3, by omega⟩ := by simp
    have h23 : (⟨2, by omega⟩ : Fin d) ≠ ⟨3, by omega⟩ := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [a, b, c, f, e0, e1, e2, e3, inner_smul_right, inner_add_right, inner_sub_right,
        stdVec_norm, stdVec_inner, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
        h12.symm, h13.symm, h23.symm]
  have hroot : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hroot]
  have hfifth : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
    rw [show 5 = 3 + 2 by rfl, pow_add, hroot, hcube]; ring
  have hinvroot : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    apply (div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)).mpr
    nlinarith only [hroot]
  have hx2 : xVec 2 = invs • (b - f) := rfl
  have hx3 : xVec 3 = invs • (b + f) := rfl
  have hy2 : ∀ s, yVec s 2 = invs • (f + v2 s) := fun _ => rfl
  have hy3 : ∀ s, yVec s 3 = invs • (f - v2 s) := fun _ => rfl
  have hpair01_S2 : pairCHSH S₂ ⟨0, Nat.succ_pos _⟩ (⟨0, by omega⟩, ⟨1, by omega⟩) =
      2 * Real.sqrt 8 / (d : ℝ) := by
    unfold pairCHSH
    simp_rw [hpair_diff_eq]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_mul, mul_one, pow_zero, pow_one,
      one_mul, neg_mul]
    have hA0_0 : S₂.A (layerAliceQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 0) ⟨0, by omega⟩ = rankOneOp e0 e0 := by
      simp [S₂, S₁, idealAngleStrategy, layerAliceQ, e0]
    have hA0_1 : S₂.A (layerAliceQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 0) ⟨1, by omega⟩ = rankOneOp e1 e1 := by
      simp [S₂, S₁, idealAngleStrategy, layerAliceQ, e1]
    have hA1_0 : S₂.A (layerAliceQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 1) ⟨0, by omega⟩ = rankOneOp (xVec 0) (xVec 0) := by
      simp [S₂, layerAliceQ]
    have hA1_1 : S₂.A (layerAliceQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 1) ⟨1, by omega⟩ = rankOneOp (xVec 1) (xVec 1) := by
      simp [S₂, layerAliceQ]
    have hB0_0 : S₂.B (layerBobQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 0) ⟨0, by omega⟩ = rankOneOp (yVec 0 0) (yVec 0 0) := by
      simp [S₂, layerBobQ]
    have hB0_1 : S₂.B (layerBobQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 0) ⟨1, by omega⟩ = rankOneOp (yVec 0 1) (yVec 0 1) := by
      simp [S₂, layerBobQ]
    have hB1_0 : S₂.B (layerBobQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 1) ⟨0, by omega⟩ = rankOneOp (yVec 1 0) (yVec 1 0) := by
      simp [S₂, layerBobQ]
    have hB1_1 : S₂.B (layerBobQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 1) ⟨1, by omega⟩ = rankOneOp (yVec 1 1) (yVec 1 1) := by
      simp [S₂, layerBobQ]
    rw [hA0_0, hA0_1, hA1_0, hA1_1, hB0_0, hB0_1, hB1_0, hB1_1]
    change (bornProb (diagState (maxEntCoeff d)) (rankOneOp e0 e0 - rankOneOp e1 e1) (rankOneOp (yVec 0 0) (yVec 0 0) - rankOneOp (yVec 0 1) (yVec 0 1)) +
            bornProb (diagState (maxEntCoeff d)) (rankOneOp e0 e0 - rankOneOp e1 e1) (rankOneOp (yVec 1 0) (yVec 1 0) - rankOneOp (yVec 1 1) (yVec 1 1))) +
           (bornProb (diagState (maxEntCoeff d)) (rankOneOp (xVec 0) (xVec 0) - rankOneOp (xVec 1) (xVec 1)) (rankOneOp (yVec 0 0) (yVec 0 0) - rankOneOp (yVec 0 1) (yVec 0 1)) +
           -bornProb (diagState (maxEntCoeff d)) (rankOneOp (xVec 0) (xVec 0) - rankOneOp (xVec 1) (xVec 1)) (rankOneOp (yVec 1 0) (yVec 1 0) - rankOneOp (yVec 1 1) (yVec 1 1))) = _
    rw [bornProb_maxEnt_diff_real hd0 (hreal_std _) (hreal_std _) (hy_real 0 0) (hy_real 0 1),
        bornProb_maxEnt_diff_real hd0 (hreal_std _) (hreal_std _) (hy_real 1 0) (hy_real 1 1),
        bornProb_maxEnt_diff_real hd0 (hx_real 0) (hx_real 1) (hy_real 0 0) (hy_real 0 1),
        bornProb_maxEnt_diff_real hd0 (hx_real 0) (hx_real 1) (hy_real 1 0) (hy_real 1 1)]
    -- Compute the 16 inner products explicitly!
    have hcalc_e : ∀ s : Fin 2,
        (⟪e0, yVec s 0⟫_ℂ).re ^ 2 - (⟪e1, yVec s 0⟫_ℂ).re ^ 2 -
        (⟪e0, yVec s 1⟫_ℂ).re ^ 2 + (⟪e1, yVec s 1⟫_ℂ).re ^ 2 = Real.sqrt 2 := by
      intro s
      fin_cases s <;>
        (simp only [yVec, v1, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, invs, inner_smul_right,
          inner_add_right, inner_sub_right, he_abcf.1, he_abcf.2.1, he_abcf.2.2.1,
          he_abcf.2.2.2.2.1, he_abcf.2.2.2.2.2.1, he_abcf.2.2.2.2.2.2.1,
          add_zero, sub_zero, mul_add, mul_sub, mul_neg, Complex.add_re, Complex.sub_re,
          Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hinvroot,
          zero_add, mul_zero, zero_mul]
         ring_nf <;> simp only [hfifth, hcube, hroot] <;> ring)
    have hcalc_x :
        ((⟪xVec 0, yVec 0 0⟫_ℂ).re ^ 2 - (⟪xVec 1, yVec 0 0⟫_ℂ).re ^ 2 -
         (⟪xVec 0, yVec 0 1⟫_ℂ).re ^ 2 + (⟪xVec 1, yVec 0 1⟫_ℂ).re ^ 2) = Real.sqrt 2 ∧
        ((⟪xVec 0, yVec 1 0⟫_ℂ).re ^ 2 - (⟪xVec 1, yVec 1 0⟫_ℂ).re ^ 2 -
         (⟪xVec 0, yVec 1 1⟫_ℂ).re ^ 2 + (⟪xVec 1, yVec 1 1⟫_ℂ).re ^ 2) = -Real.sqrt 2 := by
      constructor <;>
        (simp only [xVec, yVec, v1, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, invs,
          inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
          inner_sub_left, inner_sub_right, Complex.conj_ofReal,
          habcf_in.1, habcf_in.2.1, habcf_in.2.2.1, habcf_in.2.2.2.1,
          habcf_in.2.2.2.2.1, habcf_in.2.2.2.2.2.1, habcf_in.2.2.2.2.2.2.1,
          habcf_in.2.2.2.2.2.2.2.1, habcf_in.2.2.2.2.2.2.2.2.1, habcf_in.2.2.2.2.2.2.2.2.2,
          hba, hca, hfa, hcb, hfb, hfc, add_zero, zero_add, sub_zero, zero_sub, mul_zero, zero_mul,
          mul_one, one_mul, mul_neg, neg_mul, Complex.add_re, Complex.sub_re, Complex.neg_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hinvroot]
         ring_nf <;> simp only [hfifth, hcube, hroot] <;> ring)
    rw [hcalc_e 0, hcalc_e 1, hcalc_x.1, hcalc_x.2, hsqrt8]; ring
  have hpair23_S2 : pairCHSH S₂ ⟨0, Nat.succ_pos _⟩ (⟨2, by omega⟩, ⟨3, by omega⟩) =
      2 * Real.sqrt 8 / (d : ℝ) := by
    unfold pairCHSH
    simp_rw [hpair_diff_eq]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_mul, mul_one, pow_zero, pow_one,
      one_mul, neg_mul]
    have hA0_2 : S₂.A (layerAliceQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 0) ⟨2, by omega⟩ = rankOneOp e2 e2 := by
      simp [S₂, S₁, idealAngleStrategy, layerAliceQ, e2]
    have hA0_3 : S₂.A (layerAliceQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 0) ⟨3, by omega⟩ = rankOneOp e3 e3 := by
      simp [S₂, S₁, idealAngleStrategy, layerAliceQ, e3]
    have hA1_2 : S₂.A (layerAliceQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 1) ⟨2, by omega⟩ = rankOneOp (xVec 2) (xVec 2) := by
      simp [S₂, layerAliceQ]
    have hA1_3 : S₂.A (layerAliceQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 1) ⟨3, by omega⟩ = rankOneOp (xVec 3) (xVec 3) := by
      simp [S₂, layerAliceQ]
    have hB0_2 : S₂.B (layerBobQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 0) ⟨2, by omega⟩ = rankOneOp (yVec 0 2) (yVec 0 2) := by
      simp [S₂, layerBobQ]
    have hB0_3 : S₂.B (layerBobQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 0) ⟨3, by omega⟩ = rankOneOp (yVec 0 3) (yVec 0 3) := by
      simp [S₂, layerBobQ]
    have hB1_2 : S₂.B (layerBobQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 1) ⟨2, by omega⟩ = rankOneOp (yVec 1 2) (yVec 1 2) := by
      simp [S₂, layerBobQ]
    have hB1_3 : S₂.B (layerBobQ (⟨0, Nat.succ_pos _⟩ : Fin (paperLayerCount d)) 1) ⟨3, by omega⟩ = rankOneOp (yVec 1 3) (yVec 1 3) := by
      simp [S₂, layerBobQ]
    rw [hA0_2, hA0_3, hA1_2, hA1_3, hB0_2, hB0_3, hB1_2, hB1_3]
    change (bornProb (diagState (maxEntCoeff d)) (rankOneOp e2 e2 - rankOneOp e3 e3) (rankOneOp (yVec 0 2) (yVec 0 2) - rankOneOp (yVec 0 3) (yVec 0 3)) +
            bornProb (diagState (maxEntCoeff d)) (rankOneOp e2 e2 - rankOneOp e3 e3) (rankOneOp (yVec 1 2) (yVec 1 2) - rankOneOp (yVec 1 3) (yVec 1 3))) +
           (bornProb (diagState (maxEntCoeff d)) (rankOneOp (xVec 2) (xVec 2) - rankOneOp (xVec 3) (xVec 3)) (rankOneOp (yVec 0 2) (yVec 0 2) - rankOneOp (yVec 0 3) (yVec 0 3)) +
           -bornProb (diagState (maxEntCoeff d)) (rankOneOp (xVec 2) (xVec 2) - rankOneOp (xVec 3) (xVec 3)) (rankOneOp (yVec 1 2) (yVec 1 2) - rankOneOp (yVec 1 3) (yVec 1 3))) = _
    rw [bornProb_maxEnt_diff_real hd0 (hreal_std _) (hreal_std _) (hy_real 0 2) (hy_real 0 3),
        bornProb_maxEnt_diff_real hd0 (hreal_std _) (hreal_std _) (hy_real 1 2) (hy_real 1 3),
        bornProb_maxEnt_diff_real hd0 (hx_real 2) (hx_real 3) (hy_real 0 2) (hy_real 0 3),
        bornProb_maxEnt_diff_real hd0 (hx_real 2) (hx_real 3) (hy_real 1 2) (hy_real 1 3)]
    have hcalc_e : ∀ s : Fin 2,
        (⟪e2, yVec s 2⟫_ℂ).re ^ 2 - (⟪e3, yVec s 2⟫_ℂ).re ^ 2 -
        (⟪e2, yVec s 3⟫_ℂ).re ^ 2 + (⟪e3, yVec s 3⟫_ℂ).re ^ 2 = Real.sqrt 2 := by
      intro s
      fin_cases s <;>
        (simp only [hy2, hy3, v2, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, invs, inner_smul_right,
          inner_add_right, inner_sub_right,
          he_abcf.2.2.2.2.2.2.2.2.2.1, he_abcf.2.2.2.2.2.2.2.2.2.2.1, he_abcf.2.2.2.2.2.2.2.2.2.2.2.1,
          he_abcf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, he_abcf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, he_abcf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          add_zero, sub_zero, zero_sub, mul_add, mul_sub, mul_neg, Complex.add_re, Complex.sub_re,
          Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hinvroot,
          zero_add, mul_zero, zero_mul]
         ring_nf <;> simp only [hfifth, hcube, hroot] <;> ring)
    have hcalc_x :
        ((⟪xVec 2, yVec 0 2⟫_ℂ).re ^ 2 - (⟪xVec 3, yVec 0 2⟫_ℂ).re ^ 2 -
         (⟪xVec 2, yVec 0 3⟫_ℂ).re ^ 2 + (⟪xVec 3, yVec 0 3⟫_ℂ).re ^ 2) = Real.sqrt 2 ∧
        ((⟪xVec 2, yVec 1 2⟫_ℂ).re ^ 2 - (⟪xVec 3, yVec 1 2⟫_ℂ).re ^ 2 -
         (⟪xVec 2, yVec 1 3⟫_ℂ).re ^ 2 + (⟪xVec 3, yVec 1 3⟫_ℂ).re ^ 2) = -Real.sqrt 2 := by
      constructor <;>
        (simp only [hx2, hx3, hy2, hy3, v2, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, invs,
          inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
          inner_sub_left, inner_sub_right, Complex.conj_ofReal,
          habcf_in.1, habcf_in.2.1, habcf_in.2.2.1, habcf_in.2.2.2.1,
          habcf_in.2.2.2.2.1, habcf_in.2.2.2.2.2.1, habcf_in.2.2.2.2.2.2.1,
          habcf_in.2.2.2.2.2.2.2.1, habcf_in.2.2.2.2.2.2.2.2.1, habcf_in.2.2.2.2.2.2.2.2.2,
          hba, hca, hfa, hcb, hfb, hfc, add_zero, zero_add, sub_zero, zero_sub, mul_zero, zero_mul,
          mul_one, one_mul, mul_neg, neg_mul, Complex.add_re, Complex.sub_re, Complex.neg_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hinvroot]
         ring_nf <;> simp only [hfifth, hcube, hroot] <;> ring)
    rw [hcalc_e 0, hcalc_e 1, hcalc_x.1, hcalc_x.2, hsqrt8]; ring
  -- Compare `scoreG (paperLayers d hd2) S₂ = scoreG (paperLayers d hd2) S₁ = 2`!
  have hagree : ∀ (r s : Fin 2) (i j : Fin d), ¬ i.val < 4 → ¬ j.val < 4 →
      stratProb S₂ (layerAliceQ ⟨0, Nat.succ_pos _⟩ r) (layerBobQ ⟨0, Nat.succ_pos _⟩ s) i j =
      stratProb S₁ (layerAliceQ ⟨0, Nat.succ_pos _⟩ r) (layerBobQ ⟨0, Nat.succ_pos _⟩ s) i j := by
    intro r s i j hi hj
    unfold stratProb
    have hA : S₂.A (layerAliceQ ⟨0, Nat.succ_pos _⟩ r) i = S₁.A (layerAliceQ ⟨0, Nat.succ_pos _⟩ r) i := by
      fin_cases r <;> simp [S₂, layerAliceQ, hi] <;> rfl
    have hB : S₂.B (layerBobQ ⟨0, Nat.succ_pos _⟩ s) j = S₁.B (layerBobQ ⟨0, Nat.succ_pos _⟩ s) j := by
      fin_cases s <;> simp [S₂, layerBobQ, hj]
    rw [hA, hB]
  have hS₂_score : scoreG (paperLayers d hd2) S₂ = 2 := by
    rw [← hS₁_score]
    unfold scoreG
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l.val = 0
    · have hl_eq : l = ⟨0, Nat.succ_pos _⟩ := Fin.ext hl
      subst hl_eq
      refine congrArg₂ (· + ·) ?_ ?_
      · apply congrArg List.sum
        refine List.map_congr_left fun e he => ?_
        apply congrArg (· / Real.sqrt 8)
        have hstandard : pairCHSH S₁ ⟨0, Nat.succ_pos _⟩ e = 2 * Real.sqrt 8 / (d : ℝ) := by
          dsimp only [S₁]
          rw [pairCHSH_idealAngleStrategy (paperLayers d hd2) hvalid hq (fun _ _ => Real.pi / 4) ⟨0, Nat.succ_pos _⟩ he,
              Real.cos_pi_div_four, Real.sin_pi_div_four, hsqrt8]
          unfold maxEntCoeff
          have hprod : (1 / Real.sqrt (d : ℝ)) ^ 2 = 1 / (d : ℝ) := by
            rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          rw [mul_assoc 4, ← sq, hprod]
          ring
        simp only [paperLayers, List.mem_map, List.mem_range] at he
        obtain ⟨m, hm, rfl⟩ := he
        by_cases hm0 : m = 0
        · subst hm0
          rw [hstandard]
          simpa [Nat.mod_eq_of_lt (by omega : 1 < d)] using hpair01_S2
        · by_cases hm1 : m = 1
          · subst hm1
            rw [hstandard]
            simpa [Nat.mod_eq_of_lt (by omega : 2 < d), Nat.mod_eq_of_lt (by omega : 3 < d)] using hpair23_S2
          · -- For `m ≥ 2`, both endpoints are `≥ 4`, so `S₂` agrees identically with `S₁`!
            have hge : ∀ (e : Fin d × Fin d), 4 ≤ e.1.val → 4 ≤ e.2.val →
                pairCHSH S₂ ⟨0, Nat.succ_pos _⟩ e = pairCHSH S₁ ⟨0, Nat.succ_pos _⟩ e := by
              intro p hp hq'
              have hz : ∀ i : Fin d, i.val < 4 → pairSign p i = 0 := by
                intro i hi
                have h1 : i ≠ p.1 := by intro he; subst i; omega
                have h2 : i ≠ p.2 := by intro he; subst i; omega
                simp [pairSign, h1, h2]
              unfold pairCHSH
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
              apply congrArg (_ * ·)
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              by_cases ha : a.val < 4
              · rw [hz a ha, zero_mul, zero_mul, zero_mul]
              by_cases hb : b.val < 4
              · rw [hz b hb, mul_zero, zero_mul, zero_mul]
              rw [hagree r s a b ha hb]
            apply hge
            · change 4 ≤ (2 * m + 0) % d
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            · change 4 ≤ (2 * m + 0 + 1) % d
              rw [Nat.mod_eq_of_lt (by omega)]; omega
      · apply congrArg List.sum
        refine List.map_congr_left fun i hi => ?_
        change i ∈ (if d % 2 = 0 then [] else [(⟨(d - 1 + 0) % d, Nat.mod_lt _ hd0⟩ : Fin d)]) at hi
        split_ifs at hi with hmod
        · simp at hi
        · rw [List.mem_singleton] at hi
          subst i
          have hi4 : ¬ ((d - 1 + 0) % d) < 4 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          unfold singletonDiag
          apply congrArg ((1 / 4 : ℝ) * ·)
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hagree r s _ _ hi4 hi4
    · -- Layer `l.val ≥ 1`: `layerAliceQ l r` has val `0` or `l.val + 1 ≥ 2`, `layerBobQ l s` has val `≥ 2`, so `S₂ = S₁`!
      have hprob_eq : ∀ (r s : Fin 2) (a b : Fin d),
          stratProb S₂ (layerAliceQ l r) (layerBobQ l s) a b =
          stratProb S₁ (layerAliceQ l r) (layerBobQ l s) a b := by
        intro r s a b; unfold stratProb
        have hAeq : S₂.A (layerAliceQ l r) a = S₁.A (layerAliceQ l r) a := by
          dsimp only [S₂]; rw [ite_eq_right]; unfold layerAliceQ; split_ifs <;> simp <;> omega
        have hBeq : S₂.B (layerBobQ l s) b = S₁.B (layerBobQ l s) b := by
          dsimp only [S₂]; rw [dite_eq_right]; unfold layerBobQ; simp; omega
        rw [hAeq, hBeq]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply congrArg List.sum
        refine List.map_congr_left fun e _ => ?_
        simp only [pairCHSH, hprob_eq]
      · apply congrArg List.sum
        refine List.map_congr_left fun i _ => ?_
        simp only [singletonDiag, hprob_eq]
  -- Compute `diffBlockProb (paperLayers d hd2) S₂ ⟨0, _⟩ 0 0 = 1 / d`!
  have hS₂_diff : diffBlockProb (paperLayers d hd2) S₂ ⟨0, Nat.succ_pos _⟩ 0 0 = 1 / (d : ℝ) := by
    have hcell_ge4 : ∀ (i j : Fin d), (4 ≤ i.val ∨ 4 ≤ j.val) →
        sameBlock (paperLayers d hd2 ⟨0, Nat.succ_pos _⟩) i j = false →
        stratProb S₂ (layerAliceQ ⟨0, Nat.succ_pos _⟩ 0) (layerBobQ ⟨0, Nat.succ_pos _⟩ 0) i j = 0 := by
      intro i j hij hnot
      by_cases hj : j.val < 4
      · -- `4 ≤ i.val` and `j.val < 4`: `S₂.B 0 j = rankOneOp (yVec 0 j) (yVec 0 j)` has `⟪stdVec i, yVec 0 j⟫ = 0`!
        have hi : 4 ≤ i.val := hij.resolve_right (by omega)
        unfold stratProb
        have hAi : S₂.A (layerAliceQ ⟨0, Nat.succ_pos _⟩ 0) i = rankOneOp (stdVec i) (stdVec i) := by
          simp [S₂, S₁, idealAngleStrategy, layerAliceQ]
        have hBj : S₂.B (layerBobQ ⟨0, Nat.succ_pos _⟩ 0) j = rankOneOp (yVec 0 ⟨j.val, hj⟩) (yVec 0 ⟨j.val, hj⟩) := by
          simp [S₂, layerBobQ, hj]
        rw [hAi, hBj, show S₂.psi = diagState (maxEntCoeff d) from rfl, bornProb_maxEnt_rankOne_real hd0 (hreal_std i) (hy_real 0 _), hy_supp 0 _ i hi]
        simp
      · -- `4 ≤ j.val`: `S₂.A 0 i = S₁.A 0 i` and `S₂.B 0 j = S₁.B 0 j`, so `stratProb S₂ = stratProb S₁ = 0`!
        have hEq : stratProb S₂ (layerAliceQ ⟨0, Nat.succ_pos _⟩ 0) (layerBobQ ⟨0, Nat.succ_pos _⟩ 0) i j =
            stratProb S₁ (layerAliceQ ⟨0, Nat.succ_pos _⟩ 0) (layerBobQ ⟨0, Nat.succ_pos _⟩ 0) i j := by
          unfold stratProb; simp [S₂, layerAliceQ, layerBobQ, hj]
        rw [hEq]
        have hnn : ∀ a b : Fin d, 0 ≤ if sameBlock (paperLayers d hd2 ⟨0, Nat.succ_pos _⟩) a b then 0
            else stratProb S₁ (layerAliceQ ⟨0, Nat.succ_pos _⟩ 0) (layerBobQ ⟨0, Nat.succ_pos _⟩ 0) a b := by
          intro a b; split
          · exact le_rfl
          · exact stratProb_nonneg S₁ _ _ _ _
        have hle := Finset.single_le_sum (f := fun a : Fin d => ∑ b : Fin d,
          if sameBlock (paperLayers d hd2 ⟨0, Nat.succ_pos _⟩) a b then 0
          else stratProb S₁ (layerAliceQ ⟨0, Nat.succ_pos _⟩ 0) (layerBobQ ⟨0, Nat.succ_pos _⟩ 0) a b)
          (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ i)
        have hle2 := Finset.single_le_sum (f := fun b : Fin d =>
          if sameBlock (paperLayers d hd2 ⟨0, Nat.succ_pos _⟩) i b then 0
          else stratProb S₁ (layerAliceQ ⟨0, Nat.succ_pos _⟩ 0) (layerBobQ ⟨0, Nat.succ_pos _⟩ 0) i b)
          (fun b _ => hnn i b) (Finset.mem_univ j)
        have h0 := hS₁_diff
        unfold diffBlockProb at h0
        have hle3 : (if sameBlock (paperLayers d hd2 ⟨0, Nat.succ_pos _⟩) i j then 0
            else stratProb S₁ (layerAliceQ ⟨0, Nat.succ_pos _⟩ 0) (layerBobQ ⟨0, Nat.succ_pos _⟩ 0) i j) ≤ 0 := hle2.trans (hle.trans h0.le)
        have hge3 := hnn i j
        simpa only [hnot, Bool.false_eq_true, ↓reduceIte] using le_antisymm hle3 hge3
    -- Reduce `diffBlockProb` to the 4 × 4 block `{0, 1, 2, 3} × {0, 1, 2, 3}`!
    have hsame4 : ∀ i j : Fin 4,
        sameBlock (paperLayers d hd2 ⟨0, Nat.succ_pos _⟩) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
          decide ((i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ 2 ≤ j.val)) := by
      intro i j
      have he01 : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ (paperLayers d hd2 ⟨0, Nat.succ_pos _⟩).pairs := by
        unfold paperLayers; simp only [List.mem_map, List.mem_range]
        refine ⟨0, by omega, ?_⟩; ext <;> simp [Nat.mod_eq_of_lt (by omega : 1 < d)]
      have he23 : (⟨2, by omega⟩, ⟨3, by omega⟩) ∈ (paperLayers d hd2 ⟨0, Nat.succ_pos _⟩).pairs := by
        unfold paperLayers; simp only [List.mem_map, List.mem_range]
        refine ⟨1, by omega, ?_⟩
        ext <;> simp [Nat.mod_eq_of_lt (by omega : 2 < d), Nat.mod_eq_of_lt (by omega : 3 < d)]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      simp only [sameBlock, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
      constructor
      · rintro (⟨e, he, hi, hj⟩ | ⟨hij, _⟩)
        · simp only [paperLayers, List.mem_map, List.mem_range] at he
          obtain ⟨m, hm, rfl⟩ := he
          simp only [Fin.ext_iff, Nat.add_zero, Nat.mod_eq_of_lt (by omega : 2 * m < d),
            Nat.mod_eq_of_lt (by omega : 2 * m + 1 < d)] at hi hj
          omega
        · have hval : i.val = j.val := congrArg (@Fin.val d) hij
          omega
      · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
        · left
          refine ⟨_, he01, ?_, ?_⟩ <;> simp only [Fin.ext_iff] <;> omega
        · left
          refine ⟨_, he23, ?_, ?_⟩ <;> simp only [Fin.ext_iff] <;> omega
    unfold diffBlockProb
    have hsplit : ∀ f : Fin d → ℝ,
        (∀ i : Fin d, 4 ≤ i.val → f i = 0) →
        ∑ i : Fin d, f i = ∑ k : Fin 4, f ⟨k.val, by omega⟩ := by
      intro f hf
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.val < 4) f]
      have h0 : ∑ i ∈ (Finset.univ : Finset (Fin d)).filter (fun i => ¬ i.val < 4), f i = 0 :=
        Finset.sum_eq_zero fun i hi => hf i (by have := (Finset.mem_filter.mp hi).2; omega)
      rw [h0, add_zero]
      have hbij : (Finset.univ : Finset (Fin d)).filter (fun i => i.val < 4) =
          Finset.univ.image (fun k : Fin 4 => (⟨k.val, by omega⟩ : Fin d)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨i.val, h⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
      rw [hbij, Finset.sum_image]
      intro a _ b _ h
      exact Fin.ext (congrArg (@Fin.val d) h)
    rw [hsplit _ (fun i hi => Finset.sum_eq_zero fun j _ => by
      cases hs : sameBlock (paperLayers d hd2 ⟨0, Nat.succ_pos _⟩) i j
      · simpa using hcell_ge4 i j (Or.inl hi) hs
      · simp)]
    have hinner : ∀ k : Fin 4,
        (∑ b : Fin d, if sameBlock (paperLayers d hd2 ⟨0, Nat.succ_pos _⟩) ⟨k.val, by omega⟩ b then 0
          else stratProb S₂ (layerAliceQ ⟨0, Nat.succ_pos _⟩ 0) (layerBobQ ⟨0, Nat.succ_pos _⟩ 0) ⟨k.val, by omega⟩ b) =
        ∑ j : Fin 4, if sameBlock (paperLayers d hd2 ⟨0, Nat.succ_pos _⟩) ⟨k.val, by omega⟩ ⟨j.val, by omega⟩ then 0
          else (1 / (d : ℝ)) * ((⟪stdVec ⟨k.val, by omega⟩, yVec 0 j⟫_ℂ).re) ^ 2 := by
      intro k
      rw [hsplit _ (fun b hb => by
        cases hs : sameBlock (paperLayers d hd2 ⟨0, Nat.succ_pos _⟩) ⟨k.val, by omega⟩ b
        · simpa using hcell_ge4 _ b (Or.inr hb) hs
        · simp)]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; unfold stratProb
      have hA : S₂.A (layerAliceQ ⟨0, Nat.succ_pos _⟩ 0) ⟨k.val, by omega⟩ =
          rankOneOp (stdVec ⟨k.val, by omega⟩) (stdVec ⟨k.val, by omega⟩) := by
        simp [S₂, S₁, idealAngleStrategy, layerAliceQ]
      have hB : S₂.B (layerBobQ ⟨0, Nat.succ_pos _⟩ 0) ⟨j.val, by omega⟩ =
          rankOneOp (yVec 0 j) (yVec 0 j) := by simp [S₂, layerBobQ, j.isLt]
      rw [hA, hB, show S₂.psi = diagState (maxEntCoeff d) from rfl, bornProb_maxEnt_rankOne_real hd0 (hreal_std _) (hy_real 0 j)]
    simp_rw [hinner, hsame4]
    -- Evaluate the 8 off-block entries `(i < 2, j ≥ 2)` and `(i ≥ 2, j < 2)`, each equal to `(1/d) * (1/8)`!
    simp only [Fin.sum_univ_four]
    have h6 : Real.sqrt 2 ^ (6 : ℕ) = 8 := by
      calc
        _ = (Real.sqrt 2 ^ 3) ^ 2 := pow_mul _ 3 2
        _ = 8 := by rw [hcube, mul_pow, hroot]; norm_num
    have hy0 : yVec 0 0 = invs • (a + v1 0) := rfl
    have hy1 : yVec 0 1 = invs • (a - v1 0) := rfl
    have h8terms :
        ((⟪e0, yVec 0 2⟫_ℂ).re ^ 2 = 1 / 8 ∧ (⟪e0, yVec 0 3⟫_ℂ).re ^ 2 = 1 / 8 ∧
         (⟪e1, yVec 0 2⟫_ℂ).re ^ 2 = 1 / 8 ∧ (⟪e1, yVec 0 3⟫_ℂ).re ^ 2 = 1 / 8 ∧
         (⟪e2, yVec 0 0⟫_ℂ).re ^ 2 = 1 / 8 ∧ (⟪e2, yVec 0 1⟫_ℂ).re ^ 2 = 1 / 8 ∧
         (⟪e3, yVec 0 0⟫_ℂ).re ^ 2 = 1 / 8 ∧ (⟪e3, yVec 0 1⟫_ℂ).re ^ 2 = 1 / 8) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [hy0, hy1, hy2, hy3, v1, v2, invs, Fin.val_zero, Fin.val_one, ↓reduceIte, inner_smul_right, inner_add_right,
          inner_sub_right, he_abcf.1, he_abcf.2.1, he_abcf.2.2.1, he_abcf.2.2.2.1,
          he_abcf.2.2.2.2.1, he_abcf.2.2.2.2.2.1, he_abcf.2.2.2.2.2.2.1, he_abcf.2.2.2.2.2.2.2.1,
          he_abcf.2.2.2.2.2.2.2.2.1, he_abcf.2.2.2.2.2.2.2.2.2.1, he_abcf.2.2.2.2.2.2.2.2.2.2.1,
          he_abcf.2.2.2.2.2.2.2.2.2.2.2.1, he_abcf.2.2.2.2.2.2.2.2.2.2.2.2.1,
          he_abcf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, he_abcf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          he_abcf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          add_zero, zero_add, sub_zero, zero_sub, mul_neg, neg_neg, Complex.neg_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hinvroot, mul_zero, zero_mul]
         ring_nf <;> norm_num [h6])
    change (((0 + 0) + (1 / (d : ℝ)) * (⟪e0, yVec 0 2⟫_ℂ).re ^ 2) + (1 / (d : ℝ)) * (⟪e0, yVec 0 3⟫_ℂ).re ^ 2) +
           (((0 + 0) + (1 / (d : ℝ)) * (⟪e1, yVec 0 2⟫_ℂ).re ^ 2) + (1 / (d : ℝ)) * (⟪e1, yVec 0 3⟫_ℂ).re ^ 2) +
           ((((1 / (d : ℝ)) * (⟪e2, yVec 0 0⟫_ℂ).re ^ 2 + (1 / (d : ℝ)) * (⟪e2, yVec 0 1⟫_ℂ).re ^ 2) + 0) + 0) +
           ((((1 / (d : ℝ)) * (⟪e3, yVec 0 0⟫_ℂ).re ^ 2 + (1 / (d : ℝ)) * (⟪e3, yVec 0 1⟫_ℂ).re ^ 2) + 0) + 0) = _
    rw [h8terms.1, h8terms.2.1, h8terms.2.2.1, h8terms.2.2.2.1,
        h8terms.2.2.2.2.1, h8terms.2.2.2.2.2.1, h8terms.2.2.2.2.2.2.1, h8terms.2.2.2.2.2.2.2]
    ring
  exact ⟨EuclideanSpace ℂ (Fin d), EuclideanSpace ℂ (Fin d), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, S₁,
    EuclideanSpace ℂ (Fin d), EuclideanSpace ℂ (Fin d), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, S₂,
    hS₁_score, hS₂_score, hS₁_diff, hS₂_diff⟩

end Part3

end ColadangeloCHSHNoCross
