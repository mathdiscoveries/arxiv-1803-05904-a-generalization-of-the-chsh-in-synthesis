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

/-! ### 4. Part 4: Common Tilt and Alternating-Coefficient Refutation (`theorem4_common_tilt_and_alternating_refutation`) -/

section Part4

lemma crossPenalty_nonneg {d : ℕ} (hd : 4 ≤ d) {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (S : QuantumStrategy d 2 H_A H_B) : 0 ≤ crossPenalty hd S := by
  unfold crossPenalty diffBlockProb
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs; exact le_rfl; exact stratProb_nonneg S _ _ _ _

lemma sum_cycleEdge_pairCHSH_eq {d : ℕ} (heven : Even d) (hd : 4 ≤ d)
    {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (S : QuantumStrategy d 2 H_A H_B) :
    ∑ k : Fin d, pairCHSH S ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ (cycleEdge k) =
      Real.sqrt 8 * scoreG (evenTwoLayers d hd) S := by
  have hd0 : 0 < d := by omega
  have hmod : d % 2 = 0 := Nat.even_iff.mp heven
  have h8pos : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  let term (l : Fin 2) (m : ℕ) := pairCHSH S l
    (⟨(2 * m + l.val) % d, Nat.mod_lt _ hd0⟩,
     ⟨(2 * m + l.val + 1) % d, Nat.mod_lt _ hd0⟩)
  have layer (l : Fin 2) :
      Real.sqrt 8 * ((((evenTwoLayers d hd l).pairs.map (fun e => pairCHSH S l e / Real.sqrt 8)).sum) +
        ((evenTwoLayers d hd l).singletons.map (fun i => singletonDiag S l i)).sum) =
        ∑ m ∈ Finset.range (d / 2), term l m := by
    simp only [evenTwoLayers, List.map_nil, List.sum_nil, add_zero, List.map_map]
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    change Real.sqrt 8 * (term l m / Real.sqrt 8) = term l m
    exact mul_div_cancel₀ _ h8pos.ne'
  let g (k : ℕ) := pairCHSH S ⟨k % 2, Nat.mod_lt _ Nat.zero_lt_two⟩
    (⟨k % d, Nat.mod_lt _ hd0⟩, ⟨(k + 1) % d, Nat.mod_lt _ hd0⟩)
  have hpair (n : ℕ) : ∑ k ∈ Finset.range (2 * n), g k =
      ∑ m ∈ Finset.range n, (term 0 m + term 1 m) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : (⟨(2 * n) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ : Fin 2) = 0 := Fin.ext (by simp)
      have ho : (⟨(2 * n + 1) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ : Fin 2) = 1 := Fin.ext (by simp)
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
      dsimp only [g]
      rw [he, ho]
      <;> rfl
  have hfin : ∑ k : Fin d, pairCHSH S ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ (cycleEdge k) =
      ∑ k ∈ Finset.range d, g k := by
    rw [← Fin.sum_univ_eq_sum_range g d]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [g, cycleEdge, Nat.mod_eq_of_lt k.isLt]
  have h := hpair (d / 2)
  rw [show 2 * (d / 2) = d by omega] at h
  rw [hfin, h, Finset.sum_add_distrib, scoreG, Fin.sum_univ_two, mul_add, layer, layer]

lemma scoreF_const_tilt {d : ℕ} (heven : Even d) (hd : 4 ≤ d)
    (u δ : ℝ) {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (S : QuantumStrategy d 2 H_A H_B) :
    scoreF hd (fun _ => u) δ S =
      (Real.sqrt 8 / tiltJ u) * scoreG (evenTwoLayers d hd) S - δ * crossPenalty hd S := by
  have hd0 : 0 < d := by omega
  unfold scoreF
  congr 1
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Telescoping marginal difference `∑ k, (p_k - p_{(k+1)%d}) = 0`!
  have htel : ∑ k : Fin d, (stratMargA S (cycleEdge k).1 - stratMargA S (cycleEdge k).2) = 0 := by
    rw [Finset.sum_sub_distrib]
    let rot : Fin d ≃ Fin d :=
      { toFun := fun k => (cycleEdge k).2
        invFun := fun k => ⟨(k.val + d - 1) % d, Nat.mod_lt _ hd0⟩
        left_inv := fun k => by
          apply Fin.ext; dsimp only [cycleEdge]
          by_cases hk : k.val + 1 < d
          · rw [Nat.mod_eq_of_lt hk, show k.val + 1 + d - 1 = k.val + d by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          · have hkd : k.val = d - 1 := by omega
            rw [show k.val + 1 = d by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega), hkd]
        right_inv := fun k => by
          apply Fin.ext; dsimp only [cycleEdge]
          by_cases hk : k.val = 0
          · rw [hk, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
                show d - 1 + 1 = d by omega, Nat.mod_self]
          · rw [show k.val + d - 1 = (k.val - 1) + d by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : k.val - 1 < d), show k.val - 1 + 1 = k.val by omega,
                Nat.mod_eq_of_lt k.isLt] }
    have heq : ∑ k : Fin d, stratMargA S (cycleEdge k).2 = ∑ k : Fin d, stratMargA S k :=
      Equiv.sum_comp rot (stratMargA S)
    rw [heq]; exact sub_self _
  rw [htel, mul_zero, add_zero, sum_cycleEdge_pairCHSH_eq heven hd S]
  ring

set_option maxHeartbeats 1800000 in
/-- **Part 4 (Common Tilt, Printed Tilt Equivalence, and Alternating-Coefficient Refutation).** -/
theorem theorem4_common_tilt_and_alternating_refutation
    (d : ℕ) (heven : Even d) (hd : 4 ≤ d) :
    (∀ (c : Fin d → ℝ), (∀ i, 0 < c i) → (∑ i, (c i) ^ 2 = 1) →
      ∀ k : Fin d,
        |printedU c k| < 2 ∧
        Real.sin (2 * Real.arctan (c (cycleEdge k).2 / c (cycleEdge k).1)) =
          Real.sqrt ((4 - (printedU c k) ^ 2) / (4 + (printedU c k) ^ 2))) ∧
    (∀ (u δ : ℝ), |u| < 2 → 0 ≤ δ →
      (∀ (H_A : Type uA) (H_B : Type uB)
        [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
        [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
        (S : QuantumStrategy d 2 H_A H_B),
        scoreF hd (fun _ => u) δ S ≤ 2 * Real.sqrt 8 / tiltJ u) ∧
      (∃ (H_A H_B : Type)
        (_ : NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A)
        (_ : NormedAddCommGroup H_B) (_ : InnerProductSpace ℂ H_B) (_ : CompleteSpace H_B)
        (S : QuantumStrategy d 2 H_A H_B),
        scoreF hd (fun _ => u) δ S = 2 * Real.sqrt 8 / tiltJ u) ∧
      (∀ (H_A : Type uA) (H_B : Type uB)
        [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
        [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
        (S : QuantumStrategy d 2 H_A H_B) (ε : ℝ),
        0 ≤ ε → 2 * Real.sqrt 8 / tiltJ u - ε ≤ scoreF hd (fun _ => u) δ S →
        ∃ (H'_A : Type uA) (H'_B : Type uB)
          (_ : NormedAddCommGroup H'_A) (_ : InnerProductSpace ℂ H'_A) (_ : CompleteSpace H'_A)
          (_ : NormedAddCommGroup H'_B) (_ : InnerProductSpace ℂ H'_B) (_ : CompleteSpace H'_B)
          (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
          (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
          (ξ : StrongDual ℂ H'_B →L[ℂ] H'_A),
          IsUnitBipartiteState ξ ∧
          extractionError (maxEntCoeff d) S.psi V_A V_B ξ ≤
            24 * (d : ℝ) * Real.sqrt (tiltJ u * ε / Real.sqrt 8))) ∧
    (∀ (r δ : ℝ), 0 < r → r < 1 → 0 ≤ δ →
      ∃ u₀ : ℝ, |u₀| < 2 ∧
        (∀ k : Fin d, printedU (alternatingCoeff d r) k = u₀) ∧
        ∃ (H_A H_B : Type)
          (_ : NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A)
          (_ : NormedAddCommGroup H_B) (_ : InnerProductSpace ℂ H_B) (_ : CompleteSpace H_B)
          (S : QuantumStrategy d 2 H_A H_B),
          scoreF hd (printedU (alternatingCoeff d r)) δ S = 2 * Real.sqrt 8 / tiltJ u₀ ∧
          ∀ (H'_A : Type uA') (H'_B : Type uB')
            [NormedAddCommGroup H'_A] [InnerProductSpace ℂ H'_A] [CompleteSpace H'_A]
            [NormedAddCommGroup H'_B] [InnerProductSpace ℂ H'_B] [CompleteSpace H'_B]
            (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
            (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
            (ξ : StrongDual ℂ H'_B →L[ℂ] H'_A),
            IsUnitBipartiteState ξ →
            extractionError (alternatingCoeff d r) S.psi V_A V_B ξ ≠ 0) := by
  have hd0 : 0 < d := by omega
  have hd2 : 2 ≤ d := by omega
  have hvalid := isValidLayerPartition_evenTwoLayers heven hd
  have hconn := isConnectedLayerGraph_evenTwoLayers heven hd
  have ht1 := theorem1_max_and_robust_selftesting.{uA, uB, uA', uB'}
    hd2 (by omega : 1 ≤ 2) (evenTwoLayers d hd) hvalid
  have hq_max : ∑ i : Fin d, (maxEntCoeff d i) ^ 2 = 1 := by
    unfold maxEntCoeff
    simp only [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (by positivity)
  let S_ideal := idealAngleStrategy (evenTwoLayers d hd) hvalid hq_max (fun _ _ => Real.pi / 4)
  have hSideal_G : scoreG (evenTwoLayers d hd) S_ideal = 2 := by
    rw [scoreG_idealAngleStrategy_pi_div_four (evenTwoLayers d hd) hvalid hq_max]
    have hzero : ∑ l : Fin 2,
        ((evenTwoLayers d hd l).pairs.map fun e => (maxEntCoeff d e.1 - maxEntCoeff d e.2) ^ 2).sum = 0 := by
      refine Finset.sum_eq_zero fun l _ => List.sum_eq_zero fun r hr => ?_
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr; simp [maxEntCoeff]
    rw [hzero, mul_zero, sub_zero]; norm_num
  have hSideal_C : crossPenalty hd S_ideal = 0 := by
    unfold crossPenalty
    exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      diffBlockProb_idealAngleStrategy (evenTwoLayers d hd) hvalid hq_max (fun _ _ => Real.pi / 4) l r s
  refine ⟨?_, ?_, ?_⟩
  · -- Part 4.1
    intro c hc _ k
    exact printedU_lt_two_and_sin_arctan hc k
  · -- Part 4.2
    intro u δ _ hδ
    have hJpos : 0 < tiltJ u := Real.sqrt_pos.mpr (by positivity)
    have h8pos : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · intro H_A H_B _ _ _ _ _ _ S
      rw [scoreF_const_tilt heven hd u δ S]
      have hGle : scoreG (evenTwoLayers d hd) S ≤ 2 := by
        simpa using ht1.1 H_A H_B S
      have hCnn : 0 ≤ crossPenalty hd S := crossPenalty_nonneg hd S
      have h1 : (Real.sqrt 8 / tiltJ u) * scoreG (evenTwoLayers d hd) S ≤
          (Real.sqrt 8 / tiltJ u) * 2 :=
        mul_le_mul_of_nonneg_left hGle (by positivity)
      have h2 : 0 ≤ δ * crossPenalty hd S := mul_nonneg hδ hCnn
      exact (sub_le_self _ h2).trans (h1.trans_eq (by ring))
    · refine ⟨EuclideanSpace ℂ (Fin d), EuclideanSpace ℂ (Fin d), inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance, S_ideal, ?_⟩
      rw [scoreF_const_tilt heven hd u δ S_ideal, hSideal_G, hSideal_C, mul_zero, sub_zero]; ring
    · intro H_A H_B _ _ _ _ _ _ S ε hε hF
      rw [scoreF_const_tilt heven hd u δ S] at hF
      have hCnn : 0 ≤ δ * crossPenalty hd S := mul_nonneg hδ (crossPenalty_nonneg hd S)
      have hG_ge : (2 : ℝ) - tiltJ u * ε / Real.sqrt 8 ≤ scoreG (evenTwoLayers d hd) S := by
        have h1 : 2 * Real.sqrt 8 / tiltJ u - ε ≤ (Real.sqrt 8 / tiltJ u) * scoreG (evenTwoLayers d hd) S := by
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ tiltJ u / Real.sqrt 8)
        have hL : (tiltJ u / Real.sqrt 8) * (2 * Real.sqrt 8 / tiltJ u - ε) =
            2 - tiltJ u * ε / Real.sqrt 8 := by
          field_simp [ne_of_gt hJpos, ne_of_gt h8pos]
        have hR : (tiltJ u / Real.sqrt 8) * ((Real.sqrt 8 / tiltJ u) * scoreG (evenTwoLayers d hd) S) =
            scoreG (evenTwoLayers d hd) S := by
          field_simp [ne_of_gt hJpos, ne_of_gt h8pos]
        linarith
      exact ht1.2.2.1 hconn H_A H_B S (tiltJ u * ε / Real.sqrt 8) (by positivity) (by simpa using hG_ge)
  · -- Part 4.3
    intro r δ hr0 hr1 hδ
    have hmod : d % 2 = 0 := Nat.even_iff.mp heven
    have hc_pos : ∀ i : Fin d, 0 < alternatingCoeff d r i := by
      intro i; unfold alternatingCoeff
      refine div_pos ?_ (Real.sqrt_pos.mpr (by positivity))
      split_ifs <;> linarith
    have hc_norm : ∑ i : Fin d, (alternatingCoeff d r i) ^ 2 = 1 := by
      have hpair_range : ∀ n : ℕ, ∀ f : ℕ → ℝ,
          ∑ k ∈ Finset.range (2 * n), f k = ∑ m ∈ Finset.range n, (f (2 * m) + f (2 * m + 1)) := by
        intro n f; induction n with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
              Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
      have hsum_num : ∑ i : Fin d, (if i.val % 2 = 0 then (1 : ℝ) else r) ^ 2 =
          ((d : ℝ) / 2) * (1 + r ^ 2) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (if k % 2 = 0 then (1 : ℝ) else r) ^ 2)]
        conv_lhs => rw [show d = 2 * (d / 2) by omega, hpair_range]
        have hterm : ∀ m : ℕ,
            (if (2 * m) % 2 = 0 then (1 : ℝ) else r) ^ 2 +
            (if (2 * m + 1) % 2 = 0 then (1 : ℝ) else r) ^ 2 = 1 + r ^ 2 := by
          intro m; simp [Nat.mul_mod_right, show (2 * m + 1) % 2 = 1 by omega]
        simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hd2_eq : ((d / 2 : ℕ) : ℝ) = (d : ℝ) / 2 := by
          have : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast (show 2 * (d / 2) = d by omega)
          linarith
        rw [hd2_eq]
      unfold alternatingCoeff
      have hden : 0 < ((d : ℝ) / 2) * (1 + r ^ 2) := by positivity
      simp_rw [div_pow, ← Finset.sum_div, hsum_num, Real.sq_sqrt hden.le]
      exact div_self hden.ne'
    let t₀ : ℝ := (1 - r ^ 2) / (1 + r ^ 2)
    let u₀ : ℝ := 2 * |t₀| / Real.sqrt (2 - t₀ ^ 2)
    have hprinted_const : ∀ k : Fin d, printedU (alternatingCoeff d r) k = u₀ := by
      intro k
      have hpar : ((cycleEdge k).2.val) % 2 ≠ k.val % 2 := by
        change (k.val + 1) % d % 2 ≠ k.val % 2
        by_cases hk : k.val + 1 < d
        · rw [Nat.mod_eq_of_lt hk]; omega
        · have hkd : k.val = d - 1 := by omega
          rw [show k.val + 1 = d by omega, Nat.mod_self]; omega
      have hT_abs : |printedT (alternatingCoeff d r) k| = |t₀| := by
        unfold printedT alternatingCoeff
        have hden_pos : (0 : ℝ) < ((d : ℝ) / 2) * (1 + r ^ 2) := by positivity
        have hsq_den : Real.sqrt (((d : ℝ) / 2) * (1 + r ^ 2)) ^ 2 = ((d : ℝ) / 2) * (1 + r ^ 2) :=
          Real.sq_sqrt (le_of_lt hden_pos)
        simp only [div_pow, hsq_den]
        have hcancel : ∀ a b : ℝ,
            (a / (((d : ℝ) / 2) * (1 + r ^ 2)) - b / (((d : ℝ) / 2) * (1 + r ^ 2))) /
            (a / (((d : ℝ) / 2) * (1 + r ^ 2)) + b / (((d : ℝ) / 2) * (1 + r ^ 2))) =
            (a - b) / (a + b) := fun a b => by
          field_simp [ne_of_gt hden_pos]
        rw [hcancel]
        change |((if k.val % 2 = 0 then (1 : ℝ) else r) ^ 2 -
                 (if (cycleEdge k).2.val % 2 = 0 then (1 : ℝ) else r) ^ 2) /
                ((if k.val % 2 = 0 then (1 : ℝ) else r) ^ 2 +
                 (if (cycleEdge k).2.val % 2 = 0 then (1 : ℝ) else r) ^ 2)| = |t₀|
        by_cases hk0 : k.val % 2 = 0
        · have hk1 : (cycleEdge k).2.val % 2 ≠ 0 := by omega
          simp [hk0, hk1, t₀]
        · have hk1 : (cycleEdge k).2.val % 2 = 0 := by omega
          simp only [hk0, hk1, ↓reduceIte, one_pow]
          have hneg : (r ^ 2 - 1) / (r ^ 2 + 1) = -t₀ := by dsimp only [t₀]; ring
          rw [hneg, abs_neg]
      dsimp only [printedU, u₀]
      have hsq : (printedT (alternatingCoeff d r) k) ^ 2 = t₀ ^ 2 := by
        rw [← sq_abs, hT_abs, sq_abs]
      rw [hT_abs, hsq]
    have hu₀_lt2 : |u₀| < 2 := by
      have h := (printedU_lt_two_and_sin_arctan hc_pos ⟨0, hd0⟩).1
      rwa [hprinted_const ⟨0, hd0⟩] at h
    refine ⟨u₀, hu₀_lt2, hprinted_const, EuclideanSpace ℂ (Fin d), EuclideanSpace ℂ (Fin d),
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      S_ideal, ?_, ?_⟩
    · have hfun : printedU (alternatingCoeff d r) = fun _ => u₀ := funext hprinted_const
      rw [hfun, scoreF_const_tilt heven hd u₀ δ S_ideal, hSideal_G, hSideal_C, mul_zero, sub_zero]; ring
    · intro H'_A H'_B _ _ _ _ _ _ V_A V_B ξ hξ
      have hne : alternatingCoeff d r ⟨0, hd0⟩ ≠ alternatingCoeff d r ⟨1, by omega⟩ := by
        unfold alternatingCoeff
        simp only [Nat.zero_mod, ↓reduceIte, show (1 : ℕ) % 2 ≠ 0 by omega]
        intro hEq
        have hden : Real.sqrt (((d : ℝ) / 2) * (1 + r ^ 2)) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        have := (div_left_inj' hden).mp hEq
        linarith
      have hsq : (alternatingCoeff d r ⟨0, hd0⟩) ^ 2 ≠
          (alternatingCoeff d r ⟨1, by omega⟩) ^ 2 := by
        intro h
        exact hne (by nlinarith only [h, hc_pos ⟨0, hd0⟩, hc_pos ⟨1, by omega⟩])
      exact extractionError_maxEnt_ne_zero_of_nonuniform hd0 hc_pos
        ⟨⟨0, hd0⟩, ⟨1, by omega⟩, hsq⟩ V_A V_B hξ

end Part4

end ColadangeloCHSHNoCross
