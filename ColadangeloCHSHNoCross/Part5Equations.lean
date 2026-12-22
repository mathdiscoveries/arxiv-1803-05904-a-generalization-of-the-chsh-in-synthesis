/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Part5Completion
public import ColadangeloCHSHNoCross.Part5Identity

set_option autoImplicit false

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

universe uA uB


/-! ### Section 7 edge mismatch and reflection equations -/

section Section7

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]


set_option maxHeartbeats 2400000 in
/-- The edge mismatch bounds and both approximate reflection equations for
an even cycle of length at least four, tilt magnitudes below two and penalty
at least one half. The error scales as the square root of the score deficit. -/
lemma section7_edge_equations {d : ℕ} (heven : Even d) (hd : 4 ≤ d)
    {u : Fin d → ℝ} (hu : ∀ k : Fin d, |u k| < 2)
    {zStar : Fin d → ℝ} (hzStar : IsProbSimplex zStar)
    (hmax : ∀ z : Fin d → ℝ, IsProbSimplex z → objW u z ≤ objW u zStar)
    {δ : ℝ} (hδ : (1 / 2 : ℝ) ≤ δ)
    (S : QuantumStrategy d 2 H_A H_B) (k : Fin d) :
    let e := cycleEdge k
    let l : Fin 2 := ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩
    let a := optEdgeTilt (zStar e.1) (zStar e.2)
    let J := tiltJ a
    let b := J / 2
    let Xhat := (1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A (layerAliceQ l 1) e.2
    let Uhat := (1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ l 0) e.2
    let Vhat := (1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ l 1) e.2
    let Sop := Uhat + Vhat
    let Dop := Uhat - Vhat
    let vi := tensorAct (S.A 0 e.1) (1 : H_B →L[ℂ] H_B) S.psi
    let vj := tensorAct (S.A 0 e.2) (1 : H_B →L[ℂ] H_B) S.psi
    let T0 := S.B (layerBobQ l 0) e.1 + S.B (layerBobQ l 0) e.2
    let T1 := S.B (layerBobQ l 1) e.1 + S.B (layerBobQ l 1) e.2
    let P1 := S.A (layerAliceQ l 1) e.1 + S.A (layerAliceQ l 1) e.2
    let η := Real.sqrt (objW u zStar - scoreF hd u δ S)
    let kv := Real.sqrt (b ^ 2 - a ^ 2)
    let C_mis := 1 / Real.sqrt sec6Kappa
    let C_R2 := J * (2 / (J / tiltJ (u k)) + 512 * C_mis ^ 2)
    let C_L := Real.sqrt (2 * J * C_R2)
    let C_R := Real.sqrt (10 * C_R2)
    let C_S := (4 / kv ^ 2) * (C_L + (|a| / 2) * C_R)
    let C_XD := C_R + C_S
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) T0 S.psi - (vi + vj)) ≤ (1 / Real.sqrt sec6Kappa) * η ∧
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) T1 S.psi - (vi + vj)) ≤ (1 / Real.sqrt sec6Kappa) * η ∧
    hsNorm (tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi - (vi + vj)) ≤ (2 * C_mis) * η ∧
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) Sop vi - (b : ℂ) • vi) ≤ C_S * η ∧
    hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj) ≤ C_S * η ∧
    hsNorm (tensorAct Xhat Dop (vi + vj) - ((b : ℂ) • (vi + vj) - (a : ℂ) • (vi - vj))) ≤ C_XD * η := by
  intro e l a J b Xhat Uhat Vhat Sop Dop vi vj T0 T1 P1 η
  dsimp only
  have hd0 : 0 < d := by omega
  have hmod : d % 2 = 0 := Nat.even_iff.mp heven
  have hpStar : ∀ i : Fin d, 0 < zStar i := max_objW_strict_pos hd hu hzStar hmax
  have ha_lt2 : |a| < 2 := optEdgeTilt_abs_lt_two (hpStar e.1) (hpStar e.2)
  have hJpos : 0 < J := tiltJ_pos a
  have hJlt4 : J < 4 := tiltJ_lt_four ha_lt2
  have hJ2 : J ^ 2 = 8 + 2 * a ^ 2 := tiltJ_sq a
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hba_pos : 0 < b ^ 2 - a ^ 2 := by
    have ha2 : a ^ 2 < 4 := by nlinarith [abs_lt.mp ha_lt2]
    dsimp only [b]; nlinarith [hJ2]
  set kv := Real.sqrt (b ^ 2 - a ^ 2)
  have hkv_pos : 0 < kv := Real.sqrt_pos.mpr hba_pos
  have hkv2 : kv ^ 2 = b ^ 2 - a ^ 2 := Real.sq_sqrt (le_of_lt hba_pos)
  have hne : e.1 ≠ e.2 := by
    intro hEq
    have hv : k.val = (k.val + 1) % d := congrArg Fin.val hEq
    by_cases hk : k.val + 1 < d
    · rw [Nat.mod_eq_of_lt hk] at hv; omega
    · rw [show k.val + 1 = d by omega, Nat.mod_self] at hv; omega
  have hmaster := section6_master_bound heven hd hu hzStar hmax hδ S
  have hkap_pos : 0 < sec6Kappa := sec6Kappa_pos
  have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
  have hres_nn : ∀ k' : Fin d, 0 ≤ edgeResidualSq S
      (fun j => optEdgeTilt (zStar (cycleEdge j).1) (zStar (cycleEdge j).2)) k' := fun k' =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _
  have hhk_pos : ∀ k' : Fin d, 0 < tiltJ (optEdgeTilt (zStar (cycleEdge k').1) (zStar (cycleEdge k').2)) /
      tiltJ (u k') := fun k' => div_pos (tiltJ_pos _) (tiltJ_pos _)
  have hdiff_nn : 0 ≤ objW u zStar - scoreF hd u δ S := by
    have h1 : 0 ≤ sec6Kappa * crossPenalty hd S := mul_nonneg (le_of_lt hkap_pos) (crossPenalty_nonneg hd S)
    have h2 : 0 ≤ ∑ k' : Fin d, (tiltJ (optEdgeTilt (zStar (cycleEdge k').1) (zStar (cycleEdge k').2)) /
        tiltJ (u k')) * edgeResidualSq S (fun j => optEdgeTilt (zStar (cycleEdge j).1) (zStar (cycleEdge j).2)) k' :=
      Finset.sum_nonneg fun k' _ => mul_nonneg (le_of_lt (hhk_pos k')) (hres_nn k')
    linarith
  have hη2 : η ^ 2 = objW u zStar - scoreF hd u δ S := Real.sq_sqrt hdiff_nn
  set C_mis := 1 / Real.sqrt sec6Kappa
  have hC_mis_pos : 0 < C_mis := by positivity
  -- Step 1: Bound `hsNorm (P_r ψ - T_s ψ) ≤ C_mis * η` for all `r, s : Fin 2`!
  set P0 := S.A 0 e.1 + S.A 0 e.2
  have hv_eq : vi + vj = tensorAct P0 (1 : H_B →L[ℂ] H_B) S.psi := by
    dsimp only [vi, vj, P0]; rw [tensorAct_add_left]
  have hcross_le : crossPenalty hd S ≤ η ^ 2 / sec6Kappa := by
    have hsum_nn : 0 ≤ ∑ k' : Fin d, (tiltJ (optEdgeTilt (zStar (cycleEdge k').1) (zStar (cycleEdge k').2)) /
        tiltJ (u k')) * edgeResidualSq S (fun j => optEdgeTilt (zStar (cycleEdge j).1) (zStar (cycleEdge j).2)) k' :=
      Finset.sum_nonneg fun k' _ => mul_nonneg (le_of_lt (hhk_pos k')) (hres_nn k')
    rw [le_div_iff₀ hkap_pos, mul_comm, hη2]; linarith
  have hNe_le : edgeResidualSq S (fun j => optEdgeTilt (zStar (cycleEdge j).1) (zStar (cycleEdge j).2)) k ≤
      η ^ 2 / (J / tiltJ (u k)) := by
    have hsingle := Finset.single_le_sum
      (f := fun k' : Fin d => (tiltJ (optEdgeTilt (zStar (cycleEdge k').1) (zStar (cycleEdge k').2)) /
        tiltJ (u k')) * edgeResidualSq S (fun j => optEdgeTilt (zStar (cycleEdge j).1) (zStar (cycleEdge j).2)) k')
      (fun k' _ => mul_nonneg (le_of_lt (hhk_pos k')) (hres_nn k')) (Finset.mem_univ k)
    have h1 : 0 ≤ sec6Kappa * crossPenalty hd S := mul_nonneg (le_of_lt hkap_pos) (crossPenalty_nonneg hd S)
    rw [le_div_iff₀ (hhk_pos k), mul_comm, hη2]; linarith
  -- Generic `hsNorm (P_r ψ - T_s ψ) ≤ C_mis * η`!
  have hPT_dist : ∀ (r s : Fin 2),
      let Pr := S.A (layerAliceQ l r) e.1 + S.A (layerAliceQ l r) e.2
      let Ts := S.B (layerBobQ l s) e.1 + S.B (layerBobQ l s) e.2
      hsNorm (tensorAct Pr (1 : H_B →L[ℂ] H_B) S.psi - tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) ≤ C_mis * η := by
    intro r s Pr Ts
    have hA := S.A_pvm (layerAliceQ l r)
    have hB := S.B_pvm (layerBobQ l s)
    have hPr_sa : ContinuousLinearMap.adjoint Pr = Pr := by simp [Pr, map_add, hA.1]
    have hPr_id : Pr * Pr = Pr := by
      dsimp only [Pr]; rw [add_mul, mul_add, mul_add, hA.2.1 e.1, hA.2.1 e.2,
        hA.2.2.1 e.1 e.2 hne, hA.2.2.1 e.2 e.1 hne.symm]; abel
    have hTs_sa : ContinuousLinearMap.adjoint Ts = Ts := by simp [Ts, map_add, hB.1]
    have hTs_id : Ts * Ts = Ts := by
      dsimp only [Ts]; rw [add_mul, mul_add, mul_add, hB.2.1 e.1, hB.2.1 e.2,
        hB.2.2.1 e.1 e.2 hne, hB.2.2.1 e.2 e.1 hne.symm]; abel
    -- `‖(P_r - T_s) ψ‖² = bornProb P_r (1 - T_s) + bornProb (1 - P_r) T_s`!
    have hsq_eq : hsNormSq (tensorAct Pr (1 : H_B →L[ℂ] H_B) S.psi - tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) =
        bornProb S.psi Pr (1 - Ts) + bornProb S.psi (1 - Pr) Ts := by
      rw [hsNormSq_sub (isHilbertSchmidt_tensorAct Pr (1 : H_B →L[ℂ] H_B) S.psi_unit.1) (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi_unit.1)]
      have hPsq : hsNormSq (tensorAct Pr (1 : H_B →L[ℂ] H_B) S.psi) = bornProb S.psi Pr 1 := by
        exact (bornProb_eq_hsNormSq_of_proj S.psi_unit.1 hPr_sa hPr_id adjoint_one_eq (one_mul _)).symm
      have hTsq : hsNormSq (tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) = bornProb S.psi 1 Ts := by
        exact (bornProb_eq_hsNormSq_of_proj S.psi_unit.1 adjoint_one_eq (one_mul _) hTs_sa hTs_id).symm
      have hPT : (hsInner (tensorAct Pr (1 : H_B →L[ℂ] H_B) S.psi) (tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi)).re = bornProb S.psi Pr Ts := by
        unfold bornProb
        have h := hsInner_tensorAct Pr (1 : H_B →L[ℂ] H_B) S.psi_unit.1
          (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi_unit.1)
        rw [← tensorAct_mul, hPr_sa, adjoint_one_eq, mul_one, one_mul] at h
        exact congrArg Complex.re h.symm
      have hsubR : bornProb S.psi Pr (1 - Ts) = bornProb S.psi Pr 1 - bornProb S.psi Pr Ts := by
        unfold bornProb
        have : tensorAct Pr (1 - Ts) S.psi = tensorAct Pr (1 : H_B →L[ℂ] H_B) S.psi - tensorAct Pr Ts S.psi := by ext φ; simp [tensorAct]
        rw [this, hsInner_sub_right S.psi_unit.1 (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
          (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1), Complex.sub_re]
      have hsubL : bornProb S.psi (1 - Pr) Ts = bornProb S.psi 1 Ts - bornProb S.psi Pr Ts := by
        unfold bornProb
        have : tensorAct (1 - Pr) Ts S.psi = tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi - tensorAct Pr Ts S.psi := by ext φ; simp [tensorAct]
        rw [this, hsInner_sub_right S.psi_unit.1 (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
          (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1), Complex.sub_re]
      rw [hPsq, hTsq, hPT, hsubR, hsubL]; ring
    -- Bound `bornProb P_r (1 - T_s) + bornProb (1 - P_r) T_s ≤ diffBlockProb l r s ≤ crossPenalty hd S`!
    have hUV_le_diff : bornProb S.psi Pr (1 - Ts) + bornProb S.psi (1 - Pr) Ts ≤
        diffBlockProb (evenTwoLayers d hd) S l r s := by
      have he_mem : e ∈ (evenTwoLayers d hd l).pairs := by
        unfold evenTwoLayers; simp only [List.mem_map, List.mem_range]
        refine ⟨k.val / 2, by omega, ?_⟩
        have hdiv : 2 * (k.val / 2) + l.val = k.val := Nat.div_add_mod k.val 2
        dsimp only [e]; unfold cycleEdge; ext <;> simp [hdiv, Nat.mod_eq_of_lt k.isLt]
      have hvalid_l := validLayerPartition_props (isValidLayerPartition_evenTwoLayers heven hd l)
      have hsame_false : ∀ x y : Fin d,
          ((x = e.1 ∨ x = e.2) ∧ (y ≠ e.1 ∧ y ≠ e.2)) ∨ ((x ≠ e.1 ∧ x ≠ e.2) ∧ (y = e.1 ∨ y = e.2)) →
          sameBlock (evenTwoLayers d hd l) x y = false := by
        intro x y hxy
        apply Bool.eq_false_iff.mpr; intro hs
        unfold sameBlock evenTwoLayers at hs
        simp only [List.any_nil, Bool.and_false, Bool.or_false, List.any_eq_true,
          Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
        obtain ⟨e', he', hx', hy'⟩ := hs
        have he'_mem : e' ∈ (evenTwoLayers d hd l).pairs := he'
        by_cases heq : e' = e
        · subst heq; rcases hxy with ⟨_, hy⟩ | ⟨hx, _⟩ <;> [rcases hy' with h | h; rcases hx' with h | h] <;> simp_all
        · have hdisj := hvalid_l.2.1 e' he'_mem e he_mem heq
          have hdj (z : Fin d) (hz : z = e.1 ∨ z = e.2) (hz' : z = e'.1 ∨ z = e'.2) : False := by
            rcases hz' with h | h <;> rcases hz with g | g
            · exact hdisj.1 (h.symm.trans g)
            · exact hdisj.2.1 (h.symm.trans g)
            · exact hdisj.2.2.1 (h.symm.trans g)
            · exact hdisj.2.2.2 (h.symm.trans g)
          exact hxy.elim (fun h => hdj x h.1 hx') (fun h => hdj y h.2 hy')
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
      have hPr_sum : Pr = ∑ x : Fin d, if x = e.1 ∨ x = e.2 then S.A (layerAliceQ l r) x else 0 := by
        have h1 : ∀ x : Fin d, (if x = e.1 ∨ x = e.2 then S.A (layerAliceQ l r) x else 0) =
            (if x = e.1 then S.A (layerAliceQ l r) x else 0) + (if x = e.2 then S.A (layerAliceQ l r) x else 0) :=
          fun x => by
            by_cases h1 : x = e.1
            · subst x; simp [hne]
            · by_cases h2 : x = e.2 <;> simp [h1, h2, hne.symm]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
      have h1Pr_sum : 1 - Pr = ∑ x : Fin d, if x ≠ e.1 ∧ x ≠ e.2 then S.A (layerAliceQ l r) x else 0 := by
        rw [← hA.2.2.2, hPr_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : x = e.1 ∨ x = e.2 <;> simp [← not_or, h]
      have hTs_sum : Ts = ∑ y : Fin d, if y = e.1 ∨ y = e.2 then S.B (layerBobQ l s) y else 0 := by
        have h1 : ∀ y : Fin d, (if y = e.1 ∨ y = e.2 then S.B (layerBobQ l s) y else 0) =
            (if y = e.1 then S.B (layerBobQ l s) y else 0) + (if y = e.2 then S.B (layerBobQ l s) y else 0) :=
          fun y => by
            by_cases h1 : y = e.1
            · subst y; simp [hne]
            · by_cases h2 : y = e.2 <;> simp [h1, h2, hne.symm]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
      have h1Ts_sum : 1 - Ts = ∑ y : Fin d, if y ≠ e.1 ∧ y ≠ e.2 then S.B (layerBobQ l s) y else 0 := by
        rw [← hB.2.2.2, hTs_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : y = e.1 ∨ y = e.2 <;> simp [← not_or, h]
      have hV_eq : bornProb S.psi Pr (1 - Ts) = ∑ x : Fin d, ∑ y : Fin d,
          if (x = e.1 ∨ x = e.2) ∧ (y ≠ e.1 ∧ y ≠ e.2) then stratProb S (layerAliceQ l r) (layerBobQ l s) x y else 0 := by
        rw [hPr_sum, h1Ts_sum, hborn_sumL]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [hborn_sumR]; refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : x = e.1 ∨ x = e.2 <;> by_cases hy : y = e.1 ∨ y = e.2 <;>
          simp [← not_or, hx, hy, stratProb, bornProb, tensorAct_zero_left,
            tensorAct_zero_right, hsInner_zero_right]
      have hU_eq : bornProb S.psi (1 - Pr) Ts = ∑ x : Fin d, ∑ y : Fin d,
          if (x ≠ e.1 ∧ x ≠ e.2) ∧ (y = e.1 ∨ y = e.2) then stratProb S (layerAliceQ l r) (layerBobQ l s) x y else 0 := by
        rw [h1Pr_sum, hTs_sum, hborn_sumL]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [hborn_sumR]; refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : x = e.1 ∨ x = e.2 <;> by_cases hy : y = e.1 ∨ y = e.2 <;>
          simp [← not_or, hx, hy, stratProb, bornProb, tensorAct_zero_left,
            tensorAct_zero_right, hsInner_zero_right]
      rw [hV_eq, hU_eq, ← Finset.sum_add_distrib]
      unfold diffBlockProb
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases h1 : (x = e.1 ∨ x = e.2) ∧ (y ≠ e.1 ∧ y ≠ e.2)
      · have h2 : ¬ ((x ≠ e.1 ∧ x ≠ e.2) ∧ (y = e.1 ∨ y = e.2)) := fun h => by
          rcases h1.1 with rfl | rfl <;> [exact h.1.1 rfl; exact h.1.2 rfl]
        rw [ite_eq_left h1, ite_eq_right h2, add_zero, hsame_false x y (Or.inl h1)]; simp
      · by_cases h2 : (x ≠ e.1 ∧ x ≠ e.2) ∧ (y = e.1 ∨ y = e.2)
        · rw [ite_eq_right h1, ite_eq_left h2, zero_add, hsame_false x y (Or.inr h2)]; simp
        · rw [ite_eq_right h1, ite_eq_right h2, add_zero]; split_ifs; exact le_rfl; exact stratProb_nonneg S _ _ _ _
    have hdiff_le_C : diffBlockProb (evenTwoLayers d hd) S l r s ≤ crossPenalty hd S := by
      unfold crossPenalty
      have h1 := Finset.single_le_sum
        (f := fun s' : Fin 2 => diffBlockProb (evenTwoLayers d hd) S l r s')
        (fun s' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs; exact le_rfl; exact stratProb_nonneg S _ _ _ _) (Finset.mem_univ s)
      have h2 := Finset.single_le_sum
        (f := fun r' : Fin 2 => ∑ s' : Fin 2, diffBlockProb (evenTwoLayers d hd) S l r' s')
        (fun r' _ => Finset.sum_nonneg fun s' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs; exact le_rfl; exact stratProb_nonneg S _ _ _ _) (Finset.mem_univ r)
      have h3 := Finset.single_le_sum
        (f := fun l' : Fin 2 => ∑ r' : Fin 2, ∑ s' : Fin 2, diffBlockProb (evenTwoLayers d hd) S l' r' s')
        (fun l' _ => Finset.sum_nonneg fun r' _ => Finset.sum_nonneg fun s' _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs; exact le_rfl; exact stratProb_nonneg S _ _ _ _) (Finset.mem_univ l)
      linarith
    have hsq_le : hsNormSq (tensorAct Pr (1 : H_B →L[ℂ] H_B) S.psi - tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi) ≤ (C_mis * η) ^ 2 := by
      have hC_sq : (C_mis * η) ^ 2 = η ^ 2 / sec6Kappa := by
        dsimp only [C_mis]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hkap_pos)]; ring
      rw [hC_sq, hsq_eq]; linarith [hUV_le_diff, hdiff_le_C, hcross_le]
    calc hsNorm (tensorAct Pr (1 : H_B →L[ℂ] H_B) S.psi - tensorAct (1 : H_A →L[ℂ] H_A) Ts S.psi)
        ≤ Real.sqrt ((C_mis * η) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = C_mis * η := Real.sqrt_sq (mul_nonneg (le_of_lt hC_mis_pos) hη_nn)
  have hT0_dist : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) T0 S.psi - (vi + vj)) ≤ C_mis * η := by
    rw [hv_eq, hsNorm_sub_rev]; simpa [P0, T0, layerAliceQ] using hPT_dist 0 0
  have hT1_dist : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) T1 S.psi - (vi + vj)) ≤ C_mis * η := by
    rw [hv_eq, hsNorm_sub_rev]; simpa [P0, T1, layerAliceQ] using hPT_dist 0 1
  have hP1_dist : hsNorm (tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi - (vi + vj)) ≤ 2 * C_mis * η := by
    have hsplit : tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi - (vi + vj) =
        (tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi - tensorAct (1 : H_A →L[ℂ] H_A) T0 S.psi) + (tensorAct (1 : H_A →L[ℂ] H_A) T0 S.psi - (vi + vj)) := by abel
    rw [hsplit]
    have h1 : hsNorm (tensorAct P1 (1 : H_B →L[ℂ] H_B) S.psi - tensorAct (1 : H_A →L[ℂ] H_A) T0 S.psi) ≤ C_mis * η := by
      simpa [P1, T0] using hPT_dist 1 0
    refine le_trans (hsNorm_add_le
      (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
        (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1))
      (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
        (isHilbertSchmidt_add (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
          (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)))) ?_
    exact (add_le_add h1 hT0_dist).trans (by linarith)
  -- Step 2: Completed reflections `Zhat, Xhat, Uhat, Vhat`, `Re ⟪v, bpR v⟫ ≤ C_R2 * η²`!
  set v := vi + vj
  have hv_hs : IsHilbertSchmidt v :=
    isHilbertSchmidt_add (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
  set Zhat : H_A →L[ℂ] H_A := 1 - (2 : ℂ) • S.A 0 e.2
  have hZhat : ContinuousLinearMap.adjoint Zhat = Zhat ∧ Zhat * Zhat = 1 ∧ ‖Zhat‖ ≤ 1 :=
    one_sub_two_proj_props ((S.A_pvm 0).1 e.2) ((S.A_pvm 0).2.1 e.2)
  have hXhat : ContinuousLinearMap.adjoint Xhat = Xhat ∧ Xhat * Xhat = 1 ∧ ‖Xhat‖ ≤ 1 :=
    one_sub_two_proj_props ((S.A_pvm (layerAliceQ l 1)).1 e.2) ((S.A_pvm (layerAliceQ l 1)).2.1 e.2)
  have hUhat : ContinuousLinearMap.adjoint Uhat = Uhat ∧ Uhat * Uhat = 1 ∧ ‖Uhat‖ ≤ 1 :=
    one_sub_two_proj_props ((S.B_pvm (layerBobQ l 0)).1 e.2) ((S.B_pvm (layerBobQ l 0)).2.1 e.2)
  have hVhat : ContinuousLinearMap.adjoint Vhat = Vhat ∧ Vhat * Vhat = 1 ∧ ‖Vhat‖ ≤ 1 :=
    one_sub_two_proj_props ((S.B_pvm (layerBobQ l 1)).1 e.2) ((S.B_pvm (layerBobQ l 1)).2.1 e.2)
  set Z := S.A 0 e.1 - S.A 0 e.2
  set X := S.A (layerAliceQ l 1) e.1 - S.A (layerAliceQ l 1) e.2
  let Bhat : Fin 2 → Fin 2 → (H_B →L[ℂ] H_B) := fun s b =>
    if b.val = 0 then (1 : H_B →L[ℂ] H_B) - S.B (layerBobQ l s) e.2 else S.B (layerBobQ l s) e.2
  obtain ⟨hBhat_props, hRhat_dist⟩ := completed_edge_residual S e l hne a ha_lt2
    C_mis η hC_mis_pos hη_nn v hv_hs hv_eq hP1_dist hT0_dist hT1_dist
  have hBadd : ∀ s, Bhat s 0 + Bhat s 1 = 1 := by
    intro s
    dsimp only [Bhat]; simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]; abel
  have hBsub : ∀ s, Bhat s 0 - Bhat s 1 = if s.val = 0 then Uhat else Vhat := by
    intro s
    have h : s = 0 ∨ s = 1 := by omega
    rcases h with rfl | rfl <;>
      simp only [Bhat, Uhat, Vhat, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] <;>
      ext y <;> simp only [sub_apply, smul_apply, one_apply_eq_self] <;> module
  have hinner_bpR := completed_residual_identity Zhat Xhat Uhat Vhat a v hv_hs
    hZhat.1 hZhat.2.1 hXhat.1 hXhat.2.1 Bhat hBhat_props hBadd hBsub
  set C_R2 := J * (2 / (J / tiltJ (u k)) + 512 * C_mis ^ 2)
  have hC_R2_nn : 0 ≤ C_R2 := by
    have hu_pos := tiltJ_pos (u k)
    dsimp only [C_R2]
    positivity
  have hinner_le : (hsInner v (bpR Zhat Xhat Uhat Vhat a v)).re ≤ C_R2 * η ^ 2 := by
    rw [hinner_bpR]
    have hsum_sq : ∑ s : Fin 2, ∑ b : Fin 2,
        hsNormSq (tensorAct (sec6ResidualOp Zhat Xhat a s b) (Bhat s b) v) ≤
        2 * edgeResidualSq S (fun j => optEdgeTilt (zStar (cycleEdge j).1) (zStar (cycleEdge j).2)) k +
        512 * C_mis ^ 2 * η ^ 2 := by
      have hpt : ∀ s b : Fin 2,
          hsNormSq (tensorAct (sec6ResidualOp Zhat Xhat a s b) (Bhat s b) v) ≤
          2 * hsNormSq (tensorAct (sec6ResidualOp Z X a s b)
            (if b.val = 0 then S.B (layerBobQ l s) e.1 else S.B (layerBobQ l s) e.2) S.psi) +
          128 * C_mis ^ 2 * η ^ 2 := by
        intro s b
        have h1 := hRhat_dist s b
        have h2 := pow_le_pow_left₀ (hsNorm_nonneg _) h1 2
        rw [hsNorm_sq] at h2
        have h3 : (hsNorm (tensorAct (sec6ResidualOp Z X a s b)
            (if b.val = 0 then S.B (layerBobQ l s) e.1 else S.B (layerBobQ l s) e.2) S.psi) + 8 * C_mis * η) ^ 2 ≤
            2 * hsNorm (tensorAct (sec6ResidualOp Z X a s b)
              (if b.val = 0 then S.B (layerBobQ l s) e.1 else S.B (layerBobQ l s) e.2) S.psi) ^ 2 +
            2 * (8 * C_mis * η) ^ 2 := by nlinarith [sq_nonneg (hsNorm (tensorAct (sec6ResidualOp Z X a s b)
              (if b.val = 0 then S.B (layerBobQ l s) e.1 else S.B (layerBobQ l s) e.2) S.psi) - 8 * C_mis * η)]
        rw [hsNorm_sq] at h3; linarith only [h2, h3]
      have htot := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin 2))) =>
        Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset (Fin 2))) => hpt s b
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at htot
      change _ ≤ 2 * edgeResidualSq S (fun j => optEdgeTilt (zStar (cycleEdge j).1) (zStar (cycleEdge j).2)) k + _ at htot
      refine htot.trans ?_
      norm_num
      exact le_of_eq (by ring)
    change J * _ ≤ C_R2 * η ^ 2
    refine (mul_le_mul_of_nonneg_left hsum_sq hJpos.le).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hNe_le (by norm_num : (0 : ℝ) ≤ 2))
        (le_refl (512 * C_mis ^ 2 * η ^ 2))) hJpos.le).trans ?_
    dsimp only [C_R2]
    exact le_of_eq (by ring)
  -- Step 3: Bound `hsNorm (bpL v) ≤ C_L * η` and `hsNorm (bpR v) ≤ C_R * η`!
  set C_L := Real.sqrt (2 * J * C_R2)
  set C_R := Real.sqrt (10 * C_R2)
  have hbpL_le : hsNorm (bpL Zhat Xhat Uhat Vhat a v) ≤ C_L * η := by
    have hsos := bamps_pironio_sos hZhat.1 hZhat.2.1 hXhat.1 hXhat.2.1 hUhat.1 hUhat.2.1 hVhat.1 hVhat.2.1 a hv_hs
    have hsq : hsNormSq (bpL Zhat Xhat Uhat Vhat a v) ≤ (C_L * η) ^ 2 := by
      have hC_sq : (C_L * η) ^ 2 = 2 * J * C_R2 * η ^ 2 := by
        dsimp only [C_L]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hC_sq]; nlinarith [hsos, hsNormSq_nonneg (bpK Zhat Xhat Uhat Vhat a v), hinner_le]
    calc hsNorm (bpL Zhat Xhat Uhat Vhat a v) ≤ Real.sqrt ((C_L * η) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = C_L * η := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hη_nn)
  have hbpR_le : hsNorm (bpR Zhat Xhat Uhat Vhat a v) ≤ C_R * η := by
    have hSop_norm : ‖Sop‖ ≤ 2 := by
      dsimp only [Sop]; exact le_trans (norm_add_le _ _) (by linarith [hUhat.2.2, hVhat.2.2])
    have hDop_norm : ‖Dop‖ ≤ 2 := by
      dsimp only [Dop]; exact le_trans (norm_sub_le _ _) (by linarith [hUhat.2.2, hVhat.2.2])
    have hR_bound : ∀ Φ, IsHilbertSchmidt Φ → hsNorm (bpR Zhat Xhat Uhat Vhat a Φ) ≤ 10 * hsNorm Φ := by
      intro Φ hΦ; unfold bpR
      have hJΦ := isHilbertSchmidt_smul (J : ℂ) hΦ
      have haΦ := isHilbertSchmidt_smul (a : ℂ)
        (isHilbertSchmidt_tensorAct Zhat (1 : H_B →L[ℂ] H_B) hΦ)
      have hZS := isHilbertSchmidt_tensorAct Zhat Sop hΦ
      have hXD := isHilbertSchmidt_tensorAct Xhat Dop hΦ
      have h1 := hsNorm_sub_le (isHilbertSchmidt_sub (isHilbertSchmidt_sub hJΦ haΦ) hZS) hXD
      have h2 := hsNorm_sub_le (isHilbertSchmidt_sub hJΦ haΦ) hZS
      have h3 := hsNorm_sub_le hJΦ haΦ
      have hb1 : hsNorm (((J : ℝ) : ℂ) • Φ) ≤ 4 * hsNorm Φ := by
        rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJpos]; exact mul_le_mul_of_nonneg_right hJlt4.le (hsNorm_nonneg Φ)
      have hb2 : hsNorm ((a : ℂ) • tensorAct Zhat (1 : H_B →L[ℂ] H_B) Φ) ≤ 2 * hsNorm Φ := by
        rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs,
            hsNorm_tensorAct_left_selfAdjoint_involution hZhat.1 hZhat.2.1 hΦ]; exact mul_le_mul_of_nonneg_right ha_lt2.le (hsNorm_nonneg Φ)
      have hb3 : hsNorm (tensorAct Zhat Sop Φ) ≤ 2 * hsNorm Φ := by
        calc _ ≤ ‖Zhat‖ * ‖Sop‖ * hsNorm Φ := hsNorm_tensorAct_le _ _ hΦ
          _ ≤ 1 * 2 * hsNorm Φ := by gcongr; exact hsNorm_nonneg _; exact hZhat.2.2
          _ = 2 * hsNorm Φ := by ring
      have hb4 : hsNorm (tensorAct Xhat Dop Φ) ≤ 2 * hsNorm Φ := by
        calc _ ≤ ‖Xhat‖ * ‖Dop‖ * hsNorm Φ := hsNorm_tensorAct_le _ _ hΦ
          _ ≤ 1 * 2 * hsNorm Φ := by gcongr; exact hsNorm_nonneg _; exact hXhat.2.2
          _ = 2 * hsNorm Φ := by ring
      change hsNorm ((J : ℂ) • Φ - (a : ℂ) • tensorAct Zhat (1 : H_B →L[ℂ] H_B) Φ -
          tensorAct Zhat Sop Φ - tensorAct Xhat Dop Φ) ≤ _
      unfold hsNorm at hb1 hb2 hb3 hb4 ⊢
      linarith only [h1, h2, h3, hb1, hb2, hb3, hb4]
    have hR_pos : ∀ Φ, IsHilbertSchmidt Φ → 0 ≤ (hsInner Φ (bpR Zhat Xhat Uhat Vhat a Φ)).re := fun Φ hΦ => by
      have hsos := bamps_pironio_sos hZhat.1 hZhat.2.1 hXhat.1 hXhat.2.1 hUhat.1 hUhat.2.1 hVhat.1 hVhat.2.1 a hΦ
      have hnn : 0 ≤ 2 * J * (hsInner Φ (bpR Zhat Xhat Uhat Vhat a Φ)).re := by
        rw [← hsos]; exact add_nonneg (hsNormSq_nonneg _) (hsNormSq_nonneg _)
      exact nonneg_of_mul_nonneg_right hnn (by positivity)
    have hR_sym : ∀ Φ Ψ, IsHilbertSchmidt Φ → IsHilbertSchmidt Ψ →
        (hsInner Φ (bpR Zhat Xhat Uhat Vhat a Ψ)).re = (hsInner (bpR Zhat Xhat Uhat Vhat a Φ) Ψ).re := by
      intro Φ Ψ hΦ hΨ; unfold bpR
      have hSsa : ContinuousLinearMap.adjoint Sop = Sop := by simp [Sop, map_add, hUhat.1, hVhat.1]
      have hDsa : ContinuousLinearMap.adjoint Dop = Dop := by simp [Dop, map_sub, hUhat.1, hVhat.1]
      have hts : ∀ (A : H_A →L[ℂ] H_A) (B : H_B →L[ℂ] H_B),
          ContinuousLinearMap.adjoint A = A → ContinuousLinearMap.adjoint B = B →
          hsInner Φ (tensorAct A B Ψ) = hsInner (tensorAct A B Φ) Ψ := fun A B hA hB => by
        rw [hsInner_tensorAct A B hΦ hΨ, hA, hB]
      rw [hsInner_sub_right hΦ (isHilbertSchmidt_sub (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ hΨ)
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hΨ))) (isHilbertSchmidt_tensorAct _ _ hΨ))
            (isHilbertSchmidt_tensorAct _ _ hΨ),
          hsInner_sub_right hΦ (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ hΨ)
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hΨ))) (isHilbertSchmidt_tensorAct _ _ hΨ),
          hsInner_sub_right hΦ (isHilbertSchmidt_smul _ hΨ) (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hΨ)),
          hsInner_sub_left (isHilbertSchmidt_sub (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ hΦ)
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hΦ))) (isHilbertSchmidt_tensorAct _ _ hΦ))
            (isHilbertSchmidt_tensorAct _ _ hΦ) hΨ,
          hsInner_sub_left (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ hΦ)
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hΦ))) (isHilbertSchmidt_tensorAct _ _ hΦ) hΨ,
          hsInner_sub_left (isHilbertSchmidt_smul _ hΦ) (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hΦ)) hΨ,
          hsInner_smul_right, hsInner_smul_right, hsInner_smul_left, hsInner_smul_left,
          Complex.conj_ofReal, Complex.conj_ofReal,
          hts Zhat 1 hZhat.1 adjoint_one_eq, hts Zhat Sop hZhat.1 hSsa, hts Xhat Dop hXhat.1 hDsa]
    have hsq := hsNorm_sq_le_bound_mul_inner_of_pos (bpR Zhat Xhat Uhat Vhat a)
      (fun Φ hΦ => isHilbertSchmidt_sub (isHilbertSchmidt_sub (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ hΦ)
        (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hΦ))) (isHilbertSchmidt_tensorAct _ _ hΦ))
        (isHilbertSchmidt_tensorAct _ _ hΦ))
      (fun Φ Ψ => by unfold bpR; ext φ; simp [tensorAct]; abel)
      (fun r Φ => by
        unfold bpR
        simp only [tensorAct_smul_state]
        ext φ
        simp only [sub_apply, smul_apply, smul_sub, smul_comm (r : ℂ)])
      hR_sym hR_pos (by norm_num) hR_bound hv_hs
    have hsq2 : hsNorm (bpR Zhat Xhat Uhat Vhat a v) ^ 2 ≤ (C_R * η) ^ 2 := by
      have hC_sq : (C_R * η) ^ 2 = 10 * C_R2 * η ^ 2 := by dsimp only [C_R]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hC_sq]; nlinarith [hsq, hinner_le]
    nlinarith [hsNorm_nonneg (bpR Zhat Xhat Uhat Vhat a v), mul_nonneg (Real.sqrt_nonneg (10 * C_R2)) hη_nn]
  -- Step 4: Invert `b • 1 - a • Zhat` to obtain Equations (7)!
  set C_S := (4 / kv ^ 2) * (C_L + (|a| / 2) * C_R)
  have hEq7_S : hsNorm ((b : ℂ) • tensorAct Zhat (1 : H_B →L[ℂ] H_B) v - tensorAct (1 : H_A →L[ℂ] H_A) Sop v) ≤ C_S * η := by
    have hfact := bpL_sub_half_a_bpR (X := Xhat) (U := Uhat) (V := Vhat) hZhat.2.1 a v
    set invOp : H_A →L[ℂ] H_A := ((kv ^ 2)⁻¹ : ℝ) • (((b : ℂ) • (1 : H_A →L[ℂ] H_A) + (a : ℂ) • Zhat))
    have hinv_mul : (((kv ^ 2)⁻¹ : ℝ) : ℂ) • ((b : ℂ) • 1 + (a : ℂ) • Zhat) *
        ((b : ℂ) • 1 - (a : ℂ) • Zhat) = 1 := by
      rw [smul_mul_assoc]
      have hprod : ((b : ℂ) • (1 : H_A →L[ℂ] H_A) + (a : ℂ) • Zhat) * ((b : ℂ) • 1 - (a : ℂ) • Zhat) =
          ((kv ^ 2 : ℝ) : ℂ) • 1 := by
        simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hZhat.2.1]
        have hba : ((b : ℂ) * (b : ℂ) - (a : ℂ) * (a : ℂ)) = ((kv ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← sq, ← sq, hkv2]
        ext x; simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]
        rw [← hba]; module
      rw [hprod, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos hkv_pos)),
          Complex.ofReal_one, one_smul]
    have hrew : (b : ℂ) • tensorAct Zhat (1 : H_B →L[ℂ] H_B) v - tensorAct (1 : H_A →L[ℂ] H_A) Sop v =
        tensorAct ((((kv ^ 2)⁻¹ : ℝ) : ℂ) • ((b : ℂ) • 1 + (a : ℂ) • Zhat)) 1
          (bpL Zhat Xhat Uhat Vhat a v - ((a / 2 : ℝ) : ℂ) • bpR Zhat Xhat Uhat Vhat a v) := by
      rw [hfact, ← tensorAct_mul, one_mul, hinv_mul, tensorAct_one_one]
    have hinv_norm : ‖(((kv ^ 2)⁻¹ : ℝ) : ℂ) • ((b : ℂ) • (1 : H_A →L[ℂ] H_A) + (a : ℂ) • Zhat)‖ ≤ 4 / kv ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hkv_pos)),
          inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg kv)
      calc ‖(b : ℂ) • (1 : H_A →L[ℂ] H_A) + (a : ℂ) • Zhat‖
          ≤ ‖(b : ℂ) • (1 : H_A →L[ℂ] H_A)‖ + ‖(a : ℂ) • Zhat‖ := norm_add_le _ _
        _ ≤ b + |a| := by
            have h1 : ‖(b : ℂ) • (1 : H_A →L[ℂ] H_A)‖ ≤ b := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
              exact mul_le_of_le_one_right (le_of_lt hb_pos) ContinuousLinearMap.norm_id_le
            have h2 : ‖(a : ℂ) • Zhat‖ ≤ |a| := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg a) hZhat.2.2
            linarith
        _ ≤ 4 := by dsimp only [b]; linarith [abs_lt.mp ha_lt2]
    rw [hrew]
    have hdiff_le : hsNorm (bpL Zhat Xhat Uhat Vhat a v - ((a / 2 : ℝ) : ℂ) • bpR Zhat Xhat Uhat Vhat a v) ≤
        (C_L + (|a| / 2) * C_R) * η := by
      have hbpL_hs : IsHilbertSchmidt (bpL Zhat Xhat Uhat Vhat a v) :=
        isHilbertSchmidt_add (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs))
          (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs)))
          (isHilbertSchmidt_smul _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ hv_hs)
            (isHilbertSchmidt_tensorAct _ _ hv_hs)))
      have hbpR_hs : IsHilbertSchmidt (bpR Zhat Xhat Uhat Vhat a v) :=
        isHilbertSchmidt_sub (isHilbertSchmidt_sub (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ hv_hs)
          (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs))) (isHilbertSchmidt_tensorAct _ _ hv_hs))
          (isHilbertSchmidt_tensorAct _ _ hv_hs)
      have h1 := hsNorm_sub_le hbpL_hs (isHilbertSchmidt_smul ((a / 2 : ℝ) : ℂ) hbpR_hs)
      change hsNorm _ ≤ hsNorm (bpL Zhat Xhat Uhat Vhat a v) +
        hsNorm (((a / 2 : ℝ) : ℂ) • bpR Zhat Xhat Uhat Vhat a v) at h1
      rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      have h2 : (|a| / 2) * hsNorm (bpR Zhat Xhat Uhat Vhat a v) ≤ (|a| / 2) * (C_R * η) :=
        mul_le_mul_of_nonneg_left hbpR_le (by positivity)
      linarith
    calc _ ≤ ‖(((kv ^ 2)⁻¹ : ℝ) : ℂ) • ((b : ℂ) • (1 : H_A →L[ℂ] H_A) + (a : ℂ) • Zhat)‖ *
            ‖(1 : H_B →L[ℂ] H_B)‖ *
            hsNorm (bpL Zhat Xhat Uhat Vhat a v - ((a / 2 : ℝ) : ℂ) • bpR Zhat Xhat Uhat Vhat a v) :=
          hsNorm_tensorAct_le _ _ (isHilbertSchmidt_sub
            (isHilbertSchmidt_add (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs))
              (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs)))
              (isHilbertSchmidt_smul _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ hv_hs)
                (isHilbertSchmidt_tensorAct _ _ hv_hs))))
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_sub (isHilbertSchmidt_sub
              (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ hv_hs)
                (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs)))
              (isHilbertSchmidt_tensorAct _ _ hv_hs)) (isHilbertSchmidt_tensorAct _ _ hv_hs))))
      _ ≤ (4 / kv ^ 2) * 1 * ((C_L + (|a| / 2) * C_R) * η) := by
          gcongr; exact hsNorm_nonneg _; exact ContinuousLinearMap.norm_id_le
      _ = C_S * η := by dsimp only [C_S]; ring
  -- Project `hEq7_S` onto `vi` and `vj` using `S.A 0 e.1` and `S.A 0 e.2`!
  have hZhat_vi : tensorAct Zhat (1 : H_B →L[ℂ] H_B) vi = vi := by
    dsimp only [vi, Zhat]; rw [← tensorAct_mul, one_mul, sub_mul, one_mul, smul_mul_assoc,
      (S.A_pvm 0).2.2.1 e.2 e.1 hne.symm, smul_zero, sub_zero]
  have hZhat_vj : tensorAct Zhat (1 : H_B →L[ℂ] H_B) vj = -vj := by
    dsimp only [vj, Zhat]; rw [← tensorAct_mul, one_mul]
    have h1 : ((1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A 0 e.2) * S.A 0 e.2 = -S.A 0 e.2 := by
      rw [sub_mul, one_mul, smul_mul_assoc, (S.A_pvm 0).2.1 e.2]
      ext x; simp only [sub_apply, smul_apply, neg_apply]; module
    rw [h1]; ext φ; simp [tensorAct]
  have hproject (A : H_A →L[ℂ] H_A) :
      tensorAct A (1 : H_B →L[ℂ] H_B) ((b : ℂ) • tensorAct Zhat (1 : H_B →L[ℂ] H_B) v -
        tensorAct (1 : H_A →L[ℂ] H_A) Sop v) =
      (b : ℂ) • tensorAct (A * Zhat) 1 v - tensorAct A Sop v := by
    have hsub (Φ Ψ : StrongDual ℂ H_B →L[ℂ] H_A) :
        tensorAct A (1 : H_B →L[ℂ] H_B) (Φ - Ψ) =
          tensorAct A (1 : H_B →L[ℂ] H_B) Φ - tensorAct A (1 : H_B →L[ℂ] H_B) Ψ := by
      ext φ; simp [tensorAct]
    rw [hsub, tensorAct_smul_state, ← tensorAct_mul, ← tensorAct_mul, one_mul, mul_one, one_mul]
  have hS_vi : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) Sop vi - (b : ℂ) • vi) ≤ C_S * η := by
    have hrew : (b : ℂ) • vi - tensorAct (1 : H_A →L[ℂ] H_A) Sop vi =
        tensorAct (S.A 0 e.1) (1 : H_B →L[ℂ] H_B) ((b : ℂ) • tensorAct Zhat (1 : H_B →L[ℂ] H_B) v - tensorAct (1 : H_A →L[ℂ] H_A) Sop v) := by
      have h1 : tensorAct (S.A 0 e.1) (1 : H_B →L[ℂ] H_B) v = vi := by
        dsimp only [v, vi, vj]
        rw [tensorAct_add_state, ← tensorAct_mul, ← tensorAct_mul, (S.A_pvm 0).2.1 e.1, (S.A_pvm 0).2.2.1 e.1 e.2 hne,
            one_mul, tensorAct_zero_left, add_zero]
      have hsub := hproject (S.A 0 e.1)
      have hAZ : S.A 0 e.1 * Zhat = S.A 0 e.1 := by
        dsimp only [Zhat]; rw [mul_sub, mul_one, mul_smul_comm, (S.A_pvm 0).2.2.1 e.1 e.2 hne, smul_zero, sub_zero]
      have hAS : tensorAct (S.A 0 e.1) Sop v = tensorAct (1 : H_A →L[ℂ] H_A) Sop vi := by
        rw [show tensorAct (S.A 0 e.1) Sop v = tensorAct (1 : H_A →L[ℂ] H_A) Sop (tensorAct (S.A 0 e.1) (1 : H_B →L[ℂ] H_B) v) by
          rw [← tensorAct_mul, one_mul, mul_one], h1]
      rw [hsub, hAZ, h1, hAS]
    rw [hsNorm_sub_rev, hrew]
    calc _ ≤ ‖S.A 0 e.1‖ * ‖(1 : H_B →L[ℂ] H_B)‖ * hsNorm ((b : ℂ) • tensorAct Zhat (1 : H_B →L[ℂ] H_B) v - tensorAct (1 : H_A →L[ℂ] H_A) Sop v) :=
          hsNorm_tensorAct_le _ _ (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs))
            (isHilbertSchmidt_tensorAct _ _ hv_hs))
      _ ≤ 1 * 1 * (C_S * η) := by
          gcongr; exact hsNorm_nonneg _; exact projection_opNorm_le_one _ ((S.A_pvm 0).1 e.1) ((S.A_pvm 0).2.1 e.1); exact ContinuousLinearMap.norm_id_le
      _ = C_S * η := by ring
  have hS_vj : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj) ≤ C_S * η := by
    have hrew : -(tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj) =
        tensorAct (S.A 0 e.2) (1 : H_B →L[ℂ] H_B) ((b : ℂ) • tensorAct Zhat (1 : H_B →L[ℂ] H_B) v - tensorAct (1 : H_A →L[ℂ] H_A) Sop v) := by
      have h1 : tensorAct (S.A 0 e.2) (1 : H_B →L[ℂ] H_B) v = vj := by
        dsimp only [v, vi, vj]
        rw [tensorAct_add_state, ← tensorAct_mul, ← tensorAct_mul, (S.A_pvm 0).2.2.1 e.2 e.1 hne.symm, (S.A_pvm 0).2.1 e.2,
            one_mul, tensorAct_zero_left, zero_add]
      have hsub := hproject (S.A 0 e.2)
      have hAZ : S.A 0 e.2 * Zhat = -S.A 0 e.2 := by
        dsimp only [Zhat]; rw [mul_sub, mul_one, mul_smul_comm, (S.A_pvm 0).2.1 e.2]
        ext x; simp only [sub_apply, smul_apply, neg_apply]; module
      have hAS : tensorAct (S.A 0 e.2) Sop v = tensorAct (1 : H_A →L[ℂ] H_A) Sop vj := by
        rw [show tensorAct (S.A 0 e.2) Sop v = tensorAct (1 : H_A →L[ℂ] H_A) Sop (tensorAct (S.A 0 e.2) (1 : H_B →L[ℂ] H_B) v) by
          rw [← tensorAct_mul, one_mul, mul_one], h1]
      rw [hsub, hAZ, hAS]
      have hneg : tensorAct (-S.A 0 e.2) 1 v = -vj := by
        rw [← h1]; ext φ; simp [tensorAct]
      rw [hneg]; ext φ; simp only [smul_apply, sub_apply, add_apply, neg_apply, smul_neg]; abel
    have hneg_norm : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj) =
        hsNorm (-(tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj)) := by
      have : -(tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj) = (-1 : ℂ) • (tensorAct (1 : H_A →L[ℂ] H_A) Sop vj + (b : ℂ) • vj) := by ext φ; simp; abel
      rw [this, hsNorm_smul]; simp
    rw [hneg_norm, hrew]
    calc _ ≤ ‖S.A 0 e.2‖ * ‖(1 : H_B →L[ℂ] H_B)‖ * hsNorm ((b : ℂ) • tensorAct Zhat (1 : H_B →L[ℂ] H_B) v - tensorAct (1 : H_A →L[ℂ] H_A) Sop v) :=
          hsNorm_tensorAct_le _ _ (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs))
            (isHilbertSchmidt_tensorAct _ _ hv_hs))
      _ ≤ 1 * 1 * (C_S * η) := by
          gcongr; exact hsNorm_nonneg _; exact projection_opNorm_le_one _ ((S.A_pvm 0).1 e.2) ((S.A_pvm 0).2.1 e.2); exact ContinuousLinearMap.norm_id_le
      _ = C_S * η := by ring
  -- Second Eq. (7): `hsNorm (tensorAct Xhat Dop v - (b • v - a • (vi - vj))) ≤ C_XD * η`!
  set C_XD := C_R + C_S
  have hZhat_v : tensorAct Zhat (1 : H_B →L[ℂ] H_B) v = vi - vj := by
    dsimp only [v]; rw [tensorAct_add_state, hZhat_vi, hZhat_vj]
    ext φ; simp only [add_apply, neg_apply, sub_apply, sub_eq_add_neg]
  have hEq7_XD : hsNorm (tensorAct Xhat Dop v - ((b : ℂ) • v - (a : ℂ) • (vi - vj))) ≤ C_XD * η := by
    have hsplit : tensorAct Xhat Dop v - ((b : ℂ) • v - (a : ℂ) • (vi - vj)) =
        tensorAct Zhat (1 : H_B →L[ℂ] H_B) ((b : ℂ) • tensorAct Zhat (1 : H_B →L[ℂ] H_B) v - tensorAct (1 : H_A →L[ℂ] H_A) Sop v) - bpR Zhat Xhat Uhat Vhat a v := by
      have h1 : tensorAct Zhat (1 : H_B →L[ℂ] H_B) ((b : ℂ) • tensorAct Zhat (1 : H_B →L[ℂ] H_B) v - tensorAct (1 : H_A →L[ℂ] H_A) Sop v) =
          (b : ℂ) • v - tensorAct Zhat Sop v := by
        have hsub := hproject Zhat
        rw [hsub, hZhat.2.1, tensorAct_one_one]
      rw [h1, ← hZhat_v]
      unfold bpR
      have hJ2b : (tiltJ a : ℂ) = (b : ℂ) + (b : ℂ) := by dsimp only [b, J]; push_cast; ring
      dsimp only [Sop, Dop]
      ext φ
      simp only [sub_apply, smul_apply, hJ2b]
      module
    rw [hsplit]
    have hδS := isHilbertSchmidt_sub
      (isHilbertSchmidt_smul (b : ℂ) (isHilbertSchmidt_tensorAct Zhat (1 : H_B →L[ℂ] H_B) hv_hs))
      (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) Sop hv_hs)
    have hRv : IsHilbertSchmidt (bpR Zhat Xhat Uhat Vhat a v) :=
      isHilbertSchmidt_sub (isHilbertSchmidt_sub (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ hv_hs)
        (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs))) (isHilbertSchmidt_tensorAct _ _ hv_hs))
        (isHilbertSchmidt_tensorAct _ _ hv_hs)
    refine (hsNorm_sub_le (isHilbertSchmidt_tensorAct Zhat (1 : H_B →L[ℂ] H_B) hδS) hRv).trans ?_
    refine (add_le_add (le_trans
      (hsNorm_tensorAct_left_selfAdjoint_involution hZhat.1 hZhat.2.1 hδS).le hEq7_S) hbpR_le).trans ?_
    dsimp only [C_XD]; exact le_of_eq (by ring)
  exact ⟨hT0_dist, hT1_dist, hP1_dist, hS_vi, hS_vj, hEq7_XD⟩

end Section7

end ColadangeloCHSHNoCross
