/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Part1
public import ColadangeloCHSHNoCross.Part5Simplex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

universe uA uB uA' uB'

/-! ### 1. Validity of `paperLayers` for `d ≥ 2` and validity and connectivity of `evenTwoLayers` for even `d ≥ 4` -/

section LayerValidity

private lemma range_flatMap_pairs_eq (n : ℕ) :
    (List.range n).flatMap (fun m => [2 * m, 2 * m + 1]) = List.range (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    have h1 : List.range (2 * (n + 1)) = List.range (2 * n) ++ [2 * n, 2 * n + 1] := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, List.range_succ, List.range_succ,
          List.append_assoc]
      rfl
    exact h1.symm

lemma isValidLayerPartition_paperLayers {d : ℕ} (hd : 2 ≤ d) (l : Fin (paperLayerCount d)) :
    IsValidLayerPartition (paperLayers d hd l) := by
  have hd0 : 0 < d := by omega
  have hl_lt : l.val < d := by
    have hlt := l.isLt; unfold paperLayerCount at hlt; split_ifs at hlt <;> omega
  let shift : ℕ → Fin d := fun k => ⟨(k + l.val) % d, Nat.mod_lt _ hd0⟩
  have hverts : (paperLayers d hd l).pairs.flatMap (fun e => [e.1, e.2]) ++
      (paperLayers d hd l).singletons = (List.range d).map shift := by
    unfold paperLayers
    have hp : (((List.range (d / 2)).map fun m =>
        (⟨(2 * m + l.val) % d, Nat.mod_lt _ hd0⟩,
         ⟨(2 * m + l.val + 1) % d, Nat.mod_lt _ hd0⟩)).flatMap (fun e => [e.1, e.2])) =
        ((List.range (d / 2)).flatMap (fun m => [2 * m, 2 * m + 1])).map shift := by
      rw [List.flatMap_map, List.map_flatMap]
      congr 1; ext m; simp [shift, add_assoc, add_comm, add_left_comm]
    rw [hp, range_flatMap_pairs_eq]
    by_cases hmod : d % 2 = 0
    · have h2 : 2 * (d / 2) = d := by omega
      simp [hmod, h2]
    · have h2 : 2 * (d / 2) = d - 1 := by omega
      have hr : List.range d = List.range (d - 1) ++ [d - 1] := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega]
        exact List.range_succ
      simp [hmod, h2, hr, shift]
  unfold IsValidLayerPartition
  rw [hverts]
  constructor
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    have hval := congrArg Fin.val heq
    dsimp only [shift] at hval
    have ha_mod : (a + l.val) % d = if a + l.val < d then a + l.val else a + l.val - d := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hb_mod : (b + l.val) % d = if b + l.val < d then b + l.val else b + l.val - d := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha_mod, hb_mod] at hval
    split_ifs at hval <;> omega
  · intro v
    rw [List.mem_map]
    refine ⟨(v.val + d - l.val) % d, List.mem_range.mpr (Nat.mod_lt _ hd0), ?_⟩
    apply Fin.ext
    dsimp only [shift]
    have hv := v.isLt
    by_cases hvl : l.val ≤ v.val
    · have h1 : (v.val + d - l.val) % d = v.val - l.val := by
        rw [show v.val + d - l.val = (v.val - l.val) + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      rw [h1, show v.val - l.val + l.val = v.val by omega, Nat.mod_eq_of_lt hv]
    · have h1 : (v.val + d - l.val) % d = v.val + d - l.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, show v.val + d - l.val + l.val = v.val + d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hv]

lemma isValidLayerPartition_evenTwoLayers {d : ℕ} (heven : Even d) (hd : 4 ≤ d) (l : Fin 2) :
    IsValidLayerPartition (evenTwoLayers d hd l) := by
  have hd2 : 2 ≤ d := by omega
  have hcount : paperLayerCount d = 2 := by unfold paperLayerCount; split_ifs <;> omega
  have hmod : d % 2 = 0 := Nat.even_iff.mp heven
  have heq : evenTwoLayers d hd l = paperLayers d hd2 ⟨l.val, by omega⟩ := by
    unfold evenTwoLayers paperLayers; simp [hmod]
  rw [heq]
  exact isValidLayerPartition_paperLayers hd2 ⟨l.val, by omega⟩

lemma isConnectedLayerGraph_evenTwoLayers {d : ℕ} (heven : Even d) (hd : 4 ≤ d) :
    IsConnectedLayerGraph (evenTwoLayers d hd) := by
  have hd0 : 0 < d := by omega
  have hmod : d % 2 = 0 := Nat.even_iff.mp heven
  have hstep : ∀ k : Fin d, layerAdj (evenTwoLayers d hd) k ⟨(k.val + 1) % d, Nat.mod_lt _ hd0⟩ := by
    intro k
    refine ⟨⟨k.val % 2, Nat.mod_lt _ (by omega)⟩, Or.inl ?_⟩
    unfold evenTwoLayers
    simp only [List.mem_map, List.mem_range]
    refine ⟨k.val / 2, by omega, ?_⟩
    have hdiv : 2 * (k.val / 2) + k.val % 2 = k.val := Nat.div_add_mod k.val 2
    ext
    · simp [hdiv, Nat.mod_eq_of_lt k.isLt]
    · simp [hdiv]
  have hsymm : ∀ u v : Fin d, layerAdj (evenTwoLayers d hd) u v → layerAdj (evenTwoLayers d hd) v u := by
    rintro u v ⟨l, h | h⟩
    · exact ⟨l, Or.inr h⟩
    · exact ⟨l, Or.inl h⟩
  have h0_to : ∀ (n : ℕ) (hn : n < d),
      Relation.ReflTransGen (layerAdj (evenTwoLayers d hd)) ⟨0, hd0⟩ ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro hn
      have hn' : n < d := by omega
      have h1 := ih hn'
      have h2 := hstep ⟨n, hn'⟩
      have hmod1 : (n + 1) % d = n + 1 := Nat.mod_eq_of_lt hn
      have h2' : layerAdj (evenTwoLayers d hd) ⟨n, hn'⟩ ⟨n + 1, hn⟩ := by
        simpa [hmod1] using h2
      exact h1.tail h2'
  have hto_0 : ∀ u : Fin d,
      Relation.ReflTransGen (layerAdj (evenTwoLayers d hd)) u ⟨0, hd0⟩ := by
    intro u
    have h := h0_to u.val u.isLt
    have hrev : ∀ a b, Relation.ReflTransGen (layerAdj (evenTwoLayers d hd)) a b →
        Relation.ReflTransGen (layerAdj (evenTwoLayers d hd)) b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact Relation.ReflTransGen.head (hsymm _ _ hst) ih
    exact hrev _ _ h
  intro u v
  exact (hto_0 u).trans (h0_to v.val v.isLt)

end LayerValidity

/-! ### 2. Part 2: Optimal `d * √ε` Extraction Rate (`theorem2_optimal_scaling_rate`) -/

section Part2

private lemma sum_cos_roots_of_unity {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    ∑ i : Fin d, Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / (d : ℝ)) = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let z : ℂ := Complex.exp (((2 * Real.pi * (k : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)
  have hz_pow : ∀ n : ℕ, z ^ n =
      Complex.exp (((2 * Real.pi * (k : ℝ) * (n : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro n
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hz_d : z ^ d = 1 := by
    rw [hz_pow d]
    have hmul : 2 * Real.pi * (k : ℝ) * (d : ℝ) / (d : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      field_simp [ne_of_gt hd_pos]
    rw [hmul, Complex.ofReal_mul, mul_assoc]
    have : ((k : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (k : ℕ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [show ((k : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      (k : ℕ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hz_ne_one : z ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have him := congrArg Complex.im hn
    simp [Complex.mul_im, Complex.mul_re] at him
    have hdiv : (k : ℝ) / (d : ℝ) = (n : ℝ) := by
      apply mul_left_cancel₀ (ne_of_gt hpi)
      rw [← mul_div_assoc]
      linarith only [him]
    have hlt1 : (k : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast (by omega : k < d))
    have hgt0 : 0 < (k : ℝ) / (d : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < k)) hd_pos
    have hn0 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
    have hn1 : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < (1 : ℝ))
    omega
  have hgeom : (z - 1) * ∑ i ∈ Finset.range d, z ^ i = 0 := by
    have h := geom_sum_mul z d
    rw [mul_comm, h, hz_d, sub_self]
  have hsum0 : ∑ i ∈ Finset.range d, z ^ i = 0 :=
    (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hz_ne_one)
  have hre := congrArg Complex.re hsum0
  rw [Complex.re_sum, Complex.zero_re] at hre
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.cos (2 * Real.pi * (k : ℝ) * (i : ℝ) / (d : ℝ)))]
  have hterm : ∀ i : ℕ, (z ^ i).re = Real.cos (2 * Real.pi * (k : ℝ) * (i : ℝ) / (d : ℝ)) := by
    intro i; rw [hz_pow i, Complex.exp_re]; simp
  simpa [hterm] using hre

private lemma sum_cos_sq_roots_of_unity {d : ℕ} (hd : 3 ≤ d) :
    ∑ i : Fin d, (Real.cos (2 * Real.pi * (i.val : ℝ) / (d : ℝ))) ^ 2 = (d : ℝ) / 2 := by
  have h1 : ∀ i : Fin d,
      (Real.cos (2 * Real.pi * (i.val : ℝ) / (d : ℝ))) ^ 2 =
      (1 + Real.cos (2 * Real.pi * (2 : ℕ) * (i.val : ℝ) / (d : ℝ))) / 2 := by
    intro i
    have h2 : 2 * Real.pi * ((2 : ℕ) : ℝ) * (i.val : ℝ) / (d : ℝ) =
        2 * (2 * Real.pi * (i.val : ℝ) / (d : ℝ)) := by push_cast; ring
    rw [h2, Real.cos_two_mul]
    ring
  simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sum_cos_roots_of_unity hd 2 (by omega) le_rfl, add_zero]

private lemma abs_cos_sub_cos_le_abs (x y : ℝ) :
    |Real.cos x - Real.cos y| ≤ |x - y| := by
  exact Real.abs_cos_sub_cos_le x y

set_option maxHeartbeats 1800000 in
/-- **Part 2 (Optimality of the `d * √ε` Extraction Rate).** -/
theorem theorem2_optimal_scaling_rate
    (d : ℕ) (hd : 3 ≤ d) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ (H_A H_B : Type)
      (_ : NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A)
      (_ : NormedAddCommGroup H_B) (_ : InnerProductSpace ℂ H_B) (_ : CompleteSpace H_B)
      (S : QuantumStrategy d (paperLayerCount d) H_A H_B) (ε : ℝ),
      0 < ε ∧ ε < ε₀ ∧
      scoreG (paperLayers d (Nat.le_of_succ_le hd)) S = (paperLayerCount d : ℝ) - ε ∧
      ∀ (H'_A : Type uA') (H'_B : Type uB')
        [NormedAddCommGroup H'_A] [InnerProductSpace ℂ H'_A] [CompleteSpace H'_A]
        [NormedAddCommGroup H'_B] [InnerProductSpace ℂ H'_B] [CompleteSpace H'_B]
        (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
        (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
        (ξ : StrongDual ℂ H'_B →L[ℂ] H'_A),
        IsUnitBipartiteState ξ →
        (d : ℝ) * Real.sqrt ε / (2 * Real.sqrt 2 * Real.pi) ≤
          extractionError (maxEntCoeff d) S.psi V_A V_B ξ := by
  have hd2 : 2 ≤ d := Nat.le_of_succ_le hd
  have hd_pos : 0 < d := by omega
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  let t : ℝ := min (1 / 2) (Real.sqrt (ε₀ / 2) * (d : ℝ) / (2 * Real.pi))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_eps : t ≤ Real.sqrt (ε₀ / 2) * (d : ℝ) / (2 * Real.pi) := min_le_right _ _
  let denom : ℝ := Real.sqrt ((d : ℝ) * (1 + t ^ 2 / 2))
  have hdenom_pos : 0 < denom := Real.sqrt_pos.mpr (by positivity)
  have hdenom_sq : denom ^ 2 = (d : ℝ) * (1 + t ^ 2 / 2) := Real.sq_sqrt (by positivity)
  let q : Fin d → ℝ := fun i => (1 + t * Real.cos (2 * Real.pi * (i.val : ℝ) / (d : ℝ))) / denom
  have hq_pos : ∀ i : Fin d, 0 < q i := by
    intro i
    have hcos : -1 ≤ Real.cos (2 * Real.pi * (i.val : ℝ) / (d : ℝ)) := Real.neg_one_le_cos _
    exact div_pos (by nlinarith) hdenom_pos
  have hq_sum_sq : ∑ i : Fin d, (q i) ^ 2 = 1 := by
    have h1 : ∀ i : Fin d, (q i) ^ 2 =
        (1 + 2 * t * Real.cos (2 * Real.pi * (1 : ℕ) * (i.val : ℝ) / (d : ℝ)) +
         t ^ 2 * (Real.cos (2 * Real.pi * (i.val : ℝ) / (d : ℝ))) ^ 2) / denom ^ 2 := by
      intro i; dsimp only [q]; rw [div_pow]; push_cast; ring
    simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sum_cos_roots_of_unity hd 1 le_rfl (by omega), sum_cos_sq_roots_of_unity hd, hdenom_sq]
    have hne : (d : ℝ) * (1 + t ^ 2 / 2) ≠ 0 := by positivity
    field_simp [hne]; ring
  have hq_sum : ∑ i : Fin d, q i = (d : ℝ) / denom := by
    have h1 : ∀ i : Fin d, q i =
        (1 + t * Real.cos (2 * Real.pi * (1 : ℕ) * (i.val : ℝ) / (d : ℝ))) / denom := by
      intro i; dsimp only [q]; push_cast; ring
    simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sum_cos_roots_of_unity hd 1 le_rfl (by omega), mul_zero, add_zero]
  have hvalid := isValidLayerPartition_paperLayers hd2
  let S := idealAngleStrategy (paperLayers d hd2) hvalid hq_sum_sq (fun _ _ => Real.pi / 4)
  let ε : ℝ := (1 / 2 : ℝ) * ∑ l : Fin (paperLayerCount d),
    ((paperLayers d hd2 l).pairs.map fun e => (q e.1 - q e.2) ^ 2).sum
  have hscore : scoreG (paperLayers d hd2) S = (paperLayerCount d : ℝ) - ε :=
    scoreG_idealAngleStrategy_pi_div_four (paperLayers d hd2) hvalid hq_sum_sq
  have hε_pos : 0 < ε := by
    have hLpos : 0 < paperLayerCount d := by unfold paperLayerCount; omega
    let l0 : Fin (paperLayerCount d) := ⟨0, hLpos⟩
    have he0_mem : (⟨0, hd_pos⟩, ⟨1, by omega⟩) ∈ (paperLayers d hd2 l0).pairs := by
      unfold paperLayers
      simp only [List.mem_map, List.mem_range]
      refine ⟨0, by omega, ?_⟩
      ext <;> simp [l0, Nat.mod_eq_of_lt (by omega : 1 < d)]
    have hcos_lt : Real.cos (2 * Real.pi * (1 : ℝ) / (d : ℝ)) < 1 := by
      have hpos_a : 0 < 2 * Real.pi * (1 : ℝ) / (d : ℝ) := by positivity
      have hlt_2pi : 2 * Real.pi * (1 : ℝ) / (d : ℝ) < 2 * Real.pi := by
        rw [div_lt_iff₀ hd_rpos]
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      have hne : Real.cos (2 * Real.pi * (1 : ℝ) / (d : ℝ)) ≠ 1 := by
        intro heq
        have hsin0 : Real.sin (2 * Real.pi * (1 : ℝ) / (d : ℝ)) = 0 := by
          have := Real.sin_sq_add_cos_sq (2 * Real.pi * (1 : ℝ) / (d : ℝ))
          rw [heq, one_pow] at this
          exact sq_eq_zero_iff.mp (by linarith)
        have hpi := Real.sin_eq_zero_iff.mp hsin0
        obtain ⟨k, hk⟩ := hpi
        have h1 : (2 : ℝ) / (d : ℝ) = (k : ℝ) := by
          apply mul_left_cancel₀ (ne_of_gt hpi_pos)
          rw [mul_comm Real.pi (k : ℝ), hk]
          ring
        have hgt0 : 0 < (2 : ℝ) / (d : ℝ) := by positivity
        have hlt1 : (2 : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_rpos).mpr (by exact_mod_cast (by omega : 2 < d))
        have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
        have hk1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (1 : ℝ))
        omega
      exact lt_of_le_of_ne (Real.cos_le_one _) hne
    have hq_diff_pos : 0 < (q ⟨0, hd_pos⟩ - q ⟨1, by omega⟩) ^ 2 := by
      apply sq_pos_of_ne_zero
      dsimp only [q]
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one, Nat.cast_one]
      have hnum : t * (1 - Real.cos (2 * Real.pi * 1 / (d : ℝ))) > 0 := by nlinarith
      intro h0
      have hsub : (1 + t - (1 + t * Real.cos (2 * Real.pi * 1 / (d : ℝ)))) / denom = 0 := by
        simpa only [sub_div, mul_one] using h0
      have := (div_eq_zero_iff.mp hsub).resolve_right (ne_of_gt hdenom_pos)
      linarith
    have hlist_ge : (q ⟨0, hd_pos⟩ - q ⟨1, by omega⟩) ^ 2 ≤
        ((paperLayers d hd2 l0).pairs.map fun e => (q e.1 - q e.2) ^ 2).sum := by
      exact List.single_le_sum (fun r hr => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _) _ (List.mem_map.mpr ⟨_, he0_mem, rfl⟩)
    apply mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
    refine Finset.sum_pos' ?_ ⟨l0, Finset.mem_univ _, hq_diff_pos.trans_le hlist_ge⟩
    intro l _
    apply List.sum_nonneg
    intro r hr
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
    exact sq_nonneg _
  have hε_le : ε ≤ 2 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 2 := by
    have hpair_bound : ∀ (l : Fin (paperLayerCount d)) (e : Fin d × Fin d),
        e ∈ (paperLayers d hd2 l).pairs →
        (q e.1 - q e.2) ^ 2 ≤ 4 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 3 := by
      intro l e he
      unfold paperLayers at he
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp he
      have hdiff_cos : |Real.cos (2 * Real.pi * (((2 * m + l.val) % d : ℕ) : ℝ) / (d : ℝ)) -
          Real.cos (2 * Real.pi * (((2 * m + l.val + 1) % d : ℕ) : ℝ) / (d : ℝ))| ≤ 2 * Real.pi / (d : ℝ) := by
        set a := (2 * m + l.val) % d
        have ha : a < d := Nat.mod_lt _ hd_pos
        have hb : (2 * m + l.val + 1) % d = (a + 1) % d := by
          exact (Nat.mod_add_mod _ _ _).symm
        rw [hb]
        by_cases hwrap : a + 1 < d
        · rw [Nat.mod_eq_of_lt hwrap]
          calc _ ≤ |2 * Real.pi * (a : ℝ) / (d : ℝ) - 2 * Real.pi * ((a + 1 : ℕ) : ℝ) / (d : ℝ)| :=
                abs_cos_sub_cos_le_abs _ _
            _ = 2 * Real.pi / (d : ℝ) := by
                have h1 : 2 * Real.pi * (a : ℝ) / (d : ℝ) - 2 * Real.pi * ((a + 1 : ℕ) : ℝ) / (d : ℝ) =
                    -(2 * Real.pi / (d : ℝ)) := by push_cast; ring
                rw [h1, abs_neg, abs_of_pos (by positivity)]
        · have ha_eq : a = d - 1 := by omega
          have hmod0 : (a + 1) % d = 0 := by rw [show a + 1 = d by omega, Nat.mod_self]
          rw [hmod0, Nat.cast_zero, mul_zero, zero_div]
          have hcos0 : Real.cos 0 = Real.cos (2 * Real.pi * (d : ℝ) / (d : ℝ)) := by
            rw [mul_div_cancel_right₀ _ (ne_of_gt hd_rpos), Real.cos_two_pi, Real.cos_zero]
          rw [hcos0]
          calc _ ≤ |2 * Real.pi * (a : ℝ) / (d : ℝ) - 2 * Real.pi * (d : ℝ) / (d : ℝ)| :=
                abs_cos_sub_cos_le_abs _ _
            _ = 2 * Real.pi / (d : ℝ) := by
                have had : (a : ℝ) - (d : ℝ) = -1 := by
                  have : (a : ℝ) + 1 = (d : ℝ) := by exact_mod_cast (by omega : a + 1 = d)
                  linarith
                have h1 : 2 * Real.pi * (a : ℝ) / (d : ℝ) - 2 * Real.pi * (d : ℝ) / (d : ℝ) =
                    -(2 * Real.pi / (d : ℝ)) := by
                  have : 2 * Real.pi * (a : ℝ) / (d : ℝ) - 2 * Real.pi * (d : ℝ) / (d : ℝ) =
                      2 * Real.pi * ((a : ℝ) - (d : ℝ)) / (d : ℝ) := by ring
                  rw [this, had]; ring
                rw [h1, abs_neg, abs_of_pos (by positivity)]
      have hq_abs : |q ⟨(2 * m + l.val) % d, Nat.mod_lt _ hd_pos⟩ -
          q ⟨(2 * m + l.val + 1) % d, Nat.mod_lt _ hd_pos⟩| ≤
          t * (2 * Real.pi / (d : ℝ)) / denom := by
        dsimp only [q]
        rw [← sub_div, abs_div, abs_of_pos hdenom_pos]
        have hnum : (1 + t * Real.cos (2 * Real.pi * (((2 * m + l.val) % d : ℕ) : ℝ) / (d : ℝ))) -
            (1 + t * Real.cos (2 * Real.pi * (((2 * m + l.val + 1) % d : ℕ) : ℝ) / (d : ℝ))) =
            t * (Real.cos (2 * Real.pi * (((2 * m + l.val) % d : ℕ) : ℝ) / (d : ℝ)) -
                 Real.cos (2 * Real.pi * (((2 * m + l.val + 1) % d : ℕ) : ℝ) / (d : ℝ))) := by ring
        rw [hnum, abs_mul, abs_of_pos ht_pos]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_cos (le_of_lt ht_pos))
          (le_of_lt hdenom_pos)
      have hsq1 : (q ⟨(2 * m + l.val) % d, Nat.mod_lt _ hd_pos⟩ -
          q ⟨(2 * m + l.val + 1) % d, Nat.mod_lt _ hd_pos⟩) ^ 2 ≤
          (t * (2 * Real.pi / (d : ℝ)) / denom) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hq_abs 2
      have hdenom_ge : (d : ℝ) ≤ denom ^ 2 := by rw [hdenom_sq]; nlinarith [sq_nonneg t]
      calc _ ≤ (t * (2 * Real.pi / (d : ℝ)) / denom) ^ 2 := hsq1
        _ = (4 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 2) / denom ^ 2 := by ring
        _ ≤ (4 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 2) / (d : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hd_rpos hdenom_ge
        _ = 4 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 3 := by ring
    have hlayer_le : ∀ l : Fin (paperLayerCount d),
        ((paperLayers d hd2 l).pairs.map fun e => (q e.1 - q e.2) ^ 2).sum ≤
        ((d / 2 : ℕ) : ℝ) * (4 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 3) := by
      intro l
      have hlen : (paperLayers d hd2 l).pairs.length = d / 2 := by simp [paperLayers]
      have hle := List.sum_le_length_nsmul ((paperLayers d hd2 l).pairs.map fun e => (q e.1 - q e.2) ^ 2)
        (4 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 3) (fun r hr => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr; exact hpair_bound l e he)
      simpa [hlen, nsmul_eq_mul] using hle
    have hcount2 : paperLayerCount d = 2 := by unfold paperLayerCount; split_ifs <;> omega
    have h2div : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.mul_div_le d 2
    calc ε = (1 / 2 : ℝ) * ∑ l : Fin (paperLayerCount d),
              ((paperLayers d hd2 l).pairs.map fun e => (q e.1 - q e.2) ^ 2).sum := rfl
      _ ≤ (1 / 2 : ℝ) * ∑ _l : Fin (paperLayerCount d),
            ((d / 2 : ℕ) : ℝ) * (4 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hlayer_le l) (by norm_num)
      _ = (1 / 2 : ℝ) * ((2 : ℝ) * ((d / 2 : ℕ) : ℝ)) * (4 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcount2, nsmul_eq_mul]
          push_cast; ring
      _ ≤ (1 / 2 : ℝ) * (d : ℝ) * (4 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 3) := by gcongr
      _ = 2 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 2 := by field_simp [ne_of_gt hd_rpos]; ring
  have hε_lt : ε < ε₀ := by
    have hsq : t ^ 2 ≤ (ε₀ / 2) * (d : ℝ) ^ 2 / (4 * Real.pi ^ 2) := by
      have h1 := pow_le_pow_left₀ (le_of_lt ht_pos) ht_le_eps 2
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
      rwa [show (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 by ring] at h1
    have hmul : 2 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 2 ≤ ε₀ / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2 / (d : ℝ) ^ 2)
      have hsimp : (2 * Real.pi ^ 2 / (d : ℝ) ^ 2) * ((ε₀ / 2) * (d : ℝ) ^ 2 / (4 * Real.pi ^ 2)) = ε₀ / 4 := by
        field_simp [ne_of_gt hd_rpos, ne_of_gt hpi_pos]
      linarith [show (2 * Real.pi ^ 2 / (d : ℝ) ^ 2) * t ^ 2 = 2 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 2 by ring]
    linarith
  refine ⟨EuclideanSpace ℂ (Fin d), EuclideanSpace ℂ (Fin d), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, S, ε, hε_pos, hε_lt, hscore, ?_⟩
  intro H'_A H'_B _ _ _ _ _ _ V_A V_B ξ hξ
  have hlow := extractionError_sq_ge_of_diagState_maxEnt hd_pos (fun i => (hq_pos i).le)
    hq_sum_sq V_A V_B hξ
  have habs_sum : (∑ i : Fin d, q i) / Real.sqrt (d : ℝ) = 1 / Real.sqrt (1 + t ^ 2 / 2) := by
    rw [hq_sum]
    dsimp only [denom]
    rw [Real.sqrt_mul (le_of_lt hd_rpos)]
    have hsqd : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_rpos)
    have hsq1 : Real.sqrt (1 + t ^ 2 / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    field_simp [hsqd, hsq1]
    rw [Real.sq_sqrt (le_of_lt hd_rpos)]
  rw [mul_div_assoc, habs_sum] at hlow
  -- Show `t ^ 2 / 4 ≤ 2 * (1 - 1 / u)` where `u = √(1 + t²/2)`!
  set u := Real.sqrt (1 + t ^ 2 / 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = 1 + t ^ 2 / 2 := Real.sq_sqrt (by positivity)
  have hu_le : u ≤ 3 / 2 := by
    have h1 : u ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [hu_sq]; nlinarith
    nlinarith
  have hu_prod : u * (u + 1) ≤ 4 := by nlinarith
  have hrat : 2 * (1 - 1 / u) = t ^ 2 / (u * (u + 1)) := by
    have hne1 : u ≠ 0 := ne_of_gt hu_pos
    have hne2 : u + 1 ≠ 0 := by linarith
    field_simp [hne1, hne2]
    nlinarith [hu_sq]
  have herr_ge_t2 : t / 2 ≤ extractionError (maxEntCoeff d) S.psi V_A V_B ξ := by
    have hsq : (t / 2) ^ 2 ≤ extractionError (maxEntCoeff d) S.psi V_A V_B ξ ^ 2 := by
      calc (t / 2) ^ 2 = t ^ 2 / 4 := by ring
        _ ≤ t ^ 2 / (u * (u + 1)) := div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hu_prod
        _ = 2 * (1 - 1 / u) := hrat.symm
        _ ≤ extractionError (maxEntCoeff d) S.psi V_A V_B ξ ^ 2 := by
          rw [mul_sub, mul_one]; exact hlow
    have hnn : 0 ≤ extractionError (maxEntCoeff d) S.psi V_A V_B ξ := Real.sqrt_nonneg _
    nlinarith only [hsq, ht_pos, hnn]
  have hrate : (d : ℝ) * Real.sqrt ε / (2 * Real.sqrt 2 * Real.pi) ≤ t / 2 := by
    have hsq_eps : Real.sqrt ε ≤ Real.sqrt 2 * Real.pi * t / (d : ℝ) := by
      have hrew : 2 * Real.pi ^ 2 * t ^ 2 / (d : ℝ) ^ 2 = (Real.sqrt 2 * Real.pi * t / (d : ℝ)) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      calc Real.sqrt ε ≤ Real.sqrt ((Real.sqrt 2 * Real.pi * t / (d : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt (hrew ▸ hε_le)
        _ = Real.sqrt 2 * Real.pi * t / (d : ℝ) := Real.sqrt_sq (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hsq_eps (le_of_lt hd_rpos)
    rw [mul_div_cancel₀ _ (ne_of_gt hd_rpos)] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2 * Real.pi)
    have hsimp : Real.sqrt 2 * Real.pi * t / (2 * Real.sqrt 2 * Real.pi) = t / 2 := by
      have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hsq2, ne_of_gt hpi_pos]
    exact hdiv.trans_eq hsimp
  exact le_trans hrate herr_ge_t2

end Part2

end ColadangeloCHSHNoCross
