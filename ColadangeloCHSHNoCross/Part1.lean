/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Part1Augment
public import ColadangeloCHSHNoCross.FiniteModels

set_option autoImplicit false

/-!
# Part 1: Spectral Cuts, Divisibility, Packet Extraction, and Disconnected Obstruction

Completes Section 2 of the proof and establishes `theorem1_max_and_robust_selftesting`:
1. Exact spectral-cut divisibility bound (equation (3)):
   `∑'_{k, ¬ (d ∣ k + 1)} (s_0 k - s_0 (k + 1))² ≤ 2 B ≤ 160 ε` on connected layer graphs.
2. Packet-averaging variance bound `‖s_0 - w‖_{ℓ²} ≤ √80 * d * √ε`, truncation to packets
   meeting the Schmidt support of `S.psi`, and eigenvalue comparison `‖s - s_0‖_{ℓ²} ≤ h ≤ 2 √ε`.
3. Explicit local isometries `V_A, V_B` into `PiLp 2 (fun _ : Fin d => WithLp 2 (H_A × H_A))`
   and `PiLp 2 (fun _ : Fin d => WithLp 2 (H_B × H_B))` (the `d`-dimensional extracted register
   tensored with the auxiliary spaces `WithLp 2 (H_A × H_A)` and `WithLp 2 (H_B × H_B)`) and
   unit auxiliary state `ξ` achieving `extractionError ≤ 24 * d * √ε`.
4. Disconnected layer-graph counterexample achieving `scoreG = L` on a connected component
   of size `1 ≤ m < d` with `extractionError ≠ 0` for all local extractions of `Φ_d`.
-/

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

universe uA uB uA' uB'

/-! ### 1. Orthogonal Series, `ℓ²` Triangle Inequality, and Schmidt Packet Isometry -/

section RealL2

private lemma summable_mul_of_sq {a b : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2) (hb : Summable fun k => (b k) ^ 2) :
    Summable fun k => |a k * b k| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
    ((ha.add hb).div_const 2)
  rw [abs_mul]
  nlinarith [sq_nonneg (|a k| - |b k|), sq_abs (a k), sq_abs (b k)]

private lemma tsum_mul_le_sqrt_mul_sqrt {a b : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2) (hb : Summable fun k => (b k) ^ 2) :
    ∑' k, a k * b k ≤ Real.sqrt (∑' k, (a k) ^ 2) * Real.sqrt (∑' k, (b k) ^ 2) := by
  have hab : Summable fun k => a k * b k := (summable_mul_of_sq ha hb).of_abs
  set A := Real.sqrt (∑' k, (a k) ^ 2)
  set B := Real.sqrt (∑' k, (b k) ^ 2)
  have hA2 : A ^ 2 = ∑' k, (a k) ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
  have hB2 : B ^ 2 = ∑' k, (b k) ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
  have hle_t : ∀ t : ℝ, 0 < t →
      ∑' k, a k * b k ≤ (t / 2) * (∑' k, (a k) ^ 2) + (1 / (2 * t)) * (∑' k, (b k) ^ 2) := by
    intro t ht
    have hpt : ∀ k, a k * b k ≤ (t / 2) * (a k) ^ 2 + (1 / (2 * t)) * (b k) ^ 2 := by
      intro k
      have hsq : 0 ≤ (t * a k - b k) ^ 2 := sq_nonneg _
      have hmul : 2 * t * (a k * b k) ≤ t ^ 2 * (a k) ^ 2 + (b k) ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * t)
      have hne : (2 * t : ℝ) ≠ 0 := by positivity
      calc a k * b k = (2 * t * (a k * b k)) / (2 * t) := by field_simp [hne]
        _ ≤ (t ^ 2 * (a k) ^ 2 + (b k) ^ 2) / (2 * t) := hdiv
        _ = (t / 2) * (a k) ^ 2 + (1 / (2 * t)) * (b k) ^ 2 := by field_simp [hne]
    calc ∑' k, a k * b k
        ≤ ∑' k, ((t / 2) * (a k) ^ 2 + (1 / (2 * t)) * (b k) ^ 2) :=
            hab.tsum_le_tsum hpt ((ha.mul_left _).add (hb.mul_left _))
      _ = (t / 2) * (∑' k, (a k) ^ 2) + (1 / (2 * t)) * (∑' k, (b k) ^ 2) := by
            rw [Summable.tsum_add (ha.mul_left _) (hb.mul_left _), tsum_mul_left, tsum_mul_left]
  by_cases hA0 : A = 0
  · have ha0 : ∀ k, a k = 0 := by
      have hsum0 : ∑' k, (a k) ^ 2 = 0 := by rw [← hA2, hA0]; norm_num
      intro k
      have hle : (a k) ^ 2 ≤ ∑' j, (a j) ^ 2 :=
        ha.le_tsum k (fun _ _ => sq_nonneg _)
      exact sq_eq_zero_iff.mp (le_antisymm (hsum0 ▸ hle) (sq_nonneg _))
    simp [ha0, hA0]
  by_cases hB0 : B = 0
  · have hb0 : ∀ k, b k = 0 := by
      have hsum0 : ∑' k, (b k) ^ 2 = 0 := by rw [← hB2, hB0]; norm_num
      intro k
      have hle : (b k) ^ 2 ≤ ∑' j, (b j) ^ 2 :=
        hb.le_tsum k (fun _ _ => sq_nonneg _)
      exact sq_eq_zero_iff.mp (le_antisymm (hsum0 ▸ hle) (sq_nonneg _))
    simp [hb0, hB0]
  have hApos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
  have hBpos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
  have h := hle_t (B / A) (div_pos hBpos hApos)
  rw [← hA2, ← hB2] at h
  have hEq : (B / A / 2) * A ^ 2 + (1 / (2 * (B / A))) * B ^ 2 = A * B := by
    field_simp [hA0, hB0]; ring
  linarith

private lemma l2_sqrt_add_le {a b : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2) (hb : Summable fun k => (b k) ^ 2) :
    Summable (fun k => (a k + b k) ^ 2) ∧
    Real.sqrt (∑' k, (a k + b k) ^ 2) ≤
      Real.sqrt (∑' k, (a k) ^ 2) + Real.sqrt (∑' k, (b k) ^ 2) := by
  have hab : Summable fun k => a k * b k := (summable_mul_of_sq ha hb).of_abs
  have hfun : (fun k => (a k + b k) ^ 2) = fun k => (a k) ^ 2 + 2 * (a k * b k) + (b k) ^ 2 := by
    ext k; ring
  have hsum : Summable fun k => (a k + b k) ^ 2 := by
    rw [hfun]; exact (ha.add (hab.mul_left 2)).add hb
  refine ⟨hsum, ?_⟩
  have hexp : ∑' k, (a k + b k) ^ 2 =
      (∑' k, (a k) ^ 2) + 2 * (∑' k, a k * b k) + (∑' k, (b k) ^ 2) := by
    rw [hfun, Summable.tsum_add (ha.add (hab.mul_left 2)) hb,
        Summable.tsum_add ha (hab.mul_left 2), tsum_mul_left]
  have hcs := tsum_mul_le_sqrt_mul_sqrt ha hb
  have hsq : ∑' k, (a k + b k) ^ 2 ≤
      (Real.sqrt (∑' k, (a k) ^ 2) + Real.sqrt (∑' k, (b k) ^ 2)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
    linarith
  calc Real.sqrt (∑' k, (a k + b k) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑' k, (a k) ^ 2) + Real.sqrt (∑' k, (b k) ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑' k, (a k) ^ 2) + Real.sqrt (∑' k, (b k) ^ 2) :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma l2_normalize_dist_le_two_mul {a b : ℕ → ℝ}
    (ha : Summable fun k => (a k) ^ 2) (hb : Summable fun k => (b k) ^ 2)
    (ha1 : ∑' k, (a k) ^ 2 = 1) (hb_pos : 0 < ∑' k, (b k) ^ 2) :
    let Z := Real.sqrt (∑' k, (b k) ^ 2)
    Summable (fun k => (a k - b k / Z) ^ 2) ∧
    Real.sqrt (∑' k, (a k - b k / Z) ^ 2) ≤ 2 * Real.sqrt (∑' k, (a k - b k) ^ 2) := by
  intro Z
  have hZpos : 0 < Z := Real.sqrt_pos.mpr hb_pos
  have hZ2 : Z ^ 2 = ∑' k, (b k) ^ 2 := Real.sq_sqrt (le_of_lt hb_pos)
  have hneg_b : Summable fun k => (-b k) ^ 2 := by simpa using hb
  have hab_diff : Summable fun k => (a k - b k) ^ 2 := by
    have := (l2_sqrt_add_le ha hneg_b).1
    simpa [sub_eq_add_neg] using this
  have hbb' : Summable fun k => (b k - b k / Z) ^ 2 := by
    have hfun : (fun k => (b k - b k / Z) ^ 2) = fun k => (1 - 1 / Z) ^ 2 * (b k) ^ 2 := by
      ext k; ring
    rw [hfun]; exact hb.mul_left _
  have htri := l2_sqrt_add_le hab_diff hbb'
  have hsplit : (fun k => (a k - b k / Z) ^ 2) = fun k => ((a k - b k) + (b k - b k / Z)) ^ 2 := by
    ext k; ring
  rw [hsplit]
  refine ⟨htri.1, ?_⟩
  have hbb'_val : Real.sqrt (∑' k, (b k - b k / Z) ^ 2) = |Z - 1| := by
    have hfun : (fun k => (b k - b k / Z) ^ 2) = fun k => (1 - 1 / Z) ^ 2 * (b k) ^ 2 := by
      ext k; ring
    rw [hfun, tsum_mul_left, ← hZ2]
    have heq : (1 - 1 / Z) ^ 2 * Z ^ 2 = (Z - 1) ^ 2 := by
      field_simp [ne_of_gt hZpos]
    rw [heq, Real.sqrt_sq_eq_abs]
  have hZ1_le : |Z - 1| ≤ Real.sqrt (∑' k, (a k - b k) ^ 2) := by
    have hcs := tsum_mul_le_sqrt_mul_sqrt ha hb
    rw [ha1, Real.sqrt_one, one_mul] at hcs
    have hab : Summable fun k => a k * b k := (summable_mul_of_sq ha hb).of_abs
    have hfun : (fun k => (a k - b k) ^ 2) = fun k => (a k) ^ 2 - 2 * (a k * b k) + (b k) ^ 2 := by
      ext k; ring
    have hexp : ∑' k, (a k - b k) ^ 2 = 1 + Z ^ 2 - 2 * (∑' k, a k * b k) := by
      rw [hfun, Summable.tsum_add (ha.sub (hab.mul_left 2)) hb,
          Summable.tsum_sub ha (hab.mul_left 2), tsum_mul_left, ha1, ← hZ2]
      ring
    have hsq : (Z - 1) ^ 2 ≤ ∑' k, (a k - b k) ^ 2 := by rw [hexp]; nlinarith
    calc |Z - 1| = Real.sqrt ((Z - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∑' k, (a k - b k) ^ 2) := Real.sqrt_le_sqrt hsq
  linarith [htri.2, hbb'_val, hZ1_le]

end RealL2

section OrthoSeries

variable {H : Type uA} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


lemma inl2_inner (x y : H) : ⟪inl2 x, inl2 y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [WithLp.prod_inner_apply]; simp [inl2_apply]

private lemma inr2_inner (x y : H) : ⟪inr2 x, inr2 y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [WithLp.prod_inner_apply]; simp [inr2_apply]

private lemma inl2_inr2_inner (x y : H) : ⟪inl2 x, inr2 y⟫_ℂ = 0 := by
  rw [WithLp.prod_inner_apply]; simp [inl2_apply, inr2_apply]

private lemma inr2_inl2_inner (x y : H) : ⟪inr2 x, inl2 y⟫_ℂ = 0 := by
  rw [WithLp.prod_inner_apply]; simp [inl2_apply, inr2_apply]

lemma inl2_norm (x : H) : ‖inl2 x‖ = ‖x‖ := by
  have h : ‖inl2 x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
    simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, inl2_apply]
  nlinarith [norm_nonneg (inl2 x), norm_nonneg x]

private lemma inr2_norm (x : H) : ‖inr2 x‖ = ‖x‖ := by
  have h : ‖inr2 x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
    simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, inr2_apply]
  nlinarith [norm_nonneg (inr2 x), norm_nonneg x]

private lemma norm_sq_sum_ortho {ι : Type*} (F : Finset ι) (u : ι → H)
    (horth : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℂ = 0) :
    ‖∑ i ∈ F, u i‖ ^ 2 = ∑ i ∈ F, ‖u i‖ ^ 2 := by
  have h1 : ⟪∑ i ∈ F, u i, ∑ j ∈ F, u j⟫_ℂ = ∑ i ∈ F, ⟪u i, u i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j _ hji; exact horth i j hji.symm
    · intro h; exact absurd hi h
  have hre := congrArg Complex.re h1
  rw [Complex.re_sum] at hre
  have hself : ∀ x : H, (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := fun x => by
    rw [inner_self_eq_norm_sq_to_K, sq, sq]; simp
  simpa only [hself] using hre

private lemma bessel_sum_range_le {e : ℕ → H}
    (hnorm : ∀ k, ‖e k‖ ≤ 1)
    (horth : ∀ j k, j ≠ k → ⟪e j, e k⟫_ℂ = 0)
    (x : H) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖⟪e k, x⟫_ℂ‖ ^ 2 * ‖e k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let p := ∑ k ∈ Finset.range n, ⟪e k, x⟫_ℂ • e k
  have hp_norm : ‖p‖ ^ 2 = ∑ k ∈ Finset.range n, ‖⟪e k, x⟫_ℂ‖ ^ 2 * ‖e k‖ ^ 2 := by
    have h := norm_sq_sum_ortho (Finset.range n) (fun k => ⟪e k, x⟫_ℂ • e k) (fun j k hjk => by
      simp [inner_smul_left, inner_smul_right, horth j k hjk])
    simpa [p, norm_smul, mul_pow] using h
  have hcross : ⟪p, x⟫_ℂ = ∑ k ∈ Finset.range n, ((‖⟪e k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [p, sum_inner, inner_smul_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hp_self : ‖p‖ ^ 2 ≤ (⟪p, x⟫_ℂ).re := by
    rw [hp_norm, hcross, Complex.re_sum]
    simp only [Complex.ofReal_re]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk : ‖e k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (e k), hnorm k]
    nlinarith [sq_nonneg ‖⟪e k, x⟫_ℂ‖]
  have hsub : 0 ≤ ‖x - p‖ ^ 2 := sq_nonneg _
  have hexp : ‖x - p‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪p, x⟫_ℂ).re + ‖p‖ ^ 2 := by
    have h1 : ⟪x - p, x - p⟫_ℂ = ⟪x, x⟫_ℂ - ⟪x, p⟫_ℂ - ⟪p, x⟫_ℂ + ⟪p, p⟫_ℂ := by
      simp only [inner_sub_left, inner_sub_right]; ring
    have hsym : (⟪x, p⟫_ℂ).re = (⟪p, x⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
    have hre := congrArg Complex.re h1
    have hself : ∀ v : H, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
      rw [inner_self_eq_norm_sq_to_K, sq, sq]; simp
    simp only [Complex.add_re, Complex.sub_re, hself, hsym] at hre
    linarith
  linarith

lemma hasSum_ortho_of_summable_sq {u : ℕ → H}
    (horth : ∀ j k, j ≠ k → ⟪u j, u k⟫_ℂ = 0)
    (hsumm : Summable fun k => ‖u k‖ ^ 2) :
    ∃ v : H, HasSum u v ∧ ‖v‖ ^ 2 = ∑' k, ‖u k‖ ^ 2 := by
  have hcr : CauchySeq (fun n => ∑ k ∈ Finset.range n, ‖u k‖ ^ 2) :=
    hsumm.hasSum.tendsto_sum_nat.cauchySeq
  have hdiff_norm : ∀ a b, a ≤ b →
      ‖(∑ k ∈ Finset.range b, u k) - (∑ k ∈ Finset.range a, u k)‖ ^ 2 =
        (∑ k ∈ Finset.range b, ‖u k‖ ^ 2) - (∑ k ∈ Finset.range a, ‖u k‖ ^ 2) := by
    intro a b hab
    have h1 : (∑ k ∈ Finset.range b, u k) - (∑ k ∈ Finset.range a, u k) =
        ∑ k ∈ Finset.Ico a b, u k := by
      rw [sub_eq_iff_eq_add, add_comm, Finset.sum_range_add_sum_Ico _ hab]
    have h2 : (∑ k ∈ Finset.range b, ‖u k‖ ^ 2) - (∑ k ∈ Finset.range a, ‖u k‖ ^ 2) =
        ∑ k ∈ Finset.Ico a b, ‖u k‖ ^ 2 := by
      rw [sub_eq_iff_eq_add, add_comm, Finset.sum_range_add_sum_Ico _ hab]
    rw [h1, h2]
    exact norm_sq_sum_ortho (Finset.Ico a b) u horth
  have hcauchy : CauchySeq (fun n => ∑ k ∈ Finset.range n, u k) := by
    rw [Metric.cauchySeq_iff] at hcr ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcr (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hlt_ab : ∀ a b, N ≤ a → N ≤ b → a ≤ b →
        dist (∑ k ∈ Finset.range b, u k) (∑ k ∈ Finset.range a, u k) < ε := by
      intro a b ha hb hab
      rw [dist_eq_norm]
      have hd := hN b hb a ha
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ => sq_nonneg _))] at hd
      have hsq : ‖(∑ k ∈ Finset.range b, u k) - (∑ k ∈ Finset.range a, u k)‖ ^ 2 < ε ^ 2 := by
        rw [hdiff_norm a b hab]; exact hd
      nlinarith [norm_nonneg ((∑ k ∈ Finset.range b, u k) - (∑ k ∈ Finset.range a, u k))]
    rcases le_total m n with hmn | hnm
    · rw [dist_comm]; exact hlt_ab m n hm hn hmn
    · exact hlt_ab n m hn hm hnm
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_norm : ‖v‖ ^ 2 = ∑' k, ‖u k‖ ^ 2 := by
    have ht1 : Filter.Tendsto (fun n => ‖∑ k ∈ Finset.range n, u k‖ ^ 2) Filter.atTop (nhds (‖v‖ ^ 2)) :=
      (hv.norm).pow 2
    have hfun : (fun n => ‖∑ k ∈ Finset.range n, u k‖ ^ 2) = fun n => ∑ k ∈ Finset.range n, ‖u k‖ ^ 2 :=
      funext fun n => norm_sq_sum_ortho (Finset.range n) u horth
    rw [hfun] at ht1
    exact tendsto_nhds_unique ht1 hsumm.hasSum.tendsto_sum_nat
  have hhas : HasSum u v := by
    change Filter.Tendsto (fun F : Finset ℕ => ∑ k ∈ F, u k) Filter.atTop (nhds v)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht_real := hsumm.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at ht_real hv
    obtain ⟨N₁, hN₁⟩ := ht_real ((ε / 2) ^ 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hv (ε / 2) (by positivity)
    let N := max N₁ N₂
    refine ⟨Finset.range N, fun F hF => ?_⟩
    have hdiff_F : (∑ k ∈ F, u k) - (∑ k ∈ Finset.range N, u k) = ∑ k ∈ F \ Finset.range N, u k := by
      rw [sub_eq_iff_eq_add, Finset.sum_sdiff hF]
    have hnorm_diff : ‖∑ k ∈ F \ Finset.range N, u k‖ < ε / 2 := by
      have hsq : ‖∑ k ∈ F \ Finset.range N, u k‖ ^ 2 < (ε / 2) ^ 2 := by
        rw [norm_sq_sum_ortho (F \ Finset.range N) u horth]
        have hle_tsum : ∑ k ∈ F, ‖u k‖ ^ 2 ≤ ∑' k, ‖u k‖ ^ 2 :=
          hsumm.sum_le_tsum F (fun _ _ => sq_nonneg _)
        have hsdiff : ∑ k ∈ F \ Finset.range N, ‖u k‖ ^ 2 =
            (∑ k ∈ F, ‖u k‖ ^ 2) - (∑ k ∈ Finset.range N, ‖u k‖ ^ 2) := by
          rw [eq_sub_iff_add_eq, Finset.sum_sdiff hF]
        have h1 := hN₁ N (le_max_left _ _)
        rw [Real.dist_eq, abs_lt] at h1
        linarith
      nlinarith [norm_nonneg (∑ k ∈ F \ Finset.range N, u k)]
    have h2 : ‖(∑ k ∈ Finset.range N, u k) - v‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₂ N (le_max_right _ _)
    rw [dist_eq_norm]
    have hsplit : (∑ k ∈ F, u k) - v =
        ((∑ k ∈ F, u k) - (∑ k ∈ Finset.range N, u k)) + ((∑ k ∈ Finset.range N, u k) - v) := by
      abel
    rw [hsplit, hdiff_F]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  exact ⟨v, hhas, hv_norm⟩

/-- Build the packet-splitting linear isometry `V : H →ₗᵢ[ℂ] PiLp 2 (Fin d → WithLp 2 (H × H))`
mapping each Schmidt vector `e (d * m + r)` (`s (d * m + r) > 0`) to `|r⟩ ⊗ inl2 (e (d * m))`,
and sending `(span e)⊥` isometrically to `|0⟩ ⊗ inr2 y`. -/
def schmidtPacketIsometry {d : ℕ} (hd : 0 < d) {s : ℕ → ℝ}
    (hs_nn : ∀ k, 0 ≤ s k) (hs_anti : Antitone s)
    {e : ℕ → H}
    (he_zero : ∀ k, s k = 0 → e k = 0)
    (he_norm : ∀ k, 0 < s k → ‖e k‖ = 1)
    (he_orth : ∀ j k, j ≠ k → ⟪e j, e k⟫_ℂ = 0) :
    { V : H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => WithLp 2 (H × H)) //
      (∀ (m : ℕ) (r : Fin d), 0 < s (d * m + r.val) →
        V (e (d * m + r.val)) = WithLp.toLp 2 (Pi.single r (inl2 (e (d * m))))) ∧
      (∀ (r : Fin d) (x : H), (∀ k, ⟪e k, x⟫_ℂ = 0) →
        (V x).ofLp r = if r.val = 0 then inr2 x else 0) ∧
      (∀ (r : Fin d) (x : H),
        HasSum (fun m => ⟪e (d * m + r.val), x⟫_ℂ • e (d * m)) ((V x).ofLp r).ofLp.1) ∧
      (∀ (r : Fin d) (x : H),
        (∀ y, (∀ k, ⟪e k, y⟫_ℂ = 0) → ⟪y, x⟫_ℂ = 0) →
        ((V x).ofLp r).ofLp.2 = 0) } := by
  have he_le1 : ∀ k, ‖e k‖ ≤ 1 := fun k => by
    by_cases h0 : s k = 0
    · rw [he_zero k h0, norm_zero]; exact zero_le_one
    · rw [he_norm k (lt_of_le_of_ne (hs_nn k) (Ne.symm h0))]
  have hnorm_sq_eq : ∀ k (x : H), ‖⟪e k, x⟫_ℂ • e k‖ ^ 2 = ‖⟪e k, x⟫_ℂ‖ ^ 2 * ‖e k‖ ^ 2 := fun k x => by
    rw [norm_smul, mul_pow]
  have hsumm_all : ∀ x : H, Summable fun k => ‖⟪e k, x⟫_ℂ • e k‖ ^ 2 := fun x => by
    simp_rw [hnorm_sq_eq]
    exact summable_of_sum_range_le (fun _ => by positivity) (bessel_sum_range_le he_le1 he_orth x)
  have hnorm_slot_eq : ∀ (r : Fin d) (m : ℕ) (x : H),
      ‖⟪e (d * m + r.val), x⟫_ℂ • e (d * m)‖ ^ 2 = ‖⟪e (d * m + r.val), x⟫_ℂ • e (d * m + r.val)‖ ^ 2 := by
    intro r m x
    by_cases h0 : s (d * m + r.val) = 0
    · simp [he_zero _ h0]
    · have hpos : 0 < s (d * m + r.val) := lt_of_le_of_ne (hs_nn _) (Ne.symm h0)
      have hpos0 : 0 < s (d * m) := lt_of_lt_of_le hpos (hs_anti (Nat.le_add_right _ _))
      simp [norm_smul, he_norm _ hpos, he_norm _ hpos0]
  have hsumm_slot : ∀ (r : Fin d) (x : H), Summable fun m => ‖⟪e (d * m + r.val), x⟫_ℂ • e (d * m)‖ ^ 2 := by
    intro r x
    simp_rw [hnorm_slot_eq r _ x]
    have hinj : Function.Injective (fun m : ℕ => d * m + r.val) := fun m₁ m₂ h => by
      have : d * m₁ = d * m₂ := Nat.add_right_cancel h
      exact Nat.eq_of_mul_eq_mul_left hd this
    exact (hsumm_all x).comp_injective hinj
  have hproj_ex : ∀ x : H, ∃ p : H, HasSum (fun k => ⟪e k, x⟫_ℂ • e k) p ∧
      ‖p‖ ^ 2 = ∑' k, ‖⟪e k, x⟫_ℂ • e k‖ ^ 2 := fun x =>
    hasSum_ortho_of_summable_sq (fun j k hjk => by simp [inner_smul_left, inner_smul_right, he_orth j k hjk])
      (hsumm_all x)
  have hslot_ex : ∀ (r : Fin d) (x : H), ∃ a : H, HasSum (fun m => ⟪e (d * m + r.val), x⟫_ℂ • e (d * m)) a ∧
      ‖a‖ ^ 2 = ∑' m, ‖⟪e (d * m + r.val), x⟫_ℂ • e (d * m)‖ ^ 2 := fun r x =>
    hasSum_ortho_of_summable_sq (fun m₁ m₂ hne => by
      have hdm : d * m₁ ≠ d * m₂ := fun h => hne (Nat.eq_of_mul_eq_mul_left hd h)
      simp [inner_smul_left, inner_smul_right, he_orth _ _ hdm])
      (hsumm_slot r x)
  let P : H → H := fun x => Classical.choose (hproj_ex x)
  let A : Fin d → H → H := fun r x => Classical.choose (hslot_ex r x)
  have hP_has : ∀ x, HasSum (fun k => ⟪e k, x⟫_ℂ • e k) (P x) := fun x => (Classical.choose_spec (hproj_ex x)).1
  have hP_norm : ∀ x, ‖P x‖ ^ 2 = ∑' k, ‖⟪e k, x⟫_ℂ • e k‖ ^ 2 := fun x => (Classical.choose_spec (hproj_ex x)).2
  have hA_has : ∀ r x, HasSum (fun m => ⟪e (d * m + r.val), x⟫_ℂ • e (d * m)) (A r x) :=
    fun r x => (Classical.choose_spec (hslot_ex r x)).1
  have hA_norm : ∀ r x, ‖A r x‖ ^ 2 = ∑' m, ‖⟪e (d * m + r.val), x⟫_ℂ • e (d * m)‖ ^ 2 :=
    fun r x => (Classical.choose_spec (hslot_ex r x)).2
  -- Orthogonality of `x - P x` to every `e k` and to `P x`!
  have hP_orth_e : ∀ (x : H) (k : ℕ), ⟪e k, x - P x⟫_ℂ = 0 := by
    intro x k
    have hinner : HasSum (fun j => ⟪e k, ⟪e j, x⟫_ℂ • e j⟫_ℂ) ⟪e k, P x⟫_ℂ :=
      (hP_has x).map (innerSL ℂ (e k)) (innerSL ℂ (e k)).continuous
    have hsingle : HasSum (fun j => ⟪e k, ⟪e j, x⟫_ℂ • e j⟫_ℂ) ⟪e k, x⟫_ℂ := by
      have hterm : ∀ j, ⟪e k, ⟪e j, x⟫_ℂ • e j⟫_ℂ = if j = k then ⟪e k, x⟫_ℂ else 0 := by
        intro j
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, inner_smul_right]
          by_cases h0 : s j = 0
          · simp [he_zero j h0]
          · rw [inner_self_eq_norm_sq_to_K, he_norm j (lt_of_le_of_ne (hs_nn j) (Ne.symm h0))]
            simp
        · simp [hjk, inner_smul_right, he_orth k j (Ne.symm hjk)]
      simp_rw [hterm]
      exact hasSum_ite_eq k _
    have heq := hinner.unique hsingle
    rw [inner_sub_right, heq, sub_self]
  have hP_pyth : ∀ x : H, ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    have horth : ⟪P x, x - P x⟫_ℂ = 0 := by
      have h2 : HasSum (fun k => ⟪x - P x, ⟪e k, x⟫_ℂ • e k⟫_ℂ) ⟪x - P x, P x⟫_ℂ :=
        (hP_has x).map (innerSL ℂ (x - P x)) (innerSL ℂ (x - P x)).continuous
      have hzero : ∀ k, ⟪x - P x, ⟪e k, x⟫_ℂ • e k⟫_ℂ = 0 := fun k => by
        rw [inner_smul_right, show ⟪x - P x, e k⟫_ℂ = 0 by rw [← inner_conj_symm, hP_orth_e x k, map_zero], mul_zero]
      have h20 := h2.unique (show HasSum (fun k => ⟪x - P x, ⟪e k, x⟫_ℂ • e k⟫_ℂ) 0 by simp_rw [hzero]; exact hasSum_zero)
      rw [← inner_conj_symm, h20, map_zero]
    have hx : x = P x + (x - P x) := by abel
    have hinner : ⟪P x + (x - P x), P x + (x - P x)⟫_ℂ = ⟪P x, P x⟫_ℂ + ⟪x - P x, x - P x⟫_ℂ := by
      have hsym : ⟪x - P x, P x⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
      simp only [inner_add_left, inner_add_right, horth, hsym, add_zero, zero_add]
    rw [← hx] at hinner
    have hre := congrArg Complex.re hinner
    have hself : ∀ v : H, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
      rw [inner_self_eq_norm_sq_to_K, sq, sq]; simp
    simpa only [Complex.add_re, hself] using hre.symm
  -- Sum of `‖A r x‖²` over `r : Fin d` equals `‖P x‖²`!
  have hsum_A : ∀ x : H, ∑ r : Fin d, ‖A r x‖ ^ 2 = ‖P x‖ ^ 2 := by
    intro x
    simp_rw [hA_norm, hnorm_slot_eq, hP_norm]
    let eqv2 : Fin d × ℕ ≃ ℕ :=
      { toFun := fun p => d * p.2 + p.1.val
        invFun := fun k => (⟨k % d, Nat.mod_lt k hd⟩, k / d)
        left_inv := fun ⟨r, m⟩ => by
          ext
          · simp [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
          · simp [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt]
        right_inv := fun k => by simp [Nat.div_add_mod] }
    have hsumm2 : Summable fun p : Fin d × ℕ => ‖⟪e (eqv2 p), x⟫_ℂ • e (eqv2 p)‖ ^ 2 :=
      (hsumm_all x).comp_injective eqv2.injective
    have h2 := Equiv.tsum_eq eqv2 (fun k => ‖⟪e k, x⟫_ℂ • e k‖ ^ 2)
    rw [← h2, hsumm2.tsum_prod' (fun r => hsumm2.comp_injective (show Function.Injective (fun m : ℕ => (r, m)) from fun _ _ h => congrArg Prod.snd h)), tsum_fintype]
    rfl
  -- Linearity of `P` and `A r`
  have hP_add : ∀ x y, P (x + y) = P x + P y := fun x y =>
    (hP_has (x + y)).unique (by
      have h := (hP_has x).add (hP_has y)
      simpa [inner_add_right, add_smul] using h)
  have hP_smul : ∀ (c : ℂ) x, P (c • x) = c • P x := fun c x =>
    (hP_has (c • x)).unique (by
      have h := (hP_has x).const_smul c
      simpa [inner_smul_right, smul_smul] using h)
  have hA_add : ∀ r x y, A r (x + y) = A r x + A r y := fun r x y =>
    (hA_has r (x + y)).unique (by
      have h := (hA_has r x).add (hA_has r y)
      simpa [inner_add_right, add_smul] using h)
  have hA_smul : ∀ r (c : ℂ) x, A r (c • x) = c • A r x := fun r c x =>
    (hA_has r (c • x)).unique (by
      have h := (hA_has r x).const_smul c
      simpa [inner_smul_right, smul_smul] using h)
  let Vlin : H →ₗ[ℂ] PiLp 2 (fun _ : Fin d => WithLp 2 (H × H)) :=
    { toFun := fun x => WithLp.toLp 2 (fun r : Fin d => WithLp.toLp 2 (A r x, if r.val = 0 then x - P x else 0))
      map_add' := fun x y => by
        apply WithLp.ofLp_injective 2; ext r : 1; apply WithLp.ofLp_injective 2
        ext <;> [exact hA_add r x y; (by_cases hr : r.val = 0 <;> simp [hr, hP_add]; abel)]
      map_smul' := fun c x => by
        apply WithLp.ofLp_injective 2; ext r : 1; apply WithLp.ofLp_injective 2
        ext <;> [exact hA_smul r c x; (by_cases hr : r.val = 0 <;> simp [hr, hP_smul, smul_sub])] }
  let V : H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => WithLp 2 (H × H)) :=
    { toLinearMap := Vlin
      norm_map' := fun x => by
        have hsq : ‖Vlin x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          have hterm : ∀ r : Fin d, ‖(Vlin x).ofLp r‖ ^ 2 =
              ‖A r x‖ ^ 2 + if r.val = 0 then ‖x - P x‖ ^ 2 else 0 := fun r => by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            change ‖A r x‖ ^ 2 + ‖if r.val = 0 then x - P x else 0‖ ^ 2 = _
            by_cases hr : r.val = 0 <;> simp [hr]
          simp_rw [hterm, Finset.sum_add_distrib, hsum_A x]
          have h0 : (∑ r : Fin d, if r.val = 0 then ‖x - P x‖ ^ 2 else 0) = ‖x - P x‖ ^ 2 := by
            have heq : ∀ r : Fin d, (if r.val = 0 then ‖x - P x‖ ^ 2 else 0) =
                if r = ⟨0, hd⟩ then ‖x - P x‖ ^ 2 else 0 := fun r => by
              by_cases hr : r = ⟨0, hd⟩
              · subst hr; simp
              · have : r.val ≠ 0 := fun h => hr (Fin.ext h)
                simp [hr, this]
            simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [h0, hP_pyth x]
        nlinarith [norm_nonneg (Vlin x), norm_nonneg x] }
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro m r hpos
    have hP_e : P (e (d * m + r.val)) = e (d * m + r.val) := by
      have hsingle : HasSum (fun k => ⟪e k, e (d * m + r.val)⟫_ℂ • e k) (e (d * m + r.val)) := by
        have ht : ∀ k, ⟪e k, e (d * m + r.val)⟫_ℂ • e k =
            if k = d * m + r.val then e (d * m + r.val) else 0 := fun k => by
          by_cases hk : k = d * m + r.val
          · subst hk
            rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, he_norm _ hpos]; simp
          · rw [ite_eq_right hk, he_orth k _ hk, zero_smul]
        simp_rw [ht]; exact hasSum_ite_eq _ _
      exact (hP_has _).unique hsingle
    have hA_e : ∀ r' : Fin d, A r' (e (d * m + r.val)) = if r' = r then e (d * m) else 0 := by
      intro r'
      have hsingle : HasSum (fun m' => ⟪e (d * m' + r'.val), e (d * m + r.val)⟫_ℂ • e (d * m'))
          (if r' = r then e (d * m) else 0) := by
        by_cases hrr' : r' = r
        · subst hrr'
          have ht : ∀ m', ⟪e (d * m' + r'.val), e (d * m + r'.val)⟫_ℂ • e (d * m') =
              if m' = m then e (d * m) else 0 := fun m' => by
            by_cases hm' : m' = m
            · subst hm'
              rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, he_norm _ hpos]; simp
            · have hne : d * m' + r'.val ≠ d * m + r'.val := fun h =>
                hm' (Nat.eq_of_mul_eq_mul_left hd (by omega))
              rw [ite_eq_right hm', he_orth _ _ hne, zero_smul]
          simp_rw [ht, ite_true]; exact hasSum_ite_eq m _
        · have ht : ∀ m', ⟪e (d * m' + r'.val), e (d * m + r.val)⟫_ℂ • e (d * m') = 0 := fun m' => by
            have hne : d * m' + r'.val ≠ d * m + r.val := by
              intro h
              have hmod := congrArg (· % d) h
              simp [Nat.mul_add_mod, Nat.mod_eq_of_lt r'.isLt, Nat.mod_eq_of_lt r.isLt] at hmod
              exact hrr' (Fin.ext hmod)
            rw [he_orth _ _ hne, zero_smul]
          simp_rw [ht, ite_eq_right hrr']; exact hasSum_zero
      exact (hA_has r' _).unique hsingle
    apply WithLp.ofLp_injective 2; ext r' : 1
    by_cases hrr' : r' = r
    · subst hrr'; apply WithLp.ofLp_injective 2; ext
      · simp [V, Vlin, hA_e, inl2_apply]
      · simp [V, Vlin, hP_e, inl2_apply]
    · apply WithLp.ofLp_injective 2; ext
      · simp [V, Vlin, hA_e, hrr', Pi.single_eq_of_ne]
      · simp [V, Vlin, hP_e, hrr', Pi.single_eq_of_ne]
  · intro r x horth
    have hP0 : P x = 0 := (hP_has x).unique (by simp [horth, hasSum_zero])
    have hA0 : A r x = 0 := (hA_has r x).unique (by simp [horth, hasSum_zero])
    apply WithLp.ofLp_injective 2
    by_cases hr : r.val = 0
    · ext <;> simp [V, Vlin, hr, hP0, hA0, inr2_apply]
    · ext <;> simp [V, Vlin, hr, hP0, hA0]
  · intro r x; exact hA_has r x
  · intro r x hspan
    have hxP : x - P x = 0 := by
      have h1 : ⟪x - P x, x - P x⟫_ℂ = 0 := by
        rw [inner_sub_right, hspan (x - P x) (hP_orth_e x), zero_sub]
        have h2 : HasSum (fun k => ⟪x - P x, ⟪e k, x⟫_ℂ • e k⟫_ℂ) ⟪x - P x, P x⟫_ℂ :=
          (hP_has x).map (innerSL ℂ (x - P x)) (innerSL ℂ (x - P x)).continuous
        have hzero : ∀ k, ⟪x - P x, ⟪e k, x⟫_ℂ • e k⟫_ℂ = 0 := fun k => by
          rw [inner_smul_right, show ⟪x - P x, e k⟫_ℂ = 0 by rw [← inner_conj_symm, hP_orth_e x k, map_zero], mul_zero]
        have h20 := h2.unique (show HasSum (fun k => ⟪x - P x, ⟪e k, x⟫_ℂ • e k⟫_ℂ) 0 by simp_rw [hzero]; exact hasSum_zero)
        rw [h20, neg_zero]
      exact inner_self_eq_zero.mp h1
    change (if r.val = 0 then x - P x else 0) = 0
    simp [hxP]

end OrthoSeries

/-! ### 2. Diagonal Pair Operator `diagPairOp` in `WithLp 2 (H_A × H_A)` × `WithLp 2 (H_B × H_B)` -/

section DiagPairOp

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

set_option maxHeartbeats 800000 in
/-- Build the diagonal HS bipartite operator
`φ ↦ inl2 (∑' m, (α m * φ (inl2 (f m))) • e m)` for orthonormal families `e, f` on the support of `α`. -/
def diagPairOp {e : ℕ → H_A} {f : ℕ → H_B}
    (he_le1 : ∀ m, ‖e m‖ ≤ 1) (he_orth : ∀ j k, j ≠ k → ⟪e j, e k⟫_ℂ = 0)
    (hf_le1 : ∀ m, ‖f m‖ ≤ 1) (hf_orth : ∀ j k, j ≠ k → ⟪f j, f k⟫_ℂ = 0)
    {α : ℕ → ℝ} (hα : Summable fun m => (α m) ^ 2) :
    { T : StrongDual ℂ (WithLp 2 (H_B × H_B)) →L[ℂ] WithLp 2 (H_A × H_A) //
      ∀ φ : StrongDual ℂ (WithLp 2 (H_B × H_B)),
        HasSum (fun m => ((α m : ℂ) * φ (inl2 (f m))) • inl2 (e m)) (T φ) } := by
  have hterm_le (φ : StrongDual ℂ (WithLp 2 (H_B × H_B))) (m : ℕ) :
      ‖((α m : ℂ) * φ (inl2 (f m))) • inl2 (e m)‖ ^ 2 ≤ (α m) ^ 2 * ‖φ‖ ^ 2 := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, inl2_norm, mul_pow, mul_pow, sq_abs]
    have hφ : ‖φ (inl2 (f m))‖ ≤ ‖φ‖ := by
      refine (φ.le_opNorm _).trans ?_
      rw [inl2_norm]
      exact mul_le_of_le_one_right (norm_nonneg φ) (hf_le1 m)
    have he1 : ‖e m‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (e m), he_le1 m]
    exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) he1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hφ 2) (sq_nonneg _))
  have hterm_summ : ∀ φ : StrongDual ℂ (WithLp 2 (H_B × H_B)),
      Summable fun m => ‖((α m : ℂ) * φ (inl2 (f m))) • inl2 (e m)‖ ^ 2 :=
    fun φ => Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hterm_le φ) (hα.mul_right _)
  have horth_term : ∀ (φ : StrongDual ℂ (WithLp 2 (H_B × H_B))) j k, j ≠ k →
      ⟪((α j : ℂ) * φ (inl2 (f j))) • inl2 (e j), ((α k : ℂ) * φ (inl2 (f k))) • inl2 (e k)⟫_ℂ = 0 := by
    intro φ j k hjk
    simp only [mul_zero, inner_smul_left, inner_smul_right, inl2_inner, he_orth j k hjk]
  have hex : ∀ φ : StrongDual ℂ (WithLp 2 (H_B × H_B)), ∃ v : WithLp 2 (H_A × H_A),
      HasSum (fun m => ((α m : ℂ) * φ (inl2 (f m))) • inl2 (e m)) v ∧
      ‖v‖ ^ 2 = ∑' m, ‖((α m : ℂ) * φ (inl2 (f m))) • inl2 (e m)‖ ^ 2 :=
    fun φ => hasSum_ortho_of_summable_sq (horth_term φ) (hterm_summ φ)
  let F : StrongDual ℂ (WithLp 2 (H_B × H_B)) → WithLp 2 (H_A × H_A) :=
    fun φ => Classical.choose (hex φ)
  have hF_has : ∀ φ, HasSum (fun m => ((α m : ℂ) * φ (inl2 (f m))) • inl2 (e m)) (F φ) :=
    fun φ => (Classical.choose_spec (hex φ)).1
  have hF_norm : ∀ φ, ‖F φ‖ ^ 2 = ∑' m, ‖((α m : ℂ) * φ (inl2 (f m))) • inl2 (e m)‖ ^ 2 :=
    fun φ => (Classical.choose_spec (hex φ)).2
  let Flin : StrongDual ℂ (WithLp 2 (H_B × H_B)) →ₗ[ℂ] WithLp 2 (H_A × H_A) :=
    { toFun := F
      map_add' := fun φ ψ => (hF_has (φ + ψ)).unique (by
        have h := (hF_has φ).add (hF_has ψ)
        simpa [add_apply, mul_add, add_smul] using h)
      map_smul' := fun c φ => (hF_has (c • φ)).unique (by
        have h := (hF_has φ).const_smul c
        simpa [smul_apply, smul_smul, mul_left_comm] using h) }
  have hbound : ∀ φ, ‖Flin φ‖ ≤ Real.sqrt (∑' m, (α m) ^ 2) * ‖φ‖ := by
    intro φ
    have hsq : ‖Flin φ‖ ^ 2 ≤ (∑' m, (α m) ^ 2) * ‖φ‖ ^ 2 := by
      change ‖F φ‖ ^ 2 ≤ _
      rw [hF_norm φ, ← tsum_mul_right]
      exact (hterm_summ φ).tsum_le_tsum (hterm_le φ) (hα.mul_right _)
    have hsq2 : ‖Flin φ‖ ^ 2 ≤ (Real.sqrt (∑' m, (α m) ^ 2) * ‖φ‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]; exact hsq
    nlinarith [norm_nonneg (Flin φ), mul_nonneg (Real.sqrt_nonneg (∑' m, (α m) ^ 2)) (norm_nonneg φ)]
  have hc : Continuous Flin := by
    have hL : ∀ x y, dist (Flin x) (Flin y) ≤
        Real.sqrt (∑' m, (α m) ^ 2) * dist x y := by
      intro x y
      have hd : dist x y = ‖x - y‖ := dist_eq_norm x y
      rw [dist_eq_norm, hd, ← map_sub]
      exact hbound (x - y)
    have hLip := LipschitzWith.of_dist_le_mul
      (f := (Flin : StrongDual ℂ (WithLp 2 (H_B × H_B)) → WithLp 2 (H_A × H_A)))
      (K := ⟨Real.sqrt (∑' m, (α m) ^ 2), Real.sqrt_nonneg _⟩) hL
    exact hLip.continuous
  let T : StrongDual ℂ (WithLp 2 (H_B × H_B)) →L[ℂ] WithLp 2 (H_A × H_A) :=
    { toLinearMap := Flin, cont := hc }
  exact ⟨T, hF_has⟩

private lemma diagPairOp_hs_props {e : ℕ → H_A} {f : ℕ → H_B}
    (he_le1 : ∀ m, ‖e m‖ ≤ 1) (he_orth : ∀ j k, j ≠ k → ⟪e j, e k⟫_ℂ = 0)
    (hf_le1 : ∀ m, ‖f m‖ ≤ 1) (hf_orth : ∀ j k, j ≠ k → ⟪f j, f k⟫_ℂ = 0)
    {α : ℕ → ℝ} (hα : Summable fun m => (α m) ^ 2)
    (hsupp_e : ∀ m, α m ≠ 0 → ‖e m‖ = 1)
    (hsupp_f : ∀ m, α m ≠ 0 → ‖f m‖ = 1) :
    let T := (diagPairOp he_le1 he_orth hf_le1 hf_orth hα).1
    IsHilbertSchmidt T ∧ hsNormSq T = ∑' m, (α m) ^ 2 := by
  intro T
  have hT_has := (diagPairOp he_le1 he_orth hf_le1 hf_orth hα).2
  set b := chosenHilbertBasis (WithLp 2 (H_B × H_B))
  have hterm_norm : ∀ k, ‖T (InnerProductSpace.toDual ℂ _ (b k))‖ ^ 2 =
      ∑' m, (α m) ^ 2 * ‖⟪b k, inl2 (f m)⟫_ℂ‖ ^ 2 := by
    intro k
    have hhas := hT_has (InnerProductSpace.toDual ℂ _ (b k))
    have ht1 : Filter.Tendsto (fun n => ‖∑ m ∈ Finset.range n,
        ((α m : ℂ) * ⟪b k, inl2 (f m)⟫_ℂ) • inl2 (e m)‖ ^ 2) Filter.atTop
        (nhds (‖T (InnerProductSpace.toDual ℂ _ (b k))‖ ^ 2)) :=
      (hhas.tendsto_sum_nat.norm).pow 2
    have hfun : ∀ n, ‖∑ m ∈ Finset.range n,
        ((α m : ℂ) * ⟪b k, inl2 (f m)⟫_ℂ) • inl2 (e m)‖ ^ 2 =
        ∑ m ∈ Finset.range n, (α m) ^ 2 * ‖⟪b k, inl2 (f m)⟫_ℂ‖ ^ 2 := by
      intro n
      rw [norm_sq_sum_ortho (Finset.range n) _ (fun i j hij => by
        simp only [mul_zero, inner_smul_left, inner_smul_right, inl2_inner, he_orth i j hij])]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h0 : α m = 0
      · simp [h0]
      · rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, inl2_norm, hsupp_e m h0,
            mul_one, mul_pow, sq_abs]
    simp_rw [hfun] at ht1
    have hsm : Summable fun m => (α m) ^ 2 * ‖⟪b k, inl2 (f m)⟫_ℂ‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hα
      have h1 : ‖⟪b k, inl2 (f m)⟫_ℂ‖ ≤ 1 := by
        calc ‖⟪b k, inl2 (f m)⟫_ℂ‖ ≤ ‖b k‖ * ‖inl2 (f m)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
          _ = 1 * ‖f m‖ := by rw [b.orthonormal.1 k, inl2_norm]
          _ ≤ 1 := by linarith [hf_le1 m]
      have h2 : ‖⟪b k, inl2 (f m)⟫_ℂ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ⟪b k, inl2 (f m)⟫_ℂ]
      nlinarith [sq_nonneg (α m)]
    exact tendsto_nhds_unique ht1 hsm.hasSum.tendsto_sum_nat
  -- Use `ENNReal` Tonelli (`ENNReal.tsum_comm`) to interchange `k` and `m`!
  have henn : ∑' k, ENNReal.ofReal (‖T (InnerProductSpace.toDual ℂ _ (b k))‖ ^ 2) =
      ENNReal.ofReal (∑' m, (α m) ^ 2) := by
    have h1 : ∀ k, ENNReal.ofReal (‖T (InnerProductSpace.toDual ℂ _ (b k))‖ ^ 2) =
        ∑' m, ENNReal.ofReal ((α m) ^ 2 * ‖⟪b k, inl2 (f m)⟫_ℂ‖ ^ 2) := by
      intro k
      rw [hterm_norm k]
      have hsm : Summable fun m => (α m) ^ 2 * ‖⟪b k, inl2 (f m)⟫_ℂ‖ ^ 2 := by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hα
        have h1 : ‖⟪b k, inl2 (f m)⟫_ℂ‖ ≤ 1 := by
          calc ‖⟪b k, inl2 (f m)⟫_ℂ‖ ≤ ‖b k‖ * ‖inl2 (f m)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
            _ = 1 * ‖f m‖ := by rw [b.orthonormal.1 k, inl2_norm]
            _ ≤ 1 := by linarith [hf_le1 m]
        have h2 : ‖⟪b k, inl2 (f m)⟫_ℂ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ⟪b k, inl2 (f m)⟫_ℂ]
        exact mul_le_of_le_one_right (sq_nonneg _) h2
      exact ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsm
    simp_rw [h1]
    rw [ENNReal.tsum_comm]
    have hinner_m : ∀ m, (∑' k, ENNReal.ofReal ((α m) ^ 2 * ‖⟪b k, inl2 (f m)⟫_ℂ‖ ^ 2)) =
        ENNReal.ofReal ((α m) ^ 2) := by
      intro m
      by_cases h0 : α m = 0
      · simp [h0]
      · have hparseval : HasSum (fun k => ‖⟪b k, inl2 (f m)⟫_ℂ‖ ^ 2) (‖inl2 (f m)‖ ^ 2) :=
          hilbertBasis_hasSum_sq_norm_inner b (inl2 (f m))
        rw [inl2_norm, hsupp_f m h0, one_pow] at hparseval
        have hmul := hparseval.mul_left ((α m) ^ 2)
        rw [mul_one] at hmul
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hmul.summable, hmul.tsum_eq]
    simp_rw [hinner_m]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hα).symm
  have hT_hs : IsHilbertSchmidt T := by
    unfold IsHilbertSchmidt
    rw [summable_iff_tsum_ennreal_ofReal_ne_top (fun _ => sq_nonneg _), henn]
    exact ENNReal.ofReal_ne_top
  refine ⟨hT_hs, ?_⟩
  unfold hsNormSq
  have hof := ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hT_hs
  rw [henn] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
    (tsum_nonneg fun _ => sq_nonneg _)).mp hof

private lemma diagPairOp_hsInner {e : ℕ → H_A} {f : ℕ → H_B}
    (he_le1 : ∀ m, ‖e m‖ ≤ 1) (he_orth : ∀ j k, j ≠ k → ⟪e j, e k⟫_ℂ = 0)
    (hf_le1 : ∀ m, ‖f m‖ ≤ 1) (hf_orth : ∀ j k, j ≠ k → ⟪f j, f k⟫_ℂ = 0)
    {α β : ℕ → ℝ} (hα : Summable fun m => (α m) ^ 2) (hβ : Summable fun m => (β m) ^ 2)
    (hsupp_e : ∀ m, α m ≠ 0 ∨ β m ≠ 0 → ‖e m‖ = 1)
    (hsupp_f : ∀ m, α m ≠ 0 ∨ β m ≠ 0 → ‖f m‖ = 1) :
    let T₁ := (diagPairOp he_le1 he_orth hf_le1 hf_orth hα).1
    let T₂ := (diagPairOp he_le1 he_orth hf_le1 hf_orth hβ).1
    (hsInner T₁ T₂).re = ∑' m, α m * β m := by
  intro T₁ T₂
  have h1 := diagPairOp_hs_props he_le1 he_orth hf_le1 hf_orth hα
    (fun m h => hsupp_e m (Or.inl h)) (fun m h => hsupp_f m (Or.inl h))
  have h2 := diagPairOp_hs_props he_le1 he_orth hf_le1 hf_orth hβ
    (fun m h => hsupp_e m (Or.inr h)) (fun m h => hsupp_f m (Or.inr h))
  have hsum_αβ : Summable fun m => (α m + β m) ^ 2 := (l2_sqrt_add_le hα hβ).1
  let Tsum := (diagPairOp he_le1 he_orth hf_le1 hf_orth hsum_αβ).1
  have hTsum_eq : T₁ + T₂ = Tsum := by
    ext φ
    have hhas1 := (diagPairOp he_le1 he_orth hf_le1 hf_orth hα).2 φ
    have hhas2 := (diagPairOp he_le1 he_orth hf_le1 hf_orth hβ).2 φ
    have hhasS := (diagPairOp he_le1 he_orth hf_le1 hf_orth hsum_αβ).2 φ
    have hadd := hhas1.add hhas2
    have hfun : (fun m => ((α m : ℂ) * φ (inl2 (f m))) • inl2 (e m) +
        ((β m : ℂ) * φ (inl2 (f m))) • inl2 (e m)) =
        fun m => ((((α m + β m : ℝ) : ℂ) * φ (inl2 (f m))) • inl2 (e m)) := by
      ext m; rw [← add_smul, ← add_mul, Complex.ofReal_add]
    rw [hfun] at hadd
    exact hadd.unique hhasS
  have h3 := diagPairOp_hs_props he_le1 he_orth hf_le1 hf_orth hsum_αβ
    (fun m h => hsupp_e m (by by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2] at h))
    (fun m h => hsupp_f m (by by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2] at h))
  have hexp := hsNormSq_add h1.1 h2.1
  rw [hTsum_eq, h3.2, h1.2, h2.2] at hexp
  have hab : Summable fun m => α m * β m := (summable_mul_of_sq hα hβ).of_abs
  have hfun : (fun m => (α m + β m) ^ 2) = fun m => (α m) ^ 2 + 2 * (α m * β m) + (β m) ^ 2 := by
    ext m; ring
  rw [hfun, Summable.tsum_add (hα.add (hab.mul_left 2)) hβ,
      Summable.tsum_add hα (hab.mul_left 2), tsum_mul_left] at hexp
  linarith

end DiagPairOp

/-! ### 3. Section 2 Spectral Cuts and Divisibility Bound (Equation (3)) -/

section SpectralCuts

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-- Sign eigenvalue of `reflA layers S l σ` on the doubled eigenvector `w (j, b)` with label `a`. -/
private def cutSignA {d L : ℕ} (layers : Fin L → LayerPartition d)
    (l : Fin L) (σ : Fin d → Bool) (a : Fin d) (b : Bool) : ℝ :=
  match (layers l).pairs.find? (fun e => a == e.1 || a == e.2) with
  | some e => if a = e.1 then bitSign (σ e.1) else -bitSign (σ e.1)
  | none => if b then -bitSign (σ a) else bitSign (σ a)

private lemma cutSignA_sq {d L : ℕ} (layers : Fin L → LayerPartition d)
    (l : Fin L) (σ : Fin d → Bool) (a : Fin d) (b : Bool) :
    (cutSignA layers l σ a b) ^ 2 = 1 := by
  unfold cutSignA
  cases (layers l).pairs.find? (fun e => a == e.1 || a == e.2) with
  | none => cases b <;> simp [bitSign_sq]
  | some e => split_ifs <;> simp [bitSign_sq]

private lemma cutSignA_eq_one_or_neg_one {d L : ℕ} (layers : Fin L → LayerPartition d)
    (l : Fin L) (σ : Fin d → Bool) (a : Fin d) (b : Bool) :
    cutSignA layers l σ a b = 1 ∨ cutSignA layers l σ a b = -1 :=
  sq_eq_one_iff.mp (cutSignA_sq layers l σ a b)

set_option maxHeartbeats 1800000 in
/-- **Section 2 Equation (3):** On any connected layer graph, the squared gaps of `D_0`
at indices `k` with `¬ (d ∣ k + 1)` satisfy `∑'_{k, ¬ d ∣ (k + 1)} (s_0 k - s_0 (k + 1))² ≤ 2 B`. -/
lemma section2_divisibility_gap_bound {d L : ℕ} (hd : 2 ≤ d)
    (layers : Fin L → LayerPartition d) (hvalid : ∀ l, IsValidLayerPartition (layers l))
    (hconn : IsConnectedLayerGraph layers)
    (S : QuantumStrategy d L H_A H_B) :
    let ld := labelEigenDecomp (by omega : 0 < d) (S.A_pvm 0)
      (sqrtRhoA_selfAdjoint S.psi) (sqrtRhoA_pos S.psi) (isHSOp_sqrtRhoA S.psi_unit.1)
    let B := ∑ l : Fin L, (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
      (hsOpNormSq (augCompressedD S * reflE layers S l σ - reflE layers S l σ * augCompressedD S) +
       (1 / 4 : ℝ) * hsOpNormSq ((reflA layers S l σ * reflE layers S l σ +
         reflE layers S l σ * reflA layers S l σ) * augCompressedD S))
    Summable (fun k : ℕ => if ¬ d ∣ (k + 1) then (ld.s k - ld.s (k + 1)) ^ 2 else 0) ∧
    (∑' k : ℕ, if ¬ d ∣ (k + 1) then (ld.s k - ld.s (k + 1)) ^ 2 else 0) ≤ 2 * B := by
  intro ld B
  set D0 := compressedD S
  set D0' := augCompressedD S
  have hP := S.A_pvm 0
  let w : ℕ × Bool → WithLp 2 (H_A × H_A) := fun p =>
    if p.2 then inr2 (ld.u p.1) else inl2 (ld.u p.1)
  let r : ℕ → ℝ := fun j => ld.s j / Real.sqrt 2
  have hw_orth : ∀ p q : ℕ × Bool, p ≠ q → ⟪w p, w q⟫_ℂ = 0 := by
    intro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ hne
    cases b₁ <;> cases b₂
    · simp only [w, Bool.false_eq_true, ↓reduceIte, inl2_inner]
      exact ld.u_orth j₁ j₂ (fun h => hne (Prod.ext h rfl))
    · simp only [Bool.false_eq_true, ↓reduceIte, w, inl2_inr2_inner]
    · simp only [Bool.false_eq_true, ↓reduceIte, w, inr2_inl2_inner]
    · simp only [w, ↓reduceIte, inr2_inner]
      exact ld.u_orth j₁ j₂ (fun h => hne (Prod.ext h rfl))
  have hw_norm : ∀ p : ℕ × Bool, 0 < ld.s p.1 → ‖w p‖ = 1 := by
    intro ⟨j, b⟩ hpos
    cases b <;> simp [w, inl2_norm, inr2_norm, ld.u_norm_of_s_pos j hpos]
  have hD0'_eig : ∀ p : ℕ × Bool, D0' (w p) = (r p.1 : ℂ) • w p := by
    intro ⟨j, b⟩
    have heig : compressedD S (ld.u j) = (ld.s j : ℂ) • ld.u j := ld.D0_apply_u j
    have hcoeff : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (ld.s j : ℂ) =
        ((ld.s j / Real.sqrt 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul]; congr 1; ring
    cases b <;> apply WithLp.ofLp_injective 2 <;> ext <;>
      simp only [D0', augCompressedD, w, r, Bool.false_eq_true, ↓reduceIte, smul_apply,
        WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, blockOp_apply_fst, blockOp_apply_snd,
        inl2_apply, inr2_apply, map_zero, Complex.ofReal_zero, zero_smul, add_zero, zero_add,
        Complex.ofReal_one, one_smul, smul_zero, smul_smul, heig, one_mul, zero_mul, mul_zero, hcoeff]
  have hA_eig : ∀ (l : Fin L) (σ : Fin d → Bool) (p : ℕ × Bool),
      reflA layers S l σ (w p) = (cutSignA layers l σ (ld.lab p.1) p.2 : ℂ) • w p := by
    intro l σ ⟨j, b⟩
    have hp := validLayerPartition_props (hvalid l)
    have hPu_other : ∀ a : Fin d, a ≠ ld.lab j → S.A 0 a (ld.u j) = 0 := by
      intro a ha
      calc S.A 0 a (ld.u j) = (S.A 0 a * S.A 0 (ld.lab j)) (ld.u j) := by
            rw [mul_apply_eq_comp, ld.u_label j]
        _ = 0 := by rw [hP.2.2.1 a (ld.lab j) ha, zero_apply]
    -- Expand `reflA` by summing over `pairs` and `singletons`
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
        · have hd' := hp.2.1 e' he'_mem e he heq
          rcases ha with rfl | rfl <;> rcases ha' with h1 | h2 <;> simp_all
    have hfind_sing : ∀ i ∈ (layers l).singletons,
        (layers l).pairs.find? (fun e => i == e.1 || i == e.2) = none := by
      intro i hi; rw [List.find?_eq_none]; intro e he; have hd' := hp.2.2.1 e he i hi; simp [hd'.1, hd'.2]
    have hlist_apply : ∀ {α : Type} (ls : List α)
        (f : α → (WithLp 2 (H_A × H_A) →L[ℂ] WithLp 2 (H_A × H_A))) (v : WithLp 2 (H_A × H_A)),
        (ls.map f).sum v = (ls.map fun x => f x v).sum := by
      intro α ls f v; induction ls with | nil => simp | cons a t ih => simp [ih]
    have hA_unfold : reflA layers S l σ (w (j, b)) =
        ((layers l).pairs.map fun e =>
          blockOp (S.A 0 e.1 - S.A 0 e.2) (bitSign (σ e.1)) 0 0 (bitSign (σ e.1)) (w (j, b))).sum +
        ((layers l).singletons.map fun i =>
          blockOp (S.A 0 i) (bitSign (σ i)) 0 0 (-bitSign (σ i)) (w (j, b))).sum := by
      unfold reflA layerReflection layerAliceQ
      simp only [Fin.val_zero, ↓reduceIte, add_apply, mul_one, mul_zero, mul_neg]
      exact congrArg₂ (· + ·)
        (hlist_apply (layers l).pairs (fun e => blockOp (S.A 0 e.1 - S.A 0 e.2)
          (bitSign (σ e.1)) 0 0 (bitSign (σ e.1))) (w (j, b)))
        (hlist_apply (layers l).singletons (fun i => blockOp (S.A 0 i)
          (bitSign (σ i)) 0 0 (-bitSign (σ i))) (w (j, b)))
    rw [hA_unfold]
    rcases hp.2.2.2.2.2 (ld.lab j) with ⟨e₀, he₀, hlab⟩ | hlab
    · have hsing0 : ((layers l).singletons.map fun i =>
          blockOp (S.A 0 i) (bitSign (σ i)) 0 0 (-bitSign (σ i)) (w (j, b))).sum = 0 := by
        refine List.sum_eq_zero fun v hv => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
        have hne : i ≠ ld.lab j := by
          have hd' := hp.2.2.1 e₀ he₀ i hi
          rcases hlab with h1 | h2 <;> [exact h1 ▸ hd'.1; exact h2 ▸ hd'.2]
        cases b <;> (apply WithLp.ofLp_injective 2; ext <;>
          simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, w, blockOp_apply_fst, blockOp_apply_snd, inl2_apply, inr2_apply, hPu_other i hne])
      have hpair_term : ∀ e ∈ (layers l).pairs,
          blockOp (S.A 0 e.1 - S.A 0 e.2) (bitSign (σ e.1)) 0 0 (bitSign (σ e.1)) (w (j, b)) =
          if e = e₀ then (cutSignA layers l σ (ld.lab j) b : ℂ) • w (j, b) else 0 := by
        intro e he
        by_cases heq : e = e₀
        · subst heq
          simp only [↓reduceIte, cutSignA, hfind_pair e he (ld.lab j) hlab]
          have hne := hp.1 e he
          rcases hlab with h1 | h2
          · rw [ite_eq_left h1]
            cases b <;> (apply WithLp.ofLp_injective 2; ext <;>
              simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, w, blockOp_apply_fst, blockOp_apply_snd, inl2_apply, inr2_apply,
                ← h1, ld.u_label j, hPu_other e.2 (h1 ▸ hne.symm)])
          · rw [ite_eq_right (h2 ▸ hne.symm)]
            cases b <;> (apply WithLp.ofLp_injective 2; ext <;>
              simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, w, blockOp_apply_fst, blockOp_apply_snd, inl2_apply, inr2_apply,
                ← h2, ld.u_label j, hPu_other e.1 (h2 ▸ hne)])
        · rw [ite_eq_right heq]
          have hd' := hp.2.1 e he e₀ he₀ heq
          have hne1 : e.1 ≠ ld.lab j := by rcases hlab with h1 | h2 <;> [exact h1 ▸ hd'.1; exact h2 ▸ hd'.2.1]
          have hne2 : e.2 ≠ ld.lab j := by rcases hlab with h1 | h2 <;> [exact h1 ▸ hd'.2.2.1; exact h2 ▸ hd'.2.2.2]
          cases b <;> (apply WithLp.ofLp_injective 2; ext <;>
            simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, w, blockOp_apply_fst, blockOp_apply_snd, inl2_apply, inr2_apply,
              hPu_other e.1 hne1, hPu_other e.2 hne2])
      rw [hsing0, add_zero, List.map_congr_left hpair_term, ← List.sum_toFinset _ hp.2.2.2.1]
      simp [Finset.sum_ite_eq', List.mem_toFinset.mpr he₀]
    · have hpair0 : ((layers l).pairs.map fun e =>
          blockOp (S.A 0 e.1 - S.A 0 e.2) (bitSign (σ e.1)) 0 0 (bitSign (σ e.1)) (w (j, b))).sum = 0 := by
        refine List.sum_eq_zero fun v hv => ?_
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
        have hd' := hp.2.2.1 e he (ld.lab j) hlab
        cases b <;> (apply WithLp.ofLp_injective 2; ext <;>
          simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, w, blockOp_apply_fst, blockOp_apply_snd, inl2_apply, inr2_apply,
            hPu_other e.1 hd'.1.symm, hPu_other e.2 hd'.2.symm])
      have hsing_term : ∀ i ∈ (layers l).singletons,
          blockOp (S.A 0 i) (bitSign (σ i)) 0 0 (-bitSign (σ i)) (w (j, b)) =
          if i = ld.lab j then (cutSignA layers l σ (ld.lab j) b : ℂ) • w (j, b) else 0 := by
        intro i hi
        by_cases hiq : i = ld.lab j
        · subst hiq
          simp only [↓reduceIte, cutSignA, hfind_sing (ld.lab j) hi]
          cases b <;> (apply WithLp.ofLp_injective 2; ext <;>
            simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, w, blockOp_apply_fst, blockOp_apply_snd, inl2_apply, inr2_apply, ld.u_label j])
        · rw [ite_eq_right hiq]
          cases b <;> (apply WithLp.ofLp_injective 2; ext <;>
            simp [-WithLp.ofLp_fst, -WithLp.ofLp_snd, w, blockOp_apply_fst, blockOp_apply_snd, inl2_apply, inr2_apply, hPu_other i hiq])
      rw [hpair0, zero_add, List.map_congr_left hsing_term, ← List.sum_toFinset _ hp.2.2.2.2.1]
      simp [Finset.sum_ite_eq', List.mem_toFinset.mpr hlab]
  -- Tail operator bound: on the orthogonal complement of `{w (j, b) | j < R}`, `‖D0' z‖ ≤ r R * ‖z‖`!
  have hD0'_tail_bound : ∀ (R : ℕ) (z : WithLp 2 (H_A × H_A)),
      (∀ j < R, ∀ b : Bool, ⟪w (j, b), z⟫_ℂ = 0) → ‖D0' z‖ ≤ r R * ‖z‖ := by
    intro R z hz
    have hcomp_bound : ∀ x : H_A, (∀ j < R, ⟪ld.u j, x⟫_ℂ = 0) → ‖D0 x‖ ^ 2 ≤ (ld.s R) ^ 2 * ‖x‖ ^ 2 := by
      intro x hx
      have hhas := ld.hasSum_D0 x
      have ht : Filter.Tendsto (fun n => ‖∑ k ∈ Finset.range n, ((ld.s k : ℂ) * ⟪ld.u k, x⟫_ℂ) • ld.u k‖ ^ 2)
          Filter.atTop (nhds (‖D0 x‖ ^ 2)) := (hhas.tendsto_sum_nat.norm).pow 2
      have hle_n : ∀ n, ‖∑ k ∈ Finset.range n, ((ld.s k : ℂ) * ⟪ld.u k, x⟫_ℂ) • ld.u k‖ ^ 2 ≤
          (ld.s R) ^ 2 * ‖x‖ ^ 2 := by
        intro n
        rw [norm_sq_sum_ortho (Finset.range n) _ (fun i j hij => by
          simp [inner_smul_left, inner_smul_right, ld.u_orth i j hij])]
        have hpt : ∀ k ∈ Finset.range n,
            ‖((ld.s k : ℂ) * ⟪ld.u k, x⟫_ℂ) • ld.u k‖ ^ 2 ≤
              (ld.s R) ^ 2 * (‖⟪ld.u k, x⟫_ℂ‖ ^ 2 * ‖ld.u k‖ ^ 2) := by
          intro k _
          by_cases hkR : k < R
          · simp [hx k hkR]
          · rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (ld.s_nonneg k), mul_pow, mul_pow]
            have hsk : ld.s k ≤ ld.s R := ld.s_antitone (Nat.le_of_not_lt hkR)
            have hsq : (ld.s k) ^ 2 ≤ (ld.s R) ^ 2 := by nlinarith [ld.s_nonneg k, ld.s_nonneg R]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        calc ∑ k ∈ Finset.range n, ‖((ld.s k : ℂ) * ⟪ld.u k, x⟫_ℂ) • ld.u k‖ ^ 2
            ≤ ∑ k ∈ Finset.range n, (ld.s R) ^ 2 * (‖⟪ld.u k, x⟫_ℂ‖ ^ 2 * ‖ld.u k‖ ^ 2) :=
                Finset.sum_le_sum hpt
          _ = (ld.s R) ^ 2 * ∑ k ∈ Finset.range n, ‖⟪ld.u k, x⟫_ℂ‖ ^ 2 * ‖ld.u k‖ ^ 2 :=
                (Finset.mul_sum _ _ _).symm
          _ ≤ (ld.s R) ^ 2 * ‖x‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (bessel_sum_range_le (fun k => by
                  by_cases h0 : ld.s k = 0
                  · rw [ld.u_zero_of_s_zero k h0, norm_zero]; exact zero_le_one
                  · rw [ld.u_norm_of_s_pos k (lt_of_le_of_ne (ld.s_nonneg k) (Ne.symm h0))])
                  ld.u_orth x n) (sq_nonneg _)
      exact le_of_tendsto ht (Filter.Eventually.of_forall hle_n)
    have h1 := hcomp_bound z.ofLp.1 (fun j hj => by
      simpa [w, inl2_apply, WithLp.prod_inner_apply] using hz j hj false)
    have h2 := hcomp_bound z.ofLp.2 (fun j hj => by
      simpa [w, inr2_apply, WithLp.prod_inner_apply] using hz j hj true)
    have hsq : ‖D0' z‖ ^ 2 ≤ (r R * ‖z‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2,
          ← WithLp.ofLp_fst, ← WithLp.ofLp_snd, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
      have hD0'z : ‖(D0' z).ofLp.1‖ ^ 2 = (1 / 2 : ℝ) * ‖D0 z.ofLp.1‖ ^ 2 ∧
          ‖(D0' z).ofLp.2‖ ^ 2 = (1 / 2 : ℝ) * ‖D0 z.ofLp.2‖ ^ 2 := by
        constructor <;>
        · simp only [D0', D0, augCompressedD, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_apply, blockOp_apply_fst, blockOp_apply_snd,
            Complex.ofReal_zero, zero_smul, add_zero, zero_add, Complex.ofReal_one, one_smul,
            norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2), mul_pow, div_pow, one_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hD0'z.1, hD0'z.2]
      have hr2 : (r R) ^ 2 = (ld.s R) ^ 2 / 2 := by
        unfold r; rw [div_pow, Real.sq_sqrt (by norm_num)]
      rw [hr2]; linarith
    have hr_nn : 0 ≤ r R := div_nonneg (ld.s_nonneg R) (Real.sqrt_nonneg 2)
    nlinarith [norm_nonneg (D0' z), mul_nonneg hr_nn (norm_nonneg z)]
  -- Step A: For every `k` with `¬ d ∣ (k + 1)`, expected `|excess|` summed over `l : Fin L` is `≥ 1`!
  have hexcess_ge_one : ∀ k : ℕ, ¬ d ∣ (k + 1) →
      (1 : ℝ) ≤ ∑ l : Fin L, (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
        |∑ p ∈ Finset.range (k + 1) ×ˢ (Finset.univ : Finset Bool),
          cutSignA layers l σ (ld.lab p.1) p.2| := by
    intro k hndiv
    let cnt : Fin d → ℕ := fun i => ((Finset.range (k + 1)).filter (fun j => ld.lab j = i)).card
    -- Not all `cnt i` can coincide since `∑ cnt i = k + 1` and `¬ d ∣ (k + 1)`!
    have hnot_const : ∃ u v : Fin d, cnt u ≠ cnt v := by
      by_contra hall
      push Not at hall
      have hsum : ∑ i : Fin d, cnt i = k + 1 := by
        have h1 := Finset.card_eq_sum_card_fiberwise (f := ld.lab) (s := Finset.range (k + 1))
          (t := (Finset.univ : Finset (Fin d))) (fun _ _ => Finset.mem_univ _)
        simpa [cnt] using h1.symm
      have h0 : Fin d := ⟨0, by omega⟩
      have heq : ∑ i : Fin d, cnt i = d * cnt h0 := by
        calc ∑ i : Fin d, cnt i = ∑ _i : Fin d, cnt h0 := Finset.sum_congr rfl fun i _ => hall i h0
          _ = d * cnt h0 := by simp [Finset.sum_const]
      exact hndiv ⟨cnt h0, hsum.symm.trans heq⟩
    -- By connectivity, some layer `l₀` has a pair `e₀` with `cnt e₀.1 ≠ cnt e₀.2`!
    have hex_edge : ∃ (l₀ : Fin L) (e₀ : Fin d × Fin d), e₀ ∈ (layers l₀).pairs ∧ cnt e₀.1 ≠ cnt e₀.2 := by
      by_contra hno
      push Not at hno
      have hadj_eq : ∀ u v : Fin d, layerAdj layers u v → cnt u = cnt v := by
        rintro u v ⟨l, he | he⟩
        · exact hno l (u, v) he
        · exact (hno l (v, u) he).symm
      have hrt_eq : ∀ u v : Fin d, Relation.ReflTransGen (layerAdj layers) u v → cnt u = cnt v := by
        intro u v hrt
        induction hrt with
        | refl => rfl
        | tail _ hstep ih => exact ih.trans (hadj_eq _ _ hstep)
      obtain ⟨u, v, huv⟩ := hnot_const
      exact huv (hrt_eq u v (hconn u v))
    obtain ⟨l₀, e₀, he₀, hcnt_ne⟩ := hex_edge
    have hp := validLayerPartition_props (hvalid l₀)
    have hfind_pair : ∀ e ∈ (layers l₀).pairs, ∀ a : Fin d, (a = e.1 ∨ a = e.2) →
        (layers l₀).pairs.find? (fun e' => a == e'.1 || a == e'.2) = some e := by
      intro e he a ha
      cases hf : (layers l₀).pairs.find? (fun e' => a == e'.1 || a == e'.2) with
      | none =>
        have hn := List.find?_eq_none.mp hf e he
        rcases ha with rfl | rfl <;> simp at hn
      | some e' =>
        have he'_mem := List.mem_of_find?_eq_some hf
        have ha' : a = e'.1 ∨ a = e'.2 := by simpa [Bool.or_eq_true, beq_iff_eq] using List.find?_some hf
        by_cases heq : e' = e
        · rw [heq]
        · have hd' := hp.2.1 e' he'_mem e he heq
          rcases ha with rfl | rfl <;> rcases ha' with h1 | h2 <;> simp_all
    have hfind_sing : ∀ i ∈ (layers l₀).singletons,
        (layers l₀).pairs.find? (fun e => i == e.1 || i == e.2) = none := by
      intro i hi; rw [List.find?_eq_none]; intro e he; have hd' := hp.2.2.1 e he i hi; simp [hd'.1, hd'.2]
    -- Compute `excess(σ)` explicitly in terms of `σ e.1` for `e ∈ (layers l₀).pairs`!
    let excess : (Fin d → Bool) → ℝ := fun σ =>
      ∑ p ∈ Finset.range (k + 1) ×ˢ (Finset.univ : Finset Bool),
        cutSignA layers l₀ σ (ld.lab p.1) p.2
    have hexcess_eq : ∀ σ : Fin d → Bool,
        excess σ = ((layers l₀).pairs.map fun e =>
          2 * bitSign (σ e.1) * ((cnt e.1 : ℝ) - (cnt e.2 : ℝ))).sum := by
      intro σ
      have h1 : excess σ = ∑ j ∈ Finset.range (k + 1),
          (cutSignA layers l₀ σ (ld.lab j) false + cutSignA layers l₀ σ (ld.lab j) true) := by
        unfold excess
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ => by simp [add_comm]
      have h2 : excess σ = ∑ a : Fin d,
          (cnt a : ℝ) * (cutSignA layers l₀ σ a false + cutSignA layers l₀ σ a true) := by
        rw [h1]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.range (k + 1))
          (t := (Finset.univ : Finset (Fin d))) (g := ld.lab)
          (f := fun j => cutSignA layers l₀ σ (ld.lab j) false + cutSignA layers l₀ σ (ld.lab j) true)
          (fun _ _ => Finset.mem_univ _)
        rw [← hfib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcon : ∀ j ∈ (Finset.range (k + 1)).filter (fun j => ld.lab j = a),
            cutSignA layers l₀ σ (ld.lab j) false + cutSignA layers l₀ σ (ld.lab j) true =
            cutSignA layers l₀ σ a false + cutSignA layers l₀ σ a true := fun j hj => by
          rw [(Finset.mem_filter.mp hj).2]
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
      rw [h2]
      have hsum_fin : ∀ (f : Fin d → ℝ),
          ((layers l₀).pairs.map fun e => f e.1 + f e.2).sum + ((layers l₀).singletons.map f).sum =
            ∑ a : Fin d, f a := by
        intro f
        have hv := hvalid l₀; unfold IsValidLayerPartition at hv
        have hset : ((layers l₀).pairs.flatMap (fun e => [e.1, e.2]) ++ (layers l₀).singletons).toFinset =
            Finset.univ := by ext v; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]; exact hv.2 v
        have hL : ∑ a : Fin d, f a =
            (((layers l₀).pairs.flatMap (fun e => [e.1, e.2]) ++ (layers l₀).singletons).map f).sum := by
          rw [← hset, List.sum_toFinset _ hv.1]
        rw [hL, List.map_append, List.sum_append]; congr 1
        clear hL hset hv
        induction (layers l₀).pairs with | nil => simp | cons e es ih => simp [ih, add_assoc]
      rw [← hsum_fin]
      have hsing0 : ((layers l₀).singletons.map fun a =>
          (cnt a : ℝ) * (cutSignA layers l₀ σ a false + cutSignA layers l₀ σ a true)).sum = 0 := by
        refine List.sum_eq_zero fun r hr => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        simp [cutSignA, hfind_sing a ha]
      rw [hsing0, add_zero]
      congr 1; refine List.map_congr_left fun e he => ?_
      have hne := hp.1 e he
      simp only [cutSignA, hfind_pair e he e.1 (Or.inl rfl), hfind_pair e he e.2 (Or.inr rfl),
        ↓reduceIte, ite_eq_right hne.symm]
      ring
    -- Flip ONLY `σ e₀.1` via involution `flip`: `|excess σ| + |excess (flip σ)| ≥ 4`!
    let flip : (Fin d → Bool) → (Fin d → Bool) := fun σ => Function.update σ e₀.1 (!(σ e₀.1))
    have hflip_inv : Function.Involutive flip := by
      intro σ; ext a
      by_cases ha : a = e₀.1
      · subst ha; simp [flip]
      · simp [flip, ha]
    have hdiff_flip : ∀ σ : Fin d → Bool,
        |excess σ - excess (flip σ)| ≥ 4 := by
      intro σ
      have hsub_list : ∀ ls : List (Fin d × Fin d), (∀ e ∈ ls, e ∈ (layers l₀).pairs) → ls.Nodup →
          (ls.map fun e => 2 * bitSign (σ e.1) * ((cnt e.1 : ℝ) - (cnt e.2 : ℝ))).sum -
          (ls.map fun e => 2 * bitSign (flip σ e.1) * ((cnt e.1 : ℝ) - (cnt e.2 : ℝ))).sum =
          if e₀ ∈ ls then 4 * bitSign (σ e₀.1) * ((cnt e₀.1 : ℝ) - (cnt e₀.2 : ℝ)) else 0 := by
        intro ls hls hnd
        induction ls with
        | nil => simp
        | cons e es ih =>
          rw [List.nodup_cons] at hnd
          have ih' := ih (fun x hx => hls x (by simp [hx])) hnd.2
          simp only [List.map_cons, List.sum_cons, List.mem_cons]
          by_cases heq : e = e₀
          · subst heq
            have hnot : e ∉ es := hnd.1
            rw [ite_eq_right hnot] at ih'
            rw [ite_eq_left (Or.inl rfl)]
            have hbf : bitSign (flip σ e.1) = -bitSign (σ e.1) := by
              simp only [flip, Function.update_self]; cases σ e.1 <;> simp [bitSign]
            rw [hbf]; linarith
          · have hne1 : e.1 ≠ e₀.1 := (hp.2.1 e (hls e (by simp)) e₀ he₀ heq).1
            have hbf : bitSign (flip σ e.1) = bitSign (σ e.1) := by
              simp [flip, hne1]
            have hmem : (e₀ = e ∨ e₀ ∈ es) ↔ e₀ ∈ es := by simp [Ne.symm heq]
            rw [hbf, if_congr hmem rfl rfl]; linarith
      rw [hexcess_eq σ, hexcess_eq (flip σ),
          hsub_list (layers l₀).pairs (fun _ h => h) hp.2.2.2.1, ite_eq_left he₀,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hbs : |bitSign (σ e₀.1)| = 1 := by cases σ e₀.1 <;> simp [bitSign]
      have hgap : (1 : ℝ) ≤ |(cnt e₀.1 : ℝ) - (cnt e₀.2 : ℝ)| := by
        rcases lt_or_gt_of_ne hcnt_ne with hlt | hgt
        · have : (cnt e₀.1 : ℝ) + 1 ≤ (cnt e₀.2 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (cnt e₀.2 : ℝ) + 1 ≤ (cnt e₀.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      rw [hbs, mul_one]; linarith
    have hl0_ge : (2 : ℝ) ≤ (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool, |excess σ| := by
      have h2sum : 2 * ∑ σ : Fin d → Bool, |excess σ| =
          ∑ σ : Fin d → Bool, (|excess σ| + |excess (flip σ)|) := by
        rw [Finset.sum_add_distrib, two_mul]
        congr 1
        exact (Equiv.sum_comp (hflip_inv.toPerm flip) (fun σ => |excess σ|)).symm
      have hge4 : 4 * (2 ^ d : ℝ) ≤ ∑ σ : Fin d → Bool, (|excess σ| + |excess (flip σ)|) := by
        calc 4 * (2 ^ d : ℝ) = ∑ _σ : Fin d → Bool, (4 : ℝ) := by
                simp [Finset.sum_const, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm]
          _ ≤ ∑ σ : Fin d → Bool, (|excess σ| + |excess (flip σ)|) := by
                refine Finset.sum_le_sum fun σ _ => ?_
                have htri : |excess σ - excess (flip σ)| ≤ |excess σ| + |excess (flip σ)| :=
                  abs_sub _ _
                linarith [hdiff_flip σ]
      have h2pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
      have hsum_ge : 2 * (2 ^ d : ℝ) ≤ ∑ σ : Fin d → Bool, |excess σ| := by linarith
      calc (2 : ℝ) = (2 ^ d : ℝ)⁻¹ * (2 * (2 ^ d : ℝ)) := by field_simp [ne_of_gt h2pos]
        _ ≤ (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool, |excess σ| :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have hsingle : (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool, |excess σ| ≤
        ∑ l : Fin L, (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
          |∑ p ∈ Finset.range (k + 1) ×ˢ (Finset.univ : Finset Bool),
            cutSignA layers l σ (ld.lab p.1) p.2| :=
      Finset.single_le_sum (f := fun l : Fin L => (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
        |∑ p ∈ Finset.range (k + 1) ×ˢ (Finset.univ : Finset Bool),
          cutSignA layers l σ (ld.lab p.1) p.2|)
        (fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.mem_univ l₀)
    linarith
  -- Step B: For any fixed `(l, σ)` and any `R : ℕ` with `∀ j < R, 0 < ld.s j`,
  -- the weighted sum of `|excess|` over `k < R` is bounded by `‖[D0', E]‖_HS² + (1/4) ‖{A, E} D0'‖_HS²`!
  have hfixed_bound : ∀ (R : ℕ), (∀ j < R, 0 < ld.s j) →
      ∀ (l : Fin L) (σ : Fin d → Bool),
        ∑ k ∈ Finset.range R, ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
          |∑ p ∈ Finset.range (k + 1) ×ˢ (Finset.univ : Finset Bool),
            cutSignA layers l σ (ld.lab p.1) p.2| ≤
        hsOpNormSq (D0' * reflE layers S l σ - reflE layers S l σ * D0') +
        (1 / 4 : ℝ) * hsOpNormSq ((reflA layers S l σ * reflE layers S l σ +
          reflE layers S l σ * reflA layers S l σ) * D0') := by
    intro R hRpos l σ
    set A := reflA layers S l σ
    set E := reflE layers S l σ
    have hA := reflA_props layers hvalid S l σ
    have hE := reflE_props layers hvalid S l σ
    let C : ℕ → Finset (ℕ × Bool) := fun m => Finset.range m ×ˢ (Finset.univ : Finset Bool)
    have hC_on : ∀ m ≤ R, ∀ p ∈ C m, ‖w p‖ = 1 := fun m hm p hp =>
      hw_norm p (hRpos p.1 (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_product.mp hp).1) hm))
    have hE_norm : ∀ x : WithLp 2 (H_A × H_A), ‖E x‖ = ‖x‖ := fun x => by
      have hsq : ‖E x‖ ^ 2 = ‖x‖ ^ 2 := by
        have h1 : ⟪E x, E x⟫_ℂ = ⟪x, x⟫_ℂ := by
          have hsa : ContinuousLinearMap.adjoint E = E := hE.1
          have hsqE : E * E = 1 := hE.2.1
          rw [← ContinuousLinearMap.adjoint_inner_right, hsa, ← mul_apply_eq_comp, hsqE, one_apply_eq_self]
        have hre := congrArg Complex.re h1
        simpa [inner_self_eq_norm_sq_to_K, sq] using hre
      nlinarith [norm_nonneg (E x), norm_nonneg x]
    -- Helper: orthogonal projection decomposition `‖x‖² = ∑_{q ∈ F} |⟪w q, x⟫|² + ‖(1 - P_F) x‖²`!
    have hpyth_proj : ∀ (m : ℕ), m ≤ R → ∀ x : WithLp 2 (H_A × H_A),
        ‖x‖ ^ 2 = (∑ q ∈ C m, ‖⟪w q, x⟫_ℂ‖ ^ 2) + ‖(1 - finiteOrthoProj (C m) w) x‖ ^ 2 := by
      intro m hm x
      set Pm := finiteOrthoProj (C m) w
      have hPm_sa : ContinuousLinearMap.adjoint Pm = Pm := finiteOrthoProj_selfAdjoint (C m) w
      have hPm_id : Pm * Pm = Pm := finiteOrthoProj_idem (C m) w
        (fun i _ j _ hij => hw_orth i j hij) (fun q hq => Or.inl (hC_on m hm q hq))
      have hPm_norm : ‖Pm x‖ ^ 2 = ∑ q ∈ C m, ‖⟪w q, x⟫_ℂ‖ ^ 2 := by
        rw [finiteOrthoProj_apply, norm_sq_sum_ortho (C m) _ (fun p q hpq => by
          simp [inner_smul_left, inner_smul_right, hw_orth p q hpq])]
        refine Finset.sum_congr rfl fun q hq => by rw [norm_smul, hC_on m hm q hq, mul_one]
      have horth : ⟪Pm x, (1 - Pm) x⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hPm_sa, ← mul_apply_eq_comp,
            mul_sub, mul_one, hPm_id, sub_self, zero_apply,
            inner_zero_right]
      have hx : x = Pm x + (1 - Pm) x := by simp [sub_apply]
      have hinner : ⟪x, x⟫_ℂ = ⟪Pm x, Pm x⟫_ℂ + ⟪(1 - Pm) x, (1 - Pm) x⟫_ℂ := by
        conv_lhs => rw [hx]
        have hsym : ⟪(1 - Pm) x, Pm x⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
        simp only [inner_add_left, inner_add_right, horth, hsym, add_zero, zero_add]
      have hre := congrArg Complex.re hinner
      have hself : ∀ v : WithLp 2 (H_A × H_A), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
        rw [inner_self_eq_norm_sq_to_K, sq, sq]; simp
      simp only [Complex.add_re, hself, hPm_norm] at hre
      exact hre
    -- Step B1: For each `k < R`, bound `|excess|` by crossing cost + same-sign above-cut cost!
    have hcut_cost : ∀ k < R,
        |∑ p ∈ C (k + 1), cutSignA layers l σ (ld.lab p.1) p.2| ≤
        (∑ p ∈ C (k + 1), ‖(1 - finiteOrthoProj (C (k + 1)) w) (E (w p))‖ ^ 2) +
        (∑ p ∈ C (k + 1), ∑ q ∈ C (k + 1),
          if cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
          then ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0) := by
      intro k hk
      let Cpos := (C (k + 1)).filter (fun p => cutSignA layers l σ (ld.lab p.1) p.2 = 1)
      let Cneg := (C (k + 1)).filter (fun p => cutSignA layers l σ (ld.lab p.1) p.2 = -1)
      have hdisj : Disjoint Cpos Cneg := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; linarith
      have hunion : Cpos ∪ Cneg = C (k + 1) := by
        ext p; simp only [Cpos, Cneg, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left,
          fun hp => (cutSignA_eq_one_or_neg_one layers l σ (ld.lab p.1) p.2).imp (⟨hp, ·⟩) (⟨hp, ·⟩)⟩
      have hexcess_card : ∑ p ∈ C (k + 1), cutSignA layers l σ (ld.lab p.1) p.2 =
          (Cpos.card : ℝ) - (Cneg.card : ℝ) := by
        rw [← hunion, Finset.sum_union hdisj]
        have h1 : ∑ p ∈ Cpos, cutSignA layers l σ (ld.lab p.1) p.2 = (Cpos.card : ℝ) := by
          rw [Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2]; simp [Cpos, Cneg]
        have h2 : ∑ p ∈ Cneg, cutSignA layers l σ (ld.lab p.1) p.2 = -(Cneg.card : ℝ) := by
          rw [Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2]; simp [Cpos, Cneg]
        linarith
      -- Generic half-bound: for any partition `M ∪ O = C (k + 1)` with uniform sign on `M` and `O`:
      have hhalf : ∀ (M O : Finset (ℕ × Bool)) (sM : ℝ),
          Disjoint M O → M ∪ O = C (k + 1) →
          (∀ p ∈ M, cutSignA layers l σ (ld.lab p.1) p.2 = sM) →
          (M.card : ℝ) - (O.card : ℝ) ≤
            (∑ p ∈ C (k + 1), ‖(1 - finiteOrthoProj (C (k + 1)) w) (E (w p))‖ ^ 2) +
            (∑ p ∈ C (k + 1), ∑ q ∈ C (k + 1),
              if cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
              then ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0) := by
        intro M O sM hMO hMunion hsM
        have hMsub : M ⊆ C (k + 1) := by rw [← hMunion]; exact Finset.subset_union_left
        have hOsub : O ⊆ C (k + 1) := by rw [← hMunion]; exact Finset.subset_union_right
        have hsumM : (M.card : ℝ) =
            (∑ p ∈ M, ∑ q ∈ M, ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2) +
            (∑ p ∈ M, ∑ q ∈ O, ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2) +
            (∑ p ∈ M, ‖(1 - finiteOrthoProj (C (k + 1)) w) (E (w p))‖ ^ 2) := by
          have h1 : ∀ p ∈ M, (1 : ℝ) =
              (∑ q ∈ M, ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2) + (∑ q ∈ O, ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2) +
              ‖(1 - finiteOrthoProj (C (k + 1)) w) (E (w p))‖ ^ 2 := by
            intro p hp
            have hpy := hpyth_proj (k + 1) hk (E (w p))
            rw [hE_norm, hC_on (k + 1) hk p (hMsub hp), one_pow, ← hMunion,
                Finset.sum_union hMO] at hpy
            simpa only [hMunion] using hpy
          calc (M.card : ℝ) = ∑ _p ∈ M, (1 : ℝ) := by simp
            _ = ∑ p ∈ M, ((∑ q ∈ M, ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2) + (∑ q ∈ O, ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2) +
                  ‖(1 - finiteOrthoProj (C (k + 1)) w) (E (w p))‖ ^ 2) := Finset.sum_congr rfl h1
            _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hcross : ∑ p ∈ M, ∑ q ∈ O, ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 ≤ (O.card : ℝ) := by
          rw [Finset.sum_comm]
          calc ∑ q ∈ O, ∑ p ∈ M, ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2
              ≤ ∑ _q ∈ O, (1 : ℝ) := by
                refine Finset.sum_le_sum fun q hq => ?_
                have hsym : ∀ p ∈ M, ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 = ‖⟪w p, E (w q)⟫_ℂ‖ ^ 2 := by
                  intro p _
                  rw [← ContinuousLinearMap.adjoint_inner_left E, hE.1, ← inner_conj_symm,
                      RCLike.norm_conj]
                rw [Finset.sum_congr rfl hsym]
                have hpy := hpyth_proj (k + 1) hk (E (w q))
                rw [hE_norm, hC_on (k + 1) hk q (hOsub hq), one_pow] at hpy
                have hsub_le : ∑ p ∈ M, ‖⟪w p, E (w q)⟫_ℂ‖ ^ 2 ≤
                    ∑ p ∈ C (k + 1), ‖⟪w p, E (w q)⟫_ℂ‖ ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => sq_nonneg _)
                linarith [sq_nonneg ‖(1 - finiteOrthoProj (C (k + 1)) w) (E (w q))‖]
            _ = (O.card : ℝ) := by simp
        have htail_le : ∑ p ∈ M, ‖(1 - finiteOrthoProj (C (k + 1)) w) (E (w p))‖ ^ 2 ≤
            ∑ p ∈ C (k + 1), ‖(1 - finiteOrthoProj (C (k + 1)) w) (E (w p))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => sq_nonneg _)
        have hsame_le : ∑ p ∈ M, ∑ q ∈ M, ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 ≤
            ∑ p ∈ C (k + 1), ∑ q ∈ C (k + 1),
              if cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
              then ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0 := by
          calc ∑ p ∈ M, ∑ q ∈ M, ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2
              ≤ ∑ p ∈ M, ∑ q ∈ C (k + 1),
                  if cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
                  then ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0 := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hrewrite : ∑ q ∈ M, ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 =
                    ∑ q ∈ M, if cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
                      then ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0 :=
                  Finset.sum_congr rfl fun q hq => by rw [hsM q hq, hsM p hp, ite_eq_left rfl]
                rw [hrewrite]
                exact Finset.sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => by split_ifs <;> positivity)
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ =>
                Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        linarith
      rw [hexcess_card, abs_le]
      -- Wait: `|a - b| ≤ X` is `abs_sub` or `le_of_le_of_eq` via `abs_le`? No, `abs_le` needs `-X ≤ a - b ≤ X`, which is `a - b ≤ X ∧ b - a ≤ X`!
      rw [← abs_le]
      rcases le_total (Cneg.card : ℝ) (Cpos.card : ℝ) with hle | hle
      · rw [abs_of_nonneg (by linarith)]
        exact hhalf Cpos Cneg 1 hdisj hunion (fun p hp => (Finset.mem_filter.mp hp).2)
      · rw [abs_of_nonpos (by linarith), neg_sub]
        exact hhalf Cneg Cpos (-1) hdisj.symm (by rw [Finset.union_comm]; exact hunion)
          (fun p hp => (Finset.mem_filter.mp hp).2)
    -- Helper: telescoping squared gaps `∑_{k ∈ Ico a b} (s k - s (k + 1))² ≤ (s a - s b)²`!
    have hgap_sq_sum_le : ∀ a b, a ≤ b →
        ∑ k ∈ Finset.Ico a b, (ld.s k - ld.s (k + 1)) ^ 2 ≤ (ld.s a - ld.s b) ^ 2 := by
      intro a b hab
      have htel : ∑ k ∈ Finset.Ico a b, (ld.s k - ld.s (k + 1)) = ld.s a - ld.s b := by
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ m ham ih => rw [Finset.sum_Ico_succ_top ham, ih]; ring
      rw [← htel]
      have hnn : ∀ k ∈ Finset.Ico a b, 0 ≤ ld.s k - ld.s (k + 1) := fun k _ =>
        sub_nonneg.mpr (ld.s_antitone (Nat.le_succ k))
      -- Sum of squares of nonneg reals ≤ square of sum!
      clear htel hab
      revert hnn
      induction (Finset.Ico a b) using Finset.induction_on with
      | empty => simp
      | insert x t hx ih =>
        intro hnn
        rw [Finset.sum_insert hx, Finset.sum_insert hx, add_sq]
        have hx0 := hnn x (Finset.mem_insert_self _ _)
        have ht0 : 0 ≤ ∑ y ∈ t, (ld.s y - ld.s (y + 1)) :=
          Finset.sum_nonneg fun y hy => hnn y (Finset.mem_insert_of_mem hy)
        have iht := ih (fun y hy => hnn y (Finset.mem_insert_of_mem hy))
        nlinarith
    -- Step B2: Bound the crossing part by `hsOpNormSq (D0' * E - E * D0')`!
    have hcross_part :
        ∑ k ∈ Finset.range R, ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
          (∑ p ∈ C (k + 1), ‖(1 - finiteOrthoProj (C (k + 1)) w) (E (w p))‖ ^ 2) ≤
        hsOpNormSq (D0' * E - E * D0') := by
      -- Express `‖(1 - P_{k+1}) x‖² = (∑_{k < i < R, c} |⟪w (i, c), x⟫|²) + ‖(1 - P_R) x‖²`!
      have hdecomp_tail : ∀ k < R, ∀ x : WithLp 2 (H_A × H_A),
          ‖(1 - finiteOrthoProj (C (k + 1)) w) x‖ ^ 2 =
            (∑ q ∈ (C R) \ (C (k + 1)), ‖⟪w q, x⟫_ℂ‖ ^ 2) + ‖(1 - finiteOrthoProj (C R) w) x‖ ^ 2 := by
        intro k hk x
        have h1 := hpyth_proj (k + 1) hk x
        have h2 := hpyth_proj R le_rfl x
        have hsub : C (k + 1) ⊆ C R := Finset.product_subset_product_left (Finset.range_mono hk)
        rw [← Finset.sum_sdiff hsub] at h2
        linarith
      -- Rewrite as a sum over `p ∈ C R`!
      have hswap :
          ∑ k ∈ Finset.range R, ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
            (∑ p ∈ C (k + 1), ‖(1 - finiteOrthoProj (C (k + 1)) w) (E (w p))‖ ^ 2) =
          ∑ p ∈ C R,
            ((∑ q ∈ C R, (if p.1 < q.1 then ∑ k ∈ Finset.Ico p.1 q.1, (ld.s k - ld.s (k + 1)) ^ 2 / 2 else 0) *
                ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2) +
             (∑ k ∈ Finset.Ico p.1 R, (ld.s k - ld.s (k + 1)) ^ 2 / 2) *
                ‖(1 - finiteOrthoProj (C R) w) (E (w p))‖ ^ 2) := by
        have h1 : ∀ k ∈ Finset.range R,
            ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
              (∑ p ∈ C (k + 1), ‖(1 - finiteOrthoProj (C (k + 1)) w) (E (w p))‖ ^ 2) =
            ∑ p ∈ C R, if p.1 ≤ k then
              ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
                ((∑ q ∈ C R, if k < q.1 then ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0) +
                 ‖(1 - finiteOrthoProj (C R) w) (E (w p))‖ ^ 2) else 0 := by
          intro k hk
          have hkR : k < R := Finset.mem_range.mp hk
          have hsub : C (k + 1) ⊆ C R := Finset.product_subset_product_left (Finset.range_mono hkR)
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hfilt : (C R).filter (fun p => p.1 ≤ k) = C (k + 1) := by
            ext ⟨j, b⟩; simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
              Finset.mem_univ, and_true]; omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hdecomp_tail k hkR (E (w p))]
          congr 2
          rw [← Finset.sum_filter]
          congr 1; ext ⟨i, c⟩
          simp only [C, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_univ, and_true]; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpR : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        have hsplit_k : ∀ k ∈ Finset.range R,
            (if p.1 ≤ k then ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
              ((∑ q ∈ C R, if k < q.1 then ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0) +
               ‖(1 - finiteOrthoProj (C R) w) (E (w p))‖ ^ 2) else 0) =
            (∑ q ∈ C R, if p.1 ≤ k ∧ k < q.1 then ((ld.s k - ld.s (k + 1)) ^ 2 / 2) * ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0) +
            (if p.1 ≤ k then ((ld.s k - ld.s (k + 1)) ^ 2 / 2) * ‖(1 - finiteOrthoProj (C R) w) (E (w p))‖ ^ 2 else 0) := by
          intro k _
          by_cases hpk : p.1 ≤ k
          · simp only [hpk, ↓reduceIte, true_and, mul_add, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : q.1 ≤ k <;> by_cases hsg :
              cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2 <;>
              simp [hq, hsg]
          · simp [hpk]
        rw [Finset.sum_congr rfl hsplit_k, Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        · refine Finset.sum_congr rfl fun q hq => ?_
          have hqR : q.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hq).1
          by_cases hpq : p.1 < q.1
          · rw [ite_eq_left hpq, Finset.sum_mul, ← Finset.sum_filter]
            congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          · rw [ite_eq_right hpq, zero_mul]
            refine Finset.sum_eq_zero fun k _ => by rw [ite_eq_right]; omega
        · rw [Finset.sum_mul, ← Finset.sum_filter]
          congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hswap]
      -- Bound each `p ∈ C R` term by `‖(D0' * E - E * D0') (w p)‖²`!
      have hper_p : ∀ p ∈ C R,
          ((∑ q ∈ C R, (if p.1 < q.1 then ∑ k ∈ Finset.Ico p.1 q.1, (ld.s k - ld.s (k + 1)) ^ 2 / 2 else 0) *
              ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2) +
           (∑ k ∈ Finset.Ico p.1 R, (ld.s k - ld.s (k + 1)) ^ 2 / 2) *
              ‖(1 - finiteOrthoProj (C R) w) (E (w p))‖ ^ 2) ≤
          ‖(D0' * E - E * D0') (w p)‖ ^ 2 := by
        intro p hp
        have hpR : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        rw [hpyth_proj R le_rfl ((D0' * E - E * D0') (w p))]
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun q _ => ?_
          by_cases hpq : p.1 < q.1
          · rw [ite_eq_left hpq]
            have hcoef : ∑ k ∈ Finset.Ico p.1 q.1, (ld.s k - ld.s (k + 1)) ^ 2 / 2 ≤ (r q.1 - r p.1) ^ 2 := by
              rw [← Finset.sum_div]
              have h1 := hgap_sq_sum_le p.1 q.1 (le_of_lt hpq)
              have hr2 : (r q.1 - r p.1) ^ 2 = (ld.s p.1 - ld.s q.1) ^ 2 / 2 := by
                unfold r; rw [← sub_div, div_pow, Real.sq_sqrt (by norm_num)]; ring
              rw [hr2]; linarith
            have hmat : ⟪w q, (D0' * E - E * D0') (w p)⟫_ℂ = ((r q.1 - r p.1 : ℝ) : ℂ) * ⟪w q, E (w p)⟫_ℂ := by
              have hD0'sa : ContinuousLinearMap.adjoint D0' = D0' := by
                unfold D0' augCompressedD
                rw [map_smulₛₗ, Complex.conj_ofReal, blockOp_adjoint, compressedD_selfAdjoint]
              rw [sub_apply, inner_sub_right, mul_apply_eq_comp,
                  mul_apply_eq_comp,
                  ← ContinuousLinearMap.adjoint_inner_left D0', hD0'sa,
                  hD0'_eig q, hD0'_eig p, inner_smul_left, map_smul, inner_smul_right,
                  Complex.conj_ofReal, Complex.ofReal_sub]
              ring
            rw [hmat, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
            exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
          · rw [ite_eq_right hpq, zero_mul]; exact sq_nonneg _
        · have hcoef : ∑ k ∈ Finset.Ico p.1 R, (ld.s k - ld.s (k + 1)) ^ 2 / 2 ≤ (r p.1 - r R) ^ 2 := by
            rw [← Finset.sum_div]
            have h1 := hgap_sq_sum_le p.1 R (le_of_lt hpR)
            have hr2 : (r p.1 - r R) ^ 2 = (ld.s p.1 - ld.s R) ^ 2 / 2 := by
              unfold r; rw [← sub_div, div_pow, Real.sq_sqrt (by norm_num)]
            rw [hr2]; linarith
          -- `Q_R` commutes with `D0'`!
          set QR := (1 : WithLp 2 (H_A × H_A) →L[ℂ] _) - finiteOrthoProj (C R) w
          have hQR_comm : QR * D0' = D0' * QR := by
            have hPR_comm : finiteOrthoProj (C R) w * D0' = D0' * finiteOrthoProj (C R) w := by
              have hD0'sa : ContinuousLinearMap.adjoint D0' = D0' := by
                unfold D0' augCompressedD
                rw [map_smulₛₗ, Complex.conj_ofReal, blockOp_adjoint, compressedD_selfAdjoint]
              ext x
              rw [mul_apply_eq_comp,
                  mul_apply_eq_comp,
                  finiteOrthoProj_apply, finiteOrthoProj_apply, map_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [map_smul, hD0'_eig q, ← ContinuousLinearMap.adjoint_inner_left D0', hD0'sa,
                  hD0'_eig q, inner_smul_left, Complex.conj_ofReal, smul_smul, mul_comm]
            dsimp only [QR]; rw [sub_mul, mul_sub, one_mul, mul_one, hPR_comm]
          have hQR_orth : ∀ j < R, ∀ b : Bool, ⟪w (j, b), QR (E (w p))⟫_ℂ = 0 := by
            intro j hj b
            have hmem : (j, b) ∈ C R := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_univ b⟩
            have hP_w : finiteOrthoProj (C R) w (w (j, b)) = w (j, b) := by
              rw [finiteOrthoProj_apply, Finset.sum_eq_single (j, b)]
              · rw [inner_self_eq_norm_sq_to_K, hC_on R le_rfl (j, b) hmem]; simp
              · intro q _ hqne; rw [hw_orth q (j, b) hqne, zero_smul]
              · intro h; exact absurd hmem h
            have hQR_sa : ContinuousLinearMap.adjoint QR = QR := by
              dsimp only [QR]; rw [map_sub, adjoint_one_eq, finiteOrthoProj_selfAdjoint]
            rw [← ContinuousLinearMap.adjoint_inner_left QR, hQR_sa]
            change ⟪w (j, b) - finiteOrthoProj (C R) w (w (j, b)), E (w p)⟫_ℂ = 0
            rw [hP_w, sub_self, inner_zero_left]
          have htail := hD0'_tail_bound R (QR (E (w p))) hQR_orth
          have hQR_comm_apply : QR ((D0' * E - E * D0') (w p)) =
              D0' (QR (E (w p))) - (r p.1 : ℂ) • QR (E (w p)) := by
            rw [sub_apply (D0' * E) (E * D0'), map_sub, mul_apply_eq_comp,
                mul_apply_eq_comp, hD0'_eig p, map_smul, map_smul]
            have h1 : QR (D0' (E (w p))) = D0' (QR (E (w p))) := by
              have := congrArg (fun T : WithLp 2 (H_A × H_A) →L[ℂ] _ => T (E (w p))) hQR_comm
              simpa [mul_apply_eq_comp] using this
            rw [h1]
          have hnorm_ge : (r p.1 - r R) * ‖QR (E (w p))‖ ≤ ‖QR ((D0' * E - E * D0') (w p))‖ := by
            rw [hQR_comm_apply]
            have hrev : ‖(r p.1 : ℂ) • QR (E (w p))‖ - ‖D0' (QR (E (w p)))‖ ≤
                ‖D0' (QR (E (w p))) - (r p.1 : ℂ) • QR (E (w p))‖ := by
              have h1 := norm_sub_norm_le ((r p.1 : ℂ) • QR (E (w p))) (D0' (QR (E (w p))))
              rw [norm_sub_rev] at h1; exact h1
            have hrp_nn : 0 ≤ r p.1 := div_nonneg (ld.s_nonneg p.1) (Real.sqrt_nonneg 2)
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrp_nn] at hrev
            linarith
          have hr_diff_nn : 0 ≤ r p.1 - r R :=
            sub_nonneg.mpr (div_le_div_of_nonneg_right (ld.s_antitone (le_of_lt hpR)) (Real.sqrt_nonneg 2))
          have hsq_ge : (r p.1 - r R) ^ 2 * ‖QR (E (w p))‖ ^ 2 ≤ ‖QR ((D0' * E - E * D0') (w p))‖ ^ 2 := by
            have := pow_le_pow_left₀ (mul_nonneg hr_diff_nn (norm_nonneg _)) hnorm_ge 2
            rwa [mul_pow] at this
          calc (∑ k ∈ Finset.Ico p.1 R, (ld.s k - ld.s (k + 1)) ^ 2 / 2) * ‖QR (E (w p))‖ ^ 2
              ≤ (r p.1 - r R) ^ 2 * ‖QR (E (w p))‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
            _ ≤ ‖QR ((D0' * E - E * D0') (w p))‖ ^ 2 := hsq_ge
      calc ∑ p ∈ C R, _ ≤ ∑ p ∈ C R, ‖(D0' * E - E * D0') (w p)‖ ^ 2 := Finset.sum_le_sum hper_p
        _ ≤ hsOpNormSq (D0' * E - E * D0') :=
            sum_sq_norm_apply_le_hsOpNormSq (C R) w
              (fun i _ j _ hij => hw_orth i j hij) (fun q hq => Or.inl (hC_on R le_rfl q hq))
              (isHSOp_sub (isHSOp_mul_right (isHSOp_smul _ (isHSOp_blockOp (isHSOp_compressedD S) 1 0 0 1)) E)
                (isHSOp_mul_left E (isHSOp_smul _ (isHSOp_blockOp (isHSOp_compressedD S) 1 0 0 1))))
    -- Step B3: Bound the same-sign above-cut part by `(1/4) * hsOpNormSq ((A * E + E * A) * D0')`!
    have hsame_part :
        ∑ k ∈ Finset.range R, ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
          (∑ p ∈ C (k + 1), ∑ q ∈ C (k + 1),
            if cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
            then ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0) ≤
        (1 / 4 : ℝ) * hsOpNormSq ((A * E + E * A) * D0') := by
      have hswap :
          ∑ k ∈ Finset.range R, ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
            (∑ p ∈ C (k + 1), ∑ q ∈ C (k + 1),
              if cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
              then ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0) =
          ∑ p ∈ C R, ∑ q ∈ C R,
            (if cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
             then (∑ k ∈ Finset.Ico (max p.1 q.1) R, (ld.s k - ld.s (k + 1)) ^ 2 / 2) *
               ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2
             else 0) := by
        have h1 : ∀ k ∈ Finset.range R,
            ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
              (∑ p ∈ C (k + 1), ∑ q ∈ C (k + 1),
                if cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
                then ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0) =
            ∑ p ∈ C R, ∑ q ∈ C R,
              if p.1 ≤ k ∧ q.1 ≤ k ∧ cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
              then ((ld.s k - ld.s (k + 1)) ^ 2 / 2) * ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0 := by
          intro k hk
          have hkR : k < R := Finset.mem_range.mp hk
          have hfilt : (C R).filter (fun p => p.1 ≤ k) = C (k + 1) := by
            ext ⟨j, b⟩; simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
              Finset.mem_univ, and_true]; omega
          rw [Finset.mul_sum, ← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hpk : p.1 ≤ k
          · simp only [hpk, ↓reduceIte, true_and, Finset.mul_sum, ← hfilt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq : q.1 ≤ k <;> by_cases hsg :
              cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2 <;>
              simp [hq, hsg]
          · simp [hpk]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q hq => ?_
        by_cases hsg : cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
        · simp only [hsg, ↓reduceIte, and_true, Finset.sum_mul, ← Finset.sum_filter]
          congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        · simp [hsg]
      rw [hswap]
      have hper_p : ∀ p ∈ C R,
          (∑ q ∈ C R,
            if cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
            then (∑ k ∈ Finset.Ico (max p.1 q.1) R, (ld.s k - ld.s (k + 1)) ^ 2 / 2) *
              ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2
            else 0) ≤
          (1 / 4 : ℝ) * ‖((A * E + E * A) * D0') (w p)‖ ^ 2 := by
        intro p hp
        have hpR : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        have hsum_q :
            (∑ q ∈ C R,
              if cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
              then (∑ k ∈ Finset.Ico (max p.1 q.1) R, (ld.s k - ld.s (k + 1)) ^ 2 / 2) *
                ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2
              else 0) ≤
            (1 / 4 : ℝ) * ∑ q ∈ C R, ‖⟪w q, ((A * E + E * A) * D0') (w p)⟫_ℂ‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q hq => ?_
          have hqR : q.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hq).1
          by_cases hsg : cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
          · rw [ite_eq_left hsg]
            have hcoef : ∑ k ∈ Finset.Ico (max p.1 q.1) R, (ld.s k - ld.s (k + 1)) ^ 2 / 2 ≤ (r p.1) ^ 2 := by
              rw [← Finset.sum_div]
              have h1 := hgap_sq_sum_le (max p.1 q.1) R (max_le (le_of_lt hpR) (le_of_lt hqR))
              have h2 : ld.s (max p.1 q.1) - ld.s R ≤ ld.s p.1 := by
                have := ld.s_antitone (le_max_left p.1 q.1)
                linarith [ld.s_nonneg R]
              have h3 : 0 ≤ ld.s (max p.1 q.1) - ld.s R :=
                sub_nonneg.mpr (ld.s_antitone (max_le (le_of_lt hpR) (le_of_lt hqR)))
              have hr2 : (r p.1) ^ 2 = (ld.s p.1) ^ 2 / 2 := by
                unfold r; rw [div_pow, Real.sq_sqrt (by norm_num)]
              rw [hr2]; nlinarith [ld.s_nonneg p.1]
            have hmat : ⟪w q, ((A * E + E * A) * D0') (w p)⟫_ℂ =
                ((2 * cutSignA layers l σ (ld.lab p.1) p.2 * r p.1 : ℝ) : ℂ) * ⟪w q, E (w p)⟫_ℂ := by
              rw [mul_apply_eq_comp, hD0'_eig p, map_smul,
                  inner_smul_right, add_apply, inner_add_right,
                  mul_apply_eq_comp,
                  mul_apply_eq_comp,
                  ← ContinuousLinearMap.adjoint_inner_left A, hA.1, hA_eig l σ q, hA_eig l σ p,
                  inner_smul_left, map_smul, inner_smul_right, Complex.conj_ofReal, hsg]
              push_cast; ring
            rw [hmat, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
            have hsq4 : (2 * cutSignA layers l σ (ld.lab p.1) p.2 * r p.1) ^ 2 = 4 * (r p.1) ^ 2 := by
              have hcsq := cutSignA_sq layers l σ (ld.lab p.1) p.2
              nlinarith
            rw [hsq4]
            have h14 : (1 / 4 : ℝ) * (4 * (r p.1) ^ 2 * ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2) =
                (r p.1) ^ 2 * ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 := by ring
            rw [h14]
            exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
          · rw [ite_eq_right hsg]; positivity
        have hpy := hpyth_proj R le_rfl (((A * E + E * A) * D0') (w p))
        have hle_n : ∑ q ∈ C R, ‖⟪w q, ((A * E + E * A) * D0') (w p)⟫_ℂ‖ ^ 2 ≤
            ‖((A * E + E * A) * D0') (w p)‖ ^ 2 := by
          linarith [sq_nonneg ‖(1 - finiteOrthoProj (C R) w) (((A * E + E * A) * D0') (w p))‖]
        linarith
      calc ∑ p ∈ C R, _ ≤ ∑ p ∈ C R, (1 / 4 : ℝ) * ‖((A * E + E * A) * D0') (w p)‖ ^ 2 :=
            Finset.sum_le_sum hper_p
        _ = (1 / 4 : ℝ) * ∑ p ∈ C R, ‖((A * E + E * A) * D0') (w p)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 4 : ℝ) * hsOpNormSq ((A * E + E * A) * D0') :=
            mul_le_mul_of_nonneg_left
              (sum_sq_norm_apply_le_hsOpNormSq (C R) w
              (fun i _ j _ hij => hw_orth i j hij) (fun q hq => Or.inl (hC_on R le_rfl q hq))
                (isHSOp_mul_left _ (isHSOp_smul _ (isHSOp_blockOp (isHSOp_compressedD S) 1 0 0 1))))
              (by norm_num)
    -- Combine B1, B2, B3!
    calc ∑ k ∈ Finset.range R, ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
            |∑ p ∈ C (k + 1), cutSignA layers l σ (ld.lab p.1) p.2|
        ≤ ∑ k ∈ Finset.range R, ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
            ((∑ p ∈ C (k + 1), ‖(1 - finiteOrthoProj (C (k + 1)) w) (E (w p))‖ ^ 2) +
             (∑ p ∈ C (k + 1), ∑ q ∈ C (k + 1),
               if cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
               then ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0)) :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left (hcut_cost k (Finset.mem_range.mp hk)) (by positivity)
      _ = (∑ k ∈ Finset.range R, ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
            (∑ p ∈ C (k + 1), ‖(1 - finiteOrthoProj (C (k + 1)) w) (E (w p))‖ ^ 2)) +
          (∑ k ∈ Finset.range R, ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
            (∑ p ∈ C (k + 1), ∑ q ∈ C (k + 1),
              if cutSignA layers l σ (ld.lab q.1) q.2 = cutSignA layers l σ (ld.lab p.1) p.2
              then ‖⟪w q, E (w p)⟫_ℂ‖ ^ 2 else 0)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ hsOpNormSq (D0' * E - E * D0') + (1 / 4 : ℝ) * hsOpNormSq ((A * E + E * A) * D0') :=
          add_le_add hcross_part hsame_part
  -- Step C: Combine Step A and Step B for every finite prefix `Finset.range N`!
  have hprefix : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (if ¬ d ∣ (k + 1) then (ld.s k - ld.s (k + 1)) ^ 2 else 0) ≤ 2 * B := by
    intro N
    -- Let `R ≤ N` be the positive prefix of `ld.s` inside `range N`!
    let R : ℕ := if h : ∃ j < N, ld.s j = 0 then Nat.find h else N
    have hRle : R ≤ N := by
      dsimp only [R]; split_ifs with h
      · exact le_of_lt (Nat.find_spec h).1
      · exact le_rfl
    have hRpos : ∀ j < R, 0 < ld.s j := by
      intro j hj
      dsimp only [R] at hj
      split_ifs at hj with h
      · have hne : ¬ (j < N ∧ ld.s j = 0) := Nat.find_min h hj
        have hjN : j < N := lt_of_lt_of_le hj (le_of_lt (Nat.find_spec h).1)
        exact lt_of_le_of_ne (ld.s_nonneg j) (fun heq => hne ⟨hjN, heq.symm⟩)
      · push Not at h
        exact lt_of_le_of_ne (ld.s_nonneg j) (Ne.symm (h j hj))
    -- Only use `k ∈ range N \ range R` where `R < N` forces `ld.s R = 0`!
    have hsum_eq : ∑ k ∈ Finset.range N, (if ¬ d ∣ (k + 1) then (ld.s k - ld.s (k + 1)) ^ 2 else 0) =
        ∑ k ∈ Finset.range R, (if ¬ d ∣ (k + 1) then (ld.s k - ld.s (k + 1)) ^ 2 else 0) := by
      rw [← Finset.sum_range_add_sum_Ico _ hRle]
      have hzero : ∑ k ∈ Finset.Ico R N, (if ¬ d ∣ (k + 1) then (ld.s k - ld.s (k + 1)) ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hRk : R ≤ k := (Finset.mem_Ico.mp hk).1
        have hkN : k < N := (Finset.mem_Ico.mp hk).2
        have hRlt : R < N := lt_of_le_of_lt hRk hkN
        have hR0 : ld.s R = 0 := by
          dsimp only [R] at hRlt ⊢
          split_ifs at hRlt ⊢ with h
          · exact (Nat.find_spec h).2
          · exact absurd hRlt (lt_irrefl N)
        have hsk : ld.s k = 0 := le_antisymm (hR0 ▸ ld.s_antitone hRk) (ld.s_nonneg k)
        have hsk1 : ld.s (k + 1) = 0 := le_antisymm (hR0 ▸ ld.s_antitone (by omega)) (ld.s_nonneg _)
        simp [hsk, hsk1]
      rw [hzero, add_zero]
    rw [hsum_eq]
    have hhalf_le : (1 / 2 : ℝ) * ∑ k ∈ Finset.range R,
        (if ¬ d ∣ (k + 1) then (ld.s k - ld.s (k + 1)) ^ 2 else 0) ≤ B := by
      calc (1 / 2 : ℝ) * ∑ k ∈ Finset.range R,
            (if ¬ d ∣ (k + 1) then (ld.s k - ld.s (k + 1)) ^ 2 else 0)
          = ∑ k ∈ Finset.range R,
              (if ¬ d ∣ (k + 1) then (ld.s k - ld.s (k + 1)) ^ 2 / 2 else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        _ ≤ ∑ k ∈ Finset.range R, ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
              (∑ l : Fin L, (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
                |∑ p ∈ Finset.range (k + 1) ×ˢ (Finset.univ : Finset Bool),
                  cutSignA layers l σ (ld.lab p.1) p.2|) := by
              refine Finset.sum_le_sum fun k _ => ?_
              by_cases hnd : ¬ d ∣ (k + 1)
              · rw [ite_eq_left hnd]
                have := hexcess_ge_one k hnd
                nlinarith [sq_nonneg (ld.s k - ld.s (k + 1))]
              · rw [ite_eq_right hnd]
                exact mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
                    (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        _ = ∑ l : Fin L, (2 ^ d : ℝ)⁻¹ * ∑ σ : Fin d → Bool,
              ∑ k ∈ Finset.range R, ((ld.s k - ld.s (k + 1)) ^ 2 / 2) *
                |∑ p ∈ Finset.range (k + 1) ×ˢ (Finset.univ : Finset Bool),
                  cutSignA layers l σ (ld.lab p.1) p.2| := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => ?_
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
        _ ≤ B := by
              refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun σ _ => hfixed_bound R hRpos l σ) (by positivity)
    linarith
  have hsumm := summable_of_sum_range_le (fun _ => by split_ifs <;> positivity) hprefix
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hprefix⟩

end SpectralCuts

/-! ### 4. Connected Robust Extraction (`≤ 24 * d * √ε`) and Disconnected Counterexample -/

section Part1Main

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

set_option maxHeartbeats 1800000 in
/-- Connected robust extraction in Part 1:
for any connected valid layer system (`d ≥ 2`, `L ≥ 1`) and strategy with `scoreG ≥ L - ε`,
there exist local isometries into `PiLp 2 (fun _ : Fin d => WithLp 2 (H_A × H_A))` and
`PiLp 2 (fun _ : Fin d => WithLp 2 (H_B × H_B))` (the `d`-dimensional target register tensored
with the auxiliary spaces `WithLp 2 (H_A × H_A)` and `WithLp 2 (H_B × H_B)`) and a unit
auxiliary state `ξ` extracting `Φ_d` with error `≤ 24 * d * √ε`. -/
lemma part1_connected_extraction {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (layers : Fin L → LayerPartition d) (hvalid : ∀ l, IsValidLayerPartition (layers l))
    (hconn : IsConnectedLayerGraph layers)
    (S : QuantumStrategy d L H_A H_B) {ε : ℝ} (hε : 0 ≤ ε)
    (hscore : (L : ℝ) - ε ≤ scoreG layers S) :
    ∃ (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => WithLp 2 (H_A × H_A)))
      (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => WithLp 2 (H_B × H_B)))
      (ξ : StrongDual ℂ (WithLp 2 (H_B × H_B)) →L[ℂ] WithLp 2 (H_A × H_A)),
      IsUnitBipartiteState ξ ∧
      extractionError (maxEntCoeff d) S.psi V_A V_B ξ ≤ 24 * (d : ℝ) * Real.sqrt ε := by
  have hd_pos : 0 < d := by omega
  have hsec2 := section2_B_le_80_eps layers hvalid S hscore
  have hgap := section2_divisibility_gap_bound hd layers hvalid hconn S
  let ld := labelEigenDecomp hd_pos (S.A_pvm 0)
    (sqrtRhoA_selfAdjoint S.psi) (sqrtRhoA_pos S.psi) (isHSOp_sqrtRhoA S.psi_unit.1)
  let sd := schmidtDecomp S.psi_unit.1
  let sp := hsPosSpectral (sqrtRhoA_selfAdjoint S.psi) (sqrtRhoA_pos S.psi) (isHSOp_sqrtRhoA S.psi_unit.1)
  -- `sd.s = sp.s` and `sd.e = sp.e` by definition of `schmidtDecomp`!
  have hsd_hasSum : ∀ x : H_A, HasSum (fun k => ((sd.s k : ℂ) * ⟪sd.e k, x⟫_ℂ) • sd.e k)
      (sqrtRhoA S.psi x) := sp.hasSum_apply
  -- Step 1: `∑' k, (sd.s k - ld.s k)² ≤ hsOpNormSq (D - D0) ≤ 4 * ε`!
  have hdiff_s_ld := tsum_sq_sub_le_hsOpNormSq_sub
    (sqrtRhoA_selfAdjoint S.psi) (compressedD_selfAdjoint S)
    (isHSOp_sqrtRhoA S.psi_unit.1) (isHSOp_compressedD S)
    sd.s_nonneg ld.s_nonneg sd.s_antitone ld.s_antitone
    sd.e_norm_of_s_pos sd.e_zero_of_s_zero ld.u_norm_of_s_pos ld.u_zero_of_s_zero
    sd.e_orth ld.u_orth sd.D_apply_e ld.D0_apply_u
    sd.s_sq_summable ld.s_sq_summable
    (by rw [hsOpNormSq_sqrtRhoA, sd.hsNormSq_eq]) ld.hsOpNormSq_D0_eq
    hsd_hasSum ld.hasSum_D0
  have hLh2 : hsOpNormSq (sqrtRhoA S.psi - compressedD S) ≤ 4 * ε := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hnn := hsOpNormSq_nonneg (sqrtRhoA S.psi - compressedD S)
    nlinarith [hsec2.1]
  have hs_ld_le : ∑' k, (sd.s k - ld.s k) ^ 2 ≤ 4 * ε := le_trans hdiff_s_ld.2 hLh2
  -- Step 2: Packet means `μ m` and repeated sequence `w k = μ (k / d)`, with `∑' (ld.s k - w k)² ≤ 80 d² ε`!
  let μ : ℕ → ℝ := fun m => (∑ r : Fin d, ld.s (d * m + r.val)) / (d : ℝ)
  let w : ℕ → ℝ := fun k => μ (k / d)
  have hpacket_var : ∀ m : ℕ,
      ∑ r : Fin d, (ld.s (d * m + r.val) - μ m) ^ 2 ≤
        ((d : ℝ) ^ 2 / 2) * ∑ t ∈ Finset.range (d - 1), (ld.s (d * m + t) - ld.s (d * m + t + 1)) ^ 2 := by
    intro m
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    -- Variance identity: `∑_r (x_r - μ)² = (1 / (2 d)) ∑_{r₁, r₂} (x_{r₁} - x_{r₂})²`!
    have hvar : ∑ r : Fin d, (ld.s (d * m + r.val) - μ m) ^ 2 =
        (1 / (2 * (d : ℝ))) * ∑ r₁ : Fin d, ∑ r₂ : Fin d,
          (ld.s (d * m + r₁.val) - ld.s (d * m + r₂.val)) ^ 2 := by
      have h1 : ∀ r₁ r₂ : Fin d,
          (ld.s (d * m + r₁.val) - ld.s (d * m + r₂.val)) ^ 2 =
          (ld.s (d * m + r₁.val)) ^ 2 - 2 * ld.s (d * m + r₁.val) * ld.s (d * m + r₂.val) +
          (ld.s (d * m + r₂.val)) ^ 2 := fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmid : ∑ r₁ : Fin d, ∑ r₂ : Fin d, 2 * ld.s (d * m + r₁.val) * ld.s (d * m + r₂.val) =
          2 * (∑ r : Fin d, ld.s (d * m + r.val)) ^ 2 := by
        have hpull : ∀ r₁ : Fin d, ∑ r₂ : Fin d, 2 * ld.s (d * m + r₁.val) * ld.s (d * m + r₂.val) =
            (2 * ld.s (d * m + r₁.val)) * ∑ r₂ : Fin d, ld.s (d * m + r₂.val) :=
          fun r₁ => (Finset.mul_sum _ _ _).symm
        simp_rw [hpull, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [hmid]
      have hlhs : ∑ r : Fin d, (ld.s (d * m + r.val) - μ m) ^ 2 =
          (∑ r : Fin d, (ld.s (d * m + r.val)) ^ 2) - (∑ r : Fin d, ld.s (d * m + r.val)) ^ 2 / (d : ℝ) := by
        have h2 : ∀ r : Fin d, (ld.s (d * m + r.val) - μ m) ^ 2 =
            (ld.s (d * m + r.val)) ^ 2 - 2 * μ m * ld.s (d * m + r.val) + (μ m) ^ 2 := fun _ => by ring
        simp_rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [μ]; field_simp [hd_ne]; ring
      rw [hlhs]; simp only [← Finset.mul_sum]; field_simp [hd_ne]; ring
    rw [hvar]
    -- Every `r₁, r₂` satisfies `(x_{r₁} - x_{r₂})² ≤ (x_0 - x_{d-1})² ≤ (d - 1) ∑_{t < d - 1} g(dm+t)²`!
    have hrange : (ld.s (d * m) - ld.s (d * m + (d - 1))) ^ 2 ≤
        ((d - 1 : ℕ) : ℝ) * ∑ t ∈ Finset.range (d - 1), (ld.s (d * m + t) - ld.s (d * m + t + 1)) ^ 2 := by
      have htel : ∑ t ∈ Finset.range (d - 1), (ld.s (d * m + t) - ld.s (d * m + t + 1)) =
          ld.s (d * m) - ld.s (d * m + (d - 1)) := by
        have hgen : ∀ n : ℕ, ∑ t ∈ Finset.range n, (ld.s (d * m + t) - ld.s (d * m + t + 1)) =
            ld.s (d * m) - ld.s (d * m + n) := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; ring
        exact hgen (d - 1)
      rw [← htel]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (d - 1))
        (fun _ => (1 : ℝ)) (fun t => ld.s (d * m + t) - ld.s (d * m + t + 1))
      simpa using hcs
    have hpair_le : ∀ r₁ r₂ : Fin d,
        (ld.s (d * m + r₁.val) - ld.s (d * m + r₂.val)) ^ 2 ≤
        if r₁ = r₂ then 0 else (ld.s (d * m) - ld.s (d * m + (d - 1))) ^ 2 := by
      intro r₁ r₂
      by_cases h12 : r₁ = r₂
      · simp [h12]
      · rw [ite_eq_right h12]
        have hlo1 : ld.s (d * m + (d - 1)) ≤ ld.s (d * m + r₁.val) := ld.s_antitone (by omega)
        have hhi1 : ld.s (d * m + r₁.val) ≤ ld.s (d * m) := ld.s_antitone (by omega)
        have hlo2 : ld.s (d * m + (d - 1)) ≤ ld.s (d * m + r₂.val) := ld.s_antitone (by omega)
        have hhi2 : ld.s (d * m + r₂.val) ≤ ld.s (d * m) := ld.s_antitone (by omega)
        have habs : |ld.s (d * m + r₁.val) - ld.s (d * m + r₂.val)| ≤
            ld.s (d * m) - ld.s (d * m + (d - 1)) := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [sq_abs (ld.s (d * m + r₁.val) - ld.s (d * m + r₂.val)),
                   abs_nonneg (ld.s (d * m + r₁.val) - ld.s (d * m + r₂.val))]
    have hsum_pairs : ∑ r₁ : Fin d, ∑ r₂ : Fin d,
        (ld.s (d * m + r₁.val) - ld.s (d * m + r₂.val)) ^ 2 ≤
        ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) * (ld.s (d * m) - ld.s (d * m + (d - 1))) ^ 2 := by
      calc _ ≤ ∑ r₁ : Fin d, ∑ r₂ : Fin d,
              if r₁ = r₂ then 0 else (ld.s (d * m) - ld.s (d * m + (d - 1))) ^ 2 :=
            Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => hpair_le r₁ r₂
        _ = ∑ r₁ : Fin d, ((d - 1 : ℕ) : ℝ) * (ld.s (d * m) - ld.s (d * m + (d - 1))) ^ 2 := by
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            have flip (r₂ : Fin d) (t : ℝ) :
                (if r₁ = r₂ then 0 else t) = (if ¬ r₁ = r₂ then t else 0) := by
              by_cases h : r₁ = r₂ <;> simp [h]
            simp_rw [flip]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.univ : Finset (Fin d)).filter (fun r₂ => ¬ r₁ = r₂)).card = d - 1 := by
              have h1 : (Finset.univ : Finset (Fin d)).filter (fun r₂ => ¬ r₁ = r₂) =
                  Finset.univ.erase r₁ := by ext x; simp [eq_comm]
              rw [h1, Finset.card_erase_of_mem (Finset.mem_univ r₁), Finset.card_univ, Fintype.card_fin]
            rw [hcard]
        _ = ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) * (ld.s (d * m) - ld.s (d * m + (d - 1))) ^ 2 := by
            simp [Finset.sum_const, mul_assoc]
    have hd1_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range (d - 1), (ld.s (d * m + t) - ld.s (d * m + t + 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (1 / (2 * (d : ℝ))) * ∑ r₁ : Fin d, ∑ r₂ : Fin d,
            (ld.s (d * m + r₁.val) - ld.s (d * m + r₂.val)) ^ 2
        ≤ (1 / (2 * (d : ℝ))) * (((d : ℝ) * ((d - 1 : ℕ) : ℝ)) *
            (ld.s (d * m) - ld.s (d * m + (d - 1))) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_pairs (by positivity)
      _ ≤ (1 / (2 * (d : ℝ))) * (((d : ℝ) * ((d - 1 : ℕ) : ℝ)) *
            (((d - 1 : ℕ) : ℝ) * ∑ t ∈ Finset.range (d - 1), (ld.s (d * m + t) - ld.s (d * m + t + 1)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrange (by positivity)) (by positivity)
      _ = (((d - 1 : ℕ) : ℝ) ^ 2 / 2) *
            ∑ t ∈ Finset.range (d - 1), (ld.s (d * m + t) - ld.s (d * m + t + 1)) ^ 2 := by
          field_simp [hd_ne]
      _ ≤ ((d : ℝ) ^ 2 / 2) *
            ∑ t ∈ Finset.range (d - 1), (ld.s (d * m + t) - ld.s (d * m + t + 1)) ^ 2 := by
          gcongr
  have hld_w_prefix : ∀ N : ℕ, ∑ k ∈ Finset.range N, (ld.s k - w k) ^ 2 ≤ 80 * (d : ℝ) ^ 2 * ε := by
    intro N
    let M := N / d + 1
    have hNM : N ≤ d * M := by
      dsimp only [M]
      rw [Nat.mul_add, Nat.mul_one]
      have hmod := Nat.mod_lt N (by omega : 0 < d)
      have hdiv := Nat.mod_add_div N d
      omega
    have hblock_sum : ∑ k ∈ Finset.range (d * M), (ld.s k - w k) ^ 2 =
        ∑ m ∈ Finset.range M, ∑ r : Fin d, (ld.s (d * m + r.val) - μ m) ^ 2 := by
      clear hNM
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun r => (ld.s (d * M + r) - μ M) ^ 2)]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hdiv : (d * M + r) / d = M := by
          rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero]
        simp [w, hdiv]
    have hgap_sum : ∑ m ∈ Finset.range M, ∑ t ∈ Finset.range (d - 1),
        (ld.s (d * m + t) - ld.s (d * m + t + 1)) ^ 2 ≤
        ∑ k ∈ Finset.range (d * M), if ¬ d ∣ (k + 1) then (ld.s k - ld.s (k + 1)) ^ 2 else 0 := by
      -- Every `(m, t)` with `m < M, t < d - 1` maps injectively to `k = d * m + t < d * M` with `¬ d ∣ (k + 1)`!
      let f : ℕ × ℕ → ℕ := fun p => d * p.1 + p.2
      have h1 : ∑ m ∈ Finset.range M, ∑ t ∈ Finset.range (d - 1),
          (ld.s (d * m + t) - ld.s (d * m + t + 1)) ^ 2 =
          ∑ p ∈ Finset.range M ×ˢ Finset.range (d - 1),
            if ¬ d ∣ (f p + 1) then (ld.s (f p) - ld.s (f p + 1)) ^ 2 else 0 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t ht => ?_
        have ht' : t < d - 1 := Finset.mem_range.mp ht
        have hnd : ¬ d ∣ (d * m + t + 1) := by
          intro hdiv
          have hmod : (d * m + (t + 1)) % d = 0 := Nat.mod_eq_zero_of_dvd (by simpa [add_assoc] using hdiv)
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        simp [f, hnd]
      rw [h1]
      have hinj : Set.InjOn f ↑(Finset.range M ×ˢ Finset.range (d - 1)) := by
        rintro ⟨m₁, t₁⟩ h₁ ⟨m₂, t₂⟩ h₂ heq
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h₁ h₂
        dsimp only [f] at heq
        have ht_eq : t₁ = t₂ := by
          have hm := congrArg (· % d) heq
          simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : t₁ < d),
            Nat.mod_eq_of_lt (by omega : t₂ < d)] using hm
        have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hd_pos (by omega)
        exact Prod.ext hm_eq ht_eq
      rw [← Finset.sum_image (f := fun k => if ¬ d ∣ (k + 1) then (ld.s k - ld.s (k + 1)) ^ 2 else 0) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by split_ifs <;> positivity)
      intro k hk
      obtain ⟨⟨m, t⟩, hmt, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hm, ht⟩ := Finset.mem_product.mp hmt
      rw [Finset.mem_range] at hm ht ⊢
      have hlt : d * m + t < d * m + d := by omega
      have hle : d * (m + 1) ≤ d * M := Nat.mul_le_mul_left d hm
      rw [Nat.mul_add, Nat.mul_one] at hle
      exact hlt.trans_le hle
    have hgap_tsum_le : ∑ k ∈ Finset.range (d * M),
        (if ¬ d ∣ (k + 1) then (ld.s k - ld.s (k + 1)) ^ 2 else 0) ≤ 160 * ε := by
      calc _ ≤ ∑' k, (if ¬ d ∣ (k + 1) then (ld.s k - ld.s (k + 1)) ^ 2 else 0) :=
            hgap.1.sum_le_tsum _ (fun _ _ => by split_ifs <;> positivity)
        _ ≤ 2 * _ := hgap.2
        _ ≤ 2 * (80 * ε) := by linarith [hsec2.2]
        _ = 160 * ε := by ring
    calc ∑ k ∈ Finset.range N, (ld.s k - w k) ^ 2
        ≤ ∑ k ∈ Finset.range (d * M), (ld.s k - w k) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) (fun _ _ _ => sq_nonneg _)
      _ = ∑ m ∈ Finset.range M, ∑ r : Fin d, (ld.s (d * m + r.val) - μ m) ^ 2 := hblock_sum
      _ ≤ ∑ m ∈ Finset.range M, ((d : ℝ) ^ 2 / 2) *
            ∑ t ∈ Finset.range (d - 1), (ld.s (d * m + t) - ld.s (d * m + t + 1)) ^ 2 :=
          Finset.sum_le_sum fun m _ => hpacket_var m
      _ = ((d : ℝ) ^ 2 / 2) * ∑ m ∈ Finset.range M,
            ∑ t ∈ Finset.range (d - 1), (ld.s (d * m + t) - ld.s (d * m + t + 1)) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((d : ℝ) ^ 2 / 2) * (160 * ε) :=
          mul_le_mul_of_nonneg_left (le_trans hgap_sum hgap_tsum_le) (by positivity)
      _ = 80 * (d : ℝ) ^ 2 * ε := by ring
  have hld_w_summ : Summable fun k => (ld.s k - w k) ^ 2 :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) hld_w_prefix
  have hld_w_le : ∑' k, (ld.s k - w k) ^ 2 ≤ 80 * (d : ℝ) ^ 2 * ε :=
    hld_w_summ.tsum_le_of_sum_range_le hld_w_prefix
  -- Step 3: Truncate `μ` to `μ' m := if sd.s (d * m) = 0 then 0 else μ m`, `w' k := μ' (k / d)`.
  let μ' : ℕ → ℝ := fun m => if sd.s (d * m) = 0 then 0 else μ m
  let w' : ℕ → ℝ := fun k => μ' (k / d)
  have hs_w_tri := l2_sqrt_add_le hdiff_s_ld.1 hld_w_summ
  have hs_w_fun : (fun k => (sd.s k - w k) ^ 2) = fun k => ((sd.s k - ld.s k) + (ld.s k - w k)) ^ 2 := by
    ext k; ring
  have hs_w_summ : Summable fun k => (sd.s k - w k) ^ 2 := by rw [hs_w_fun]; exact hs_w_tri.1
  have hs_w'_pt : ∀ k, (sd.s k - w' k) ^ 2 ≤ (sd.s k - w k) ^ 2 := by
    intro k
    by_cases h0 : sd.s (d * (k / d)) = 0
    · have hk0 : sd.s k = 0 :=
        le_antisymm (h0 ▸ sd.s_antitone (Nat.mul_div_le k d)) (sd.s_nonneg k)
      simp [w', μ', h0, hk0, sq_nonneg]
    · simp [w', μ', w, h0]
  have hs_w'_summ : Summable fun k => (sd.s k - w' k) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hs_w'_pt hs_w_summ
  have hs_w'_le : Real.sqrt (∑' k, (sd.s k - w' k) ^ 2) ≤ (2 + Real.sqrt 80 * (d : ℝ)) * Real.sqrt ε := by
    have h1 : ∑' k, (sd.s k - w' k) ^ 2 ≤ ∑' k, (sd.s k - w k) ^ 2 :=
      hs_w'_summ.tsum_le_tsum hs_w'_pt hs_w_summ
    have h2 : Real.sqrt (∑' k, (sd.s k - w k) ^ 2) ≤
        Real.sqrt (∑' k, (sd.s k - ld.s k) ^ 2) + Real.sqrt (∑' k, (ld.s k - w k) ^ 2) := by
      rw [hs_w_fun]; exact hs_w_tri.2
    have h3 : Real.sqrt (∑' k, (sd.s k - ld.s k) ^ 2) ≤ 2 * Real.sqrt ε := by
      calc _ ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt hs_ld_le
        _ = 2 * Real.sqrt ε := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h4 : Real.sqrt (∑' k, (ld.s k - w k) ^ 2) ≤ Real.sqrt 80 * (d : ℝ) * Real.sqrt ε := by
      calc _ ≤ Real.sqrt (80 * (d : ℝ) ^ 2 * ε) := Real.sqrt_le_sqrt hld_w_le
        _ = Real.sqrt 80 * (d : ℝ) * Real.sqrt ε := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
                Real.sqrt_sq (by positivity)]
    have h5 := Real.sqrt_le_sqrt h1
    linarith
  have hw'_summ : Summable fun k => (w' k) ^ 2 := by
    have hfun : (fun k => (w' k) ^ 2) = fun k => (sd.s k + (w' k - sd.s k)) ^ 2 := by ext k; ring
    rw [hfun]
    have hneg : Summable fun k => (w' k - sd.s k) ^ 2 := by
      have : (fun k => (w' k - sd.s k) ^ 2) = fun k => (sd.s k - w' k) ^ 2 := by ext k; ring
      rwa [this]
    exact (l2_sqrt_add_le sd.s_sq_summable hneg).1
  -- Show `0 < sd.s 0` and `0 < ld.s 0`, hence `0 < ∑' k, (w' k)²`!
  have hsd0_pos : 0 < sd.s 0 := by
    by_contra hle; push Not at hle
    have h0 : ∀ k, sd.s k = 0 := fun k => le_antisymm (le_trans (sd.s_antitone (Nat.zero_le k)) hle) (sd.s_nonneg k)
    have hnorm0 : hsNormSq S.psi = 0 := by rw [sd.hsNormSq_eq]; simp [h0]
    linarith [S.psi_unit.2]
  have hld0_pos : 0 < ld.s 0 := by
    by_contra hle; push Not at hle
    have h0 : ∀ k, ld.s k = 0 := fun k => le_antisymm (le_trans (ld.s_antitone (Nat.zero_le k)) hle) (ld.s_nonneg k)
    have hD0_norm0 : hsOpNormSq (compressedD S) = 0 := by rw [compressedD, ld.hsOpNormSq_D0_eq]; simp [h0]
    -- `hsOpNormSq D0 = 0` implies `D0 = 0`, which implies `sqrtOp D = 0`, hence `D = 0`, contradicting `hsNormSq S.psi = 1`!
    have hD0_eq0 : compressedD S = 0 := by
      have h1 := opNorm_le_hsOpNorm (isHSOp_compressedD S)
      rw [hD0_norm0, Real.sqrt_zero] at h1
      exact norm_le_zero_iff.mp h1
    have hD := sqrtRhoA S.psi
    set R := sqrtOp (sqrtRhoA S.psi)
    have hRsa : ContinuousLinearMap.adjoint R = R :=
      sqrtOp_selfAdjoint (sqrtRhoA_selfAdjoint S.psi) (sqrtRhoA_pos S.psi)
    have hRsq : R * R = sqrtRhoA S.psi :=
      sqrtOp_mul_self (sqrtRhoA_selfAdjoint S.psi) (sqrtRhoA_pos S.psi)
    have hRP0 : ∀ (i : Fin d) (x : H_A), R (S.A 0 i x) = 0 := by
      intro i x
      exact inner_self_eq_zero.mp (by
        have hstep : ⟪S.A 0 i x, (compressedD S) (S.A 0 i x)⟫_ℂ = ⟪S.A 0 i x, sqrtRhoA S.psi (S.A 0 i x)⟫_ℂ := by
          unfold compressedD; rw [sum_apply, Finset.sum_eq_single i]
          · rw [mul_apply_eq_comp, mul_apply_eq_comp,
                ← ContinuousLinearMap.adjoint_inner_left (S.A 0 i),
                (S.A_pvm 0).1 i, ← mul_apply_eq_comp, (S.A_pvm 0).2.1 i]
          · intro j _ hji
            rw [mul_apply_eq_comp, ← mul_apply_eq_comp (S.A 0 j) (S.A 0 i),
                (S.A_pvm 0).2.2.1 j i hji, zero_apply, map_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        calc ⟪R (S.A 0 i x), R (S.A 0 i x)⟫_ℂ
            = ⟪S.A 0 i x, sqrtRhoA S.psi (S.A 0 i x)⟫_ℂ := by
                rw [← ContinuousLinearMap.adjoint_inner_right, hRsa,
                    ← mul_apply_eq_comp, hRsq]
          _ = ⟪S.A 0 i x, (compressedD S) (S.A 0 i x)⟫_ℂ := hstep.symm
          _ = 0 := by rw [hD0_eq0, zero_apply, inner_zero_right])
    have hR0 : R = 0 := by
      ext x
      have hx : x = ∑ i : Fin d, S.A 0 i x := by
        have := congrArg (fun T : H_A →L[ℂ] H_A => T x) (S.A_pvm 0).2.2.2
        simpa using this.symm
      rw [hx, map_sum, Finset.sum_eq_zero fun i _ => hRP0 i x]; rfl
    have hD0 : sqrtRhoA S.psi = 0 := by rw [← hRsq, hR0, zero_mul]
    have hnorm0 : hsNormSq S.psi = 0 := by rw [← hsOpNormSq_sqrtRhoA, hD0, hsOpNormSq_zero]
    linarith [S.psi_unit.2]
  have hμ'0_pos : 0 < μ' 0 := by
    have hsd_ne : sd.s (d * 0) ≠ 0 := by simpa using ne_of_gt hsd0_pos
    simp only [μ', hsd_ne, ↓reduceIte, μ]
    have hsum_pos : 0 < ∑ r : Fin d, ld.s (d * 0 + r.val) := by
      let r0 : Fin d := ⟨0, hd_pos⟩
      have hpos : 0 < ld.s (d * 0 + r0.val) := by simpa [r0] using hld0_pos
      exact hpos.trans_le (Finset.single_le_sum
        (f := fun r : Fin d => ld.s (d * 0 + r.val))
        (fun r _ => ld.s_nonneg _) (Finset.mem_univ r0))
    exact div_pos hsum_pos (by positivity)
  have hw'_pos : 0 < ∑' k, (w' k) ^ 2 := by
    calc (0 : ℝ) < (w' 0) ^ 2 := sq_pos_of_pos (by simpa [w'] using hμ'0_pos)
      _ ≤ ∑' k, (w' k) ^ 2 := hw'_summ.le_tsum 0 (fun _ _ => sq_nonneg _)
  -- Step 4: Construct `V_A, V_B` via `schmidtPacketIsometry` and `ξ` via `diagPairOp`!
  set Z := Real.sqrt (∑' k, (w' k) ^ 2)
  have hZpos : 0 < Z := Real.sqrt_pos.mpr hw'_pos
  have hZ2 : Z ^ 2 = ∑' k, (w' k) ^ 2 := Real.sq_sqrt (le_of_lt hw'_pos)
  let c : ℕ → ℝ := fun m => Real.sqrt (d : ℝ) * μ' m / Z
  have hμ'_sq_summ : Summable fun m => (μ' m) ^ 2 := by
    have hinj : Function.Injective (fun m : ℕ => d * m) := fun m₁ m₂ h =>
      Nat.eq_of_mul_eq_mul_left hd_pos h
    have h : Summable (fun m => (w' (d * m)) ^ 2) := hw'_summ.comp_injective hinj
    have hfun : (fun m => (w' (d * m)) ^ 2) = fun m => (μ' m) ^ 2 := by
      ext m; simp [w', Nat.mul_div_right m hd_pos]
    rwa [hfun] at h
  have hc_summ : Summable fun m => (c m) ^ 2 := by
    have hfun : (fun m => (c m) ^ 2) = fun m => ((d : ℝ) / Z ^ 2) * (μ' m) ^ 2 := by
      ext m; dsimp only [c]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hfun]; exact hμ'_sq_summ.mul_left _
  have hw'_tsum_eq : ∑' k, (w' k) ^ 2 = (d : ℝ) * ∑' m, (μ' m) ^ 2 := by
    let eqv : Fin d × ℕ ≃ ℕ :=
      { toFun := fun p => d * p.2 + p.1.val
        invFun := fun k => (⟨k % d, Nat.mod_lt k hd_pos⟩, k / d)
        left_inv := fun ⟨r, m⟩ => by
          ext
          · simp [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
          · simp [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt r.isLt]
        right_inv := fun k => by simp [Nat.div_add_mod] }
    have hsumm2 : Summable fun p : Fin d × ℕ => (w' (eqv p)) ^ 2 :=
      hw'_summ.comp_injective eqv.injective
    rw [← Equiv.tsum_eq eqv (fun k => (w' k) ^ 2),
        hsumm2.tsum_prod' (fun r => hsumm2.comp_injective (show Function.Injective (fun m : ℕ => (r, m)) from fun _ _ h => congrArg Prod.snd h)), tsum_fintype]
    have hconst : ∀ r : Fin d, (∑' m : ℕ, (w' (d * m + r.val)) ^ 2) = ∑' m : ℕ, (μ' m) ^ 2 := by
      intro r; congr 1; ext m
      have hdiv : (d * m + r.val) / d = m := by
        rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt r.isLt, add_zero]
      simp [w', hdiv]
    change ∑ r : Fin d, ∑' m : ℕ, (w' (d * m + r.val)) ^ 2 = _
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc_sum_one : ∑' m, (c m) ^ 2 = 1 := by
    have hfun : (fun m => (c m) ^ 2) = fun m => ((d : ℝ) / Z ^ 2) * (μ' m) ^ 2 := by
      ext m; dsimp only [c]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hfun, tsum_mul_left, hZ2, hw'_tsum_eq]
    have hne : (d : ℝ) * ∑' m, (μ' m) ^ 2 ≠ 0 := by rw [← hw'_tsum_eq]; exact ne_of_gt hw'_pos
    rw [div_mul_eq_mul_div, div_self hne]
  have hVA_pkg := schmidtPacketIsometry hd_pos sd.s_nonneg sd.s_antitone
    sd.e_zero_of_s_zero sd.e_norm_of_s_pos sd.e_orth
  have hVB_pkg := schmidtPacketIsometry hd_pos sd.s_nonneg sd.s_antitone
    sd.f_zero_of_s_zero sd.f_norm_of_s_pos sd.f_orth
  let V_A := hVA_pkg.1
  let V_B := hVB_pkg.1
  have he_le1 : ∀ m, ‖sd.e (d * m)‖ ≤ 1 := fun m => by
    by_cases h0 : sd.s (d * m) = 0
    · rw [sd.e_zero_of_s_zero _ h0, norm_zero]; exact zero_le_one
    · rw [sd.e_norm_of_s_pos _ (lt_of_le_of_ne (sd.s_nonneg _) (Ne.symm h0))]
  have hf_le1 : ∀ m, ‖sd.f (d * m)‖ ≤ 1 := fun m => by
    by_cases h0 : sd.s (d * m) = 0
    · rw [sd.f_zero_of_s_zero _ h0, norm_zero]; exact zero_le_one
    · rw [sd.f_norm_of_s_pos _ (lt_of_le_of_ne (sd.s_nonneg _) (Ne.symm h0))]
  have he_orth_m : ∀ j k, j ≠ k → ⟪sd.e (d * j), sd.e (d * k)⟫_ℂ = 0 := fun j k hjk =>
    sd.e_orth _ _ (fun h => hjk (Nat.eq_of_mul_eq_mul_left hd_pos h))
  have hf_orth_m : ∀ j k, j ≠ k → ⟪sd.f (d * j), sd.f (d * k)⟫_ℂ = 0 := fun j k hjk =>
    sd.f_orth _ _ (fun h => hjk (Nat.eq_of_mul_eq_mul_left hd_pos h))
  let ξ := (diagPairOp he_le1 he_orth_m hf_le1 hf_orth_m hc_summ).1
  have hξ_props := diagPairOp_hs_props he_le1 he_orth_m hf_le1 hf_orth_m hc_summ
    (fun m hcne => by
      have hsd_ne : sd.s (d * m) ≠ 0 := fun h0 => hcne (by simp [c, μ', h0])
      exact sd.e_norm_of_s_pos _ (lt_of_le_of_ne (sd.s_nonneg _) (Ne.symm hsd_ne)))
    (fun m hcne => by
      have hsd_ne : sd.s (d * m) ≠ 0 := fun h0 => hcne (by simp [c, μ', h0])
      exact sd.f_norm_of_s_pos _ (lt_of_le_of_ne (sd.s_nonneg _) (Ne.symm hsd_ne)))
  have hξ_unit : IsUnitBipartiteState ξ := ⟨hξ_props.1, by rw [hξ_props.2, hc_sum_one]⟩
  -- Identify each diagonal coordinate block of `(V_A ⊗ V_B)(S.psi)` with `diagPairOp (fun m => sd.s (d * m + r))`!
  have hblock_eq : ∀ r : Fin d,
      have hsr : Summable fun m => (sd.s (d * m + r.val)) ^ 2 :=
        sd.s_sq_summable.comp_injective (fun m₁ m₂ h => Nat.eq_of_mul_eq_mul_left hd_pos (by omega))
      tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
                ((piLpCoordProj r).comp V_B.toContinuousLinearMap) S.psi =
        (diagPairOp he_le1 he_orth_m hf_le1 hf_orth_m hsr).1 := by
    intro r hsr
    ext φ
    let wB : WithLp 2 (H_B × H_B) := (InnerProductSpace.toDual ℂ (WithLp 2 (H_B × H_B))).symm φ
    have hφ_eq : φ = InnerProductSpace.toDual ℂ (WithLp 2 (H_B × H_B)) wB :=
      ((InnerProductSpace.toDual ℂ (WithLp 2 (H_B × H_B))).apply_symm_apply φ).symm
    let uB : H_B := ContinuousLinearMap.adjoint ((piLpCoordProj r).comp V_B.toContinuousLinearMap) wB
    have hcomp_dual : φ.comp ((piLpCoordProj r).comp V_B.toContinuousLinearMap) =
        InnerProductSpace.toDual ℂ H_B uB := by
      ext y
      rw [ContinuousLinearMap.comp_apply, hφ_eq, InnerProductSpace.toDual_apply_apply,
          InnerProductSpace.toDual_apply_apply]
      exact (ContinuousLinearMap.adjoint_inner_left ((piLpCoordProj r).comp V_B.toContinuousLinearMap) y wB).symm
    have hLHS : tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
        ((piLpCoordProj r).comp V_B.toContinuousLinearMap) S.psi φ =
        (V_A (S.psi (InnerProductSpace.toDual ℂ H_B uB))).ofLp r := by
      change (V_A (S.psi (φ.comp ((piLpCoordProj r).comp V_B.toContinuousLinearMap)))).ofLp r = _
      rw [hcomp_dual]
    rw [hLHS]
    have hhas1 : HasSum (fun m => ((sd.s (d * m + r.val) : ℂ) * φ (inl2 (sd.f (d * m)))) • sd.e (d * m))
        ((V_A (S.psi (InnerProductSpace.toDual ℂ H_B uB))).ofLp r).ofLp.1 := by
      have h0 := hVA_pkg.2.2.2.1 r (S.psi (InnerProductSpace.toDual ℂ H_B uB))
      have hterm : ∀ m, ⟪sd.e (d * m + r.val), S.psi (InnerProductSpace.toDual ℂ H_B uB)⟫_ℂ • sd.e (d * m) =
          ((sd.s (d * m + r.val) : ℂ) * φ (inl2 (sd.f (d * m)))) • sd.e (d * m) := by
        intro m
        rw [sd.psi_inner_e_toDual]
        by_cases h0s : sd.s (d * m + r.val) = 0
        · simp [h0s]
        · have hpos : 0 < sd.s (d * m + r.val) := lt_of_le_of_ne (sd.s_nonneg _) (Ne.symm h0s)
          have huB_in : ⟪uB, sd.f (d * m + r.val)⟫_ℂ = φ (inl2 (sd.f (d * m))) := by
            dsimp only [uB]
            rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]
            have hVf := hVB_pkg.2.1 m r hpos
            change ⟪wB, (V_B (sd.f (d * m + r.val))).ofLp r⟫_ℂ = _
            rw [hVf, hφ_eq, InnerProductSpace.toDual_apply_apply]
            simp [Pi.single_eq_same]
          rw [huB_in]
      simpa [hterm] using h0
    have h0_snd : ((V_A (S.psi (InnerProductSpace.toDual ℂ H_B uB))).ofLp r).ofLp.2 = 0 :=
      hVA_pkg.2.2.2.2 r _ (fun y hy => sd.psi_orth_range y uB hy)
    have hhas_pair : HasSum (fun m => ((sd.s (d * m + r.val) : ℂ) * φ (inl2 (sd.f (d * m)))) • inl2 (sd.e (d * m)))
        ((V_A (S.psi (InnerProductSpace.toDual ℂ H_B uB))).ofLp r) := by
      have hcont := hhas1.map (inl2 (H := H_A)) inl2.continuous
      have hEq : inl2 (((V_A (S.psi (InnerProductSpace.toDual ℂ H_B uB))).ofLp r).ofLp.1) =
          (V_A (S.psi (InnerProductSpace.toDual ℂ H_B uB))).ofLp r := by
        apply WithLp.ofLp_injective 2; ext
        · rfl
        · exact h0_snd.symm
      rw [hEq] at hcont
      simpa only [Function.comp_def, map_smul] using hcont
    exact hhas_pair.unique ((diagPairOp he_le1 he_orth_m hf_le1 hf_orth_m hsr).2 φ)
  -- Compute `extractionError (maxEntCoeff d) S.psi V_A V_B ξ ^ 2 = ∑' k, (sd.s k - w' k / Z)²`!
  have hnorm_res := l2_normalize_dist_le_two_mul sd.s_sq_summable hw'_summ
    (by rw [← sd.hsNormSq_eq, S.psi_unit.2]) hw'_pos
  have herr_sq : extractionError (maxEntCoeff d) S.psi V_A V_B ξ ^ 2 =
      ∑' k, (sd.s k - w' k / Z) ^ 2 := by
    have h1 : ∑ i : Fin d, (maxEntCoeff d i) ^ 2 = 1 := by
      unfold maxEntCoeff
      simp only [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (by positivity)
    rw [extractionError_sq_eq h1 S.psi_unit V_A V_B hξ_unit]
    have hcross_r : ∀ r : Fin d,
        maxEntCoeff d r * (hsInner ξ (tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
          ((piLpCoordProj r).comp V_B.toContinuousLinearMap) S.psi)).re =
        ∑' m : ℕ, sd.s (d * m + r.val) * (w' (d * m + r.val) / Z) := by
      intro r
      have hsr : Summable fun m => (sd.s (d * m + r.val)) ^ 2 :=
        sd.s_sq_summable.comp_injective (fun m₁ m₂ h => Nat.eq_of_mul_eq_mul_left hd_pos (by omega))
      rw [← hsInner_conj_symm, Complex.conj_re, hblock_eq r]
      have hin := diagPairOp_hsInner he_le1 he_orth_m hf_le1 hf_orth_m hsr hc_summ
        (fun m h => by
          rcases h with h1 | h2
          · exact sd.e_norm_of_s_pos _ (lt_of_lt_of_le (lt_of_le_of_ne (sd.s_nonneg _) (Ne.symm h1))
              (sd.s_antitone (Nat.le_add_right _ _)))
          · have hsd_ne : sd.s (d * m) ≠ 0 := fun h0 => h2 (by simp [c, μ', h0])
            exact sd.e_norm_of_s_pos _ (lt_of_le_of_ne (sd.s_nonneg _) (Ne.symm hsd_ne)))
        (fun m h => by
          rcases h with h1 | h2
          · exact sd.f_norm_of_s_pos _ (lt_of_lt_of_le (lt_of_le_of_ne (sd.s_nonneg _) (Ne.symm h1))
              (sd.s_antitone (Nat.le_add_right _ _)))
          · have hsd_ne : sd.s (d * m) ≠ 0 := fun h0 => h2 (by simp [c, μ', h0])
            exact sd.f_norm_of_s_pos _ (lt_of_le_of_ne (sd.s_nonneg _) (Ne.symm hsd_ne)))
      dsimp only [ξ]
      rw [hin, ← tsum_mul_left]
      congr 1; ext m
      have hdiv : (d * m + r.val) / d = m := by
        rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt r.isLt, add_zero]
      have hsqd : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      dsimp only [maxEntCoeff, c, w']
      rw [hdiv]; field_simp [hsqd]
    simp_rw [hcross_r]
    have hcross_tot : ∑ r : Fin d, ∑' m : ℕ, sd.s (d * m + r.val) * (w' (d * m + r.val) / Z) =
        ∑' k : ℕ, sd.s k * (w' k / Z) := by
      let eqv : Fin d × ℕ ≃ ℕ :=
        { toFun := fun p => d * p.2 + p.1.val
          invFun := fun k => (⟨k % d, Nat.mod_lt k hd_pos⟩, k / d)
          left_inv := fun ⟨r, m⟩ => by
            ext
            · simp [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
            · simp [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt r.isLt]
          right_inv := fun k => by simp [Nat.div_add_mod] }
      have hw'_div : Summable fun k => (w' k / Z) ^ 2 := by
        have hfun : (fun k => (w' k / Z) ^ 2) = fun k => (1 / Z ^ 2) * (w' k) ^ 2 := by ext k; ring
        rw [hfun]; exact hw'_summ.mul_left _
      have hprod_summ : Summable fun k => sd.s k * (w' k / Z) :=
        (summable_mul_of_sq sd.s_sq_summable hw'_div).of_abs
      have hsumm2 : Summable fun p : Fin d × ℕ => sd.s (eqv p) * (w' (eqv p) / Z) :=
        hprod_summ.comp_injective eqv.injective
      rw [← Equiv.tsum_eq eqv (fun k => sd.s k * (w' k / Z)),
          hsumm2.tsum_prod' (fun r => hsumm2.comp_injective (show Function.Injective (fun m : ℕ => (r, m)) from fun _ _ h => congrArg Prod.snd h)), tsum_fintype]
      rfl
    rw [hcross_tot]
    have hw'_div : Summable fun k => (w' k / Z) ^ 2 := by
      have hfun : (fun k => (w' k / Z) ^ 2) = fun k => (1 / Z ^ 2) * (w' k) ^ 2 := by ext k; ring
      rw [hfun]; exact hw'_summ.mul_left _
    have hprod_summ : Summable fun k => sd.s k * (w' k / Z) :=
      (summable_mul_of_sq sd.s_sq_summable hw'_div).of_abs
    have hfun : (fun k => (sd.s k - w' k / Z) ^ 2) =
        fun k => (sd.s k) ^ 2 - 2 * (sd.s k * (w' k / Z)) + (w' k / Z) ^ 2 := by ext k; ring
    have hw'_div_sum : ∑' k, (w' k / Z) ^ 2 = 1 := by
      have hfun2 : (fun k => (w' k / Z) ^ 2) = fun k => (1 / Z ^ 2) * (w' k) ^ 2 := by ext k; ring
      rw [hfun2, tsum_mul_left, ← hZ2]
      exact one_div_mul_cancel (by positivity)
    rw [hfun, Summable.tsum_add (sd.s_sq_summable.sub (hprod_summ.mul_left 2)) hw'_div,
        Summable.tsum_sub sd.s_sq_summable (hprod_summ.mul_left 2), tsum_mul_left,
        ← sd.hsNormSq_eq, S.psi_unit.2, hw'_div_sum]
    ring
  refine ⟨V_A, V_B, ξ, hξ_unit, ?_⟩
  have herr_eq : extractionError (maxEntCoeff d) S.psi V_A V_B ξ =
      Real.sqrt (∑' k, (sd.s k - w' k / Z) ^ 2) := by
    rw [← herr_sq, Real.sqrt_sq (by unfold extractionError; exact Real.sqrt_nonneg _)]
  rw [herr_eq]
  have h80_lt : Real.sqrt 80 < 9 := by
    have : Real.sqrt 80 ^ 2 < (9 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 80]
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hconst : 2 * (2 + Real.sqrt 80 * (d : ℝ)) ≤ 24 * (d : ℝ) := by nlinarith
  calc Real.sqrt (∑' k, (sd.s k - w' k / Z) ^ 2)
      ≤ 2 * Real.sqrt (∑' k, (sd.s k - w' k) ^ 2) := hnorm_res.2
    _ ≤ 2 * ((2 + Real.sqrt 80 * (d : ℝ)) * Real.sqrt ε) :=
        mul_le_mul_of_nonneg_left hs_w'_le (by norm_num)
    _ = (2 * (2 + Real.sqrt 80 * (d : ℝ))) * Real.sqrt ε := by ring
    _ ≤ 24 * (d : ℝ) * Real.sqrt ε :=
        mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg ε)

/-- Disconnected counterexample in Part 1:
when `¬ IsConnectedLayerGraph layers`, restricting the ideal `Φ_m` strategy to a connected
component of size `1 ≤ m < d` achieves `scoreG layers S = L` while forbidding exact extraction
of `Φ_d` into any auxiliary Hilbert spaces. -/
lemma part1_disconnected_counterexample {d L : ℕ} (hd : 2 ≤ d)
    (layers : Fin L → LayerPartition d) (hvalid : ∀ l, IsValidLayerPartition (layers l))
    (hdisc : ¬ IsConnectedLayerGraph layers) :
    ∃ (H_A H_B : Type)
      (_ : NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A)
      (_ : NormedAddCommGroup H_B) (_ : InnerProductSpace ℂ H_B) (_ : CompleteSpace H_B)
      (S : QuantumStrategy d L H_A H_B),
      scoreG layers S = (L : ℝ) ∧
      ∀ (H'_A : Type uA') (H'_B : Type uB')
        [NormedAddCommGroup H'_A] [InnerProductSpace ℂ H'_A] [CompleteSpace H'_A]
        [NormedAddCommGroup H'_B] [InnerProductSpace ℂ H'_B] [CompleteSpace H'_B]
        (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
        (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
        (ξ : StrongDual ℂ H'_B →L[ℂ] H'_A),
        IsUnitBipartiteState ξ →
        extractionError (maxEntCoeff d) S.psi V_A V_B ξ ≠ 0 := by
  unfold IsConnectedLayerGraph at hdisc
  push Not at hdisc
  obtain ⟨u₀, v₁, huv⟩ := hdisc
  classical
  let C : Finset (Fin d) := Finset.univ.filter (fun v => Relation.ReflTransGen (layerAdj layers) u₀ v)
  have hu₀ : u₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hv₁ : v₁ ∉ C := fun h => huv (Finset.mem_filter.mp h).2
  let m := C.card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨u₀, hu₀⟩
  have hmd : m < d := by
    have hss : C ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => hv₁ (h ▸ Finset.mem_univ v₁)⟩
    simpa [m] using Finset.card_lt_card hss
  have hC_closed : ∀ (l : Fin L) (e : Fin d × Fin d), e ∈ (layers l).pairs → (e.1 ∈ C ↔ e.2 ∈ C) := by
    intro l e he
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact h.tail ⟨l, Or.inl he⟩
    · intro h; exact h.tail ⟨l, Or.inr he⟩
  let eC : Fin m ≃ {v : Fin d // v ∈ C} := (Fintype.equivFinOfCardEq (by simp [m])).symm
  -- Membership of the endpoints does not depend on the list being traversed.
  let restrictPairs (ls : List (Fin d × Fin d)) (hc : ∀ e ∈ ls, e.1 ∈ C ↔ e.2 ∈ C) :=
    (ls.filter (fun e => decide (e.1 ∈ C))).pmap
      (P := fun e => e.1 ∈ C ∧ e.2 ∈ C)
      (fun e he => (eC.symm ⟨e.1, he.1⟩, eC.symm ⟨e.2, he.2⟩))
      (fun e he => by
        have h := List.mem_filter.mp he
        have h1 := of_decide_eq_true h.2
        exact ⟨h1, (hc e h.1).mp h1⟩)
  let restrictSingles (ls : List (Fin d)) :=
    (ls.filter (fun i => decide (i ∈ C))).pmap (P := fun i => i ∈ C)
      (fun i hi => eC.symm ⟨i, hi⟩) (fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  let resLayers : Fin L → LayerPartition m := fun l =>
    { pairs := restrictPairs (layers l).pairs (hC_closed l)
      singletons := restrictSingles (layers l).singletons }
  have hres_valid : ∀ l : Fin L, IsValidLayerPartition (resLayers l) := by
    intro l
    have hv := hvalid l
    unfold IsValidLayerPartition at hv ⊢
    -- Map `eC` sends the restricted vertex list injectively into `(layers l).pairs.flatMap ... ++ singletons`!
    let origList := (layers l).pairs.flatMap (fun e => [e.1, e.2]) ++ (layers l).singletons
    let resList := (resLayers l).pairs.flatMap (fun e => [e.1, e.2]) ++ (resLayers l).singletons
    have hmap_eq : resList.map (fun k => (eC k).1) = origList.filter (fun v => decide (v ∈ C)) := by
      dsimp only [resList, origList, resLayers]
      rw [List.map_append, List.filter_append]
      congr 1
      · have hgen : ∀ ls : List (Fin d × Fin d), ∀ hls : (∀ e ∈ ls, e.1 ∈ C ↔ e.2 ∈ C),
            ((restrictPairs ls hls).flatMap (fun e => [e.1, e.2])).map (fun k => (eC k).1) =
            (ls.flatMap (fun e => [e.1, e.2])).filter (fun v => decide (v ∈ C)) := by
          intro ls hls
          induction ls with
          | nil => rfl
          | cons e es ih =>
            have h12 := hls e (by simp)
            have ih' := ih (fun x hx => hls x (by simp [hx]))
            by_cases h1 : e.1 ∈ C
            · have h2 : e.2 ∈ C := h12.mp h1
              simp only [restrictPairs, List.filter_cons, decide_eq_true h1, decide_eq_true h2, ↓reduceIte,
                List.pmap, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
                List.cons_append, List.nil_append, Equiv.apply_symm_apply]
              exact congrArg (fun t => e.1 :: e.2 :: t) ih'
            · have h2 : e.2 ∉ C := fun h => h1 (h12.mpr h)
              simp only [restrictPairs, List.filter_cons, decide_eq_false h1, decide_eq_false h2, Bool.false_eq_true,
                ↓reduceIte, List.flatMap_cons, List.cons_append, List.nil_append]
              exact ih'
        exact hgen (layers l).pairs (fun e he => hC_closed l e he)
      · have hgen : ∀ ls : List (Fin d),
            (restrictSingles ls).map (fun k => (eC k).1) = ls.filter (fun i => decide (i ∈ C)) := by
          intro ls; induction ls with
          | nil => rfl
          | cons i is ih =>
            by_cases hi : i ∈ C
            · simp only [restrictSingles, List.filter_cons, decide_eq_true hi, ↓reduceIte, List.pmap, List.map_cons,
                Equiv.apply_symm_apply]
              exact congrArg (List.cons i) ih
            · simp only [restrictSingles, List.filter_cons, decide_eq_false hi, Bool.false_eq_true, ↓reduceIte]
              exact ih
        exact hgen (layers l).singletons
    constructor
    · have hnd_f : (origList.filter (fun v => decide (v ∈ C))).Nodup := hv.1.filter _
      rw [← hmap_eq] at hnd_f
      exact List.Nodup.of_map _ hnd_f
    · intro k
      have hmem : (eC k).1 ∈ origList.filter (fun v => decide (v ∈ C)) :=
        List.mem_filter.mpr ⟨hv.2 (eC k).1, decide_eq_true (eC k).2⟩
      rw [← hmap_eq, List.mem_map] at hmem
      obtain ⟨k', hk', heq⟩ := hmem
      have hkk' : k' = k := eC.injective (Subtype.ext heq)
      exact hkk' ▸ hk'
  have hqm : ∑ i : Fin m, (maxEntCoeff m i) ^ 2 = 1 := by
    unfold maxEntCoeff
    simp only [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg m), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (by positivity)
  let S_res := idealAngleStrategy resLayers hres_valid hqm (fun _ _ => Real.pi / 4)
  -- Extend PVMs on `Fin m` to `Fin d` by putting `0` outside `C`!
  let extPVM : (Fin m → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) →
      (Fin d → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) :=
    fun M a => if h : a ∈ C then M (eC.symm ⟨a, h⟩) else 0
  have sum_ext {E : Type} [AddCommMonoid E] (f : Fin m → E) :
      (∑ a : Fin d, if h : a ∈ C then f (eC.symm ⟨a, h⟩) else 0) = ∑ k, f k := by
    let g (a : Fin d) := if h : a ∈ C then f (eC.symm ⟨a, h⟩) else 0
    calc
      _ = ∑ a ∈ C, g a := (Finset.sum_subset (Finset.subset_univ C)
        (f := g) (fun a _ ha => dite_eq_right ha)).symm
      _ = ∑ x ∈ C.attach, g x.val := (Finset.sum_attach C g).symm
      _ = ∑ x ∈ C.attach, f (eC.symm x) := Finset.sum_congr rfl fun x _ => dite_eq_left x.2
      _ = ∑ k, f k := Fintype.sum_equiv eC.symm (fun x => f (eC.symm x)) f (fun _ => rfl)
  have hext_pvm : ∀ M, IsPVM M → IsPVM (extPVM M) := by
    intro M hM
    refine ⟨fun a => ?_, fun a => ?_, fun a b hab => ?_, ?_⟩
    · dsimp only [extPVM]; split_ifs with h
      · exact hM.1 _
      · simp
    · dsimp only [extPVM]; split_ifs with h
      · exact hM.2.1 _
      · simp
    · dsimp only [extPVM]; split_ifs with ha hb
      · exact hM.2.2.1 _ _ (fun heq => hab (congrArg Subtype.val (eC.symm.injective heq)))
      · simp
      · simp
      · simp
    · exact (sum_ext M).trans hM.2.2.2
  let S : QuantumStrategy d L (EuclideanSpace ℂ (Fin m)) (EuclideanSpace ℂ (Fin m)) :=
    { psi := S_res.psi
      psi_unit := S_res.psi_unit
      A := fun x => extPVM (S_res.A x)
      B := fun y => extPVM (S_res.B y)
      A_pvm := fun x => hext_pvm _ (S_res.A_pvm x)
      B_pvm := fun y => hext_pvm _ (S_res.B_pvm y) }
  have hprob_S : ∀ x y (a b : Fin d),
      stratProb S x y a b =
        if ha : a ∈ C then if hb : b ∈ C then stratProb S_res x y (eC.symm ⟨a, ha⟩) (eC.symm ⟨b, hb⟩) else 0 else 0 := by
    intro x y a b
    unfold stratProb; dsimp only [S, extPVM]
    split_ifs with ha hb
    · rfl
    · unfold bornProb; simp [tensorAct_zero_right, hsInner_zero_right]
    · unfold bornProb; simp [tensorAct_zero_left, hsInner_zero_right]
    · unfold bornProb; simp [tensorAct_zero_left, hsInner_zero_right]
  have hscore_eq : scoreG layers S = scoreG resLayers S_res := by
    unfold scoreG
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    · have hpair_match : ∀ e : Fin d × Fin d, ∀ he : e ∈ (layers l).pairs,
          pairCHSH S l e =
            if h1 : e.1 ∈ C then
              pairCHSH S_res l (eC.symm ⟨e.1, h1⟩, eC.symm ⟨e.2, (hC_closed l e he).mp h1⟩)
            else 0 := by
        intro e he
        by_cases h1 : e.1 ∈ C
        · have h2 : e.2 ∈ C := (hC_closed l e he).mp h1
          rw [dite_eq_left h1]
          unfold pairCHSH
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          congr 1
          have hsum_a : ∀ a : Fin d,
              (∑ b : Fin d, pairSign e a * pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b) =
              if ha : a ∈ C then
                ∑ b : Fin m, pairSign (eC.symm ⟨e.1, h1⟩, eC.symm ⟨e.2, h2⟩) (eC.symm ⟨a, ha⟩) *
                  pairSign (eC.symm ⟨e.1, h1⟩, eC.symm ⟨e.2, h2⟩) b *
                  stratProb S_res (layerAliceQ l r) (layerBobQ l s) (eC.symm ⟨a, ha⟩) b
              else 0 := by
            intro a
            by_cases ha : a ∈ C
            · rw [dite_eq_left ha]
              have hps_a : pairSign e a = pairSign (eC.symm ⟨e.1, h1⟩, eC.symm ⟨e.2, h2⟩) (eC.symm ⟨a, ha⟩) := by
                unfold pairSign
                by_cases h1a : a = e.1
                · subst h1a; simp
                · have hne1 : eC.symm ⟨a, ha⟩ ≠ eC.symm ⟨e.1, h1⟩ := fun h => h1a (congrArg Subtype.val (eC.symm.injective h))
                  by_cases h2a : a = e.2
                  · subst h2a; simp [h1a, hne1]
                  · have hne2 : eC.symm ⟨a, ha⟩ ≠ eC.symm ⟨e.2, h2⟩ := fun h => h2a (congrArg Subtype.val (eC.symm.injective h))
                    simp [h1a, h2a, hne1, hne2]
              have hterm : ∀ b : Fin d,
                  pairSign e a * pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b =
                  if hb : b ∈ C then
                    pairSign (eC.symm ⟨e.1, h1⟩, eC.symm ⟨e.2, h2⟩) (eC.symm ⟨a, ha⟩) *
                    pairSign (eC.symm ⟨e.1, h1⟩, eC.symm ⟨e.2, h2⟩) (eC.symm ⟨b, hb⟩) *
                    stratProb S_res (layerAliceQ l r) (layerBobQ l s) (eC.symm ⟨a, ha⟩) (eC.symm ⟨b, hb⟩)
                  else 0 := by
                intro b; rw [hprob_S, dite_eq_left ha]
                by_cases hb : b ∈ C
                · rw [dite_eq_left hb, dite_eq_left hb, hps_a]
                  have hps_b : pairSign e b = pairSign (eC.symm ⟨e.1, h1⟩, eC.symm ⟨e.2, h2⟩) (eC.symm ⟨b, hb⟩) := by
                    unfold pairSign
                    by_cases h1b : b = e.1
                    · subst h1b; simp
                    · have hne1 : eC.symm ⟨b, hb⟩ ≠ eC.symm ⟨e.1, h1⟩ := fun h => h1b (congrArg Subtype.val (eC.symm.injective h))
                      by_cases h2b : b = e.2
                      · subst h2b; simp [h1b, hne1]
                      · have hne2 : eC.symm ⟨b, hb⟩ ≠ eC.symm ⟨e.2, h2⟩ := fun h => h2b (congrArg Subtype.val (eC.symm.injective h))
                        simp [h1b, h2b, hne1, hne2]
                  rw [hps_b]
                · rw [dite_eq_right hb, dite_eq_right hb, mul_zero]
              simp_rw [hterm]
              exact sum_ext (fun b =>
                pairSign (eC.symm ⟨e.1, h1⟩, eC.symm ⟨e.2, h2⟩) (eC.symm ⟨a, ha⟩) *
                pairSign (eC.symm ⟨e.1, h1⟩, eC.symm ⟨e.2, h2⟩) b *
                stratProb S_res (layerAliceQ l r) (layerBobQ l s) (eC.symm ⟨a, ha⟩) b)
            · rw [dite_eq_right ha]
              refine Finset.sum_eq_zero fun b _ => by rw [hprob_S, dite_eq_right ha, mul_zero]
          simp_rw [hsum_a]
          exact sum_ext (fun a => ∑ b : Fin m,
            pairSign (eC.symm ⟨e.1, h1⟩, eC.symm ⟨e.2, h2⟩) a *
            pairSign (eC.symm ⟨e.1, h1⟩, eC.symm ⟨e.2, h2⟩) b *
            stratProb S_res (layerAliceQ l r) (layerBobQ l s) a b)
        · rw [dite_eq_right h1]
          have h2 : e.2 ∉ C := fun h => h1 ((hC_closed l e he).mpr h)
          unfold pairCHSH
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
          have hz : ∑ a : Fin d, ∑ b : Fin d,
              pairSign e a * pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b = 0 := by
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
            by_cases ha : a ∈ C
            · have ha1 : a ≠ e.1 := fun h => h1 (h ▸ ha)
              have ha2 : a ≠ e.2 := fun h => h2 (h ▸ ha)
              simp [pairSign, ha1, ha2]
            · rw [hprob_S, dite_eq_right ha, mul_zero]
          rw [hz, mul_zero]
      -- Compare the `List.sum` of `pairs` and `resLayers l`.pairs!
      have hgen_pairs : ∀ ls : List (Fin d × Fin d), ∀ hls : (∀ e ∈ ls, e ∈ (layers l).pairs),
          (ls.map fun e => pairCHSH S l e / Real.sqrt 8).sum =
          ((restrictPairs ls (fun e he => hC_closed l e (hls e he))).map
            fun e => pairCHSH S_res l e / Real.sqrt 8).sum := by
        intro ls hls
        induction ls with
        | nil => rfl
        | cons e es ih =>
          have he := hls e (by simp)
          have ih' := ih (fun x hx => hls x (by simp [hx]))
          by_cases h1 : e.1 ∈ C
          · simp only [restrictPairs, List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true h1,
              ↓reduceIte, List.pmap, hpair_match e he, dite_eq_left h1]
            exact congrArg (fun t => pairCHSH S_res l (eC.symm ⟨e.1, h1⟩, eC.symm ⟨e.2, (hC_closed l e he).mp h1⟩) / Real.sqrt 8 + t) ih'
          · simp only [restrictPairs, List.map_cons, List.sum_cons, List.filter_cons, decide_eq_false h1,
              Bool.false_eq_true, ↓reduceIte, hpair_match e he, dite_eq_right h1, zero_div, zero_add]
            exact ih'
      exact hgen_pairs (layers l).pairs (fun _ h => h)
    · have hgen_sings : ∀ ls : List (Fin d),
          (ls.map fun i => singletonDiag S l i).sum =
          ((restrictSingles ls).map fun i => singletonDiag S_res l i).sum := by
        intro ls; induction ls with
        | nil => rfl
        | cons i is ih =>
          by_cases hi : i ∈ C
          · simp only [restrictSingles, List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true hi,
              ↓reduceIte, List.pmap]
            refine congrArg₂ (· + ·) ?_ ih
            unfold singletonDiag
            refine congrArg (fun t : ℝ => 1 / 4 * t) ?_
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            rw [hprob_S, dite_eq_left hi, dite_eq_left hi]
          · simp only [restrictSingles, List.map_cons, List.sum_cons, List.filter_cons, decide_eq_false hi,
              Bool.false_eq_true, ↓reduceIte]
            have h0 : singletonDiag S l i = 0 := by
              unfold singletonDiag
              apply mul_eq_zero_of_right
              refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
              rw [hprob_S, dite_eq_right hi]
            rw [h0, zero_add]; exact ih
      exact hgen_sings (layers l).singletons
  have hscore_L : scoreG layers S = (L : ℝ) := by
    rw [hscore_eq, scoreG_idealAngleStrategy_pi_div_four resLayers hres_valid hqm]
    have hzero : ∑ l : Fin L, ((resLayers l).pairs.map fun e => (maxEntCoeff m e.1 - maxEntCoeff m e.2) ^ 2).sum = 0 := by
      refine Finset.sum_eq_zero fun l _ => List.sum_eq_zero fun r hr => ?_
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
      simp [maxEntCoeff]
    rw [hzero, mul_zero, sub_zero]
  refine ⟨EuclideanSpace ℂ (Fin m), EuclideanSpace ℂ (Fin m), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, S, hscore_L, ?_⟩
  intro H'_A H'_B _ _ _ _ _ _ V_A V_B ξ hξ
  exact extractionError_ne_zero_of_lt_dim hmd S.psi_unit V_A V_B hξ

/-- **Part 1 (Quantum Maximum and Robust Zero-Penalty Self-Testing iff Connectivity).** -/
theorem theorem1_max_and_robust_selftesting
    {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (layers : Fin L → LayerPartition d) (hvalid : ∀ l, IsValidLayerPartition (layers l)) :
    (∀ (H_A : Type uA) (H_B : Type uB)
      [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
      [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
      (S : QuantumStrategy d L H_A H_B),
      scoreG layers S ≤ (L : ℝ)) ∧
    (∃ (H_A H_B : Type)
      (_ : NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A)
      (_ : NormedAddCommGroup H_B) (_ : InnerProductSpace ℂ H_B) (_ : CompleteSpace H_B)
      (S : QuantumStrategy d L H_A H_B),
      scoreG layers S = (L : ℝ)) ∧
    (IsConnectedLayerGraph layers →
      ∀ (H_A : Type uA) (H_B : Type uB)
        [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
        [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
        (S : QuantumStrategy d L H_A H_B) (ε : ℝ),
        0 ≤ ε → (L : ℝ) - ε ≤ scoreG layers S →
        ∃ (H'_A : Type uA) (H'_B : Type uB)
          (_ : NormedAddCommGroup H'_A) (_ : InnerProductSpace ℂ H'_A) (_ : CompleteSpace H'_A)
          (_ : NormedAddCommGroup H'_B) (_ : InnerProductSpace ℂ H'_B) (_ : CompleteSpace H'_B)
          (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
          (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
          (ξ : StrongDual ℂ H'_B →L[ℂ] H'_A),
          IsUnitBipartiteState ξ ∧
          extractionError (maxEntCoeff d) S.psi V_A V_B ξ ≤ 24 * (d : ℝ) * Real.sqrt ε) ∧
    (¬ IsConnectedLayerGraph layers →
      ∃ (H_A H_B : Type)
        (_ : NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A)
        (_ : NormedAddCommGroup H_B) (_ : InnerProductSpace ℂ H_B) (_ : CompleteSpace H_B)
        (S : QuantumStrategy d L H_A H_B),
        scoreG layers S = (L : ℝ) ∧
        ∀ (H'_A : Type uA') (H'_B : Type uB')
          [NormedAddCommGroup H'_A] [InnerProductSpace ℂ H'_A] [CompleteSpace H'_A]
          [NormedAddCommGroup H'_B] [InnerProductSpace ℂ H'_B] [CompleteSpace H'_B]
          (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
          (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
          (ξ : StrongDual ℂ H'_B →L[ℂ] H'_A),
          IsUnitBipartiteState ξ →
          extractionError (maxEntCoeff d) S.psi V_A V_B ξ ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H_A H_B _ _ _ _ _ _ S
    exact scoreG_le_L layers hvalid S
  · have hq : ∑ i : Fin d, (maxEntCoeff d i) ^ 2 = 1 := by
      unfold maxEntCoeff
      simp only [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (by positivity)
    refine ⟨EuclideanSpace ℂ (Fin d), EuclideanSpace ℂ (Fin d), inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      idealAngleStrategy layers hvalid hq (fun _ _ => Real.pi / 4), ?_⟩
    rw [scoreG_idealAngleStrategy_pi_div_four layers hvalid hq]
    have hzero : ∑ l : Fin L, ((layers l).pairs.map fun e => (maxEntCoeff d e.1 - maxEntCoeff d e.2) ^ 2).sum = 0 := by
      refine Finset.sum_eq_zero fun l _ => List.sum_eq_zero fun r hr => ?_
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
      simp [maxEntCoeff]
    rw [hzero, mul_zero, sub_zero]
  · intro hconn H_A H_B _ _ _ _ _ _ S ε hε hscore
    obtain ⟨V_A, V_B, ξ, hξ, herr⟩ := part1_connected_extraction hd hL layers hvalid hconn S hε hscore
    exact ⟨WithLp 2 (H_A × H_A), WithLp 2 (H_B × H_B), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, V_A, V_B, ξ, hξ, herr⟩
  · intro hdisc
    exact part1_disconnected_counterexample hd layers hvalid hdisc

end Part1Main

end ColadangeloCHSHNoCross
