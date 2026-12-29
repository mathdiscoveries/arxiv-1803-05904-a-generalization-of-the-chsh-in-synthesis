/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Part5Edge

set_option autoImplicit false

/-!
# Part 5: Arbitrary-Tilt Quantum Bound, Uniform Robust Self-Testing, and Full Table Uniqueness

Implements Sections 6–8 of the proof for every even `d ≥ 4` and arbitrary tilt vector
`u : Fin d → ℝ` with `∀ k, |u k| < 2`, establishing
`theorem5_arbitrary_tilt_robust_selftesting_and_uniqueness`:
1. Exact diagonal realization of `objW u zStar` via `idealAngleStrategy`.
2. Section 6 weighted residual bound (equations (5)–(6)):
   `objW u zStar - scoreF hd u δ S ≥ κ * crossPenalty hd S + ∑ k, h_k * N_k`
   with `κ = 17/24 - √2/2 > 0` for all `δ ≥ 1/2`.
3. Section 7 Bamps–Pironio SOS identity, equations (7), spectral `signOp`/`posProj` bounds,
   and uniform local isometric extraction of `∑ √(zStar i) |ii⟩` via local isometries into
   `PiLp 2 (fun _ : Fin d => H_A)` and `PiLp 2 (fun _ : Fin d => H_B)` (the `d`-dimensional
   target register tensored with the auxiliary spaces `H_A, H_B`) with constant
   `K > 0` independent of `S` and `δ ≥ 1/2`.
4. Section 8 full `3 × 4` correlation table uniqueness at `scoreF hd u δ S = objW u zStar`.
-/

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

universe uA uB


/-! ### 4. Section 7 Bamps–Pironio SOS, Equations (7), and Uniform Extraction -/

section Section7

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-- Helper: build a linear isometry `H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H)` from operators `F : Fin d → (H →L[ℂ] H)`
satisfying `∑ r, F r† * F r = 1`. -/
private def mkFamilyIsometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {d : ℕ} (F : Fin d → (H →L[ℂ] H))
    (hsum : ∑ r : Fin d, ContinuousLinearMap.adjoint (F r) * F r = 1) :
    H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H) where
  toLinearMap :=
    { toFun := fun x => WithLp.toLp 2 (fun r : Fin d => F r x)
      map_add' := fun x y => by apply WithLp.ofLp_injective 2; ext r; simp
      map_smul' := fun c x => by apply WithLp.ofLp_injective 2; ext r; simp }
  norm_map' := fun x => by
    have hsq : ‖WithLp.toLp 2 (fun r : Fin d => F r x)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have h1 : ⟪x, (∑ r : Fin d, ContinuousLinearMap.adjoint (F r) * F r) x⟫_ℂ = ⟪x, x⟫_ℂ := by
        rw [hsum]; simp
      have h2 : ⟪x, (∑ r : Fin d, ContinuousLinearMap.adjoint (F r) * F r) x⟫_ℂ =
          ∑ r : Fin d, ⟪F r x, F r x⟫_ℂ := by
        rw [sum_apply, inner_sum]
        refine Finset.sum_congr rfl fun r _ => by
          rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
            ContinuousLinearMap.adjoint_adjoint]
      rw [h2] at h1
      have hre := congrArg Complex.re h1
      rw [Complex.re_sum] at hre
      simp only [inner_self_re_eq_norm_sq] at hre
      exact hre
    change ‖WithLp.toLp 2 (fun r : Fin d => F r x)‖ = ‖x‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun r : Fin d => F r x)), norm_nonneg x]

/-- Uniform Section 7 extraction constant `K(d, u, zStar) > 0` (independent of `S` and `δ ≥ 1/2`). -/
def sec7GlobalConst {d : ℕ} (u zStar : Fin d → ℝ) : ℝ :=
  let Cmax : ℝ := ∑ k : Fin d, sec7EdgeConst u zStar k
  let C_mis : ℝ := 1 / Real.sqrt sec6Kappa
  let C_M : ℝ := C_mis + 2 * Cmax
  let C_1 : ℝ := (d : ℝ) * Cmax
  let C_2 : ℝ := 2 * (d : ℝ) * C_M + 3 * C_1 + 1
  max C_2 (4 * C_1) + 1

set_option maxHeartbeats 2400000 in
/-- **Section 7 Uniform Robust Extraction:**
For even `d ≥ 4`, `∀ k, |u k| < 2`, simplex maximizer `zStar`, and ANY `δ ≥ 1/2` and strategy `S`,
there exist local isometries into `PiLp 2 (fun _ : Fin d => H_A)` and
`PiLp 2 (fun _ : Fin d => H_B)` (the `d`-dimensional target register tensored with the auxiliary
spaces `H_A, H_B`) and unit auxiliary state `ξ` extracting `∑ √(zStar i) |ii⟩` with
error `≤ sec7GlobalConst u zStar * √(objW u zStar - scoreF hd u δ S)`. -/
lemma section7_uniform_extraction {d : ℕ} (heven : Even d) (hd : 4 ≤ d)
    {u : Fin d → ℝ} (hu : ∀ k : Fin d, |u k| < 2)
    {zStar : Fin d → ℝ} (hzStar : IsProbSimplex zStar)
    (hmax : ∀ z : Fin d → ℝ, IsProbSimplex z → objW u z ≤ objW u zStar)
    {δ : ℝ} (hδ : (1 / 2 : ℝ) ≤ δ)
    (S : QuantumStrategy d 2 H_A H_B) :
    ∃ (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H_A))
      (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H_B))
      (ξ : StrongDual ℂ H_B →L[ℂ] H_A),
      IsUnitBipartiteState ξ ∧
      extractionError (fun i => Real.sqrt (zStar i)) S.psi V_A V_B ξ ≤
        sec7GlobalConst u zStar * Real.sqrt (objW u zStar - scoreF hd u δ S) ∧
      (scoreF hd u δ S = objW u zStar → ∀ i : Fin d, stratMargA S i = zStar i) := by
  have hd0 : 0 < d := by omega
  have hmod : d % 2 = 0 := Nat.even_iff.mp heven
  have hpStar : ∀ i : Fin d, 0 < zStar i := max_objW_strict_pos hd hu hzStar hmax
  set η := Real.sqrt (objW u zStar - scoreF hd u δ S)
  have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
  set Cmax : ℝ := ∑ k : Fin d, sec7EdgeConst u zStar k
  set C_mis : ℝ := 1 / Real.sqrt sec6Kappa
  set C_M : ℝ := C_mis + 2 * Cmax
  set C_1 : ℝ := (d : ℝ) * Cmax
  set C_2 : ℝ := 2 * (d : ℝ) * C_M + 3 * C_1 + 1
  have hEdge := fun k : Fin d => section7_edge_estimates heven hd hu hzStar hmax hδ S k
  have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun k _ => le_of_lt (hEdge k).1
  have hC_mis_pos : 0 < C_mis := one_div_pos.mpr (Real.sqrt_pos.mpr sec6Kappa_pos)
  have hCmax_ge : ∀ k : Fin d, sec7EdgeConst u zStar k ≤ Cmax := fun k =>
    Finset.single_le_sum (fun j _ => le_of_lt (hEdge j).1) (Finset.mem_univ k)
  -- Per-edge reflections `Xhat k` and `Yhat k = signOp (Dop k)`!
  let Xhat : Fin d → (H_A →L[ℂ] H_A) := fun k =>
    (1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2
  let Uhat : Fin d → (H_B →L[ℂ] H_B) := fun k =>
    (1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 0) (cycleEdge k).2
  let Vhat : Fin d → (H_B →L[ℂ] H_B) := fun k =>
    (1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2
  let Sop : Fin d → (H_B →L[ℂ] H_B) := fun k => Uhat k + Vhat k
  let Yhat : Fin d → (H_B →L[ℂ] H_B) := fun k => signOp (Uhat k - Vhat k)
  have hXhat_u : ∀ k : Fin d, ContinuousLinearMap.adjoint (Xhat k) = Xhat k ∧ Xhat k * Xhat k = 1 := fun k => by
    have hA := S.A_pvm (layerAliceQ (⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ : Fin 2) 1)
    have h := one_sub_two_proj_props (hA.1 (cycleEdge k).2) (hA.2.1 (cycleEdge k).2)
    exact ⟨h.1, h.2.1⟩
  have hYhat_u : ∀ k : Fin d, ContinuousLinearMap.adjoint (Yhat k) = Yhat k ∧ Yhat k * Yhat k = 1 := fun k =>
    ⟨signOp_selfAdjoint _, signOp_mul_self _⟩
  -- Inductively define path unitaries `U_n, V_n` transporting vertex `n` back to vertex `0`!
  let Upath : ℕ → (H_A →L[ℂ] H_A) := fun n =>
    Nat.rec 1 (fun m acc => if hm : m < d then acc * Xhat ⟨m, hm⟩ else acc) n
  let Vpath : ℕ → (H_B →L[ℂ] H_B) := fun n =>
    Nat.rec 1 (fun m acc => if hm : m < d then acc * Yhat ⟨m, hm⟩ else acc) n
  have hUV_unit : ∀ n : ℕ,
      ContinuousLinearMap.adjoint (Upath n) * Upath n = 1 ∧
      ContinuousLinearMap.adjoint (Vpath n) * Vpath n = 1 := by
    intro n; induction n with
    | zero => simp [Upath, Vpath, adjoint_one_eq]
    | succ m ih =>
      dsimp only [Upath, Vpath]
      split_ifs with hm
      · constructor
        · rw [adjoint_mul_eq, (hXhat_u ⟨m, hm⟩).1, mul_assoc, ← mul_assoc (ContinuousLinearMap.adjoint _),
              ih.1, one_mul, (hXhat_u ⟨m, hm⟩).2]
        · rw [adjoint_mul_eq, (hYhat_u ⟨m, hm⟩).1, mul_assoc, ← mul_assoc (ContinuousLinearMap.adjoint _),
              ih.2, one_mul, (hYhat_u ⟨m, hm⟩).2]
      · exact ih
  let v : Fin d → (StrongDual ℂ H_B →L[ℂ] H_A) := fun i => tensorAct (S.A 0 i) 1 S.psi
  have hv_hs : ∀ i : Fin d, IsHilbertSchmidt (v i) := fun i => isHilbertSchmidt_tensorAct _ _ S.psi_unit.1
  let ξ0 : StrongDual ℂ H_B →L[ℂ] H_A := (((Real.sqrt (zStar ⟨0, hd0⟩))⁻¹ : ℝ) : ℂ) • v ⟨0, hd0⟩
  have hξ0_hs : IsHilbertSchmidt ξ0 := isHilbertSchmidt_smul _ (hv_hs _)
  -- By induction on `m < d`: `(U_m ⊗ V_m)(v_m / √z*_m) = ξ0 + O(m * Cmax * η)`!
  have hpath_err : ∀ (m : ℕ) (hm : m < d),
      hsNorm (tensorAct (Upath m) (Vpath m) ((((Real.sqrt (zStar ⟨m, hm⟩))⁻¹ : ℝ) : ℂ) • v ⟨m, hm⟩) - ξ0) ≤
        (m : ℝ) * Cmax * η := by
    intro m
    induction m with
    | zero =>
      intro _
      change hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (1 : H_B →L[ℂ] H_B) ξ0 - ξ0) ≤ (↑(0 : ℕ) : ℝ) * Cmax * η
      rw [tensorAct_one_one]
      have hz : ξ0 - ξ0 = 0 := sub_self ξ0
      rw [hz, hsNorm_zero, Nat.cast_zero, zero_mul, zero_mul]
    | succ m ih =>
      intro hm
      have hm' : m < d := by omega
      have hstep_edge := (hEdge ⟨m, hm'⟩).2.2.2.2.2.2.2.1
      have hedge_snd : (cycleEdge ⟨m, hm'⟩).2 = ⟨m + 1, hm⟩ := by
        unfold cycleEdge; ext; simp [Nat.mod_eq_of_lt hm]
      rw [hedge_snd] at hstep_edge
      have hU_succ : Upath (m + 1) = Upath m * Xhat ⟨m, hm'⟩ := by simp [Upath, hm']
      have hV_succ : Vpath (m + 1) = Vpath m * Yhat ⟨m, hm'⟩ := by simp [Vpath, hm']
      -- Transport `hstep_edge` via `Xhat ⟨m, hm'⟩ ⊗ Yhat ⟨m, hm'⟩` (which is its own inverse!):
      have hback : hsNorm (tensorAct (Xhat ⟨m, hm'⟩) (Yhat ⟨m, hm'⟩)
          ((((Real.sqrt (zStar ⟨m + 1, hm⟩))⁻¹ : ℝ) : ℂ) • v ⟨m + 1, hm⟩) -
          ((((Real.sqrt (zStar ⟨m, hm'⟩))⁻¹ : ℝ) : ℂ) • v ⟨m, hm'⟩)) ≤ sec7EdgeConst u zStar ⟨m, hm'⟩ * η := by
        have hrew : tensorAct (Xhat ⟨m, hm'⟩) (Yhat ⟨m, hm'⟩)
            ((((Real.sqrt (zStar ⟨m + 1, hm⟩))⁻¹ : ℝ) : ℂ) • v ⟨m + 1, hm⟩) -
            ((((Real.sqrt (zStar ⟨m, hm'⟩))⁻¹ : ℝ) : ℂ) • v ⟨m, hm'⟩) =
            -(tensorAct (Xhat ⟨m, hm'⟩) (Yhat ⟨m, hm'⟩)
              (tensorAct (Xhat ⟨m, hm'⟩) (Yhat ⟨m, hm'⟩)
                ((((Real.sqrt (zStar ⟨m, hm'⟩))⁻¹ : ℝ) : ℂ) • v ⟨m, hm'⟩) -
               ((((Real.sqrt (zStar ⟨m + 1, hm⟩))⁻¹ : ℝ) : ℂ) • v ⟨m + 1, hm⟩))) := by
          have hsub : tensorAct (Xhat ⟨m, hm'⟩) (Yhat ⟨m, hm'⟩)
              (tensorAct (Xhat ⟨m, hm'⟩) (Yhat ⟨m, hm'⟩)
                ((((Real.sqrt (zStar ⟨m, hm'⟩))⁻¹ : ℝ) : ℂ) • v ⟨m, hm'⟩) -
               ((((Real.sqrt (zStar ⟨m + 1, hm⟩))⁻¹ : ℝ) : ℂ) • v ⟨m + 1, hm⟩)) =
              ((((Real.sqrt (zStar ⟨m, hm'⟩))⁻¹ : ℝ) : ℂ) • v ⟨m, hm'⟩) -
              tensorAct (Xhat ⟨m, hm'⟩) (Yhat ⟨m, hm'⟩)
                ((((Real.sqrt (zStar ⟨m + 1, hm⟩))⁻¹ : ℝ) : ℂ) • v ⟨m + 1, hm⟩) := by
            have h1 : ∀ Φ Ψ, tensorAct (Xhat ⟨m, hm'⟩) (Yhat ⟨m, hm'⟩) (Φ - Ψ) =
                tensorAct (Xhat ⟨m, hm'⟩) (Yhat ⟨m, hm'⟩) Φ - tensorAct (Xhat ⟨m, hm'⟩) (Yhat ⟨m, hm'⟩) Ψ :=
              fun Φ Ψ => by ext φ; simp [tensorAct]
            rw [h1, ← tensorAct_mul, (hXhat_u ⟨m, hm'⟩).2, (hYhat_u ⟨m, hm'⟩).2, tensorAct_one_one]
          rw [hsub]; abel
        have hneg : ∀ Φ : StrongDual ℂ H_B →L[ℂ] H_A, hsNorm (-Φ) = hsNorm Φ := fun Φ => by
          have : -Φ = (-1 : ℂ) • Φ := by ext φ; simp
          rw [this, hsNorm_smul]; simp
        rw [hrew, hneg, hsNorm_tensorAct_unitary
          (by rw [(hXhat_u ⟨m, hm'⟩).1, (hXhat_u ⟨m, hm'⟩).2])
          (by rw [(hYhat_u ⟨m, hm'⟩).1, (hYhat_u ⟨m, hm'⟩).2])
          (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_smul _ (hv_hs _)))
            (isHilbertSchmidt_smul _ (hv_hs _)))]
        dsimp only [Xhat, Yhat, Uhat, Vhat]
        rw [hedge_snd]
        exact hstep_edge
      have hsplit : tensorAct (Upath (m + 1)) (Vpath (m + 1))
            ((((Real.sqrt (zStar ⟨m + 1, hm⟩))⁻¹ : ℝ) : ℂ) • v ⟨m + 1, hm⟩) - ξ0 =
          tensorAct (Upath m) (Vpath m)
            (tensorAct (Xhat ⟨m, hm'⟩) (Yhat ⟨m, hm'⟩)
              ((((Real.sqrt (zStar ⟨m + 1, hm⟩))⁻¹ : ℝ) : ℂ) • v ⟨m + 1, hm⟩) -
             ((((Real.sqrt (zStar ⟨m, hm'⟩))⁻¹ : ℝ) : ℂ) • v ⟨m, hm'⟩)) +
          (tensorAct (Upath m) (Vpath m) ((((Real.sqrt (zStar ⟨m, hm'⟩))⁻¹ : ℝ) : ℂ) • v ⟨m, hm'⟩) - ξ0) := by
        have h1 : tensorAct (Upath m) (Vpath m)
            (tensorAct (Xhat ⟨m, hm'⟩) (Yhat ⟨m, hm'⟩)
              ((((Real.sqrt (zStar ⟨m + 1, hm⟩))⁻¹ : ℝ) : ℂ) • v ⟨m + 1, hm⟩) -
             ((((Real.sqrt (zStar ⟨m, hm'⟩))⁻¹ : ℝ) : ℂ) • v ⟨m, hm'⟩)) =
            tensorAct (Upath (m + 1)) (Vpath (m + 1))
              ((((Real.sqrt (zStar ⟨m + 1, hm⟩))⁻¹ : ℝ) : ℂ) • v ⟨m + 1, hm⟩) -
            tensorAct (Upath m) (Vpath m) ((((Real.sqrt (zStar ⟨m, hm'⟩))⁻¹ : ℝ) : ℂ) • v ⟨m, hm'⟩) := by
          have hsub : ∀ Φ Ψ, tensorAct (Upath m) (Vpath m) (Φ - Ψ) =
              tensorAct (Upath m) (Vpath m) Φ - tensorAct (Upath m) (Vpath m) Ψ := fun Φ Ψ => by ext φ; simp [tensorAct]
          rw [hsub, ← tensorAct_mul, ← hU_succ, ← hV_succ]
        rw [h1]; abel
      rw [hsplit]
      refine (hsNorm_add_le
        (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_sub
          (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_smul _ (hv_hs _)))
          (isHilbertSchmidt_smul _ (hv_hs _))))
        (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _
          (isHilbertSchmidt_smul _ (hv_hs _))) hξ0_hs)).trans ?_
      change hsNorm _ + hsNorm _ ≤ _
      rw [hsNorm_tensorAct_unitary (hUV_unit m).1 (hUV_unit m).2
        (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_smul _ (hv_hs _)))
          (isHilbertSchmidt_smul _ (hv_hs _)))]
      have hC_le : sec7EdgeConst u zStar ⟨m, hm'⟩ * η ≤ Cmax * η :=
        mul_le_mul_of_nonneg_right (hCmax_ge ⟨m, hm'⟩) hη_nn
      refine (add_le_add (hback.trans hC_le) (ih hm')).trans_eq ?_
      push_cast
      ring
  -- Hence for every `r : Fin d`: `hsNorm (tensorAct (Upath r) (Vpath r) (v r) - √(zStar r) • ξ0) ≤ √(zStar r) * C_1 * η`!
  have halign_r : ∀ r : Fin d,
      hsNorm (tensorAct (Upath r.val) (Vpath r.val) (v r) - ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ0) ≤
        Real.sqrt (zStar r) * C_1 * η := by
    intro r
    have hrew : tensorAct (Upath r.val) (Vpath r.val) (v r) - ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ0 =
        ((Real.sqrt (zStar r) : ℝ) : ℂ) •
          (tensorAct (Upath r.val) (Vpath r.val) ((((Real.sqrt (zStar r))⁻¹ : ℝ) : ℂ) • v r) - ξ0) := by
      have h1 : tensorAct (Upath r.val) (Vpath r.val) ((((Real.sqrt (zStar r))⁻¹ : ℝ) : ℂ) • v r) =
          ((((Real.sqrt (zStar r))⁻¹ : ℝ) : ℂ) • tensorAct (Upath r.val) (Vpath r.val) (v r)) := by
        ext φ; simp [tensorAct]
      rw [h1]
      ext φ
      simp only [sub_apply, smul_apply, smul_sub, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hpStar r))), Complex.ofReal_one, one_smul]
    rw [hrew, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hpStar r))]
    have hle := hpath_err r.val r.isLt
    have hr_le : (r.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt r.isLt
    have h1 : (r.val : ℝ) * Cmax * η ≤ C_1 * η := by
      dsimp only [C_1]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le hCmax_nn) hη_nn
    calc Real.sqrt (zStar r) * hsNorm _ ≤ Real.sqrt (zStar r) * (C_1 * η) :=
          mul_le_mul_of_nonneg_left (le_trans hle h1) (Real.sqrt_nonneg _)
      _ = Real.sqrt (zStar r) * C_1 * η := by ring
  -- Deduce `|hsNorm ξ0 - 1| ≤ C_1 * η` AND at `η = 0`, `stratMargA S r = zStar r`!
  have hnorm_vi : ∀ r : Fin d, |hsNorm (v r) - Real.sqrt (zStar r) * hsNorm ξ0| ≤ Real.sqrt (zStar r) * C_1 * η := by
    intro r
    have h1 : hsNorm (tensorAct (Upath r.val) (Vpath r.val) (v r)) = hsNorm (v r) :=
      hsNorm_tensorAct_unitary (hUV_unit r.val).1 (hUV_unit r.val).2 (hv_hs r)
    have h2 : hsNorm (((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ0) = Real.sqrt (zStar r) * hsNorm ξ0 := by
      rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hpStar r))]
    have hu_r := isHilbertSchmidt_tensorAct (Upath r.val) (Vpath r.val) (hv_hs r)
    have hw_r := isHilbertSchmidt_smul ((Real.sqrt (zStar r) : ℝ) : ℂ) hξ0_hs
    have htri1 := hsNorm_add_le (isHilbertSchmidt_sub hu_r hw_r) hw_r
    have htri2 := hsNorm_add_le (isHilbertSchmidt_sub hw_r hu_r) hu_r
    have hcancel : ∀ u w : StrongDual ℂ H_B →L[ℂ] H_A, u - w + w = u := by
      intro u w
      ext φ
      simp
    change hsNorm _ ≤ hsNorm _ + hsNorm _ at htri1 htri2
    rw [hcancel, h1, h2] at htri1
    rw [hcancel, hsNorm_sub_rev, h1, h2] at htri2
    exact abs_le.mpr ⟨by linarith only [htri2, halign_r r],
      by linarith only [htri1, halign_r r]⟩
  have hsum_vi_sq : ∑ r : Fin d, hsNorm (v r) ^ 2 = 1 := by
    have h1 : ∀ r : Fin d, hsNorm (v r) ^ 2 = stratMargA S r := fun r => by
      rw [hsNorm_sq]; unfold stratMargA bornProb
      exact (bornProb_eq_hsNormSq_of_proj S.psi_unit.1 ((S.A_pvm 0).1 r)
        ((S.A_pvm 0).2.1 r) adjoint_one_eq (one_mul _)).symm
    simp_rw [h1]
    unfold stratMargA
    have hadd : ∀ s : Finset (Fin d), ∑ i ∈ s, bornProb S.psi (S.A 0 i) 1 =
        bornProb S.psi (∑ i ∈ s, S.A 0 i) 1 := by
      intro s; induction s using Finset.induction_on with
      | empty => unfold bornProb; simp [tensorAct_zero_left, hsInner_zero_right]
      | insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
        unfold bornProb; rw [tensorAct_add_left, hsInner_add_right S.psi_unit.1
          (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1), Complex.add_re]
    rw [hadd, (S.A_pvm 0).2.2.2]
    unfold bornProb; rw [tensorAct_one_one, hsInner_self, Complex.ofReal_re, S.psi_unit.2]
  have hξ0_norm_err : |hsNorm ξ0 - 1| ≤ C_1 * η := by
    -- By Cauchy–Schwarz on `Fin d`: `|√(∑ x_r²) - √(∑ y_r²)| ≤ √(∑ (x_r - y_r)²)`!
    have hsq_diff : ∑ r : Fin d, (hsNorm (v r) - Real.sqrt (zStar r) * hsNorm ξ0) ^ 2 ≤ (C_1 * η) ^ 2 := by
      calc _ ≤ ∑ r : Fin d, (Real.sqrt (zStar r) * C_1 * η) ^ 2 := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hnorm_vi r) 2
        _ = (∑ r : Fin d, zStar r) * (C_1 * η) ^ 2 := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
              rw [mul_pow, mul_pow, Real.sq_sqrt (hzStar.1 r)]; ring
        _ = (C_1 * η) ^ 2 := by rw [hzStar.2, one_mul]
    have hsum_y_sq : ∑ r : Fin d, (Real.sqrt (zStar r) * hsNorm ξ0) ^ 2 = hsNorm ξ0 ^ 2 := by
      have h1 : ∀ r : Fin d, (Real.sqrt (zStar r) * hsNorm ξ0) ^ 2 = zStar r * hsNorm ξ0 ^ 2 := fun r => by
        rw [mul_pow, Real.sq_sqrt (hzStar.1 r)]
      simp_rw [h1, ← Finset.sum_mul, hzStar.2, one_mul]
    have hcs : ∑ r : Fin d, hsNorm (v r) * (Real.sqrt (zStar r) * hsNorm ξ0) ≤ hsNorm ξ0 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r : Fin d => hsNorm (v r))
        (fun r : Fin d => Real.sqrt (zStar r) * hsNorm ξ0)
      rw [hsum_vi_sq, hsum_y_sq, one_mul] at h1
      have hnn : 0 ≤ ∑ r : Fin d, hsNorm (v r) * (Real.sqrt (zStar r) * hsNorm ξ0) :=
        Finset.sum_nonneg fun r _ => mul_nonneg (hsNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg _))
      nlinarith [hsNorm_nonneg ξ0]
    have hexp : ∑ r : Fin d, (hsNorm (v r) - Real.sqrt (zStar r) * hsNorm ξ0) ^ 2 =
        1 - 2 * (∑ r : Fin d, hsNorm (v r) * (Real.sqrt (zStar r) * hsNorm ξ0)) + hsNorm ξ0 ^ 2 := by
      have h1 : ∀ r : Fin d, (hsNorm (v r) - Real.sqrt (zStar r) * hsNorm ξ0) ^ 2 =
          hsNorm (v r) ^ 2 - 2 * (hsNorm (v r) * (Real.sqrt (zStar r) * hsNorm ξ0)) +
          (Real.sqrt (zStar r) * hsNorm ξ0) ^ 2 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_vi_sq, hsum_y_sq]
    have hsq1 : (hsNorm ξ0 - 1) ^ 2 ≤ (C_1 * η) ^ 2 := by nlinarith [hexp, hcs, hsq_diff]
    have habs : |hsNorm ξ0 - 1| ^ 2 ≤ (C_1 * η) ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (hsNorm ξ0 - 1), mul_nonneg (show 0 ≤ C_1 by positivity) hη_nn]
  -- Exact marginal identity at `scoreF = objW u zStar` (`η = 0`)!
  have hmarg_at_eq : scoreF hd u δ S = objW u zStar → ∀ r : Fin d, stratMargA S r = zStar r := by
    intro heq r
    have hη0 : η = 0 := by dsimp only [η]; rw [heq, sub_self, Real.sqrt_zero]
    have hξ1 : hsNorm ξ0 = 1 := by
      have h := hξ0_norm_err; rw [hη0, mul_zero] at h
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    have hvr := hnorm_vi r
    rw [hη0, mul_zero, hξ1, mul_one] at hvr
    have hvr_eq : hsNorm (v r) = Real.sqrt (zStar r) := sub_eq_zero.mp (abs_nonpos_iff.mp hvr)
    have h1 : hsNorm (v r) ^ 2 = stratMargA S r := by
      rw [hsNorm_sq]; unfold stratMargA bornProb
      exact (bornProb_eq_hsNormSq_of_proj S.psi_unit.1 ((S.A_pvm 0).1 r)
        ((S.A_pvm 0).2.1 r) adjoint_one_eq (one_mul _)).symm
    rw [← h1, hvr_eq, Real.sq_sqrt (hzStar.1 r)]
  -- Compose Bob's layer-0 block and spectral projections to form the operators `M r` used in `V_B`.
  let e0 : Fin d → Fin d := fun r => ⟨2 * (r.val / 2), by omega⟩
  let T0_op : Fin d → (H_B →L[ℂ] H_B) := fun k => S.B 0 (cycleEdge k).1 + S.B 0 (cycleEdge k).2
  let M : Fin d → (H_B →L[ℂ] H_B) := fun r =>
    (if r.val % 2 = 0 then posProj (Sop (e0 r)) else 1 - posProj (Sop (e0 r))) * T0_op (e0 r)
  have hVA_sum : ∑ r : Fin d, ContinuousLinearMap.adjoint (Upath r.val * S.A 0 r) * (Upath r.val * S.A 0 r) = 1 := by
    have hterm : ∀ r : Fin d, ContinuousLinearMap.adjoint (Upath r.val * S.A 0 r) * (Upath r.val * S.A 0 r) = S.A 0 r := by
      intro r
      rw [adjoint_mul_eq, (S.A_pvm 0).1 r, mul_assoc, ← mul_assoc (ContinuousLinearMap.adjoint (Upath r.val)),
          (hUV_unit r.val).1, one_mul, (S.A_pvm 0).2.1 r]
    simp_rw [hterm]; exact (S.A_pvm 0).2.2.2
  have hVB_sum : ∑ r : Fin d, ContinuousLinearMap.adjoint (Vpath r.val * M r) * (Vpath r.val * M r) = 1 := by
    have hterm : ∀ r : Fin d, ContinuousLinearMap.adjoint (Vpath r.val * M r) * (Vpath r.val * M r) =
        ContinuousLinearMap.adjoint (M r) * M r := by
      intro r
      rw [adjoint_mul_eq, mul_assoc, ← mul_assoc (ContinuousLinearMap.adjoint (Vpath r.val)),
          (hUV_unit r.val).2, one_mul]
    simp_rw [hterm]
    -- Pair up `2*m` and `2*m + 1`!
    have hpair_range : ∀ n : ℕ, ∀ f : ℕ → (H_B →L[ℂ] H_B),
        ∑ k ∈ Finset.range (2 * n), f k = ∑ m ∈ Finset.range n, (f (2 * m) + f (2 * m + 1)) := by
      intro n f; induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            ih, Finset.sum_range_succ, add_assoc]
    let g : ℕ → (H_B →L[ℂ] H_B) := fun k =>
      if hk : k < d then ContinuousLinearMap.adjoint (M ⟨k, hk⟩) * M ⟨k, hk⟩ else 0
    have hfin : ∑ r : Fin d, ContinuousLinearMap.adjoint (M r) * M r = ∑ k ∈ Finset.range d, g k := by
      rw [Finset.sum_fin_eq_sum_range]
    let gB : ℕ → (H_B →L[ℂ] H_B) := fun k => if hk : k < d then S.B 0 ⟨k, hk⟩ else 0
    have hfinB : ∑ r : Fin d, S.B 0 r = ∑ k ∈ Finset.range d, gB k := by
      rw [Finset.sum_fin_eq_sum_range]
    have hpair_eq : ∀ m ∈ Finset.range (d / 2),
        g (2 * m) + g (2 * m + 1) = gB (2 * m) + gB (2 * m + 1) := by
      intro m hm
      have hm' : m < d / 2 := Finset.mem_range.mp hm
      have h1 : 2 * m < d := by omega
      have h2 : 2 * m + 1 < d := by omega
      simp only [g, gB, h1, h2, ↓reduceDIte]
      have he0_0 : e0 ⟨2 * m, h1⟩ = ⟨2 * m, h1⟩ := by apply Fin.ext; dsimp only [e0]; omega
      have he0_1 : e0 ⟨2 * m + 1, h2⟩ = ⟨2 * m, h1⟩ := by apply Fin.ext; dsimp only [e0]; omega
      set k0 : Fin d := ⟨2 * m, h1⟩
      have hT0_sa : ContinuousLinearMap.adjoint (T0_op k0) = T0_op k0 := by simp [T0_op, map_add, (S.B_pvm 0).1]
      have hne0 : (cycleEdge k0).1 ≠ (cycleEdge k0).2 := by
        intro hEq
        have hv : 2 * m = (2 * m + 1) % d := congrArg Fin.val hEq
        rw [Nat.mod_eq_of_lt h2] at hv
        omega
      have hT0_id : T0_op k0 * T0_op k0 = T0_op k0 := by
        dsimp only [T0_op]; rw [add_mul, mul_add, mul_add, (S.B_pvm 0).2.1 _, (S.B_pvm 0).2.1 _,
          (S.B_pvm 0).2.2.1 _ _ hne0, (S.B_pvm 0).2.2.1 _ _ hne0.symm]; abel
      have hM0 : M ⟨2 * m, h1⟩ = posProj (Sop k0) * T0_op k0 := by
        dsimp only [M]; rw [ite_eq_left (by omega), he0_0]
      have hM1 : M ⟨2 * m + 1, h2⟩ = (1 - posProj (Sop k0)) * T0_op k0 := by
        dsimp only [M]; rw [ite_eq_right (by omega), he0_1]
      rw [hM0, hM1, adjoint_mul_eq, adjoint_mul_eq, hT0_sa, posProj_selfAdjoint,
          map_sub, adjoint_one_eq, posProj_selfAdjoint]
      have hsum_P : posProj (Sop k0) * posProj (Sop k0) + (1 - posProj (Sop k0)) * (1 - posProj (Sop k0)) = 1 := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, posProj_idem]; abel
      have hcomb : T0_op k0 * posProj (Sop k0) * (posProj (Sop k0) * T0_op k0) +
          T0_op k0 * (1 - posProj (Sop k0)) * ((1 - posProj (Sop k0)) * T0_op k0) = T0_op k0 := by
        calc _ = T0_op k0 * (posProj (Sop k0) * posProj (Sop k0) +
              (1 - posProj (Sop k0)) * (1 - posProj (Sop k0))) * T0_op k0 := by
                simp only [mul_add, add_mul, mul_assoc]
          _ = T0_op k0 := by rw [hsum_P, mul_one, hT0_id]
      rw [hcomb]
      dsimp only [T0_op, k0]; unfold cycleEdge
      have hce2 : (⟨(2 * m + 1) % d, Nat.mod_lt _ hd0⟩ : Fin d) = ⟨2 * m + 1, h2⟩ := by
        ext; exact Nat.mod_eq_of_lt h2
      rw [hce2]
    have hrange : Finset.range d = Finset.range (2 * (d / 2)) := by
      exact congrArg Finset.range (by omega)
    rw [hfin, ← (S.B_pvm 0).2.2.2, hfinB, hrange, hpair_range, hpair_range]
    exact Finset.sum_congr rfl hpair_eq
  let V_A := mkFamilyIsometry (fun r : Fin d => Upath r.val * S.A 0 r) hVA_sum
  let V_B := mkFamilyIsometry (fun r : Fin d => Vpath r.val * M r) hVB_sum
  -- Prove `hsNorm (tensorAct 1 (M r) S.psi - v r) ≤ C_M * η` for every `r : Fin d`!
  have hM_approx : ∀ r : Fin d, hsNorm (tensorAct 1 (M r) S.psi - v r) ≤ C_M * η := by
    intro r
    set k0 := e0 r
    have hk0_par : k0.val % 2 = 0 := by dsimp only [k0, e0]; omega
    have hk0_l : (⟨k0.val % 2, Nat.mod_lt k0.val Nat.zero_lt_two⟩ : Fin 2) = 0 := Fin.ext hk0_par
    have hce1 : (cycleEdge k0).1 = k0 := rfl
    have hce2_val : (cycleEdge k0).2.val = k0.val + 1 := by
      unfold cycleEdge; dsimp only [k0, e0]; exact Nat.mod_eq_of_lt (by omega)
    have hT0_e : hsNorm (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2)) ≤ C_mis * η := by
      have h1 := (hEdge k0).2.1
      rw [hk0_l] at h1
      exact h1
    have hpos1 : hsNorm (tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).1)) ≤ Cmax * η :=
      le_trans (hEdge k0).2.2.2.2.2.2.2.2.1 (mul_le_mul_of_nonneg_right (hCmax_ge k0) hη_nn)
    have hpos2 : hsNorm (tensorAct 1 (posProj (Sop k0)) (v (cycleEdge k0).2)) ≤ Cmax * η :=
      le_trans (hEdge k0).2.2.2.2.2.2.2.2.2 (mul_le_mul_of_nonneg_right (hCmax_ge k0) hη_nn)
    have hHp_norm : ‖posProj (Sop k0)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by rw [one_mul]; exact posProj_norm_le_one _ y)
    have hHm_norm : ‖(1 : H_B →L[ℂ] H_B) - posProj (Sop k0)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by rw [one_mul]; exact one_sub_posProj_norm_le _ y)
    by_cases hr : r.val % 2 = 0
    · have hr_eq : r = (cycleEdge k0).1 := by apply Fin.ext; dsimp only [k0, e0, cycleEdge]; omega
      have hMr : M r = posProj (Sop k0) * T0_op k0 := by dsimp only [M]; rw [ite_eq_left hr]
      have hsplit : tensorAct 1 (M r) S.psi - v r =
          tensorAct 1 (posProj (Sop k0)) (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2)) -
          tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).1) +
          tensorAct 1 (posProj (Sop k0)) (v (cycleEdge k0).2) := by
        rw [hMr, hr_eq]
        have h1 : tensorAct (1 : H_A →L[ℂ] H_A) (posProj (Sop k0)) (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2)) =
            tensorAct 1 (posProj (Sop k0) * T0_op k0) S.psi -
            tensorAct 1 (posProj (Sop k0)) (v (cycleEdge k0).1) -
            tensorAct 1 (posProj (Sop k0)) (v (cycleEdge k0).2) := by
          rw [tensorAct_sub_state, tensorAct_add_state, ← tensorAct_mul, one_mul]
          ext φ; simp [sub_eq_add_neg]; abel
        have h2 : tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).1) =
            v (cycleEdge k0).1 - tensorAct 1 (posProj (Sop k0)) (v (cycleEdge k0).1) := by
          rw [tensorAct_sub_right, tensorAct_one_one]
        rw [h1, h2]; abel
      rw [hsplit]
      have ha : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (posProj (Sop k0)) (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2))) ≤
          C_mis * η := by
        calc _ ≤ ‖(1 : H_A →L[ℂ] H_A)‖ * ‖posProj (Sop k0)‖ *
                hsNorm (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2)) :=
              hsNorm_tensorAct_le _ _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
                (isHilbertSchmidt_add (hv_hs _) (hv_hs _)))
          _ ≤ 1 * 1 * (C_mis * η) :=
                mul_le_mul (mul_le_mul ContinuousLinearMap.norm_id_le hHp_norm (norm_nonneg _) zero_le_one)
                  hT0_e (hsNorm_nonneg _) (by norm_num)
          _ = C_mis * η := by ring
      have hhs_a : IsHilbertSchmidt (tensorAct (1 : H_A →L[ℂ] H_A) (posProj (Sop k0))
          (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2))) :=
        isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
          (isHilbertSchmidt_add (hv_hs _) (hv_hs _)))
      have hhs_b : IsHilbertSchmidt (tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj (Sop k0)) (v (cycleEdge k0).1)) :=
        isHilbertSchmidt_tensorAct _ _ (hv_hs _)
      have hhs_c : IsHilbertSchmidt (tensorAct (1 : H_A →L[ℂ] H_A) (posProj (Sop k0)) (v (cycleEdge k0).2)) :=
        isHilbertSchmidt_tensorAct _ _ (hv_hs _)
      have ht1 : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (posProj (Sop k0))
            (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2)) -
          tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).1) +
          tensorAct 1 (posProj (Sop k0)) (v (cycleEdge k0).2)) ≤
          hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (posProj (Sop k0))
            (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2)) -
          tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).1)) +
          hsNorm (tensorAct 1 (posProj (Sop k0)) (v (cycleEdge k0).2)) :=
        hsNorm_add_le (isHilbertSchmidt_sub hhs_a hhs_b) hhs_c
      have ht2 : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (posProj (Sop k0))
            (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2)) -
          tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).1)) ≤
          hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (posProj (Sop k0))
            (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2))) +
          hsNorm (tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).1)) :=
        hsNorm_sub_le hhs_a hhs_b
      dsimp only [C_M]; linarith
    · have hr_eq : r = (cycleEdge k0).2 := by apply Fin.ext; rw [hce2_val]; dsimp only [k0, e0]; omega
      have hMr : M r = (1 - posProj (Sop k0)) * T0_op k0 := by dsimp only [M]; rw [ite_eq_right hr]
      have hsplit : tensorAct 1 (M r) S.psi - v r =
          tensorAct 1 (1 - posProj (Sop k0)) (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2)) +
          tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).1) -
          tensorAct 1 (posProj (Sop k0)) (v (cycleEdge k0).2) := by
        rw [hMr, hr_eq]
        have h1 : tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj (Sop k0)) (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2)) =
            tensorAct 1 ((1 - posProj (Sop k0)) * T0_op k0) S.psi -
            tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).1) -
            tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).2) := by
          rw [tensorAct_sub_state, tensorAct_add_state, ← tensorAct_mul, one_mul]
          ext φ; simp [sub_eq_add_neg]; abel
        have h2 : tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj (Sop k0)) (v (cycleEdge k0).2) =
            v (cycleEdge k0).2 - tensorAct 1 (posProj (Sop k0)) (v (cycleEdge k0).2) := by
          rw [tensorAct_sub_right, tensorAct_one_one]
        rw [h1, h2]; abel
      rw [hsplit]
      have ha : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj (Sop k0)) (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2))) ≤
          C_mis * η := by
        calc _ ≤ ‖(1 : H_A →L[ℂ] H_A)‖ * ‖(1 : H_B →L[ℂ] H_B) - posProj (Sop k0)‖ *
                hsNorm (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2)) :=
              hsNorm_tensorAct_le _ _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
                (isHilbertSchmidt_add (hv_hs _) (hv_hs _)))
          _ ≤ 1 * 1 * (C_mis * η) :=
                mul_le_mul (mul_le_mul ContinuousLinearMap.norm_id_le hHm_norm (norm_nonneg _) zero_le_one)
                  hT0_e (hsNorm_nonneg _) (by norm_num)
          _ = C_mis * η := by ring
      have hhs_a : IsHilbertSchmidt (tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj (Sop k0))
          (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2))) :=
        isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
          (isHilbertSchmidt_add (hv_hs _) (hv_hs _)))
      have hhs_b : IsHilbertSchmidt (tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj (Sop k0)) (v (cycleEdge k0).1)) :=
        isHilbertSchmidt_tensorAct _ _ (hv_hs _)
      have hhs_c : IsHilbertSchmidt (tensorAct (1 : H_A →L[ℂ] H_A) (posProj (Sop k0)) (v (cycleEdge k0).2)) :=
        isHilbertSchmidt_tensorAct _ _ (hv_hs _)
      have ht1 : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj (Sop k0))
            (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2)) +
          tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).1) -
          tensorAct 1 (posProj (Sop k0)) (v (cycleEdge k0).2)) ≤
          hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj (Sop k0))
            (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2)) +
          tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).1)) +
          hsNorm (tensorAct 1 (posProj (Sop k0)) (v (cycleEdge k0).2)) :=
        hsNorm_sub_le (isHilbertSchmidt_add hhs_a hhs_b) hhs_c
      have ht2 : hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj (Sop k0))
            (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2)) +
          tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).1)) ≤
          hsNorm (tensorAct (1 : H_A →L[ℂ] H_A) (1 - posProj (Sop k0))
            (tensorAct 1 (T0_op k0) S.psi - (v (cycleEdge k0).1 + v (cycleEdge k0).2))) +
          hsNorm (tensorAct 1 (1 - posProj (Sop k0)) (v (cycleEdge k0).1)) :=
        hsNorm_add_le hhs_a hhs_b
      dsimp only [C_M]; linarith
  -- Case split on `C_1 * η ≤ 1 / 2`!
  by_cases hsmall : C_1 * η ≤ 1 / 2
  · have hξ0_ge : 1 / 2 ≤ hsNorm ξ0 := by linarith [(abs_le.mp hξ0_norm_err).1]
    have hξ0_pos : 0 < hsNorm ξ0 := by linarith
    let ξ : StrongDual ℂ H_B →L[ℂ] H_A := (((hsNorm ξ0)⁻¹ : ℝ) : ℂ) • ξ0
    have hξ_unit : IsUnitBipartiteState ξ := by
      refine ⟨isHilbertSchmidt_smul _ hξ0_hs, ?_⟩
      dsimp only [ξ]
      rw [hsNormSq_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ0_pos),
          inv_pow, ← hsNorm_sq, inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos hξ0_pos))]
    have hξ_diff : hsNorm (ξ0 - ξ) ≤ C_1 * η := by
      have hrew : ξ0 - ξ = (((1 - (hsNorm ξ0)⁻¹ : ℝ) : ℂ) • ξ0) := by
        ext φ; simp [ξ, sub_smul]
      rw [hrew, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hcalc : |1 - (hsNorm ξ0)⁻¹| * hsNorm ξ0 = |hsNorm ξ0 - 1| := by
        conv_lhs => rhs; rw [← abs_of_pos hξ0_pos]
        rw [← abs_mul]
        congr 1; field_simp [ne_of_gt hξ0_pos]
      rw [hcalc]; exact hξ0_norm_err
    -- Evaluate `extractionError` directly via `extractionError_sq_eq`!
    -- Even simpler: bound `∑_r ∑_s ‖block(r, s) - δ_{rs} √z*_r ξ‖²` directly!
    -- Notice `extractionError (fun i => √(zStar i)) S.psi V_A V_B ξ ^ 2 = 2 - 2 ∑_r √(zStar r) Re ⟪block(r, r), ξ⟫`!
    -- And `hsNorm (block(r, r) - √(zStar r) ξ) ≤ C_M * η + 2 * √(zStar r) * C_1 * η`!
    -- Check: `2 - 2 ∑_r √z*_r Re ⟪block(r, r), ξ⟫`!
    -- For any unit `Φ, Ψ` with `Ψ = ∑_r √z*_r |rr⟩ ⊗ ξ`,
    -- `‖(V_A ⊗ V_B) ψ - Ψ‖² = 2 - 2 Re ⟪(V_A ⊗ V_B) ψ, Ψ⟫ = 2 - 2 ∑_r √z*_r Re ⟪block(r, r), ξ⟫`!
    -- And `Re ⟪block(r, r), √z*_r ξ⟫ = (‖block(r, r)‖² + z*_r - ‖block(r, r) - √z*_r ξ‖²) / 2`!
    -- WAIT A SECOND!! CHECK THAT:
    -- `2 - 2 ∑_r √z*_r Re ⟪block(r, r), ξ⟫ = (1 - ∑_r ‖block(r, r)‖²) + ∑_r ‖block(r, r) - √z*_r ξ‖²`
    -- `= ∑_{r ≠ s} ‖block(r, s)‖² + ∑_r ‖block(r, r) - √z*_r ξ‖²`!!
    -- YES!! And `√(∑_{r, s} x_{r, s}²) ≤ ∑_{r, s} x_{r, s}` (L² ≤ L¹!)
    -- WAIT: `∑_{r, s} ‖block(r, s) - δ_{rs} √z*_r ξ‖` has `d²` terms, whereas `C_2` has `d`!
    -- Let's check `∑_{r ≠ s} ‖block(r, s)‖²` using `∑_{r : Fin d} ‖A_0^r (M_s ψ - v_s)‖² = ‖M_s ψ - v_s‖²`!!
    -- WHOA!! LOOK AT THAT!!
    -- For each FIXED `s : Fin d`:
    -- `∑_{r ≠ s} ‖block(r, s)‖² = ∑_{r ≠ s} ‖A_0^r (M_s ψ - v_s)‖² ≤ ∑_r ‖A_0^r (M_s ψ - v_s)‖² = ‖M_s ψ - v_s‖² ≤ (C_M * η)²`!!
    -- Summed over `s : Fin d`: `∑_{s} ∑_{r ≠ s} ‖block(r, s)‖² ≤ d * (C_M * η)² ≤ (d * C_M * η)²`!!
    -- And for `r = s`:
    -- `‖block(r, r) - √z*_r ξ‖ ≤ ‖A_0^r (M_r ψ - v_r)‖ + ‖(U_r ⊗ V_r) v_r - √z*_r ξ0‖ + √z*_r ‖ξ0 - ξ‖`
    -- `≤ C_M * η + 2 * √z*_r * C_1 * η`!
    -- By triangle inequality in `ℓ²(Fin d)`:
    -- `√(∑_r ‖block(r, r) - √z*_r ξ‖²) ≤ √(∑_r (C_M η)²) + √(∑_r (2 √z*_r C_1 η)²) = √d * C_M * η + 2 * C_1 * η`!!
    -- Total `extractionError ≤ √((d * C_M * η)² + (d * C_M * η + 2 * C_1 * η)²) ≤ 2 * d * C_M * η + 2 * C_1 * η ≤ C_2 * η`!!
    -- Summing squared errors by column saves a factor of `d`. Both `C_M` and `C_1` depend on `d`.
    have hblock_id : ∀ r s : Fin d,
        tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
                  ((piLpCoordProj s).comp V_B.toContinuousLinearMap) S.psi =
        tensorAct (Upath r.val * S.A 0 r) (Vpath s.val * M s) S.psi := fun r s => rfl
    have hoff_sum : ∑ s : Fin d, ∑ r : Fin d, (if r = s then 0 else
        hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath s.val * M s) S.psi)) ≤
        (d : ℝ) * (C_M * η) ^ 2 := by
      have hterm : ∀ s : Fin d,
          ∑ r : Fin d, (if r = s then 0 else
            hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath s.val * M s) S.psi)) ≤
          (C_M * η) ^ 2 := by
        intro s
        have hpt : ∀ r : Fin d,
            (if r = s then 0 else hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath s.val * M s) S.psi)) ≤
            hsNormSq (tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) (tensorAct 1 (M s) S.psi - v s)) := by
          intro r
          by_cases hrs : r = s
          · simp [hrs, hsNormSq_nonneg]
          · rw [ite_eq_right hrs]
            have hkill : tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) (v s) = 0 := by
              dsimp only [v]; rw [← tensorAct_mul, one_mul, (S.A_pvm 0).2.2.1 r s hrs, tensorAct_zero_left]
            have hrew : tensorAct (Upath r.val * S.A 0 r) (Vpath s.val * M s) S.psi =
                tensorAct (Upath r.val) (Vpath s.val) (tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) (tensorAct 1 (M s) S.psi - v s)) := by
              have hsub : tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) (tensorAct 1 (M s) S.psi - v s) =
                  tensorAct (S.A 0 r) (M s) S.psi := by
                rw [tensorAct_sub_state, hkill,
                    show tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) (tensorAct 1 (M s) S.psi) - 0 =
                      tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) (tensorAct 1 (M s) S.psi) by ext φ; simp,
                    ← tensorAct_mul, mul_one, one_mul]
              rw [hsub, ← tensorAct_mul]
            rw [hrew, ← hsNorm_sq, hsNorm_tensorAct_unitary (hUV_unit r.val).1 (hUV_unit s.val).2
              (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (hv_hs s))),
              hsNorm_sq]
        have hpyth_A : ∀ Φ : StrongDual ℂ H_B →L[ℂ] H_A, IsHilbertSchmidt Φ →
            ∑ r : Fin d, hsNormSq (tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) Φ) = hsNormSq Φ := by
          intro Φ hΦ
          have h1 : ∀ r : Fin d, (hsNormSq (tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) Φ) : ℂ) =
              hsInner Φ (tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) Φ) := by
            intro r
            have h2 := hsInner_tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B)
              (isHilbertSchmidt_tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) hΦ) hΦ
            rw [(S.A_pvm 0).1 r, adjoint_one_eq, ← tensorAct_mul, (S.A_pvm 0).2.1 r, one_mul,
                hsInner_self, ← hsInner_conj_symm] at h2
            have h3 := congrArg (starRingEnd ℂ) h2
            simpa using h3
          have hsumC : ((∑ r : Fin d, hsNormSq (tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) Φ) : ℝ) : ℂ) = (hsNormSq Φ : ℂ) := by
            rw [Complex.ofReal_sum]
            simp_rw [h1]
            have hadd : ∀ t : Finset (Fin d), ∑ r ∈ t, hsInner Φ (tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) Φ) =
                hsInner Φ (tensorAct (∑ r ∈ t, S.A 0 r) (1 : H_B →L[ℂ] H_B) Φ) := by
              intro t; induction t using Finset.induction_on with
              | empty => simp [tensorAct_zero_left, hsInner_zero_right]
              | insert a u ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, tensorAct_add_left,
                    hsInner_add_right hΦ (isHilbertSchmidt_tensorAct _ _ hΦ) (isHilbertSchmidt_tensorAct _ _ hΦ)]
            rw [hadd, (S.A_pvm 0).2.2.2, tensorAct_one_one, hsInner_self]
          exact_mod_cast hsumC
        exact (Finset.sum_le_sum fun r _ => hpt r).trans
          ((hpyth_A _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (hv_hs s))).trans_le
            (by rw [← hsNorm_sq]; exact pow_le_pow_left₀ (hsNorm_nonneg _) (hM_approx s) 2))
      exact (Finset.sum_le_sum fun s _ => hterm s).trans_eq (by simp [Finset.sum_const])
    have hdiag_sum : ∑ r : Fin d, hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi -
        ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ) ≤ 2 * (d : ℝ) * (C_M * η) ^ 2 + 8 * (C_1 * η) ^ 2 := by
      have hpt : ∀ r : Fin d,
          hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi -
            ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ) ≤
          2 * (C_M * η) ^ 2 + 8 * zStar r * (C_1 * η) ^ 2 := by
        intro r
        have hsplit : tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi -
              ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ =
            tensorAct (Upath r.val) (Vpath r.val) (tensorAct (S.A 0 r) 1 (tensorAct 1 (M r) S.psi - v r)) +
            ((tensorAct (Upath r.val) (Vpath r.val) (v r) - ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ0) +
             ((Real.sqrt (zStar r) : ℝ) : ℂ) • (ξ0 - ξ)) := by
          have h1 : tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) (tensorAct 1 (M r) S.psi - v r) =
              tensorAct (S.A 0 r) (M r) S.psi - v r := by
            have hvr : tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B) (v r) = v r := by
              dsimp only [v]; rw [← tensorAct_mul, one_mul, (S.A_pvm 0).2.1 r]
            rw [tensorAct_sub_state, hvr, ← tensorAct_mul, mul_one, one_mul]
          have h2 : tensorAct (Upath r.val) (Vpath r.val) (tensorAct (S.A 0 r) (M r) S.psi - v r) =
              tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi -
              tensorAct (Upath r.val) (Vpath r.val) (v r) := by
            rw [tensorAct_sub_state, ← tensorAct_mul]
          rw [h1, h2]
          ext φ; simp [smul_sub]
        have hn1 : hsNorm (tensorAct (Upath r.val) (Vpath r.val)
            (tensorAct (S.A 0 r) 1 (tensorAct 1 (M r) S.psi - v r))) ≤ C_M * η := by
          rw [hsNorm_tensorAct_unitary (hUV_unit r.val).1 (hUV_unit r.val).2
            (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (hv_hs r)))]
          calc _ ≤ ‖S.A 0 r‖ * ‖(1 : H_B →L[ℂ] H_B)‖ * hsNorm (tensorAct 1 (M r) S.psi - v r) :=
                hsNorm_tensorAct_le _ _ (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (hv_hs r))
            _ ≤ 1 * 1 * (C_M * η) := by
                have hA_n : ‖S.A 0 r‖ ≤ 1 := by
                  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x; rw [one_mul]
                  have hsq : ‖S.A 0 r x‖ ^ 2 ≤ ‖x‖ * ‖S.A 0 r x‖ := by
                    have h1 : ⟪S.A 0 r x, S.A 0 r x⟫_ℂ = ⟪x, S.A 0 r x⟫_ℂ := by
                      rw [← ContinuousLinearMap.adjoint_inner_right, (S.A_pvm 0).1 r, ← mul_apply_eq_comp, (S.A_pvm 0).2.1 r]
                    have hre : ‖S.A 0 r x‖ ^ 2 = (⟪x, S.A 0 r x⟫_ℂ).re := by
                      rw [← inner_self_re_eq_norm_sq, h1]
                    rw [hre]
                    exact le_trans (Complex.re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) x (S.A 0 r x))
                  by_cases h0 : ‖S.A 0 r x‖ = 0; rw [h0]; exact norm_nonneg x
                  nlinarith [lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)]
                exact mul_le_mul
                  (mul_le_mul hA_n ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one)
                  (hM_approx r) (hsNorm_nonneg _) (by norm_num)
            _ = C_M * η := by ring
        have hn2 : hsNorm ((tensorAct (Upath r.val) (Vpath r.val) (v r) - ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ0) +
            ((Real.sqrt (zStar r) : ℝ) : ℂ) • (ξ0 - ξ)) ≤ 2 * Real.sqrt (zStar r) * C_1 * η := by
          have htri : hsNorm ((tensorAct (Upath r.val) (Vpath r.val) (v r) - ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ0) +
              ((Real.sqrt (zStar r) : ℝ) : ℂ) • (ξ0 - ξ)) ≤
              hsNorm (tensorAct (Upath r.val) (Vpath r.val) (v r) - ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ0) +
              hsNorm (((Real.sqrt (zStar r) : ℝ) : ℂ) • (ξ0 - ξ)) :=
            hsNorm_add_le
              (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct (Upath r.val) (Vpath r.val) (hv_hs r))
                (isHilbertSchmidt_smul (((Real.sqrt (zStar r) : ℝ) : ℂ)) hξ0_hs))
              (isHilbertSchmidt_smul (((Real.sqrt (zStar r) : ℝ) : ℂ)) (isHilbertSchmidt_sub hξ0_hs hξ_unit.1))
          have h2 : hsNorm (((Real.sqrt (zStar r) : ℝ) : ℂ) • (ξ0 - ξ)) ≤ Real.sqrt (zStar r) * C_1 * η := by
            rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hpStar r))]
            have := mul_le_mul_of_nonneg_left hξ_diff (Real.sqrt_nonneg (zStar r)); linarith
          linarith [halign_r r]
        rw [hsplit]
        have htri : hsNorm (tensorAct (Upath r.val) (Vpath r.val) (tensorAct (S.A 0 r) 1 (tensorAct 1 (M r) S.psi - v r)) +
            ((tensorAct (Upath r.val) (Vpath r.val) (v r) - ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ0) +
             ((Real.sqrt (zStar r) : ℝ) : ℂ) • (ξ0 - ξ))) ≤
            hsNorm (tensorAct (Upath r.val) (Vpath r.val) (tensorAct (S.A 0 r) 1 (tensorAct 1 (M r) S.psi - v r))) +
            hsNorm ((tensorAct (Upath r.val) (Vpath r.val) (v r) - ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ0) +
             ((Real.sqrt (zStar r) : ℝ) : ℂ) • (ξ0 - ξ)) :=
          hsNorm_add_le
            (isHilbertSchmidt_tensorAct (Upath r.val) (Vpath r.val)
              (isHilbertSchmidt_tensorAct (S.A 0 r) (1 : H_B →L[ℂ] H_B)
                (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) (M r) S.psi_unit.1) (hv_hs r))))
            (isHilbertSchmidt_add
              (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct (Upath r.val) (Vpath r.val) (hv_hs r))
                (isHilbertSchmidt_smul (((Real.sqrt (zStar r) : ℝ) : ℂ)) hξ0_hs))
              (isHilbertSchmidt_smul (((Real.sqrt (zStar r) : ℝ) : ℂ)) (isHilbertSchmidt_sub hξ0_hs hξ_unit.1)))
        have hle : hsNorm (tensorAct (Upath r.val) (Vpath r.val) (tensorAct (S.A 0 r) 1 (tensorAct 1 (M r) S.psi - v r)) +
            ((tensorAct (Upath r.val) (Vpath r.val) (v r) - ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ0) +
             ((Real.sqrt (zStar r) : ℝ) : ℂ) • (ξ0 - ξ))) ≤
            C_M * η + 2 * Real.sqrt (zStar r) * C_1 * η := by linarith
        have hsq := pow_le_pow_left₀ (hsNorm_nonneg _) hle 2
        rw [hsNorm_sq] at hsq
        have h2ab : (C_M * η + 2 * Real.sqrt (zStar r) * C_1 * η) ^ 2 ≤
            2 * (C_M * η) ^ 2 + 2 * (2 * Real.sqrt (zStar r) * C_1 * η) ^ 2 := by
          nlinarith [sq_nonneg (C_M * η - 2 * Real.sqrt (zStar r) * C_1 * η)]
        have hr2 : 2 * (2 * Real.sqrt (zStar r) * C_1 * η) ^ 2 = 8 * zStar r * (C_1 * η) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hzStar.1 r)]; ring
        linarith
      calc _ ≤ ∑ r : Fin d, (2 * (C_M * η) ^ 2 + 8 * zStar r * (C_1 * η) ^ 2) := Finset.sum_le_sum fun r _ => hpt r
        _ = 2 * (d : ℝ) * (C_M * η) ^ 2 + 8 * (∑ r : Fin d, zStar r) * (C_1 * η) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            congr 1
            · ring
            · rw [Finset.mul_sum, Finset.sum_mul]
        _ = 2 * (d : ℝ) * (C_M * η) ^ 2 + 8 * (C_1 * η) ^ 2 := by rw [hzStar.2, mul_one]
    -- Combine `hoff_sum` + `hdiag_sum` into `extractionError ^ 2`!
    have herr_sq : extractionError (fun i => Real.sqrt (zStar i)) S.psi V_A V_B ξ ^ 2 =
        (∑ s : Fin d, ∑ r : Fin d, if r = s then 0 else
          hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath s.val * M s) S.psi)) +
        ∑ r : Fin d, hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi -
          ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ) := by
      rw [extractionError_sq_eq (c := fun i => Real.sqrt (zStar i))
          (by simp_rw [Real.sq_sqrt (hzStar.1 _)]; exact hzStar.2) S.psi_unit V_A V_B hξ_unit]
      have htot_blocks := sum_hsNormSq_piLp_blocks V_A V_B S.psi_unit.1
      rw [S.psi_unit.2] at htot_blocks
      simp_rw [hblock_id] at htot_blocks ⊢
      have hsym_ξ : ∀ r : Fin d,
          (hsInner ξ (tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi)).re =
          (hsInner (tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi) ξ).re :=
        fun r => by rw [← hsInner_conj_symm, Complex.conj_re]
      simp_rw [hsym_ξ]
      have hsplit_tot : ∑ r : Fin d, ∑ s : Fin d,
          hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath s.val * M s) S.psi) =
          (∑ s : Fin d, ∑ r : Fin d, if r = s then 0 else
            hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath s.val * M s) S.psi)) +
          ∑ r : Fin d, hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi) := by
        rw [Finset.sum_comm]
        have h1 : ∀ s : Fin d, ∑ r : Fin d,
            hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath s.val * M s) S.psi) =
            (∑ r : Fin d, if r = s then 0 else hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath s.val * M s) S.psi)) +
            hsNormSq (tensorAct (Upath s.val * S.A 0 s) (Vpath s.val * M s) S.psi) := by
          intro s
          have h2 : ∀ r : Fin d, hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath s.val * M s) S.psi) =
              (if r = s then 0 else hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath s.val * M s) S.psi)) +
              (if r = s then hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath s.val * M s) S.psi) else 0) :=
            fun r => by split_ifs <;> ring
          conv_lhs => arg 2; ext r; rw [h2 r]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [h1, Finset.sum_add_distrib]
      have hdiag_exp : ∑ r : Fin d, hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi -
          ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ) =
          (∑ r : Fin d, hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi)) -
          2 * ∑ r : Fin d, Real.sqrt (zStar r) *
            (hsInner (tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi) ξ).re + 1 := by
        have hpt : ∀ r : Fin d,
            hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi -
              ((Real.sqrt (zStar r) : ℝ) : ℂ) • ξ) =
            hsNormSq (tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi) -
            2 * (Real.sqrt (zStar r) * (hsInner (tensorAct (Upath r.val * S.A 0 r) (Vpath r.val * M r) S.psi) ξ).re) +
            zStar r := by
          intro r
          rw [hsNormSq_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1) (isHilbertSchmidt_smul _ hξ_unit.1),
              hsNormSq_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (hpStar r)),
              Real.sq_sqrt (hzStar.1 r), hξ_unit.2, mul_one, hsInner_smul_right,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hzStar.2]
      linarith [htot_blocks, hsplit_tot, hdiag_exp]
    refine ⟨V_A, V_B, ξ, hξ_unit, ?_, hmarg_at_eq⟩
    have hsq_bound : extractionError (fun i => Real.sqrt (zStar i)) S.psi V_A V_B ξ ^ 2 ≤
        (sec7GlobalConst u zStar * η) ^ 2 := by
      have hd_ge4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hC_ge : C_2 ≤ sec7GlobalConst u zStar := by
        dsimp only [sec7GlobalConst]; linarith [le_max_left C_2 (4 * C_1)]
      have hsq_C2 : 3 * (d : ℝ) * (C_M * η) ^ 2 + 8 * (C_1 * η) ^ 2 ≤ (C_2 * η) ^ 2 := by
        have h1 : (C_2 * η) ^ 2 = (2 * (d : ℝ) * C_M + 3 * C_1 + 1) ^ 2 * η ^ 2 := by dsimp only [C_2]; ring
        rw [h1]
        have hCM_nn : 0 ≤ C_M := by dsimp only [C_M]; positivity
        have hC1_nn : 0 ≤ C_1 := by dsimp only [C_1]; positivity
        have hcoef : 3 * (d : ℝ) * C_M ^ 2 + 8 * C_1 ^ 2 ≤ (2 * (d : ℝ) * C_M + 3 * C_1 + 1) ^ 2 := by
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ)) (sq_nonneg C_M), sq_nonneg C_1,
            mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ)) hCM_nn) hC1_nn]
        nlinarith [sq_nonneg η]
      have hK_nn : 0 ≤ sec7GlobalConst u zStar := by
        dsimp only [sec7GlobalConst]; have : 0 ≤ C_2 := by dsimp only [C_2, C_M, C_1]; positivity
        linarith [le_max_left C_2 (4 * C_1)]
      have hC2_nn : 0 ≤ C_2 := by dsimp only [C_2, C_M, C_1]; positivity
      have hsq_K : (C_2 * η) ^ 2 ≤ (sec7GlobalConst u zStar * η) ^ 2 := by
        exact pow_le_pow_left₀ (mul_nonneg hC2_nn hη_nn) (mul_le_mul_of_nonneg_right hC_ge hη_nn) 2
      linarith [herr_sq, hoff_sum, hdiag_sum, hsq_C2, hsq_K]
    have hK_nn : 0 ≤ sec7GlobalConst u zStar := by
      dsimp only [sec7GlobalConst]; have : 0 ≤ C_2 := by dsimp only [C_2, C_M, C_1]; positivity
      linarith [le_max_left C_2 (4 * C_1)]
    nlinarith [(show 0 ≤ extractionError (fun i => Real.sqrt (zStar i)) S.psi V_A V_B ξ from Real.sqrt_nonneg _), mul_nonneg hK_nn hη_nn]
  · -- Large deficit `1 / 2 < C_1 * η`: use `ξ = S.psi` and the trivial distance bound `extractionError ≤ 2 < 4 * C_1 * η`!
    push Not at hsmall
    refine ⟨V_A, V_B, S.psi, S.psi_unit, ?_, hmarg_at_eq⟩
    have htriv : extractionError (fun i => Real.sqrt (zStar i)) S.psi V_A V_B S.psi ≤ 2 := by
      have hsq : extractionError (fun i => Real.sqrt (zStar i)) S.psi V_A V_B S.psi ^ 2 ≤ 4 := by
        rw [extractionError_sq_eq (c := fun i => Real.sqrt (zStar i))
            (by simp_rw [Real.sq_sqrt (hzStar.1 _)]; exact hzStar.2) S.psi_unit V_A V_B S.psi_unit]
        have hcross : -1 ≤ ∑ r : Fin d, Real.sqrt (zStar r) *
            (hsInner S.psi (tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
              ((piLpCoordProj r).comp V_B.toContinuousLinearMap) S.psi)).re := by
          have habs : |∑ r : Fin d, Real.sqrt (zStar r) *
              (hsInner S.psi (tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
                ((piLpCoordProj r).comp V_B.toContinuousLinearMap) S.psi)).re| ≤ 1 := by
            have h1 : ∀ r : Fin d, |(hsInner S.psi (tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
                ((piLpCoordProj r).comp V_B.toContinuousLinearMap) S.psi)).re| ≤
                hsNorm (tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
                  ((piLpCoordProj r).comp V_B.toContinuousLinearMap) S.psi) := fun r => by
              refine le_trans (Complex.abs_re_le_norm _) ?_
              have h := norm_hsInner_le S.psi_unit.1
                (isHilbertSchmidt_tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
                  ((piLpCoordProj r).comp V_B.toContinuousLinearMap) S.psi_unit.1)
              rw [S.psi_unit.2, Real.sqrt_one, one_mul] at h
              exact h
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r : Fin d => Real.sqrt (zStar r))
              (fun r : Fin d => hsNorm (tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
                ((piLpCoordProj r).comp V_B.toContinuousLinearMap) S.psi))
            have hsum_z : ∑ r : Fin d, Real.sqrt (zStar r) ^ 2 = 1 := by
              simp_rw [Real.sq_sqrt (hzStar.1 _)]; exact hzStar.2
            have hsum_b : ∑ r : Fin d, hsNorm (tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
                ((piLpCoordProj r).comp V_B.toContinuousLinearMap) S.psi) ^ 2 ≤ 1 := by
              simp_rw [hsNorm_sq]
              have htot := sum_hsNormSq_piLp_blocks V_A V_B S.psi_unit.1
              rw [S.psi_unit.2] at htot
              rw [← htot]
              refine Finset.sum_le_sum fun r _ =>
                Finset.single_le_sum (f := fun j : Fin d => hsNormSq
                  (tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
                    ((piLpCoordProj j).comp V_B.toContinuousLinearMap) S.psi))
                  (fun _ _ => hsNormSq_nonneg _) (Finset.mem_univ r)
            have hprod_le : ∑ r : Fin d, Real.sqrt (zStar r) * hsNorm (tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
                ((piLpCoordProj r).comp V_B.toContinuousLinearMap) S.psi) ≤ 1 := by
              rw [hsum_z, one_mul] at hcs
              have hnn : 0 ≤ ∑ r : Fin d, Real.sqrt (zStar r) * hsNorm (tensorAct ((piLpCoordProj r).comp V_A.toContinuousLinearMap)
                  ((piLpCoordProj r).comp V_B.toContinuousLinearMap) S.psi) :=
                Finset.sum_nonneg fun r _ => mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg _)
              nlinarith
            calc |∑ r : Fin d, Real.sqrt (zStar r) * (hsInner S.psi _).re|
                ≤ ∑ r : Fin d, |Real.sqrt (zStar r) * (hsInner S.psi _).re| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ r : Fin d, Real.sqrt (zStar r) * hsNorm _ := by
                    refine Finset.sum_le_sum fun r _ => ?_
                    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                    exact mul_le_mul_of_nonneg_left (h1 r) (Real.sqrt_nonneg _)
              _ ≤ 1 := hprod_le
          exact (abs_le.mp habs).1
        linarith
      nlinarith [(show 0 ≤ extractionError (fun i => Real.sqrt (zStar i)) S.psi V_A V_B S.psi from Real.sqrt_nonneg _)]
    have hK_ge : 4 * C_1 ≤ sec7GlobalConst u zStar := by
      dsimp only [sec7GlobalConst]; linarith [le_max_right C_2 (4 * C_1)]
    have h4 : 2 < 4 * C_1 * η := by linarith
    have hle : 4 * C_1 * η ≤ sec7GlobalConst u zStar * η := mul_le_mul_of_nonneg_right hK_ge hη_nn
    linarith

end Section7

/-! ### 5. Section 8 Full `3 × 4` Correlation Table Uniqueness & Main Theorem 5 -/

section Section8

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-- Section 8 probability formula for outcomes `a, b` on the same edge `k` at local inputs
`r, s`. The full table uses this formula together with a separate rule for different layers. -/
private def pTableSame {d : ℕ} (zStar : Fin d → ℝ) (k : Fin d) (r s : Fin 2) (a b : Fin d) : ℝ :=
  let e := cycleEdge k
  let a_k := optEdgeTilt (zStar e.1) (zStar e.2)
  let J := tiltJ a_k
  let bk := J / 2
  let m := zStar e.1 + zStar e.2
  let q := zStar e.1 - zStar e.2
  let sa : ℝ := if a = e.1 then 1 else -1
  let sb : ℝ := if b = e.1 then 1 else -1
  let sz : ℝ := if s.val = 0 then 1 else -1
  if r.val = 0 then
    (m + sa * q + sb * (bk * q / 2) + sa * sb * (bk * m / 2)) / 4
  else
    (m + sb * (bk * q / 2) + sa * sb * (sz * (bk * m - a_k * q) / 2)) / 4

set_option maxHeartbeats 2400000 in
/-- Section 8 unique correlation table formula for ANY strategy `S` achieving `scoreF hd u δ S = objW u zStar`. -/
private lemma section8_table_unique {d : ℕ} (heven : Even d) (hd : 4 ≤ d)
    {u : Fin d → ℝ} (hu : ∀ k : Fin d, |u k| < 2)
    {zStar : Fin d → ℝ} (hzStar : IsProbSimplex zStar)
    (hmax : ∀ z : Fin d → ℝ, IsProbSimplex z → objW u z ≤ objW u zStar)
    {δ : ℝ} (hδ : (1 / 2 : ℝ) ≤ δ)
    (S : QuantumStrategy d 2 H_A H_B) (heq : scoreF hd u δ S = objW u zStar) :
    crossPenalty hd S = 0 ∧
    (∀ i : Fin d, stratMargA S i = zStar i) ∧
    (∀ (x : Fin 3) (y : Fin 4) (a b : Fin d),
      let lB : Fin 2 := ⟨y.val / 2, by omega⟩
      let sB : Fin 2 := ⟨y.val % 2, Nat.mod_lt y.val Nat.zero_lt_two⟩
      let edgeOf : Fin 2 → Fin d → Fin d := fun l w =>
        if w.val % 2 = l.val then w else ⟨(w.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
      stratProb S x y a b =
        if x.val = 0 then
          if edgeOf lB a = edgeOf lB b then pTableSame zStar (edgeOf lB a) 0 sB a b else 0
        else if x.val = lB.val + 1 then
          if edgeOf lB a = edgeOf lB b then pTableSame zStar (edgeOf lB a) 1 sB a b else 0
        else
          let lA : Fin 2 := ⟨x.val - 1, by omega⟩
          let eA := cycleEdge (edgeOf lA a)
          let eB := cycleEdge (edgeOf lB b)
          if eA.1 = eB.1 ∨ eA.1 = eB.2 then (1 / 2 : ℝ) * pTableSame zStar (edgeOf lB b) 0 sB eA.1 b
          else if eA.2 = eB.1 ∨ eA.2 = eB.2 then (1 / 2 : ℝ) * pTableSame zStar (edgeOf lB b) 0 sB eA.2 b
          else 0) := by
  have hd0 : 0 < d := by omega
  have hmod : d % 2 = 0 := Nat.even_iff.mp heven
  have hpStar : ∀ i : Fin d, 0 < zStar i := max_objW_strict_pos hd hu hzStar hmax
  have hmaster := section6_master_bound heven hd hu hzStar hmax hδ S
  rw [heq, sub_self] at hmaster
  have hC0 : crossPenalty hd S = 0 := by
    have hsum_nn : 0 ≤ ∑ k : Fin d, (tiltJ (optEdgeTilt (zStar (cycleEdge k).1) (zStar (cycleEdge k).2)) /
        tiltJ (u k)) * edgeResidualSq S (fun j => optEdgeTilt (zStar (cycleEdge j).1) (zStar (cycleEdge j).2)) k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (le_of_lt (tiltJ_pos _)) (le_of_lt (tiltJ_pos _)))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _)
    have hle : sec6Kappa * crossPenalty hd S ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hle sec6Kappa_pos) (crossPenalty_nonneg hd S)
  obtain ⟨_, _, _, _, _, hmarg_fn⟩ := section7_uniform_extraction heven hd hu hzStar hmax hδ S
  have hmarg : ∀ i : Fin d, stratMargA S i = zStar i := hmarg_fn heq
  refine ⟨hC0, hmarg, ?_⟩
  -- Extract ZERO-error edge equalities from `section7_edge_estimates` at `η = 0`!
  let edgeOf : Fin 2 → Fin d → Fin d := fun l w =>
    if w.val % 2 = l.val then w else ⟨(w.val + d - 1) % d, Nat.mod_lt _ hd0⟩
  have hedgeOf_props : ∀ (l : Fin 2) (x : Fin d),
      (edgeOf l x).val % 2 = l.val ∧
      ((cycleEdge (edgeOf l x)).1 = x ∨ (cycleEdge (edgeOf l x)).2 = x) ∧
      (∀ k : Fin d, k.val % 2 = l.val → ((x = (cycleEdge k).1 ∨ x = (cycleEdge k).2) ↔ k = edgeOf l x)) :=
    evenCycle_edgeOf_props heven hd
  let v : Fin d → (StrongDual ℂ H_B →L[ℂ] H_A) := fun i => tensorAct (S.A 0 i) 1 S.psi
  have hv_hs : ∀ i : Fin d, IsHilbertSchmidt (v i) := fun i => isHilbertSchmidt_tensorAct _ _ S.psi_unit.1
  have hv_norm_sq : ∀ i : Fin d, hsNormSq (v i) = zStar i := by
    intro i
    have h1 : hsNormSq (v i) = stratMargA S i := by
      unfold stratMargA bornProb
      have h2 := hsInner_tensorAct (S.A 0 i) (1 : H_B →L[ℂ] H_B) S.psi_unit.1
        (isHilbertSchmidt_tensorAct_left (S.A 0 i) S.psi_unit.1)
      rw [← tensorAct_mul, (S.A_pvm 0).1 i, adjoint_one_eq, (S.A_pvm 0).2.1 i,
        one_mul, hsInner_self] at h2
      exact ((congrArg Complex.re h2).trans (Complex.ofReal_re _)).symm
    rw [h1, hmarg i]
  have hzero_edge : ∀ k : Fin d,
      let e := cycleEdge k
      let l : Fin 2 := ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩
      let a_k := optEdgeTilt (zStar e.1) (zStar e.2)
      let bk := tiltJ a_k / 2
      let Xhat := (1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A (layerAliceQ l 1) e.2
      let Uhat := (1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ l 0) e.2
      let Vhat := (1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ l 1) e.2
      let Sop := Uhat + Vhat
      let Dop := Uhat - Vhat
      let T0 := S.B (layerBobQ l 0) e.1 + S.B (layerBobQ l 0) e.2
      let T1 := S.B (layerBobQ l 1) e.1 + S.B (layerBobQ l 1) e.2
      let P1 := S.A (layerAliceQ l 1) e.1 + S.A (layerAliceQ l 1) e.2
      tensorAct 1 T0 S.psi = v e.1 + v e.2 ∧
      tensorAct 1 T1 S.psi = v e.1 + v e.2 ∧
      tensorAct P1 1 S.psi = v e.1 + v e.2 ∧
      tensorAct 1 Sop (v e.1) = (bk : ℂ) • v e.1 ∧
      tensorAct 1 Sop (v e.2) = -((bk : ℂ) • v e.2) ∧
      tensorAct Xhat Dop (v e.1 + v e.2) = (bk : ℂ) • (v e.1 + v e.2) - (a_k : ℂ) • (v e.1 - v e.2) ∧
      tensorAct Xhat (signOp Dop) (v e.1) = ((Real.sqrt (zStar e.1 / zStar e.2) : ℝ) : ℂ) • v e.2 := by
    intro k
    have hE := section7_edge_estimates heven hd hu hzStar hmax hδ S k
    rw [heq, sub_self, Real.sqrt_zero] at hE
    simp only [mul_zero] at hE
    have h1 : tensorAct 1 (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 0) (cycleEdge k).1 +
        S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 0) (cycleEdge k).2) S.psi =
        v (cycleEdge k).1 + v (cycleEdge k).2 :=
      sub_eq_zero.mp ((hsNorm_eq_zero_iff (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
        (isHilbertSchmidt_add (hv_hs _) (hv_hs _)))).mp (le_antisymm hE.2.1 (hsNorm_nonneg _)))
    have h2 : tensorAct 1 (S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).1 +
        S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2) S.psi =
        v (cycleEdge k).1 + v (cycleEdge k).2 :=
      sub_eq_zero.mp ((hsNorm_eq_zero_iff (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
        (isHilbertSchmidt_add (hv_hs _) (hv_hs _)))).mp (le_antisymm hE.2.2.1 (hsNorm_nonneg _)))
    have h3 : tensorAct (S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).1 +
        S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2) 1 S.psi =
        v (cycleEdge k).1 + v (cycleEdge k).2 :=
      sub_eq_zero.mp ((hsNorm_eq_zero_iff (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ S.psi_unit.1)
        (isHilbertSchmidt_add (hv_hs _) (hv_hs _)))).mp (le_antisymm hE.2.2.2.1 (hsNorm_nonneg _)))
    have h4 : tensorAct 1 (((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 0) (cycleEdge k).2) +
        ((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)) (v (cycleEdge k).1) =
        ((tiltJ (optEdgeTilt (zStar (cycleEdge k).1) (zStar (cycleEdge k).2)) / 2 : ℝ) : ℂ) • v (cycleEdge k).1 :=
      sub_eq_zero.mp ((hsNorm_eq_zero_iff (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ (hv_hs _))
        (isHilbertSchmidt_smul _ (hv_hs _)))).mp (le_antisymm hE.2.2.2.2.1 (hsNorm_nonneg _)))
    have h5 : tensorAct 1 (((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 0) (cycleEdge k).2) +
        ((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)) (v (cycleEdge k).2) =
        -(((tiltJ (optEdgeTilt (zStar (cycleEdge k).1) (zStar (cycleEdge k).2)) / 2 : ℝ) : ℂ) • v (cycleEdge k).2) := by
      have hsum := (hsNorm_eq_zero_iff (isHilbertSchmidt_add (isHilbertSchmidt_tensorAct _ _ (hv_hs _))
        (isHilbertSchmidt_smul _ (hv_hs _)))).mp (le_antisymm hE.2.2.2.2.2.1 (hsNorm_nonneg _))
      ext φ
      exact eq_neg_of_add_eq_zero_left (congrArg (fun f => f φ) hsum)
    have h6 : tensorAct ((1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)
        (((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 0) (cycleEdge k).2) -
         ((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2))
        (v (cycleEdge k).1 + v (cycleEdge k).2) =
        ((tiltJ (optEdgeTilt (zStar (cycleEdge k).1) (zStar (cycleEdge k).2)) / 2 : ℝ) : ℂ) • (v (cycleEdge k).1 + v (cycleEdge k).2) -
        ((optEdgeTilt (zStar (cycleEdge k).1) (zStar (cycleEdge k).2) : ℝ) : ℂ) • (v (cycleEdge k).1 - v (cycleEdge k).2) :=
      sub_eq_zero.mp ((hsNorm_eq_zero_iff (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_add (hv_hs _) (hv_hs _)))
        (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ (isHilbertSchmidt_add (hv_hs _) (hv_hs _)))
          (isHilbertSchmidt_smul _ (isHilbertSchmidt_sub (hv_hs _) (hv_hs _)))))).mp
        (le_antisymm hE.2.2.2.2.2.2.1 (hsNorm_nonneg _)))
    have h7_raw : tensorAct ((1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)
        (signOp (((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 0) (cycleEdge k).2) -
         ((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)))
        ((((Real.sqrt (zStar (cycleEdge k).1))⁻¹ : ℝ) : ℂ) • v (cycleEdge k).1) =
        (((Real.sqrt (zStar (cycleEdge k).2))⁻¹ : ℝ) : ℂ) • v (cycleEdge k).2 := by
      have hdiff := (hsNorm_eq_zero_iff (isHilbertSchmidt_sub
        (isHilbertSchmidt_tensorAct _ _ (isHilbertSchmidt_smul _ (hv_hs _)))
        (isHilbertSchmidt_smul _ (hv_hs _)))).mp (le_antisymm hE.2.2.2.2.2.2.2.1 (hsNorm_nonneg _))
      ext φ
      exact sub_eq_zero.mp (congrArg (fun f => f φ) hdiff)
    have h7 : tensorAct ((1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)
        (signOp (((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 0) (cycleEdge k).2) -
         ((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)))
        (v (cycleEdge k).1) =
        ((Real.sqrt (zStar (cycleEdge k).1 / zStar (cycleEdge k).2) : ℝ) : ℂ) • v (cycleEdge k).2 := by
      have hsc := congrArg (((Real.sqrt (zStar (cycleEdge k).1) : ℝ) : ℂ) • ·) h7_raw
      have hL : ((Real.sqrt (zStar (cycleEdge k).1) : ℝ) : ℂ) •
          tensorAct ((1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)
            (signOp (((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 0) (cycleEdge k).2) -
             ((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)))
            ((((Real.sqrt (zStar (cycleEdge k).1))⁻¹ : ℝ) : ℂ) • v (cycleEdge k).1) =
          tensorAct ((1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)
            (signOp (((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 0) (cycleEdge k).2) -
             ((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)))
            (v (cycleEdge k).1) := by
        have hpull : ∀ Φ : StrongDual ℂ H_B →L[ℂ] H_A,
            tensorAct ((1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)
              (signOp (((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 0) (cycleEdge k).2) -
               ((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)))
              ((((Real.sqrt (zStar (cycleEdge k).1))⁻¹ : ℝ) : ℂ) • Φ) =
            ((((Real.sqrt (zStar (cycleEdge k).1))⁻¹ : ℝ) : ℂ) •
              tensorAct ((1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A (layerAliceQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2)
                (signOp (((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 0) (cycleEdge k).2) -
                 ((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ 1) (cycleEdge k).2))) Φ) :=
          fun Φ => by ext φ; simp [tensorAct]
        rw [hpull, smul_smul, ← Complex.ofReal_mul,
            mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hpStar _))), Complex.ofReal_one, one_smul]
      rw [hL, smul_smul, ← Complex.ofReal_mul, ← div_eq_mul_inv,
          ← Real.sqrt_div (le_of_lt (hpStar _))] at hsc
      exact hsc
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  -- **Key Bob-Support Orthogonality Lemma (Section 8):**
  -- For ANY `w₁ ≠ w₂ : Fin d` and ANY Alice operator `M : H_A →L[ℂ] H_A`, `hsInner (tensorAct M 1 (v w₁)) (v w₂) = 0`!
  have hBob_orth : ∀ (w₁ w₂ : Fin d), w₁ ≠ w₂ → ∀ (M : H_A →L[ℂ] H_A),
      hsInner (tensorAct M 1 (v w₁)) (v w₂) = 0 := by
    intro w₁ w₂ hne M
    have hT0_v : ∀ (w : Fin d),
        let k0 := edgeOf 0 w
        tensorAct 1 (S.B 0 (cycleEdge k0).1 + S.B 0 (cycleEdge k0).2) (v w) = v w := by
      intro w k0
      have hk0_par : k0.val % 2 = 0 := (hedgeOf_props 0 w).1
      have hk0_l : (⟨k0.val % 2, Nat.mod_lt k0.val Nat.zero_lt_two⟩ : Fin 2) = 0 := Fin.ext hk0_par
      have hT0 := (hzero_edge k0).1
      have hB0_eq : layerBobQ ⟨k0.val % 2, Nat.mod_lt k0.val Nat.zero_lt_two⟩ 0 = 0 := by
        apply Fin.ext; simp [layerBobQ, hk0_par]
      rw [hB0_eq] at hT0
      have hA_apply := congrArg (tensorAct (S.A 0 w) (1 : H_B →L[ℂ] H_B)) hT0
      have hL : tensorAct (S.A 0 w) 1 (tensorAct 1 (S.B 0 (cycleEdge k0).1 + S.B 0 (cycleEdge k0).2) S.psi) =
          tensorAct 1 (S.B 0 (cycleEdge k0).1 + S.B 0 (cycleEdge k0).2) (v w) := by
        dsimp only [v]; rw [← tensorAct_mul, ← tensorAct_mul, mul_one, one_mul, mul_one, one_mul]
      have hne_e : (cycleEdge k0).1 ≠ (cycleEdge k0).2 := by
        intro hEq; have hv : k0.val = (k0.val + 1) % d := congrArg Fin.val hEq
        by_cases hlt : k0.val + 1 < d
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show k0.val + 1 = d by omega, Nat.mod_self] at hv; omega
      have hR : tensorAct (S.A 0 w) 1 (v (cycleEdge k0).1 + v (cycleEdge k0).2) = v w := by
        rw [tensorAct_add_state]
        rcases (hedgeOf_props 0 w).2.1 with h1 | h2
        · rw [h1]; dsimp only [v]
          rw [← tensorAct_mul, ← tensorAct_mul, one_mul, (S.A_pvm 0).2.1 w,
              (S.A_pvm 0).2.2.1 w (cycleEdge k0).2 (h1 ▸ hne_e), tensorAct_zero_left, add_zero]
        · rw [h2]; dsimp only [v]
          rw [← tensorAct_mul, ← tensorAct_mul, one_mul, (S.A_pvm 0).2.1 w,
              (S.A_pvm 0).2.2.1 w (cycleEdge k0).1 (h2 ▸ hne_e.symm), tensorAct_zero_left, zero_add]
      rw [hL, hR] at hA_apply; exact hA_apply
    by_cases hsame : edgeOf 0 w₁ = edgeOf 0 w₂
    · -- Same layer-0 edge `k0`: use `Sop k0` with eigenvalues `+b` and `-b` (`b > 0`)!
      set k0 := edgeOf 0 w₁
      set Sop0 := ((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k0.val % 2, Nat.mod_lt k0.val Nat.zero_lt_two⟩ 0) (cycleEdge k0).2) +
                  ((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ ⟨k0.val % 2, Nat.mod_lt k0.val Nat.zero_lt_two⟩ 1) (cycleEdge k0).2)
      set bk := tiltJ (optEdgeTilt (zStar (cycleEdge k0).1) (zStar (cycleEdge k0).2)) / 2
      have hbk_pos : 0 < bk := div_pos (tiltJ_pos _) (by norm_num)
      have hSsa : ContinuousLinearMap.adjoint Sop0 = Sop0 := by
        dsimp only [Sop0]
        rw [map_add, (one_sub_two_proj_props ((S.B_pvm _).1 _) ((S.B_pvm _).2.1 _)).1,
            (one_sub_two_proj_props ((S.B_pvm _).1 _) ((S.B_pvm _).2.1 _)).1]
      have hS1 := (hzero_edge k0).2.2.2.1
      have hS2 := (hzero_edge k0).2.2.2.2.1
      have hmem1 := (hedgeOf_props 0 w₁).2.1
      have hmem2 := (hedgeOf_props 0 w₂).2.1
      rw [← hsame] at hmem2
      have hflip_sgn : (tensorAct 1 Sop0 (v w₁) = (bk : ℂ) • v w₁ ∧ tensorAct 1 Sop0 (v w₂) = -((bk : ℂ) • v w₂)) ∨
          (tensorAct 1 Sop0 (v w₁) = -((bk : ℂ) • v w₁) ∧ tensorAct 1 Sop0 (v w₂) = (bk : ℂ) • v w₂) := by
        rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
        · exact absurd (h1.symm.trans h2) hne
        · left; exact ⟨h1 ▸ hS1, h2 ▸ hS2⟩
        · right; exact ⟨h1 ▸ hS2, h2 ▸ hS1⟩
        · exact absurd (h1.symm.trans h2) hne
      have hcomm : hsInner (tensorAct M 1 (tensorAct 1 Sop0 (v w₁))) (v w₂) =
          hsInner (tensorAct M 1 (v w₁)) (tensorAct 1 Sop0 (v w₂)) := by
        rw [← tensorAct_mul, mul_one, one_mul,
            show tensorAct M Sop0 (v w₁) = tensorAct 1 Sop0 (tensorAct M 1 (v w₁)) by
              conv_rhs => rw [← tensorAct_mul, one_mul, mul_one],
            hsInner_tensorAct 1 Sop0 (isHilbertSchmidt_tensorAct M 1 (hv_hs w₁)) (hv_hs w₂),
            adjoint_one_eq, hSsa]
      have hpull : ∀ (c : ℂ) (Φ : StrongDual ℂ H_B →L[ℂ] H_A),
          tensorAct M (1 : H_B →L[ℂ] H_B) (c • Φ) = c • tensorAct M 1 Φ := fun c Φ => tensorAct_smul_state _ _ _ _
      have hneg (w : Fin d) : -((bk : ℂ) • v w) = (-(bk : ℂ)) • v w := by
        ext φ
        simp only [neg_apply, smul_apply, neg_smul]
      rcases hflip_sgn with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · rw [hs1, hs2, hneg, hpull, hsInner_smul_left, hsInner_smul_right,
            Complex.conj_ofReal] at hcomm
        have h2b : (2 : ℂ) * (bk : ℂ) * hsInner (tensorAct M 1 (v w₁)) (v w₂) = 0 := by
          linear_combination hcomm
        exact (mul_eq_zero.mp h2b).resolve_left (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hbk_pos)))
      · rw [hs1, hs2, hneg,
            hpull, hsInner_smul_left, hsInner_smul_right, map_neg, Complex.conj_ofReal] at hcomm
        have h2b : (2 : ℂ) * (bk : ℂ) * hsInner (tensorAct M 1 (v w₁)) (v w₂) = 0 := by
          linear_combination -hcomm
        exact (mul_eq_zero.mp h2b).resolve_left (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hbk_pos)))
    · -- Different layer-0 edges: `T0_{k1} * T0_{k2} = 0`!
      set k1 := edgeOf 0 w₁
      set k2 := edgeOf 0 w₂
      set T1 := S.B 0 (cycleEdge k1).1 + S.B 0 (cycleEdge k1).2
      set T2 := S.B 0 (cycleEdge k2).1 + S.B 0 (cycleEdge k2).2
      have hT12 : T2 * T1 = 0 := by
        have hdisj : (cycleEdge k2).1 ≠ (cycleEdge k1).1 ∧ (cycleEdge k2).1 ≠ (cycleEdge k1).2 ∧
            (cycleEdge k2).2 ≠ (cycleEdge k1).1 ∧ (cycleEdge k2).2 ≠ (cycleEdge k1).2 := by
          have hk1 := (hedgeOf_props 0 w₁).1
          have hk2 := (hedgeOf_props 0 w₂).1
          have disjoint (w : Fin d)
              (hw₂ : w = (cycleEdge k2).1 ∨ w = (cycleEdge k2).2)
              (hw₁ : w = (cycleEdge k1).1 ∨ w = (cycleEdge k1).2) : False :=
            hsame (((hedgeOf_props 0 w).2.2 k1 hk1).mp hw₁ |>.trans
              (((hedgeOf_props 0 w).2.2 k2 hk2).mp hw₂).symm)
          exact ⟨fun h => disjoint _ (Or.inl rfl) (Or.inl h),
            fun h => disjoint _ (Or.inl rfl) (Or.inr h),
            fun h => disjoint _ (Or.inr rfl) (Or.inl h),
            fun h => disjoint _ (Or.inr rfl) (Or.inr h)⟩
        dsimp only [T1, T2]
        rw [add_mul, mul_add, mul_add, (S.B_pvm 0).2.2.1 _ _ hdisj.1, (S.B_pvm 0).2.2.1 _ _ hdisj.2.1,
            (S.B_pvm 0).2.2.1 _ _ hdisj.2.2.1, (S.B_pvm 0).2.2.1 _ _ hdisj.2.2.2, add_zero, add_zero]
      have hT2_sa : ContinuousLinearMap.adjoint T2 = T2 := by simp [T2, map_add, (S.B_pvm 0).1]
      calc hsInner (tensorAct M 1 (v w₁)) (v w₂)
          = hsInner (tensorAct M 1 (tensorAct 1 T1 (v w₁))) (tensorAct 1 T2 (v w₂)) := by
              rw [hT0_v w₁, hT0_v w₂]
        _ = hsInner (tensorAct M (T2 * T1) (v w₁)) (v w₂) := by
              rw [← tensorAct_mul, mul_one, one_mul,
                  hsInner_tensorAct _ T2 (isHilbertSchmidt_tensorAct M T1 (hv_hs w₁)) (hv_hs w₂),
                  adjoint_one_eq, hT2_sa, ← tensorAct_mul, one_mul]
        _ = 0 := by rw [hT12, tensorAct_zero_right, hsInner_zero_left]
  -- Helper: `stratProb S (layerAliceQ l r) (layerBobQ l s) a b` for SAME layer `l`!
  have hsame_layer : ∀ (l r s : Fin 2) (a b : Fin d),
      stratProb S (layerAliceQ l r) (layerBobQ l s) a b =
        if edgeOf l a = edgeOf l b then pTableSame zStar (edgeOf l a) r s a b else 0 := by
    intro l r s a b
    by_cases hsame : edgeOf l a = edgeOf l b
    · rw [ite_eq_left hsame]
      set k := edgeOf l a
      have hk_par : k.val % 2 = l.val := (hedgeOf_props l a).1
      have hk_l : (⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩ : Fin 2) = l := Fin.ext hk_par
      set e := cycleEdge k
      have hne_e : e.1 ≠ e.2 := by
        intro hEq
        have hv : k.val = (k.val + 1) % d := congrArg Fin.val hEq
        by_cases hlt : k.val + 1 < d
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show k.val + 1 = d by omega, Nat.mod_self] at hv; omega
      have ha_in : a = e.1 ∨ a = e.2 := (hedgeOf_props l a).2.1.imp Eq.symm Eq.symm
      have hb_in : b = e.1 ∨ b = e.2 := by
        have := (hedgeOf_props l b).2.1; rw [← hsame] at this; exact this.imp Eq.symm Eq.symm
      have hE0 := hzero_edge k
      simp only [hk_l] at hE0
      set a_k := optEdgeTilt (zStar e.1) (zStar e.2)
      set bk := tiltJ a_k / 2
      set Zhat : H_A →L[ℂ] H_A := 1 - (2 : ℂ) • S.A 0 e.2
      set Xhat : H_A →L[ℂ] H_A := 1 - (2 : ℂ) • S.A (layerAliceQ l 1) e.2
      set Uhat : H_B →L[ℂ] H_B := 1 - (2 : ℂ) • S.B (layerBobQ l 0) e.2
      set Vhat : H_B →L[ℂ] H_B := 1 - (2 : ℂ) • S.B (layerBobQ l 1) e.2
      set Sop := Uhat + Vhat
      set Dop := Uhat - Vhat
      set v_e := v e.1 + v e.2
      have hv_e_hs : IsHilbertSchmidt v_e := isHilbertSchmidt_add (hv_hs e.1) (hv_hs e.2)
      -- Express `A_{l, r}^a S.psi` and `B_{l, s}^b S.psi` via completed binary projectors on `v_e`!
      set sa : ℝ := if a = e.1 then 1 else -1
      set sb : ℝ := if b = e.1 then 1 else -1
      set A_op : H_A →L[ℂ] H_A := if r.val = 0 then Zhat else Xhat
      set B_op : H_B →L[ℂ] H_B := if s.val = 0 then Uhat else Vhat
      have hA_on_psi : tensorAct (S.A (layerAliceQ l r) a) 1 S.psi =
          ((1 / 2 : ℝ) : ℂ) • (v_e + (sa : ℂ) • tensorAct A_op 1 v_e) := by
        have hP_psi : tensorAct (S.A (layerAliceQ l r) e.1 + S.A (layerAliceQ l r) e.2) 1 S.psi = v_e := by
          fin_cases r
          · dsimp only [v_e, v, layerAliceQ]; simp only [↓reduceIte]; rw [tensorAct_add_left]
          · exact hE0.2.2.1
        have hA_proj : S.A (layerAliceQ l r) a =
            ((1 / 2 : ℝ) : ℂ) • (1 + (sa : ℂ) • A_op) * (S.A (layerAliceQ l r) e.1 + S.A (layerAliceQ l r) e.2) := by
          have hP := S.A_pvm (layerAliceQ l r)
          have hAdef : A_op = 1 - (2 : ℂ) • S.A (layerAliceQ l r) e.2 := by
            fin_cases r <;> simp [A_op, Zhat, Xhat, layerAliceQ]
          rw [hAdef]
          rcases ha_in with ha1 | ha2
          · have hsa : sa = 1 := ite_eq_left ha1
            rw [hsa, ha1]
            simp only [Complex.ofReal_one, one_smul]
            rw [smul_mul_assoc, add_mul, one_mul, sub_mul, one_mul, smul_mul_assoc,
                mul_add, hP.2.2.1 e.2 e.1 hne_e.symm, hP.2.1 e.2, zero_add]
            ext x; simp only [add_apply, sub_apply, smul_apply]
            have : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by push_cast; norm_num
            module
          · have hsa : sa = -1 := ite_eq_right (fun h => hne_e (h.symm.trans ha2))
            rw [hsa, ha2]
            simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
            rw [smul_mul_assoc, add_mul, one_mul, neg_mul, sub_mul, one_mul, smul_mul_assoc,
                mul_add, hP.2.2.1 e.2 e.1 hne_e.symm, hP.2.1 e.2, zero_add]
            ext x; simp only [add_apply, sub_apply, neg_apply, smul_apply]
            have : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by push_cast; norm_num
            module
        rw [hA_proj, show tensorAct (((1 / 2 : ℝ) : ℂ) • (1 + (sa : ℂ) • A_op) *
            (S.A (layerAliceQ l r) e.1 + S.A (layerAliceQ l r) e.2)) 1 S.psi =
            tensorAct (((1 / 2 : ℝ) : ℂ) • (1 + (sa : ℂ) • A_op)) 1
              (tensorAct (S.A (layerAliceQ l r) e.1 + S.A (layerAliceQ l r) e.2) 1 S.psi) by
              rw [← tensorAct_mul, mul_one], hP_psi,
            tensorAct_smul_left, tensorAct_add_left, tensorAct_one_one, tensorAct_smul_left]
      have hB_on_psi : tensorAct 1 (S.B (layerBobQ l s) b) S.psi =
          ((1 / 2 : ℝ) : ℂ) • (v_e + (sb : ℂ) • tensorAct 1 B_op v_e) := by
        have hT_psi : tensorAct 1 (S.B (layerBobQ l s) e.1 + S.B (layerBobQ l s) e.2) S.psi = v_e := by
          fin_cases s <;> [exact hE0.1; exact hE0.2.1]
        have hB_proj : S.B (layerBobQ l s) b =
            ((1 / 2 : ℝ) : ℂ) • (1 + (sb : ℂ) • B_op) * (S.B (layerBobQ l s) e.1 + S.B (layerBobQ l s) e.2) := by
          have hP := S.B_pvm (layerBobQ l s)
          have hBdef : B_op = 1 - (2 : ℂ) • S.B (layerBobQ l s) e.2 := by
            fin_cases s <;> simp [B_op, Uhat, Vhat]
          rw [hBdef]
          rcases hb_in with hb1 | hb2
          · have hsb : sb = 1 := ite_eq_left hb1
            rw [hsb, hb1]
            simp only [Complex.ofReal_one, one_smul]
            rw [smul_mul_assoc, add_mul, one_mul, sub_mul, one_mul, smul_mul_assoc,
                mul_add, hP.2.2.1 e.2 e.1 hne_e.symm, hP.2.1 e.2, zero_add]
            ext y; simp only [add_apply, sub_apply, smul_apply]
            have : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by push_cast; norm_num
            module
          · have hsb : sb = -1 := ite_eq_right (fun h => hne_e (h.symm.trans hb2))
            rw [hsb, hb2]
            simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
            rw [smul_mul_assoc, add_mul, one_mul, neg_mul, sub_mul, one_mul, smul_mul_assoc,
                mul_add, hP.2.2.1 e.2 e.1 hne_e.symm, hP.2.1 e.2, zero_add]
            ext y; simp only [add_apply, sub_apply, neg_apply, smul_apply]
            have : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by push_cast; norm_num
            module
        rw [hB_proj, show tensorAct 1 (((1 / 2 : ℝ) : ℂ) • (1 + (sb : ℂ) • B_op) *
            (S.B (layerBobQ l s) e.1 + S.B (layerBobQ l s) e.2)) S.psi =
            tensorAct 1 (((1 / 2 : ℝ) : ℂ) • (1 + (sb : ℂ) • B_op))
              (tensorAct 1 (S.B (layerBobQ l s) e.1 + S.B (layerBobQ l s) e.2) S.psi) by
              rw [← tensorAct_mul, mul_one], hT_psi,
            tensorAct_smul_right, tensorAct_add_right, tensorAct_one_one, tensorAct_smul_right]
      -- Compute `stratProb = (hsInner (A_a ψ) (B_b ψ)).re`!
      have hprob_in : stratProb S (layerAliceQ l r) (layerBobQ l s) a b =
          (hsInner (tensorAct (S.A (layerAliceQ l r) a) 1 S.psi)
                   (tensorAct 1 (S.B (layerBobQ l s) b) S.psi)).re := by
        unfold stratProb bornProb
        have h := hsInner_tensorAct (S.A (layerAliceQ l r) a) 1 S.psi_unit.1
          (isHilbertSchmidt_tensorAct 1 (S.B (layerBobQ l s) b) S.psi_unit.1)
        rw [(S.A_pvm _).1 a, adjoint_one_eq, ← tensorAct_mul, mul_one, one_mul] at h
        rw [h]
      rw [hprob_in, hA_on_psi, hB_on_psi]
      have hAop_sa : ContinuousLinearMap.adjoint A_op = A_op := by
        fin_cases r <;> [exact (one_sub_two_proj_props ((S.A_pvm 0).1 _) ((S.A_pvm 0).2.1 _)).1;
                         exact (one_sub_two_proj_props ((S.A_pvm _).1 _) ((S.A_pvm _).2.1 _)).1]
      have hBop_sa : ContinuousLinearMap.adjoint B_op = B_op := by
        fin_cases s <;> [exact (one_sub_two_proj_props ((S.B_pvm _).1 _) ((S.B_pvm _).2.1 _)).1;
                         exact (one_sub_two_proj_props ((S.B_pvm _).1 _) ((S.B_pvm _).2.1 _)).1]
      have hexp4 : (hsInner (((1 / 2 : ℝ) : ℂ) • (v_e + (sa : ℂ) • tensorAct A_op 1 v_e))
          (((1 / 2 : ℝ) : ℂ) • (v_e + (sb : ℂ) • tensorAct 1 B_op v_e))).re =
          (hsNormSq v_e + sa * (hsInner v_e (tensorAct A_op 1 v_e)).re +
           sb * (hsInner v_e (tensorAct 1 B_op v_e)).re +
           sa * sb * (hsInner v_e (tensorAct A_op B_op v_e)).re) / 4 := by
        rw [hsInner_smul_left, hsInner_smul_right,
            hsInner_add_left hv_e_hs (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_e_hs))
              (isHilbertSchmidt_add hv_e_hs (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_e_hs))),
            hsInner_add_right hv_e_hs hv_e_hs (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_e_hs)),
            hsInner_add_right (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_e_hs))
              hv_e_hs (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_e_hs)),
            hsInner_smul_right, hsInner_smul_left, hsInner_smul_left, hsInner_smul_right,
            hsInner_self]
        have hA_sym : (hsInner (tensorAct A_op 1 v_e) v_e).re = (hsInner v_e (tensorAct A_op 1 v_e)).re := by
          rw [← hsInner_conj_symm, Complex.conj_re]
        have hAB_sym : hsInner (tensorAct A_op 1 v_e) (tensorAct 1 B_op v_e) = hsInner v_e (tensorAct A_op B_op v_e) := by
          have h := hsInner_tensorAct A_op 1 hv_e_hs (isHilbertSchmidt_tensorAct 1 B_op hv_e_hs)
          rw [hAop_sa, adjoint_one_eq, ← tensorAct_mul, mul_one, one_mul] at h
          exact h.symm
        rw [hAB_sym]
        simp only [Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hA_sym]
        ring
      rw [hexp4]
      -- Compute the 8 exact expectations on `v_e`!
      have hv_orth : hsInner (v e.1) (v e.2) = 0 := by
        simpa [tensorAct_one_one] using hBob_orth e.1 e.2 hne_e 1
      have hv_e_norm : hsNormSq v_e = zStar e.1 + zStar e.2 := by
        dsimp only [v_e]; rw [hsNormSq_add (hv_hs e.1) (hv_hs e.2), hv_norm_sq, hv_norm_sq,
          hv_orth, Complex.zero_re, mul_zero, add_zero]
      have hZ_ve : tensorAct Zhat 1 v_e = v e.1 - v e.2 := by
        have hZ1 : tensorAct Zhat 1 (v e.1) = v e.1 := by
          dsimp only [Zhat, v]; rw [← tensorAct_mul, one_mul, sub_mul, one_mul, smul_mul_assoc,
            (S.A_pvm 0).2.2.1 e.2 e.1 hne_e.symm, smul_zero, sub_zero]
        have hZ2 : tensorAct Zhat 1 (v e.2) = -v e.2 := by
          dsimp only [Zhat, v]; rw [← tensorAct_mul, one_mul]
          have h1 : ((1 : H_A →L[ℂ] H_A) - (2 : ℂ) • S.A 0 e.2) * S.A 0 e.2 = -S.A 0 e.2 := by
            rw [sub_mul, one_mul, smul_mul_assoc, (S.A_pvm 0).2.1 e.2]
            ext x; simp only [sub_apply, smul_apply, neg_apply]; module
          rw [h1]; ext φ; simp [tensorAct]
        dsimp only [v_e]; rw [tensorAct_add_state, hZ1, hZ2]
        ext φ; simp [sub_eq_add_neg]
      have hExp_Z : (hsInner v_e (tensorAct Zhat 1 v_e)).re = zStar e.1 - zStar e.2 := by
        rw [hZ_ve]; dsimp only [v_e]
        rw [hsInner_add_left (hv_hs e.1) (hv_hs e.2) (isHilbertSchmidt_sub (hv_hs e.1) (hv_hs e.2)),
            hsInner_sub_right (hv_hs e.1) (hv_hs e.1) (hv_hs e.2),
            hsInner_sub_right (hv_hs e.2) (hv_hs e.1) (hv_hs e.2),
            hsInner_self, hsInner_self, hv_norm_sq, hv_norm_sq, hv_orth,
            show hsInner (v e.2) (v e.1) = 0 by rw [← hsInner_conj_symm, hv_orth, map_zero]]
        simp; ring
      have hExp_S : (hsInner v_e (tensorAct 1 Sop v_e)).re = bk * (zStar e.1 - zStar e.2) := by
        have hSv : tensorAct 1 Sop v_e = (bk : ℂ) • (v e.1 - v e.2) := by
          dsimp only [v_e]; rw [tensorAct_add_state, hE0.2.2.2.1, hE0.2.2.2.2.1]
          ext φ; simp [e, sub_eq_add_neg]
        rw [hSv, hsInner_smul_right, ← hZ_ve, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, hExp_Z]
      have hExp_ZS : (hsInner v_e (tensorAct Zhat Sop v_e)).re = bk * (zStar e.1 + zStar e.2) := by
        have hSv : tensorAct 1 Sop v_e = (bk : ℂ) • tensorAct Zhat 1 v_e := by
          rw [hZ_ve]; dsimp only [v_e]
          rw [tensorAct_add_state, hE0.2.2.2.1, hE0.2.2.2.2.1]
          ext φ; simp [e, sub_eq_add_neg]
        have hZSv : tensorAct Zhat Sop v_e = (bk : ℂ) • v_e := by
          rw [show tensorAct Zhat Sop v_e = tensorAct Zhat 1 (tensorAct 1 Sop v_e) by rw [← tensorAct_mul, mul_one, one_mul],
              hSv, tensorAct_smul_state, ← tensorAct_mul, one_mul,
              (one_sub_two_proj_props ((S.A_pvm 0).1 _) ((S.A_pvm 0).2.1 _)).2.1, tensorAct_one_one]
        rw [hZSv, hsInner_smul_right, hsInner_self, hv_e_norm]
        simp [Complex.mul_re]
      -- `D_op` flips `Sop` eigenspaces `+b ↔ -b`, so `hsInner (v w) (tensorAct 1 Dop (v w)) = 0` for `w ∈ e`,
      -- and `A_0^{e.1} ⊥ A_0^{e.2}` kills cross terms `hsInner (v e.1) (tensorAct 1 Dop (v e.2)) = 0`!
      have hD_orth : ∀ w₁ w₂ : Fin d, (w₁ = e.1 ∨ w₁ = e.2) → (w₂ = e.1 ∨ w₂ = e.2) →
          hsInner (v w₁) (tensorAct 1 Dop (v w₂)) = 0 := by
        intro w₁ w₂ hw₁ hw₂
        by_cases h12 : w₁ = w₂
        · subst h12
          have hSsa : ContinuousLinearMap.adjoint Sop = Sop := by
            dsimp only [Sop]; rw [map_add, (one_sub_two_proj_props ((S.B_pvm _).1 _) ((S.B_pvm _).2.1 _)).1,
              (one_sub_two_proj_props ((S.B_pvm _).1 _) ((S.B_pvm _).2.1 _)).1]
          have hSD_anti : Sop * Dop = -(Dop * Sop) := by
            have hU2 : Uhat * Uhat = 1 := (one_sub_two_proj_props ((S.B_pvm _).1 _) ((S.B_pvm _).2.1 _)).2.1
            have hV2 : Vhat * Vhat = 1 := (one_sub_two_proj_props ((S.B_pvm _).1 _) ((S.B_pvm _).2.1 _)).2.1
            have h1 : Sop * Dop + Dop * Sop = 0 := by
              dsimp only [Sop, Dop]
              simp only [add_mul, mul_add, sub_mul, mul_sub, hU2, hV2]; abel
            ext y
            exact eq_neg_of_add_eq_zero_left (congrArg (fun f => f y) h1)
          have hbk_pos : 0 < bk := div_pos (tiltJ_pos _) (by norm_num)
          have hcomm : hsInner (tensorAct (1 : H_A →L[ℂ] H_A) Sop (v w₁)) (tensorAct (1 : H_A →L[ℂ] H_A) Dop (v w₁)) =
              -(hsInner (v w₁) (tensorAct (1 : H_A →L[ℂ] H_A) Dop (tensorAct (1 : H_A →L[ℂ] H_A) Sop (v w₁)))) := by
            have h := hsInner_tensorAct (1 : H_A →L[ℂ] H_A) Sop (hv_hs w₁)
              (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) Dop (hv_hs w₁))
            rw [adjoint_one_eq, hSsa] at h
            rw [← h, ← tensorAct_mul, one_mul, hSD_anti,
                show tensorAct (1 : H_A →L[ℂ] H_A) (-(Dop * Sop)) (v w₁) =
                  (-1 : ℂ) • (tensorAct (1 : H_A →L[ℂ] H_A) Dop (tensorAct (1 : H_A →L[ℂ] H_A) Sop (v w₁))) by
                  conv_rhs => rw [← tensorAct_mul, one_mul]
                  rw [show -(Dop * Sop) = (-1 : ℂ) • (Dop * Sop) by ext y; simp, tensorAct_smul_right],
                hsInner_smul_right, neg_one_mul]
          rcases hw₁ with rfl | rfl
          · rw [hE0.2.2.2.1, hsInner_smul_left, tensorAct_smul_state, hsInner_smul_right, Complex.conj_ofReal] at hcomm
            have h2b : (2 : ℂ) * (bk : ℂ) * hsInner (v e.1) (tensorAct 1 Dop (v e.1)) = 0 := by linear_combination hcomm
            exact (mul_eq_zero.mp h2b).resolve_left (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hbk_pos)))
          · rw [hE0.2.2.2.2.1, show -((bk : ℂ) • v e.2) = (-(bk : ℂ)) • v e.2 by ext φ; simp [neg_smul],
                hsInner_smul_left, tensorAct_smul_state, hsInner_smul_right, map_neg, Complex.conj_ofReal] at hcomm
            have h2b : (2 : ℂ) * (bk : ℂ) * hsInner (v e.2) (tensorAct 1 Dop (v e.2)) = 0 := by linear_combination -hcomm
            exact (mul_eq_zero.mp h2b).resolve_left (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hbk_pos)))
        · -- `w₁ ≠ w₂`: Alice projections `S.A 0 w₁` and `S.A 0 w₂` are orthogonal!
          dsimp only [v]
          have h := hsInner_tensorAct (S.A 0 w₁) (1 : H_B →L[ℂ] H_B) S.psi_unit.1
            (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) Dop
              (isHilbertSchmidt_tensorAct (S.A 0 w₂) (1 : H_B →L[ℂ] H_B) S.psi_unit.1))
          rw [(S.A_pvm 0).1 w₁, adjoint_one_eq] at h
          rw [← h, ← tensorAct_mul, ← tensorAct_mul,
              mul_one, one_mul, (S.A_pvm 0).2.2.1 w₁ w₂ h12, tensorAct_zero_left, hsInner_zero_right]
      have hExp_D : (hsInner v_e (tensorAct 1 Dop v_e)).re = 0 := by
        dsimp only [v_e]
        rw [show tensorAct 1 Dop (v e.1 + v e.2) = tensorAct 1 Dop (v e.1) + tensorAct 1 Dop (v e.2) by ext φ; simp [tensorAct],
            hsInner_add_left (hv_hs e.1) (hv_hs e.2) (isHilbertSchmidt_add (isHilbertSchmidt_tensorAct _ _ (hv_hs e.1))
              (isHilbertSchmidt_tensorAct _ _ (hv_hs e.2))),
            hsInner_add_right (hv_hs e.1) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.1)) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.2)),
            hsInner_add_right (hv_hs e.2) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.1)) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.2)),
            hD_orth e.1 e.1 (Or.inl rfl) (Or.inl rfl), hD_orth e.1 e.2 (Or.inl rfl) (Or.inr rfl),
            hD_orth e.2 e.1 (Or.inr rfl) (Or.inl rfl), hD_orth e.2 e.2 (Or.inr rfl) (Or.inr rfl)]
        simp
      have hExp_ZD : (hsInner v_e (tensorAct Zhat Dop v_e)).re = 0 := by
        rw [show tensorAct Zhat Dop v_e = tensorAct 1 Dop (tensorAct Zhat 1 v_e) by rw [← tensorAct_mul, one_mul, mul_one],
            hZ_ve]
        dsimp only [v_e]
        rw [show tensorAct 1 Dop (v e.1 - v e.2) = tensorAct 1 Dop (v e.1) - tensorAct 1 Dop (v e.2) by ext φ; simp [tensorAct],
            hsInner_add_left (hv_hs e.1) (hv_hs e.2) (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ (hv_hs e.1))
              (isHilbertSchmidt_tensorAct _ _ (hv_hs e.2))),
            hsInner_sub_right (hv_hs e.1) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.1)) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.2)),
            hsInner_sub_right (hv_hs e.2) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.1)) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.2)),
            hD_orth e.1 e.1 (Or.inl rfl) (Or.inl rfl), hD_orth e.1 e.2 (Or.inl rfl) (Or.inr rfl),
            hD_orth e.2 e.1 (Or.inr rfl) (Or.inl rfl), hD_orth e.2 e.2 (Or.inr rfl) (Or.inr rfl)]
        simp
      -- `Xhat` maps `v e.1` into Alice label `e.2` and `v e.2` into Alice label `e.1`, so `⟨Xhat⟩ = 0` and `⟨Xhat Sop⟩ = 0`!
      have hX_orth : ∀ w : Fin d, (w = e.1 ∨ w = e.2) → hsInner (v w) (tensorAct Xhat 1 (v w)) = 0 := by
        intro w hw
        have hY_u : signOp Dop * signOp Dop = 1 := signOp_mul_self _
        have hswap1 : tensorAct Xhat 1 (v e.1) = ((Real.sqrt (zStar e.1 / zStar e.2) : ℝ) : ℂ) •
            tensorAct 1 (signOp Dop) (v e.2) := by
          have h := congrArg (tensorAct (1 : H_A →L[ℂ] H_A) (signOp Dop)) hE0.2.2.2.2.2.2
          rw [← tensorAct_mul, one_mul, hY_u, tensorAct_smul_state] at h
          exact h
        have hswap2 : tensorAct Xhat 1 (v e.2) = ((Real.sqrt (zStar e.2 / zStar e.1) : ℝ) : ℂ) •
            tensorAct 1 (signOp Dop) (v e.1) := by
          have h := congrArg (tensorAct Xhat (1 : H_B →L[ℂ] H_B)) hswap1
          rw [← tensorAct_mul, mul_one, (one_sub_two_proj_props ((S.A_pvm _).1 _) ((S.A_pvm _).2.1 _)).2.1, tensorAct_one_one] at h
          have hpull : tensorAct Xhat (1 : H_B →L[ℂ] H_B) (((Real.sqrt (zStar e.1 / zStar e.2) : ℝ) : ℂ) •
              tensorAct (1 : H_A →L[ℂ] H_A) (signOp Dop) (v e.2)) =
              ((Real.sqrt (zStar e.1 / zStar e.2) : ℝ) : ℂ) •
              tensorAct (1 : H_A →L[ℂ] H_A) (signOp Dop) (tensorAct Xhat (1 : H_B →L[ℂ] H_B) (v e.2)) := by
            rw [tensorAct_smul_state, ← tensorAct_mul, mul_one, one_mul]
            conv_rhs => rw [← tensorAct_mul, one_mul, mul_one]
          rw [hpull] at h
          have h2 := congrArg (fun Φ => ((Real.sqrt (zStar e.2 / zStar e.1) : ℝ) : ℂ) •
              tensorAct (1 : H_A →L[ℂ] H_A) (signOp Dop) Φ) h
          have hprod : Real.sqrt (zStar e.2 / zStar e.1) * Real.sqrt (zStar e.1 / zStar e.2) = 1 := by
            rw [← Real.sqrt_mul (div_nonneg (le_of_lt (hpStar e.2)) (le_of_lt (hpStar e.1))),
                show zStar e.2 / zStar e.1 * (zStar e.1 / zStar e.2) = 1 by field_simp [ne_of_gt (hpStar e.1), ne_of_gt (hpStar e.2)],
                Real.sqrt_one]
          have hR : ((Real.sqrt (zStar e.2 / zStar e.1) : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) (signOp Dop)
              (((Real.sqrt (zStar e.1 / zStar e.2) : ℝ) : ℂ) •
                tensorAct (1 : H_A →L[ℂ] H_A) (signOp Dop) (tensorAct Xhat (1 : H_B →L[ℂ] H_B) (v e.2))) =
              tensorAct Xhat (1 : H_B →L[ℂ] H_B) (v e.2) := by
            rw [tensorAct_smul_state, ← tensorAct_mul, one_mul, hY_u, tensorAct_one_one,
                smul_smul, ← Complex.ofReal_mul, hprod, Complex.ofReal_one, one_smul]
          rw [hR] at h2; exact h2.symm
        rcases hw with rfl | rfl
        · rw [hswap1, hsInner_smul_right]
          dsimp only [v]
          have h := hsInner_tensorAct (S.A 0 e.1) (1 : H_B →L[ℂ] H_B) S.psi_unit.1
            (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) (signOp Dop)
              (isHilbertSchmidt_tensorAct (S.A 0 e.2) (1 : H_B →L[ℂ] H_B) S.psi_unit.1))
          rw [(S.A_pvm 0).1 e.1, adjoint_one_eq] at h
          rw [← h, ← tensorAct_mul, ← tensorAct_mul,
              mul_one, one_mul, (S.A_pvm 0).2.2.1 e.1 e.2 hne_e, tensorAct_zero_left, hsInner_zero_right, mul_zero]
        · rw [hswap2, hsInner_smul_right]
          dsimp only [v]
          have h := hsInner_tensorAct (S.A 0 e.2) (1 : H_B →L[ℂ] H_B) S.psi_unit.1
            (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) (signOp Dop)
              (isHilbertSchmidt_tensorAct (S.A 0 e.1) (1 : H_B →L[ℂ] H_B) S.psi_unit.1))
          rw [(S.A_pvm 0).1 e.2, adjoint_one_eq] at h
          rw [← h, ← tensorAct_mul, ← tensorAct_mul,
              mul_one, one_mul, (S.A_pvm 0).2.2.1 e.2 e.1 hne_e.symm, tensorAct_zero_left, hsInner_zero_right, mul_zero]
      have hExp_X : (hsInner v_e (tensorAct Xhat 1 v_e)).re = 0 := by
        dsimp only [v_e]
        rw [show tensorAct Xhat 1 (v e.1 + v e.2) = tensorAct Xhat 1 (v e.1) + tensorAct Xhat 1 (v e.2) by ext φ; simp [tensorAct],
            hsInner_add_left (hv_hs e.1) (hv_hs e.2) (isHilbertSchmidt_add (isHilbertSchmidt_tensorAct _ _ (hv_hs e.1))
              (isHilbertSchmidt_tensorAct _ _ (hv_hs e.2))),
            hsInner_add_right (hv_hs e.1) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.1)) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.2)),
            hsInner_add_right (hv_hs e.2) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.1)) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.2)),
            hX_orth e.1 (Or.inl rfl), hX_orth e.2 (Or.inr rfl),
            show hsInner (v e.1) (tensorAct Xhat 1 (v e.2)) = 0 by
              rw [← hsInner_conj_symm, hBob_orth e.2 e.1 hne_e.symm Xhat, map_zero],
            show hsInner (v e.2) (tensorAct Xhat 1 (v e.1)) = 0 by
              rw [← hsInner_conj_symm, hBob_orth e.1 e.2 hne_e Xhat, map_zero]]
        simp
      have hExp_XS : (hsInner v_e (tensorAct Xhat Sop v_e)).re = 0 := by
        have hSv : tensorAct 1 Sop v_e = (bk : ℂ) • (v e.1 - v e.2) := by
          dsimp only [v_e]; rw [tensorAct_add_state, hE0.2.2.2.1, hE0.2.2.2.2.1]
          ext φ; simp [e, sub_eq_add_neg]
        rw [show tensorAct Xhat Sop v_e = tensorAct Xhat 1 (tensorAct 1 Sop v_e) by rw [← tensorAct_mul, mul_one, one_mul],
            hSv, show tensorAct Xhat 1 ((bk : ℂ) • (v e.1 - v e.2)) = (bk : ℂ) • (tensorAct Xhat 1 (v e.1) - tensorAct Xhat 1 (v e.2)) by
              ext φ; simp [tensorAct], hsInner_smul_right]
        dsimp only [v_e]
        rw [hsInner_add_left (hv_hs e.1) (hv_hs e.2) (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct _ _ (hv_hs e.1))
              (isHilbertSchmidt_tensorAct _ _ (hv_hs e.2))),
            hsInner_sub_right (hv_hs e.1) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.1)) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.2)),
            hsInner_sub_right (hv_hs e.2) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.1)) (isHilbertSchmidt_tensorAct _ _ (hv_hs e.2)),
            hX_orth e.1 (Or.inl rfl), hX_orth e.2 (Or.inr rfl),
            show hsInner (v e.1) (tensorAct Xhat 1 (v e.2)) = 0 by
              rw [← hsInner_conj_symm, hBob_orth e.2 e.1 hne_e.symm Xhat, map_zero],
            show hsInner (v e.2) (tensorAct Xhat 1 (v e.1)) = 0 by
              rw [← hsInner_conj_symm, hBob_orth e.1 e.2 hne_e Xhat, map_zero]]
        simp
      have hExp_XD : (hsInner v_e (tensorAct Xhat Dop v_e)).re = bk * (zStar e.1 + zStar e.2) - a_k * (zStar e.1 - zStar e.2) := by
        rw [hE0.2.2.2.2.2.1, hsInner_sub_right hv_e_hs (isHilbertSchmidt_smul _ hv_e_hs)
            (isHilbertSchmidt_smul _ (isHilbertSchmidt_sub (hv_hs e.1) (hv_hs e.2))),
            hsInner_smul_right, hsInner_smul_right, hsInner_self, hv_e_norm, ← hZ_ve]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hExp_Z]
      -- Expand `B_op = (Sop ± Dop) / 2` and match `pTableSame`!
      have hB_split : ∀ (A : H_A →L[ℂ] H_A),
          (hsInner v_e (tensorAct A B_op v_e)).re =
            ((hsInner v_e (tensorAct A Sop v_e)).re + (if s.val = 0 then (1 : ℝ) else -1) *
              (hsInner v_e (tensorAct A Dop v_e)).re) / 2 := by
        intro A
        set ss : ℝ := if s.val = 0 then (1 : ℝ) else -1
        have hB_eq : B_op = ((1 / 2 : ℝ) : ℂ) • (Sop + (ss : ℂ) • Dop) := by
          fin_cases s
          · dsimp only [B_op, Sop, Dop, ss]
            simp only [↓reduceIte]
            ext y; simp only [add_apply, sub_apply, smul_apply, Complex.ofReal_one]
            have : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by push_cast; norm_num
            module
          · dsimp only [B_op, Sop, Dop, ss]
            simp only [one_ne_zero, ↓reduceIte]
            ext y; simp only [add_apply, sub_apply, smul_apply, Complex.ofReal_neg, Complex.ofReal_one]
            have : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by push_cast; norm_num
            module
        rw [hB_eq, tensorAct_smul_right, tensorAct_add_right, tensorAct_smul_right,
            hsInner_smul_right, hsInner_add_right hv_e_hs (isHilbertSchmidt_tensorAct _ _ hv_e_hs)
              (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_e_hs)),
            hsInner_smul_right]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      rw [hB_split 1, hB_split A_op, hExp_S, hExp_D, hv_e_norm]
      unfold pTableSame
      fin_cases r
      · simp only [A_op, ↓reduceIte, hExp_Z, hExp_ZS, hExp_ZD]
        ring
      · simp only [A_op, one_ne_zero, ↓reduceIte, hExp_X, hExp_XS, hExp_XD]
        ring
    · -- Different blocks in the same layer: `diffBlockProb = 0` since `crossPenalty = 0`!
      rw [ite_eq_right hsame]
      have hsame_false : sameBlock (evenTwoLayers d hd l) a b = false := by
        apply Bool.eq_false_iff.mpr; intro hs
        unfold sameBlock evenTwoLayers at hs
        simp only [List.any_nil, Bool.and_false, Bool.or_false, List.any_eq_true, List.mem_map,
          List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
        obtain ⟨e', ⟨m, hm, rfl⟩, ha', hb'⟩ := hs
        let k' : Fin d := ⟨2 * m + l.val, by omega⟩
        have hk'_par : k'.val % 2 = l.val := by dsimp only [k']; omega
        have he'_eq : (⟨(2 * m + l.val) % d, Nat.mod_lt _ hd0⟩, ⟨(2 * m + l.val + 1) % d, Nat.mod_lt _ hd0⟩) =
            cycleEdge k' := by unfold cycleEdge; ext <;> simp [k', Nat.mod_eq_of_lt (by omega : 2 * m + l.val < d)]
        rw [he'_eq] at ha' hb'
        exact hsame (((hedgeOf_props l a).2.2 k' hk'_par).mp ha' |>.symm.trans
          (((hedgeOf_props l b).2.2 k' hk'_par).mp hb'))
      have hdiff0 : diffBlockProb (evenTwoLayers d hd) S l r s = 0 := by
        have hle1 := Finset.single_le_sum (f := fun s' : Fin 2 => diffBlockProb (evenTwoLayers d hd) S l r s')
          (fun s' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs; exact le_rfl; exact stratProb_nonneg S _ _ _ _) (Finset.mem_univ s)
        have hle2 := Finset.single_le_sum (f := fun r' : Fin 2 => ∑ s' : Fin 2, diffBlockProb (evenTwoLayers d hd) S l r' s')
          (fun r' _ => Finset.sum_nonneg fun s' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs; exact le_rfl; exact stratProb_nonneg S _ _ _ _) (Finset.mem_univ r)
        have hle3 := Finset.single_le_sum (f := fun l' : Fin 2 => ∑ r' : Fin 2, ∑ s' : Fin 2, diffBlockProb (evenTwoLayers d hd) S l' r' s')
          (fun l' _ => Finset.sum_nonneg fun r' _ => Finset.sum_nonneg fun s' _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
              split_ifs; exact le_rfl; exact stratProb_nonneg S _ _ _ _) (Finset.mem_univ l)
        have hnn : 0 ≤ diffBlockProb (evenTwoLayers d hd) S l r s :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs; exact le_rfl; exact stratProb_nonneg S _ _ _ _
        change ∑ l' : Fin 2, ∑ r' : Fin 2, ∑ s' : Fin 2, diffBlockProb (evenTwoLayers d hd) S l' r' s' = 0 at hC0
        linarith
      unfold diffBlockProb at hdiff0
      have hle_a := Finset.single_le_sum (f := fun a' : Fin d => ∑ b' : Fin d,
          if sameBlock (evenTwoLayers d hd l) a' b' then 0 else stratProb S (layerAliceQ l r) (layerBobQ l s) a' b')
        (fun a' _ => Finset.sum_nonneg fun b' _ => by split_ifs; exact le_rfl; exact stratProb_nonneg S _ _ _ _)
        (Finset.mem_univ a)
      have hle_b := Finset.single_le_sum (f := fun b' : Fin d =>
          if sameBlock (evenTwoLayers d hd l) a b' then 0 else stratProb S (layerAliceQ l r) (layerBobQ l s) a b')
        (fun b' _ => by split_ifs; exact le_rfl; exact stratProb_nonneg S _ _ _ _)
        (Finset.mem_univ b)
      have hle0 : (if sameBlock (evenTwoLayers d hd l) a b then 0 else stratProb S (layerAliceQ l r) (layerBobQ l s) a b) ≤ 0 := by
        linarith
      rw [hsame_false] at hle0; simp at hle0
      exact le_antisymm hle0 (stratProb_nonneg S _ _ _ _)
  -- Now prove the full `3 × 4` table formula for arbitrary `(x, y, a, b)`!
  intro x y a b lB sB edgeOf'
  have hy_eq : y = layerBobQ lB sB := by
    apply Fin.ext; unfold layerBobQ; dsimp only [lB, sB]; exact (Nat.div_add_mod y.val 2).symm
  by_cases hx0 : x.val = 0
  · rw [ite_eq_left hx0]
    have hx_eq : x = layerAliceQ lB 0 := by apply Fin.ext; simp [layerAliceQ, hx0]
    rw [hx_eq, hy_eq]; exact hsame_layer lB 0 sB a b
  · rw [ite_eq_right hx0]
    by_cases hxl : x.val = lB.val + 1
    · rw [ite_eq_left hxl]
      have hx_eq : x = layerAliceQ lB 1 := by apply Fin.ext; simp [layerAliceQ, hxl]
      rw [hx_eq, hy_eq]; exact hsame_layer lB 1 sB a b
    · -- Cross-layer case: `lA ≠ lB`!
      rw [ite_eq_right hxl]
      set lA : Fin 2 := ⟨x.val - 1, by omega⟩
      have hl_ne : lA ≠ lB := fun h => hxl (by have := congrArg Fin.val h; dsimp only [lA] at this; omega)
      have hx_eq : x = layerAliceQ lA 1 := by
        apply Fin.ext; unfold layerAliceQ; simp [lA]; omega
      set kA := edgeOf lA a
      set kB := edgeOf lB b
      set eA := cycleEdge kA
      set eB := cycleEdge kB
      have hkA_par : kA.val % 2 = lA.val := (hedgeOf_props lA a).1
      have hkB_par : kB.val % 2 = lB.val := (hedgeOf_props lB b).1
      have hkA_l : (⟨kA.val % 2, Nat.mod_lt kA.val Nat.zero_lt_two⟩ : Fin 2) = lA := Fin.ext hkA_par
      have hkB_l : (⟨kB.val % 2, Nat.mod_lt kB.val Nat.zero_lt_two⟩ : Fin 2) = lB := Fin.ext hkB_par
      have hne_eA : eA.1 ≠ eA.2 := by
        intro hEq
        have hv : kA.val = (kA.val + 1) % d := congrArg Fin.val hEq
        by_cases hlt : kA.val + 1 < d
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show kA.val + 1 = d by omega, Nat.mod_self] at hv; omega
      have hne_eB : eB.1 ≠ eB.2 := by
        intro hEq
        have hv : kB.val = (kB.val + 1) % d := congrArg Fin.val hEq
        by_cases hlt : kB.val + 1 < d
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show kB.val + 1 = d by omega, Nat.mod_self] at hv; omega
      -- Since `lA ≠ lB` and `d ≥ 4`, `eA` and `eB` share AT MOST ONE vertex (`eA.1 ∈ eB → eA.2 ∉ eB` and vice versa)!
      have hnot_both : ¬ ((eA.1 = eB.1 ∨ eA.1 = eB.2) ∧ (eA.2 = eB.1 ∨ eA.2 = eB.2)) := by
        rintro ⟨h1, h2⟩
        have hval1 : eA.2.val = (eA.1.val + 1) % d := rfl
        have hval2 : eB.2.val = (eB.1.val + 1) % d := rfl
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hne_eA (h1.trans h2.symm)
        · exact hl_ne (by have : kA = kB := h1; rw [← hkA_l, ← hkB_l, this])
        · -- `eA.1 = eB.2` and `eA.2 = eB.1` implies `kB + 2 ≡ kB (mod d)`, impossible for `d ≥ 4`!
          have hv1 := congrArg Fin.val h1
          have hv2 := congrArg Fin.val h2
          have hmod2 : (eB.1.val + 2) % d = eB.1.val := by
            have : ((eB.1.val + 1) + 1) % d = eB.1.val := by
              rw [Nat.add_mod (eB.1.val + 1) 1 d, ← hval2, ← hv1, Nat.add_mod_mod, ← hval1, hv2]
            simpa [add_assoc] using this
          by_cases hlt : eB.1.val + 2 < d
          · rw [Nat.mod_eq_of_lt hlt] at hmod2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod2; omega
        · exact hne_eA (h1.trans h2.symm)
      -- Express `stratProb S x y a b = Re ⟪tensorAct (S.A (layerAliceQ lA 1) a) 1 (tensorAct 1 T_B S.psi), tensorAct 1 (S.B (layerBobQ lB sB) b) S.psi⟫`!
      set TB : H_B →L[ℂ] H_B := S.B (layerBobQ lB sB) eB.1 + S.B (layerBobQ lB sB) eB.2
      set QA : H_A →L[ℂ] H_A := S.A (layerAliceQ lA 1) eA.1 + S.A (layerAliceQ lA 1) eA.2
      have hTB_psi : tensorAct 1 TB S.psi = v eB.1 + v eB.2 := by
        have hE := hzero_edge kB; simp only [hkB_l] at hE
        dsimp only [TB]
        have hsB : sB = 0 ∨ sB = 1 := by
          cases sB with | mk v hv => interval_cases v <;> [left; right] <;> rfl
        rcases hsB with hsB | hsB
        · rw [hsB]; exact hE.1
        · rw [hsB]; exact hE.2.1
      have hQA_psi : tensorAct QA 1 S.psi = v eA.1 + v eA.2 := by
        have hE := hzero_edge kA; simp only [hkA_l] at hE; exact hE.2.2.1
      have hTB_v : ∀ w : Fin d, tensorAct 1 TB (v w) = if w = eB.1 ∨ w = eB.2 then v w else 0 := by
        intro w
        have hA_apply := congrArg (tensorAct (S.A 0 w) (1 : H_B →L[ℂ] H_B)) hTB_psi
        have hL : tensorAct (S.A 0 w) (1 : H_B →L[ℂ] H_B) (tensorAct 1 TB S.psi) = tensorAct 1 TB (v w) := by
          dsimp only [v]; rw [← tensorAct_mul, ← tensorAct_mul, mul_one, one_mul, mul_one, one_mul]
        have hR : tensorAct (S.A 0 w) (1 : H_B →L[ℂ] H_B) (v eB.1 + v eB.2) = if w = eB.1 ∨ w = eB.2 then v w else 0 := by
          rw [tensorAct_add_state]; dsimp only [v]
          rw [← tensorAct_mul, ← tensorAct_mul, one_mul]
          by_cases h1 : w = eB.1
          · rw [h1, ite_eq_left (Or.inl rfl), (S.A_pvm 0).2.1 eB.1, (S.A_pvm 0).2.2.1 eB.1 eB.2 hne_eB,
                tensorAct_zero_left, add_zero]
          · by_cases h2 : w = eB.2
            · rw [h2, ite_eq_left (Or.inr rfl), (S.A_pvm 0).2.1 eB.2, (S.A_pvm 0).2.2.1 eB.2 eB.1 hne_eB.symm,
                  tensorAct_zero_left, zero_add]
            · simp [h1, h2, (S.A_pvm 0).2.2.1 w eB.1 h1, (S.A_pvm 0).2.2.1 w eB.2 h2, tensorAct_zero_left]
        rw [hL, hR] at hA_apply; exact hA_apply
      have hB_TB : S.B (layerBobQ lB sB) b * TB = S.B (layerBobQ lB sB) b := by
        have hP := S.B_pvm (layerBobQ lB sB)
        rcases (hedgeOf_props lB b).2.1 with hb1 | hb2
        · dsimp only [TB]; rw [← hb1, mul_add, hP.2.1 eB.1, hP.2.2.1 eB.1 eB.2 hne_eB, add_zero]
        · dsimp only [TB]; rw [← hb2, mul_add, hP.2.2.1 eB.2 eB.1 hne_eB.symm, hP.2.1 eB.2, zero_add]
      have hA_QA : S.A (layerAliceQ lA 1) a * QA = S.A (layerAliceQ lA 1) a := by
        have hP := S.A_pvm (layerAliceQ lA 1)
        rcases (hedgeOf_props lA a).2.1 with ha1 | ha2
        · dsimp only [QA]; rw [← ha1, mul_add, hP.2.1 eA.1, hP.2.2.1 eA.1 eA.2 hne_eA, add_zero]
        · dsimp only [QA]; rw [← ha2, mul_add, hP.2.2.1 eA.2 eA.1 hne_eA.symm, hP.2.1 eA.2, zero_add]
      have hprob_rew : stratProb S x y a b =
          (hsInner (tensorAct (S.A (layerAliceQ lA 1) a) 1
            ((if eA.1 = eB.1 ∨ eA.1 = eB.2 then v eA.1 else 0) +
             (if eA.2 = eB.1 ∨ eA.2 = eB.2 then v eA.2 else 0)))
            (tensorAct 1 (S.B (layerBobQ lB sB) b) (v eB.1 + v eB.2))).re := by
        rw [hx_eq, hy_eq]; unfold stratProb bornProb
        have hTB_sa : ContinuousLinearMap.adjoint TB = TB := by simp [TB, map_add, (S.B_pvm _).1]
        have hL : tensorAct (S.A (layerAliceQ lA 1) a) TB S.psi =
            tensorAct (S.A (layerAliceQ lA 1) a) 1
              ((if eA.1 = eB.1 ∨ eA.1 = eB.2 then v eA.1 else 0) +
               (if eA.2 = eB.1 ∨ eA.2 = eB.2 then v eA.2 else 0)) := by
          calc tensorAct (S.A (layerAliceQ lA 1) a) TB S.psi
              = tensorAct (S.A (layerAliceQ lA 1) a * QA) TB S.psi := by rw [hA_QA]
            _ = tensorAct (S.A (layerAliceQ lA 1) a) 1 (tensorAct 1 TB (tensorAct QA 1 S.psi)) := by
                  rw [← tensorAct_mul, ← tensorAct_mul, mul_one, one_mul, mul_one]
            _ = tensorAct (S.A (layerAliceQ lA 1) a) 1 (tensorAct 1 TB (v eA.1) + tensorAct 1 TB (v eA.2)) := by
                  rw [hQA_psi, tensorAct_add_state]
            _ = _ := by rw [hTB_v eA.1, hTB_v eA.2]
        have hR : tensorAct (1 : H_A →L[ℂ] H_A) (S.B (layerBobQ lB sB) b) S.psi =
            tensorAct (1 : H_A →L[ℂ] H_A) (S.B (layerBobQ lB sB) b) (v eB.1 + v eB.2) := by
          rw [← hTB_psi, ← tensorAct_mul, one_mul, hB_TB]
        have hin : hsInner S.psi (tensorAct (S.A (layerAliceQ lA 1) a) (S.B (layerBobQ lB sB) b) S.psi) =
            hsInner (tensorAct (S.A (layerAliceQ lA 1) a) TB S.psi)
                    (tensorAct 1 (S.B (layerBobQ lB sB) b) S.psi) := by
          have hTB_comm : TB * S.B (layerBobQ lB sB) b = S.B (layerBobQ lB sB) b := by
            have := congrArg ContinuousLinearMap.adjoint hB_TB
            rwa [adjoint_mul_eq, hTB_sa, (S.B_pvm _).1 b] at this
          have h := hsInner_tensorAct (S.A (layerAliceQ lA 1) a) TB S.psi_unit.1
            (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) (S.B (layerBobQ lB sB) b) S.psi_unit.1)
          rw [(S.A_pvm _).1 a, hTB_sa, ← tensorAct_mul, mul_one, hTB_comm] at h
          exact h
        rw [hin, hL, hR]
      -- Helper for a single intersection vertex `w ∈ eA ∩ eB`:
      -- `Re ⟪(S.A (lA + 1) a ⊗ 1) v_w, (1 ⊗ B_b)(v_{eB.1} + v_{eB.2})⟫ = (1/2) * pTableSame zStar kB 0 sB w b`!
      have hsingle_vert : ∀ (w w' : Fin d), (w = eA.1 ∧ w' = eA.2 ∨ w = eA.2 ∧ w' = eA.1) →
          (w = eB.1 ∨ w = eB.2) → w' ≠ eB.1 → w' ≠ eB.2 →
          (hsInner (tensorAct (S.A (layerAliceQ lA 1) a) 1 (v w))
                   (tensorAct 1 (S.B (layerBobQ lB sB) b) (v eB.1 + v eB.2))).re =
          (1 / 2 : ℝ) * pTableSame zStar kB 0 sB w b := by
        intro w w' hww' hwB hw'1 hw'2
        set XhatA : H_A →L[ℂ] H_A := 1 - (2 : ℂ) • S.A (layerAliceQ lA 1) eA.2
        set DopA : H_B →L[ℂ] H_B :=
          ((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ lA 0) eA.2) -
          ((1 : H_B →L[ℂ] H_B) - (2 : ℂ) • S.B (layerBobQ lA 1) eA.2)
        have hEA0 := hzero_edge kA; simp only [hkA_l] at hEA0
        -- Show `tensorAct QA 1 (v w) = v w` (by `hBob_orth` applied to `QA ψ = v eA.1 + v eA.2`!)
        have hQA_vw : tensorAct QA 1 (v w) = v w := by
          have hQA_sum : ∑ u : Fin d, (tensorAct QA 1 (v u) - if u = eA.1 ∨ u = eA.2 then v u else 0) = 0 := by
            have hsub_sum : ∑ u : Fin d, (tensorAct QA 1 (v u) - if u = eA.1 ∨ u = eA.2 then v u else 0) =
                (∑ u : Fin d, tensorAct QA 1 (v u)) - (∑ u : Fin d, if u = eA.1 ∨ u = eA.2 then v u else 0) := by
              ext φ; simp [Finset.sum_sub_distrib]
            rw [hsub_sum]
            have hL : ∑ u : Fin d, tensorAct QA (1 : H_B →L[ℂ] H_B) (v u) = tensorAct QA (1 : H_B →L[ℂ] H_B) S.psi := by
              have hadd : ∀ s : Finset (Fin d), ∑ u ∈ s, tensorAct QA (1 : H_B →L[ℂ] H_B) (v u) =
                  tensorAct QA (1 : H_B →L[ℂ] H_B) (tensorAct (∑ u ∈ s, S.A 0 u) (1 : H_B →L[ℂ] H_B) S.psi) := by
                intro s; induction s using Finset.induction_on with
                | empty =>
                  simp only [Finset.sum_empty, tensorAct_zero_left]
                  ext φ; simp [tensorAct]
                | insert x t hx ih =>
                  rw [Finset.sum_insert hx, Finset.sum_insert hx, ih,
                      tensorAct_add_left (S.A 0 x) (∑ u ∈ t, S.A 0 u), tensorAct_add_state]
              rw [hadd, (S.A_pvm 0).2.2.2, tensorAct_one_one]
            have hR : ∑ u : Fin d, (if u = eA.1 ∨ u = eA.2 then v u else 0) = v eA.1 + v eA.2 := by
              have h1 : ∀ u : Fin d, (if u = eA.1 ∨ u = eA.2 then v u else 0) =
                  (if u = eA.1 then v u else 0) + (if u = eA.2 then v u else 0) := fun u => by
                by_cases h1 : u = eA.1; subst h1; simp [hne_eA]
                by_cases h2 : u = eA.2; subst h2; simp [h1]; simp [h1, h2]
              simp_rw [h1]
              simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hL, hR, hQA_psi]
            ext φ; simp
          have hnorm0 : hsNormSq (tensorAct QA 1 (v w) - v w) = 0 := by
            have hterm_eq : ∀ u : Fin d,
                tensorAct QA 1 (v u) - (if u = eA.1 ∨ u = eA.2 then v u else 0) =
                tensorAct (if u = eA.1 ∨ u = eA.2 then QA - 1 else QA) 1 (v u) := fun u => by
              split_ifs
              · ext φ; simp [tensorAct]; rfl
              · ext φ; simp
            have horth_u : ∀ u₁ u₂ : Fin d, u₁ ≠ u₂ →
                hsInner (tensorAct QA 1 (v u₁) - if u₁ = eA.1 ∨ u₁ = eA.2 then v u₁ else 0)
                        (tensorAct QA 1 (v u₂) - if u₂ = eA.1 ∨ u₂ = eA.2 then v u₂ else 0) = 0 := by
              intro u₁ u₂ hu12
              rw [hterm_eq u₁, hterm_eq u₂]
              set M1 := if u₁ = eA.1 ∨ u₁ = eA.2 then QA - 1 else QA
              set M2 := if u₂ = eA.1 ∨ u₂ = eA.2 then QA - 1 else QA
              rw [hsInner_tensorAct M2 1 (isHilbertSchmidt_tensorAct M1 1 (hv_hs u₁)) (hv_hs u₂),
                  adjoint_one_eq, ← tensorAct_mul, one_mul]
              exact hBob_orth u₁ u₂ hu12 _
            have hpyth : ∀ F : Finset (Fin d),
                hsNormSq (∑ u ∈ F, (tensorAct QA 1 (v u) - if u = eA.1 ∨ u = eA.2 then v u else 0)) =
                ∑ u ∈ F, hsNormSq (tensorAct QA 1 (v u) - if u = eA.1 ∨ u = eA.2 then v u else 0) := by
              intro F; induction F using Finset.induction_on with
              | empty => simp [hsNormSq_zero]
              | insert x t hx ih =>
                rw [Finset.sum_insert hx, Finset.sum_insert hx,
                    hsNormSq_add (by rw [hterm_eq]; exact isHilbertSchmidt_tensorAct _ _ (hv_hs x))
                      (isHilbertSchmidt_sum t _ fun u _ => by rw [hterm_eq]; exact isHilbertSchmidt_tensorAct _ _ (hv_hs u)),
                    ih]
                have hin0 : hsInner (tensorAct QA 1 (v x) - if x = eA.1 ∨ x = eA.2 then v x else 0)
                    (∑ u ∈ t, (tensorAct QA 1 (v u) - if u = eA.1 ∨ u = eA.2 then v u else 0)) = 0 := by
                  have hsum_in : ∀ s : Finset (Fin d), x ∉ s →
                      hsInner (tensorAct QA 1 (v x) - if x = eA.1 ∨ x = eA.2 then v x else 0)
                        (∑ u ∈ s, (tensorAct QA 1 (v u) - if u = eA.1 ∨ u = eA.2 then v u else 0)) = 0 := by
                    intro s hxs; induction s using Finset.induction_on with
                    | empty => simp [hsInner_zero_right]
                    | insert y r hy ihr =>
                      rw [Finset.sum_insert hy,
                          hsInner_add_right (by rw [hterm_eq]; exact isHilbertSchmidt_tensorAct _ _ (hv_hs x))
                            (by rw [hterm_eq]; exact isHilbertSchmidt_tensorAct _ _ (hv_hs y))
                            (isHilbertSchmidt_sum r _ fun u _ => by rw [hterm_eq]; exact isHilbertSchmidt_tensorAct _ _ (hv_hs u)),
                          horth_u x y (fun h => hxs (h ▸ Finset.mem_insert_self _ _)),
                          ihr (fun h => hxs (Finset.mem_insert_of_mem h)), add_zero]
                  exact hsum_in t hx
                rw [hin0, Complex.zero_re, mul_zero, add_zero]
            have h0 := hpyth Finset.univ
            rw [hQA_sum, hsNormSq_zero] at h0
            have hle := Finset.single_le_sum (f := fun u : Fin d =>
                hsNormSq (tensorAct QA 1 (v u) - if u = eA.1 ∨ u = eA.2 then v u else 0))
              (fun _ _ => hsNormSq_nonneg _) (Finset.mem_univ w)
            have hwA : w = eA.1 ∨ w = eA.2 := hww'.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
            rw [ite_eq_left hwA] at hle
            exact le_antisymm (by linarith) (hsNormSq_nonneg _)
          have hdiff0 : tensorAct QA 1 (v w) - v w = 0 :=
            (hsNorm_eq_zero_iff (isHilbertSchmidt_sub (isHilbertSchmidt_tensorAct QA (1 : H_B →L[ℂ] H_B) (hv_hs w)) (hv_hs w))).mp
              (by unfold hsNorm; rw [hnorm0, Real.sqrt_zero])
          ext φ; exact sub_eq_zero.mp (congrArg (fun f => f φ) hdiff0)
        -- Write `S.A (lA + 1) a * QA = (1/2) (1 + sa XhatA) * QA`!
        set sa : ℝ := if a = eA.1 then 1 else -1
        have hAa_vw : tensorAct (S.A (layerAliceQ lA 1) a) 1 (v w) =
            ((1 / 2 : ℝ) : ℂ) • (v w + (sa : ℂ) • tensorAct XhatA 1 (v w)) := by
          have hproj : S.A (layerAliceQ lA 1) a = ((1 / 2 : ℝ) : ℂ) • (1 + (sa : ℂ) • XhatA) * QA := by
            have hP := S.A_pvm (layerAliceQ lA 1)
            rcases (hedgeOf_props lA a).2.1 with ha1 | ha2
            · have hsa : sa = 1 := ite_eq_left ha1.symm
              rw [hsa, ← ha1]
              simp only [Complex.ofReal_one, one_smul, XhatA, QA]
              rw [smul_mul_assoc, add_mul, one_mul, sub_mul, one_mul, smul_mul_assoc,
                  mul_add, hP.2.2.1 eA.2 eA.1 hne_eA.symm, hP.2.1 eA.2, zero_add]
              ext x; simp only [add_apply, sub_apply, smul_apply]
              have : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by push_cast; norm_num
              module
            · have hsa : sa = -1 := ite_eq_right (fun h => hne_eA (h.symm.trans ha2.symm))
              rw [hsa, ← ha2]
              simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, XhatA, QA]
              rw [smul_mul_assoc, add_mul, one_mul, neg_mul, sub_mul, one_mul, smul_mul_assoc,
                  mul_add, hP.2.2.1 eA.2 eA.1 hne_eA.symm, hP.2.1 eA.2, zero_add]
              ext x; simp only [add_apply, sub_apply, neg_apply, smul_apply]
              have : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by push_cast; norm_num
              module
          have hcomp : tensorAct (((1 / 2 : ℝ) : ℂ) • (1 + (sa : ℂ) • XhatA) * QA) (1 : H_B →L[ℂ] H_B) (v w) =
              tensorAct (((1 / 2 : ℝ) : ℂ) • (1 + (sa : ℂ) • XhatA)) (1 : H_B →L[ℂ] H_B) (tensorAct QA (1 : H_B →L[ℂ] H_B) (v w)) := by
            conv_rhs => rw [← tensorAct_mul, mul_one]
          rw [hproj, hcomp, hQA_vw,
              tensorAct_smul_left, tensorAct_add_left, tensorAct_one_one, tensorAct_smul_left]
        -- Show `hsInner (tensorAct XhatA 1 (v w)) (tensorAct 1 B_b (v eB.1 + v eB.2)) = 0` because `XhatA v_w` lies in `A_0^{w'}`!
        have hX_zero : hsInner (tensorAct XhatA 1 (v w)) (tensorAct 1 (S.B (layerBobQ lB sB) b) (v eB.1 + v eB.2)) = 0 := by
          have hY_u : signOp DopA * signOp DopA = 1 := signOp_mul_self _
          have hswap1 : tensorAct XhatA 1 (v eA.1) = ((Real.sqrt (zStar eA.1 / zStar eA.2) : ℝ) : ℂ) •
              tensorAct 1 (signOp DopA) (v eA.2) := by
            have h := congrArg (tensorAct (1 : H_A →L[ℂ] H_A) (signOp DopA)) hEA0.2.2.2.2.2.2
            rw [← tensorAct_mul, one_mul, hY_u, tensorAct_smul_state] at h
            exact h
          have hswap2 : tensorAct XhatA 1 (v eA.2) = ((Real.sqrt (zStar eA.2 / zStar eA.1) : ℝ) : ℂ) •
              tensorAct 1 (signOp DopA) (v eA.1) := by
            have h := congrArg (tensorAct XhatA (1 : H_B →L[ℂ] H_B)) hswap1
            rw [← tensorAct_mul, mul_one, (one_sub_two_proj_props ((S.A_pvm _).1 _) ((S.A_pvm _).2.1 _)).2.1, tensorAct_one_one] at h
            have hpull : tensorAct XhatA (1 : H_B →L[ℂ] H_B) (((Real.sqrt (zStar eA.1 / zStar eA.2) : ℝ) : ℂ) •
                tensorAct (1 : H_A →L[ℂ] H_A) (signOp DopA) (v eA.2)) =
                ((Real.sqrt (zStar eA.1 / zStar eA.2) : ℝ) : ℂ) •
                tensorAct (1 : H_A →L[ℂ] H_A) (signOp DopA) (tensorAct XhatA (1 : H_B →L[ℂ] H_B) (v eA.2)) := by
              rw [tensorAct_smul_state, ← tensorAct_mul, mul_one, one_mul]
              conv_rhs => rw [← tensorAct_mul, one_mul, mul_one]
            rw [hpull] at h
            have h2 := congrArg (fun Φ => ((Real.sqrt (zStar eA.2 / zStar eA.1) : ℝ) : ℂ) •
                tensorAct (1 : H_A →L[ℂ] H_A) (signOp DopA) Φ) h
            have hprod : Real.sqrt (zStar eA.2 / zStar eA.1) * Real.sqrt (zStar eA.1 / zStar eA.2) = 1 := by
              rw [← Real.sqrt_mul (div_nonneg (le_of_lt (hpStar eA.2)) (le_of_lt (hpStar eA.1))),
                  show zStar eA.2 / zStar eA.1 * (zStar eA.1 / zStar eA.2) = 1 by field_simp [ne_of_gt (hpStar eA.1), ne_of_gt (hpStar eA.2)],
                  Real.sqrt_one]
            have hR : ((Real.sqrt (zStar eA.2 / zStar eA.1) : ℝ) : ℂ) • tensorAct (1 : H_A →L[ℂ] H_A) (signOp DopA)
                (((Real.sqrt (zStar eA.1 / zStar eA.2) : ℝ) : ℂ) •
                  tensorAct (1 : H_A →L[ℂ] H_A) (signOp DopA) (tensorAct XhatA (1 : H_B →L[ℂ] H_B) (v eA.2))) =
                tensorAct XhatA (1 : H_B →L[ℂ] H_B) (v eA.2) := by
              rw [tensorAct_smul_state, ← tensorAct_mul, one_mul, hY_u, tensorAct_one_one,
                  smul_smul, ← Complex.ofReal_mul, hprod, Complex.ofReal_one, one_smul]
            rw [hR] at h2; exact h2.symm
          have hswap_w : ∃ c : ℝ, tensorAct XhatA 1 (v w) = (c : ℂ) • tensorAct 1 (signOp DopA) (v w') := by
            rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Real.sqrt (zStar eA.1 / zStar eA.2), hswap1⟩
            · exact ⟨Real.sqrt (zStar eA.2 / zStar eA.1), hswap2⟩
          obtain ⟨c, hc⟩ := hswap_w
          rw [hc, hsInner_smul_left]
          have hzero_pair : ∀ u : Fin d, w' ≠ u →
              hsInner (tensorAct (1 : H_A →L[ℂ] H_A) (signOp DopA) (v w'))
                (tensorAct (1 : H_A →L[ℂ] H_A) (S.B (layerBobQ lB sB) b) (v u)) = 0 := by
            intro u hne
            dsimp only [v]
            rw [← tensorAct_mul, mul_one, one_mul, ← tensorAct_mul, mul_one, one_mul]
            have h := hsInner_tensorAct (S.A 0 w') (signOp DopA) S.psi_unit.1
              (isHilbertSchmidt_tensorAct (S.A 0 u) (S.B (layerBobQ lB sB) b) S.psi_unit.1)
            rw [(S.A_pvm 0).1 w', signOp_selfAdjoint] at h
            rw [← h, ← tensorAct_mul, (S.A_pvm 0).2.2.1 w' u hne, tensorAct_zero_left, hsInner_zero_right]
          rw [tensorAct_add_state,
              hsInner_add_right (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) (signOp DopA) (hv_hs w'))
                (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) (S.B (layerBobQ lB sB) b) (hv_hs eB.1))
                (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) (S.B (layerBobQ lB sB) b) (hv_hs eB.2)),
              hzero_pair eB.1 hw'1, hzero_pair eB.2 hw'2, add_zero, mul_zero]
        rw [hAa_vw, hsInner_smul_left,
            hsInner_add_left (hv_hs w)
              (isHilbertSchmidt_smul ((sa : ℂ)) (isHilbertSchmidt_tensorAct XhatA (1 : H_B →L[ℂ] H_B) (hv_hs w)))
              (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) (S.B (layerBobQ lB sB) b)
                (isHilbertSchmidt_add (hv_hs eB.1) (hv_hs eB.2))),
            hsInner_smul_left, hX_zero, mul_zero, add_zero, Complex.conj_ofReal,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        -- Identify `(hsInner (v w) (tensorAct 1 B_b (v eB.1 + v eB.2))).re = stratProb S (layerAliceQ lB 0) (layerBobQ lB sB) w b`!
        have hsame_w : (hsInner (v w) (tensorAct (1 : H_A →L[ℂ] H_A) (S.B (layerBobQ lB sB) b) (v eB.1 + v eB.2))).re =
            pTableSame zStar kB 0 sB w b := by
          have h1 : tensorAct (1 : H_A →L[ℂ] H_A) (S.B (layerBobQ lB sB) b) (v eB.1 + v eB.2) =
              tensorAct (1 : H_A →L[ℂ] H_A) (S.B (layerBobQ lB sB) b) S.psi := by
            rw [← hTB_psi, ← tensorAct_mul, one_mul, hB_TB]
          rw [h1]
          have h2 : (hsInner (v w) (tensorAct (1 : H_A →L[ℂ] H_A) (S.B (layerBobQ lB sB) b) S.psi)).re =
              stratProb S (layerAliceQ lB 0) (layerBobQ lB sB) w b := by
            dsimp only [v]; unfold stratProb bornProb layerAliceQ
            simp only [Fin.val_zero, ↓reduceIte]
            have h := hsInner_tensorAct (S.A 0 w) (1 : H_B →L[ℂ] H_B) S.psi_unit.1
              (isHilbertSchmidt_tensorAct (1 : H_A →L[ℂ] H_A) (S.B (layerBobQ lB sB) b) S.psi_unit.1)
            rw [(S.A_pvm 0).1 w, adjoint_one_eq, ← tensorAct_mul, mul_one, one_mul] at h
            rw [← h]
          rw [h2, hsame_layer lB 0 sB w b]
          have hkw : edgeOf lB w = kB := ((hedgeOf_props lB w).2.2 kB hkB_par).mp hwB |>.symm
          rw [hkw, ite_eq_left rfl]
        rw [hsame_w]
      rw [hprob_rew]
      by_cases h1 : eA.1 = eB.1 ∨ eA.1 = eB.2
      · have h2 : ¬ (eA.2 = eB.1 ∨ eA.2 = eB.2) := fun h => hnot_both ⟨h1, h⟩
        rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, add_zero]
        exact hsingle_vert eA.1 eA.2 (Or.inl ⟨rfl, rfl⟩) h1 (not_or.mp h2).1 (not_or.mp h2).2
      · by_cases h2 : eA.2 = eB.1 ∨ eA.2 = eB.2
        · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, zero_add]
          exact hsingle_vert eA.2 eA.1 (Or.inr ⟨rfl, rfl⟩) h2 (not_or.mp h1).1 (not_or.mp h1).2
        · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, add_zero,
              show tensorAct (S.A (layerAliceQ lA 1) a) (1 : H_B →L[ℂ] H_B) (0 : StrongDual ℂ H_B →L[ℂ] H_A) = 0 by
                ext φ; simp [tensorAct],
              hsInner_zero_left, Complex.zero_re]

/-- **Part 5 (Arbitrary Tilts at `δ ≥ 1/2`: Unique Maximizer, Exact `M = 2` Criterion,
Correlation Uniqueness, and Uniform Robust Self-Testing).** -/
theorem theorem5_arbitrary_tilt_robust_selftesting_and_uniqueness
    (d : ℕ) (heven : Even d) (hd : 4 ≤ d)
    (u : Fin d → ℝ) (hu : ∀ k : Fin d, |u k| < 2) :
    ∃ (zStar : Fin d → ℝ) (K : ℝ) (pStar : Fin 3 → Fin 4 → Fin d → Fin d → ℝ),
      IsProbSimplex zStar ∧
      (∀ i : Fin d, 0 < zStar i) ∧
      (∀ z : Fin d → ℝ, IsProbSimplex z → objW u z ≤ objW u zStar) ∧
      (∀ z : Fin d → ℝ, IsProbSimplex z → objW u z = objW u zStar → z = zStar) ∧
      objW u zStar ≤ 2 ∧
      (objW u zStar = 2 ↔
        ∏ k : Fin d, (1 - 2 * u k / tiltJ (u k)) / (1 + 2 * u k / tiltJ (u k)) = 1) ∧
      (∀ (c : Fin d → ℝ), (∀ i, 0 < c i) → (∑ i, (c i) ^ 2 = 1) → (∃ i j, c i ≠ c j) →
        u = printedU c →
        objW u zStar < 2) ∧
      0 < K ∧
      (∀ (δ : ℝ), (1 / 2 : ℝ) ≤ δ →
        (∀ (H_A : Type uA) (H_B : Type uB)
          [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
          [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
          (S : QuantumStrategy d 2 H_A H_B),
          scoreF hd u δ S ≤ objW u zStar) ∧
        (∃ (H_A H_B : Type)
          (_ : NormedAddCommGroup H_A) (_ : InnerProductSpace ℂ H_A) (_ : CompleteSpace H_A)
          (_ : NormedAddCommGroup H_B) (_ : InnerProductSpace ℂ H_B) (_ : CompleteSpace H_B)
          (S : QuantumStrategy d 2 H_A H_B),
          scoreF hd u δ S = objW u zStar) ∧
        (∀ (H_A : Type uA) (H_B : Type uB)
          [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
          [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
          (S : QuantumStrategy d 2 H_A H_B),
          scoreF hd u δ S = objW u zStar →
          crossPenalty hd S = 0 ∧
          (∀ i : Fin d, stratMargA S i = zStar i) ∧
          (∀ x y a b, stratProb S x y a b = pStar x y a b)) ∧
        (∀ (H_A : Type uA) (H_B : Type uB)
          [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
          [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
          (S : QuantumStrategy d 2 H_A H_B),
          ∃ (H'_A : Type uA) (H'_B : Type uB)
            (_ : NormedAddCommGroup H'_A) (_ : InnerProductSpace ℂ H'_A) (_ : CompleteSpace H'_A)
            (_ : NormedAddCommGroup H'_B) (_ : InnerProductSpace ℂ H'_B) (_ : CompleteSpace H'_B)
            (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
            (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
            (ξ : StrongDual ℂ H'_B →L[ℂ] H'_A),
            IsUnitBipartiteState ξ ∧
            extractionError (fun i => Real.sqrt (zStar i)) S.psi V_A V_B ξ ≤
              K * Real.sqrt (objW u zStar - scoreF hd u δ S))) := by
  have hd0 : 0 < d := by omega
  obtain ⟨zStar, hzStar, hmax⟩ := exists_max_objW hd0 u
  have hpStar : ∀ i : Fin d, 0 < zStar i := max_objW_strict_pos hd hu hzStar hmax
  have huniq : ∀ z : Fin d → ℝ, IsProbSimplex z → objW u z = objW u zStar → z = zStar :=
    fun z hz heq => max_objW_unique hd hu hzStar hz hmax heq
  have hle2 : objW u zStar ≤ 2 := objW_le_two u hzStar
  have heq2_iff : objW u zStar = 2 ↔
      ∏ k : Fin d, (1 - 2 * u k / tiltJ (u k)) / (1 + 2 * u k / tiltJ (u k)) = 1 := by
    rw [← exists_simplex_objW_eq_two_iff hd0 hu]
    exact ⟨fun h => ⟨zStar, hzStar, h⟩, fun ⟨z, hz, hz2⟩ => le_antisymm hle2 (hz2 ▸ hmax z hz)⟩
  have hprinted_lt2 : ∀ (c : Fin d → ℝ), (∀ i, 0 < c i) → (∑ i, (c i) ^ 2 = 1) → (∃ i j, c i ≠ c j) →
      u = printedU c → objW u zStar < 2 := by
    intro c hc _ hnonconst hu_eq
    apply lt_of_le_of_ne hle2
    intro h2
    have hprod1 := heq2_iff.mp h2
    have hprod_lt := printedU_prod_lt_one hd0 hc hnonconst
    rw [← hu_eq] at hprod_lt
    linarith
  let edgeOf : Fin 2 → Fin d → Fin d := fun l w =>
    if w.val % 2 = l.val then w else ⟨(w.val + d - 1) % d, Nat.mod_lt _ hd0⟩
  let pStar : Fin 3 → Fin 4 → Fin d → Fin d → ℝ := fun x y a b =>
    let lB : Fin 2 := ⟨y.val / 2, by omega⟩
    let sB : Fin 2 := ⟨y.val % 2, Nat.mod_lt y.val Nat.zero_lt_two⟩
    if x.val = 0 then
      if edgeOf lB a = edgeOf lB b then pTableSame zStar (edgeOf lB a) 0 sB a b else 0
    else if x.val = lB.val + 1 then
      if edgeOf lB a = edgeOf lB b then pTableSame zStar (edgeOf lB a) 1 sB a b else 0
    else
      let lA : Fin 2 := ⟨x.val - 1, by omega⟩
      let eA := cycleEdge (edgeOf lA a)
      let eB := cycleEdge (edgeOf lB b)
      if eA.1 = eB.1 ∨ eA.1 = eB.2 then (1 / 2 : ℝ) * pTableSame zStar (edgeOf lB b) 0 sB eA.1 b
      else if eA.2 = eB.1 ∨ eA.2 = eB.2 then (1 / 2 : ℝ) * pTableSame zStar (edgeOf lB b) 0 sB eA.2 b
      else 0
  let K : ℝ := sec7GlobalConst u zStar
  have hK_pos : 0 < K := by
    obtain ⟨S_att, _, _⟩ := exists_strategy_scoreF_eq_objW heven hd u (1 / 2) hzStar hpStar
    have hC_nn : 0 ≤ ∑ k : Fin d, sec7EdgeConst u zStar k :=
      Finset.sum_nonneg fun k _ => le_of_lt (section7_edge_estimates heven hd hu hzStar hmax le_rfl S_att k).1
    dsimp only [K, sec7GlobalConst]
    have h1 : 0 ≤ 4 * ((d : ℝ) * ∑ k : Fin d, sec7EdgeConst u zStar k) := by positivity
    linarith [le_max_right (2 * (d : ℝ) * (1 / Real.sqrt sec6Kappa + 2 * ∑ k : Fin d, sec7EdgeConst u zStar k) +
      3 * ((d : ℝ) * ∑ k : Fin d, sec7EdgeConst u zStar k) + 1) (4 * ((d : ℝ) * ∑ k : Fin d, sec7EdgeConst u zStar k))]
  refine ⟨zStar, K, pStar, hzStar, hpStar, hmax, huniq, hle2, heq2_iff, hprinted_lt2, hK_pos, ?_⟩
  intro δ hδ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H_A H_B _ _ _ _ _ _ S
    have hmaster := section6_master_bound heven hd hu hzStar hmax hδ S
    have h1 : 0 ≤ sec6Kappa * crossPenalty hd S := mul_nonneg (le_of_lt sec6Kappa_pos) (crossPenalty_nonneg hd S)
    have h2 : 0 ≤ ∑ k : Fin d, (tiltJ (optEdgeTilt (zStar (cycleEdge k).1) (zStar (cycleEdge k).2)) /
        tiltJ (u k)) * edgeResidualSq S (fun j => optEdgeTilt (zStar (cycleEdge j).1) (zStar (cycleEdge j).2)) k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (le_of_lt (tiltJ_pos _)) (le_of_lt (tiltJ_pos _)))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _)
    linarith
  · obtain ⟨S, hS, _⟩ := exists_strategy_scoreF_eq_objW heven hd u δ hzStar hpStar
    exact ⟨EuclideanSpace ℂ (Fin d), EuclideanSpace ℂ (Fin d), inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, S, hS⟩
  · intro H_A H_B _ _ _ _ _ _ S hSeq
    exact section8_table_unique heven hd hu hzStar hmax hδ S hSeq
  · intro H_A H_B _ _ _ _ _ _ S
    obtain ⟨V_A, V_B, ξ, hξ, herr, _⟩ := section7_uniform_extraction heven hd hu hzStar hmax hδ S
    exact ⟨H_A, H_B, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, V_A, V_B, ξ, hξ, herr⟩

end Section8

end ColadangeloCHSHNoCross
