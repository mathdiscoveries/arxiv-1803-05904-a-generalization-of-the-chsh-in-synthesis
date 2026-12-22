/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Part5SOS

set_option autoImplicit false

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

universe uA uB

section Section7

variable {H_A : Type uA} {H_B : Type uB}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

set_option maxHeartbeats 1000000 in
/-- For two Alice reflections and paired Bob projections, the real expectation
of the tilted deficit is the scaled sum of four squared residual norms. -/
lemma completed_residual_identity (Zhat Xhat : H_A →L[ℂ] H_A)
    (Uhat Vhat : H_B →L[ℂ] H_B) (a : ℝ) (v : StrongDual ℂ H_B →L[ℂ] H_A)
    (hv_hs : IsHilbertSchmidt v)
    (hZsa : ContinuousLinearMap.adjoint Zhat = Zhat) (hZ2 : Zhat * Zhat = 1)
    (hXsa : ContinuousLinearMap.adjoint Xhat = Xhat) (hX2 : Xhat * Xhat = 1)
    (Bhat : Fin 2 → Fin 2 → (H_B →L[ℂ] H_B))
    (hBhat_props : ∀ s b : Fin 2, ContinuousLinearMap.adjoint (Bhat s b) = Bhat s b ∧
      Bhat s b * Bhat s b = Bhat s b ∧ ‖Bhat s b‖ ≤ 1)
    (hsum : ∀ s, Bhat s 0 + Bhat s 1 = 1)
    (hdiff : ∀ s, Bhat s 0 - Bhat s 1 = if s.val = 0 then Uhat else Vhat) :
    (hsInner v (bpR Zhat Xhat Uhat Vhat a v)).re =
      tiltJ a * ∑ s : Fin 2, ∑ b : Fin 2,
        hsNormSq (tensorAct (sec6ResidualOp Zhat Xhat a s b) (Bhat s b) v) := by
  set J := tiltJ a
  have hJpos : 0 < J := tiltJ_pos a
  have hJ2 : J ^ 2 = 8 + 2 * a ^ 2 := tiltJ_sq a
  set Sop := Uhat + Vhat
  set Dop := Uhat - Vhat
  set w := 1 / J
  set lam := a / (2 * J)
  set μ := w ^ 2 - lam ^ 2
  have h2wl : 2 * (w ^ 2 + lam ^ 2) = 1 / 4 := by
    dsimp only [w, lam]; field_simp [ne_of_gt hJpos]; nlinarith [hJ2]
  let Yhat : Fin 2 → (H_A →L[ℂ] H_A) := fun s =>
    let zv : ℝ := if s.val = 0 then 1 else -1
    ((1 / 2 : ℝ) : ℂ) • 1 + (zv : ℂ) • ((lam : ℂ) • Xhat + (μ : ℂ) • (Zhat * Xhat + Xhat * Zhat))
  have hR2_id : ∀ s b : Fin 2,
      let zv : ℝ := if s.val = 0 then 1 else -1
      let bv : ℝ := if b.val = 0 then 1 else -1
      sec6ResidualOp Zhat Xhat a s b * sec6ResidualOp Zhat Xhat a s b =
        Yhat s - (lam : ℂ) • Zhat - ((bv * w : ℝ) : ℂ) • (Zhat + (zv : ℂ) • Xhat) := by
    intro s b zv bv
    have hbv2 : bv ^ 2 = 1 := by dsimp only [bv]; split_ifs <;> norm_num
    have hzv2 : zv ^ 2 = 1 := by dsimp only [zv]; split_ifs <;> norm_num
    unfold sec6ResidualOp Yhat
    change (((1 / 2 : ℝ) : ℂ) • 1 - ((lam + bv * w : ℝ) : ℂ) • Zhat -
        ((zv * (bv * w - lam) : ℝ) : ℂ) • Xhat) *
      (((1 / 2 : ℝ) : ℂ) • 1 - ((lam + bv * w : ℝ) : ℂ) • Zhat -
        ((zv * (bv * w - lam) : ℝ) : ℂ) • Xhat) =
      ((1 / 2 : ℝ) : ℂ) • 1 + (zv : ℂ) • ((lam : ℂ) • Xhat + (μ : ℂ) • (Zhat * Xhat + Xhat * Zhat)) -
        (lam : ℂ) • Zhat - ((bv * w : ℝ) : ℂ) • (Zhat + (zv : ℂ) • Xhat)
    let p := lam + bv * w
    let q := zv * (bv * w - lam)
    have hc : 1 / 2 * (1 / 2) + p * p + q * q = 1 / 2 := by
      have hq : q ^ 2 = (bv * w - lam) ^ 2 := by
        dsimp only [q]; rw [mul_pow, hzv2, one_mul]
      dsimp only [p]
      rw [← sq q, hq]
      linear_combination h2wl + 2 * w ^ 2 * hbv2
    have hpq : p * q = zv * μ := by
      dsimp only [p, q, μ]
      linear_combination zv * w ^ 2 * hbv2
    calc
      _ = (((1 / 2 * (1 / 2) + p * p + q * q : ℝ) : ℂ) • (1 : H_A →L[ℂ] H_A) -
            (p : ℂ) • Zhat - (q : ℂ) • Xhat +
            ((p * q : ℝ) : ℂ) • (Zhat * Xhat + Xhat * Zhat)) := by
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hZ2, hX2]
          ext x
          simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, p, q]
          push_cast
          module
      _ = _ := by
          rw [hc, hpq]
          ext x
          simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, p, q]
          push_cast
          module
  have hterm : ∀ s b : Fin 2,
      hsNormSq (tensorAct (sec6ResidualOp Zhat Xhat a s b) (Bhat s b) v) =
      (hsInner v (tensorAct (Yhat s - (lam : ℂ) • Zhat -
        (((if b.val = 0 then (1 : ℝ) else -1) * w : ℝ) : ℂ) • (Zhat + ((if s.val = 0 then (1 : ℝ) else -1) : ℂ) • Xhat))
        (Bhat s b) v)).re := by
    intro s b
    have hRsa : ContinuousLinearMap.adjoint (sec6ResidualOp Zhat Xhat a s b) = sec6ResidualOp Zhat Xhat a s b := by
      unfold sec6ResidualOp
      simp only [map_sub, map_smulₛₗ, Complex.conj_ofReal, adjoint_one_eq, hZsa, hXsa]
    have h1 := hsInner_tensorAct (sec6ResidualOp Zhat Xhat a s b) (Bhat s b)
      (isHilbertSchmidt_tensorAct (sec6ResidualOp Zhat Xhat a s b) (Bhat s b) hv_hs) hv_hs
    rw [hsInner_self, ← tensorAct_mul, hRsa, (hBhat_props s b).1,
        hR2_id s b, (hBhat_props s b).2.1, ← hsInner_conj_symm] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.conj_re, Complex.ofReal_re] at h2
    by_cases hs : s.val = 0 <;> simpa [hs] using h2
  simp_rw [hterm]
  -- Sum the two outcomes before summing the two measurement settings.
  have hsum_b : ∀ s : Fin 2,
      (hsInner v (tensorAct (Yhat s - (lam : ℂ) • Zhat - ((1 * w : ℝ) : ℂ) • (Zhat + ((if s.val = 0 then (1 : ℝ) else -1) : ℂ) • Xhat))
          (Bhat s 0) v)).re +
      (hsInner v (tensorAct (Yhat s - (lam : ℂ) • Zhat - (((-1 : ℝ) * w : ℝ) : ℂ) • (Zhat + ((if s.val = 0 then (1 : ℝ) else -1) : ℂ) • Xhat))
          (Bhat s 1) v)).re =
      (hsInner v (tensorAct (Yhat s - (lam : ℂ) • Zhat) 1 v)).re -
      w * (hsInner v (tensorAct (Zhat + ((if s.val = 0 then (1 : ℝ) else -1) : ℂ) • Xhat)
            (if s.val = 0 then Uhat else Vhat) v)).re := by
    intro s
    have hBadd := hsum s
    have hBsub := hdiff s
    have hlin : ∀ (A₁ A₂ : H_A →L[ℂ] H_A) (B : H_B →L[ℂ] H_B) (c : ℝ),
        (hsInner v (tensorAct (A₁ - (c : ℂ) • A₂) B v)).re =
          (hsInner v (tensorAct A₁ B v)).re - c * (hsInner v (tensorAct A₂ B v)).re := fun A₁ A₂ B c => by
      have h1 : tensorAct (A₁ - (c : ℂ) • A₂) B v = tensorAct A₁ B v - (c : ℂ) • tensorAct A₂ B v := by
        ext φ; simp [tensorAct]
      rw [h1, hsInner_sub_right hv_hs (isHilbertSchmidt_tensorAct _ _ hv_hs)
          (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs)),
          hsInner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
    have hadd : (hsInner v (tensorAct (Yhat s - (lam : ℂ) • Zhat) (Bhat s 0) v)).re +
        (hsInner v (tensorAct (Yhat s - (lam : ℂ) • Zhat) (Bhat s 1) v)).re =
        (hsInner v (tensorAct (Yhat s - (lam : ℂ) • Zhat) 1 v)).re := by
      rw [← Complex.add_re,
        ← hsInner_add_right hv_hs (isHilbertSchmidt_tensorAct _ _ hv_hs) (isHilbertSchmidt_tensorAct _ _ hv_hs),
        ← tensorAct_add_right, hBadd]
    have hsubB : (hsInner v (tensorAct (Zhat + ((if s.val = 0 then (1 : ℝ) else -1) : ℂ) • Xhat) (Bhat s 0) v)).re -
        (hsInner v (tensorAct (Zhat + ((if s.val = 0 then (1 : ℝ) else -1) : ℂ) • Xhat) (Bhat s 1) v)).re =
        (hsInner v (tensorAct (Zhat + ((if s.val = 0 then (1 : ℝ) else -1) : ℂ) • Xhat)
          (if s.val = 0 then Uhat else Vhat) v)).re := by
      rw [← hBsub, ← Complex.sub_re, ← hsInner_sub_right hv_hs (isHilbertSchmidt_tensorAct _ _ hv_hs)
        (isHilbertSchmidt_tensorAct _ _ hv_hs)]
      congr 2; ext φ; simp [tensorAct]
    rw [hlin _ _ _ (1 * w), hlin _ _ _ (-1 * w), ← hadd, ← hsubB]
    ring
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 := hsum_b 0
  have h1 := hsum_b 1
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at h0 h1 ⊢
  rw [h0, h1]
  have hYsum : (Yhat 0 - (lam : ℂ) • Zhat) + (Yhat 1 - (lam : ℂ) • Zhat) =
      1 - ((2 * lam : ℝ) : ℂ) • Zhat := by
    unfold Yhat; simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    ext x
    simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]
    push_cast
    module
  have hUV_comb :
      (hsInner v (tensorAct (Zhat + ((1 : ℝ) : ℂ) • Xhat) Uhat v)).re +
      (hsInner v (tensorAct (Zhat + ((-1 : ℝ) : ℂ) • Xhat) Vhat v)).re =
      (hsInner v (tensorAct Zhat Sop v)).re + (hsInner v (tensorAct Xhat Dop v)).re := by
    have h1 : tensorAct (Zhat + ((1 : ℝ) : ℂ) • Xhat) Uhat v =
        tensorAct Zhat Uhat v + tensorAct Xhat Uhat v := by
      rw [Complex.ofReal_one, one_smul, tensorAct_add_left]
    have h2 : tensorAct (Zhat + ((-1 : ℝ) : ℂ) • Xhat) Vhat v =
        tensorAct Zhat Vhat v - tensorAct Xhat Vhat v := by
      ext φ; simp [tensorAct, sub_eq_add_neg]
    have h3 : tensorAct Zhat Sop v = tensorAct Zhat Uhat v + tensorAct Zhat Vhat v := by
      dsimp only [Sop]; rw [tensorAct_add_right]
    have h4 : tensorAct Xhat Dop v = tensorAct Xhat Uhat v - tensorAct Xhat Vhat v := by
      dsimp only [Dop]; ext φ; simp [tensorAct]
    rw [h1, h2, h3, h4,
        hsInner_add_right hv_hs (isHilbertSchmidt_tensorAct _ _ hv_hs) (isHilbertSchmidt_tensorAct _ _ hv_hs),
        hsInner_sub_right hv_hs (isHilbertSchmidt_tensorAct _ _ hv_hs) (isHilbertSchmidt_tensorAct _ _ hv_hs),
        hsInner_add_right hv_hs (isHilbertSchmidt_tensorAct _ _ hv_hs) (isHilbertSchmidt_tensorAct _ _ hv_hs),
        hsInner_sub_right hv_hs (isHilbertSchmidt_tensorAct _ _ hv_hs) (isHilbertSchmidt_tensorAct _ _ hv_hs),
        Complex.add_re, Complex.sub_re, Complex.add_re, Complex.sub_re]
    ring
  have hfirst : (hsInner v (tensorAct (Yhat 0 - (lam : ℂ) • Zhat) 1 v)).re +
      (hsInner v (tensorAct (Yhat 1 - (lam : ℂ) • Zhat) 1 v)).re =
      hsNormSq v - (2 * lam) * (hsInner v (tensorAct Zhat (1 : H_B →L[ℂ] H_B) v)).re := by
    rw [← Complex.add_re, ← hsInner_add_right hv_hs (isHilbertSchmidt_tensorAct _ _ hv_hs)
        (isHilbertSchmidt_tensorAct _ _ hv_hs), ← tensorAct_add_left, hYsum]
    have h1 : tensorAct (1 - ((2 * lam : ℝ) : ℂ) • Zhat) 1 v =
        v - ((2 * lam : ℝ) : ℂ) • tensorAct Zhat (1 : H_B →L[ℂ] H_B) v := by
      have hsub (A B : H_A →L[ℂ] H_A) :
          tensorAct (A - B) (1 : H_B →L[ℂ] H_B) v =
            tensorAct A (1 : H_B →L[ℂ] H_B) v - tensorAct B (1 : H_B →L[ℂ] H_B) v := by
        ext φ; simp [tensorAct]
      rw [hsub, tensorAct_one_one, tensorAct_smul_left]
    rw [h1, hsInner_sub_right hv_hs hv_hs (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs)),
        hsInner_self, hsInner_smul_right, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hbpR_re : (hsInner v (bpR Zhat Xhat Uhat Vhat a v)).re =
      J * hsNormSq v - a * (hsInner v (tensorAct Zhat (1 : H_B →L[ℂ] H_B) v)).re -
      (hsInner v (tensorAct Zhat Sop v)).re - (hsInner v (tensorAct Xhat Dop v)).re := by
    unfold bpR
    rw [hsInner_sub_right hv_hs (isHilbertSchmidt_sub (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ hv_hs)
          (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs))) (isHilbertSchmidt_tensorAct _ _ hv_hs))
          (isHilbertSchmidt_tensorAct _ _ hv_hs),
        hsInner_sub_right hv_hs (isHilbertSchmidt_sub (isHilbertSchmidt_smul _ hv_hs)
          (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs))) (isHilbertSchmidt_tensorAct _ _ hv_hs),
        hsInner_sub_right hv_hs (isHilbertSchmidt_smul _ hv_hs) (isHilbertSchmidt_smul _ (isHilbertSchmidt_tensorAct _ _ hv_hs)),
        hsInner_smul_right, hsInner_smul_right, hsInner_self]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    all_goals rfl
  rw [hbpR_re]
  have hJ2lam : J * (2 * lam) = a := by dsimp only [lam]; field_simp [ne_of_gt hJpos]
  have hJw : J * w = 1 := by dsimp only [w]; field_simp [ne_of_gt hJpos]
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at hUV_comb ⊢
  linear_combination -J * hfirst + J * w * hUV_comb +
    (hsInner v (tensorAct Zhat (1 : H_B →L[ℂ] H_B) v)).re * hJ2lam +
    ((hsInner v (tensorAct Zhat Sop v)).re + (hsInner v (tensorAct Xhat Dop v)).re) * hJw

end Section7

end ColadangeloCHSHNoCross
