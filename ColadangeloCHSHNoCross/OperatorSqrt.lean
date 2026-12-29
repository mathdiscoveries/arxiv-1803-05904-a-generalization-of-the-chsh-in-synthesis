/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.HilbertTensor
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit false

/-!
# Elementary Banach-Algebra Operator Square Root, Sign, and Spectral Projection (`OperatorSqrt.lean`)

Constructs the positive square root `sqrtOp T` of any bounded positive self-adjoint
operator `T : H →L[ℂ] H` via the monotone fixed-point iteration
`p_{n+1}(t) = (t + p_n(t)²) / 2` (norm-convergent without Borel functional calculus or
weak topology), and derives:
- `absOp S := sqrtOp (S * S)`
- `posProj S` (orthogonal projection onto `closure (range (absOp S + S))`)
- `signOp S := 2 • posProj S - 1`
together with the exact commutator, reflection, and Section-7 spectral distance bounds.
-/

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

/-! ### 1. Positive-Coefficient Real Polynomials and Operator Evaluation -/

def polyAdd : List ℝ → List ℝ → List ℝ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (c : ℝ) : List ℝ → List ℝ
  | [] => []
  | a :: p => (c * a) :: polyScale c p

def polyMul : List ℝ → List ℝ → List ℝ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

private def polyNonneg (p : List ℝ) : Prop :=
  ∀ c ∈ p, 0 ≤ c

private def evalReal : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: p, t => a + t * evalReal p t

def evalOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    List ℝ → (H →L[ℂ] H) → (H →L[ℂ] H)
  | [], _ => 0
  | a :: p, X => (a : ℂ) • (1 : H →L[ℂ] H) + X * evalOp p X

private lemma polyNonneg_add {p q : List ℝ} (hp : polyNonneg p) (hq : polyNonneg q) :
    polyNonneg (polyAdd p q) := by
  induction p generalizing q with
  | nil => exact hq
  | cons a p ih =>
    cases q with
    | nil => exact hp
    | cons b q =>
      intro c hc
      simp only [polyAdd, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact add_nonneg (hp a (by simp)) (hq b (by simp))
      · exact ih (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx])) c hc

private lemma polyNonneg_scale {c : ℝ} (hc : 0 ≤ c) {p : List ℝ} (hp : polyNonneg p) :
    polyNonneg (polyScale c p) := by
  induction p with
  | nil => intro _ h; cases h
  | cons a p ih =>
    intro x hx
    simp only [polyScale, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact mul_nonneg hc (hp a (by simp))
    · exact ih (fun y hy => hp y (by simp [hy])) x hx

private lemma polyNonneg_mul {p q : List ℝ} (hp : polyNonneg p) (hq : polyNonneg q) :
    polyNonneg (polyMul p q) := by
  induction p with
  | nil => intro _ h; cases h
  | cons a p ih =>
    apply polyNonneg_add (polyNonneg_scale (hp a (by simp)) hq)
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · exact ih (fun y hy => hp y (by simp [hy])) x hx

private lemma evalReal_add (p q : List ℝ) (t : ℝ) :
    evalReal (polyAdd p q) t = evalReal p t + evalReal q t := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalReal]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, evalReal]
    | cons b q => simp only [polyAdd, evalReal, ih]; ring

private lemma evalReal_scale (c : ℝ) (p : List ℝ) (t : ℝ) :
    evalReal (polyScale c p) t = c * evalReal p t := by
  induction p with
  | nil => simp [polyScale, evalReal]
  | cons a p ih => simp only [polyScale, evalReal, ih]; ring

private lemma evalReal_mul (p q : List ℝ) (t : ℝ) :
    evalReal (polyMul p q) t = evalReal p t * evalReal q t := by
  induction p with
  | nil => simp [polyMul, evalReal]
  | cons a p ih =>
    simp only [polyMul, evalReal_add, evalReal_scale, evalReal, ih]
    ring

section OpPoly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma evalOp_add (p q : List ℝ) (X : H →L[ℂ] H) :
    evalOp (polyAdd p q) X = evalOp p X + evalOp q X := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalOp]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, evalOp]
    | cons b q =>
      simp only [polyAdd, evalOp, ih, Complex.ofReal_add, add_smul, mul_add]
      abel

private lemma evalOp_scale (c : ℝ) (p : List ℝ) (X : H →L[ℂ] H) :
    evalOp (polyScale c p) X = (c : ℂ) • evalOp p X := by
  induction p with
  | nil => simp [polyScale, evalOp]
  | cons a p ih =>
    simp only [polyScale, evalOp, ih, Complex.ofReal_mul, smul_add, mul_smul, mul_smul_comm]

private lemma evalOp_comm_self (p : List ℝ) (X : H →L[ℂ] H) :
    X * evalOp p X = evalOp p X * X := by
  induction p with
  | nil => simp [evalOp]
  | cons a p ih =>
    simp only [evalOp, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [ih, ← mul_assoc, ih]

private lemma evalOp_mul (p q : List ℝ) (X : H →L[ℂ] H) :
    evalOp (polyMul p q) X = evalOp p X * evalOp q X := by
  induction p with
  | nil => simp [polyMul, evalOp]
  | cons a p ih =>
    simp only [polyMul, evalOp_add, evalOp_scale, evalOp, Complex.ofReal_zero, zero_smul, zero_add,
      ih, add_mul, smul_mul_assoc, one_mul, mul_assoc]

private lemma evalOp_comm {C X : H →L[ℂ] H} (hCX : C * X = X * C) (p : List ℝ) :
    C * evalOp p X = evalOp p X * C := by
  induction p with
  | nil => simp [evalOp]
  | cons a p ih =>
    simp only [evalOp, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [← mul_assoc, hCX, mul_assoc, ih, ← mul_assoc]

lemma adjoint_one_eq :
    ContinuousLinearMap.adjoint (1 : H →L[ℂ] H) = 1 := by
  ext x; apply ext_inner_left ℂ; intro y
  simp [ContinuousLinearMap.adjoint_inner_right]

lemma adjoint_mul_eq (A B : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (A * B) =
      ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A := by
  ext x; apply ext_inner_left ℂ; intro y
  simp [ContinuousLinearMap.adjoint_inner_right]

private lemma evalOp_adjoint {X : H →L[ℂ] H} (hX : ContinuousLinearMap.adjoint X = X) (p : List ℝ) :
    ContinuousLinearMap.adjoint (evalOp p X) = evalOp p X := by
  induction p with
  | nil => simp [evalOp]
  | cons a p ih =>
    simp only [evalOp, map_add, map_smulₛₗ, Complex.conj_ofReal, adjoint_one_eq,
      adjoint_mul_eq, ih, hX, evalOp_comm_self]

private lemma norm_evalOp_le {p : List ℝ} (hp : polyNonneg p) {X : H →L[ℂ] H} (hX : ‖X‖ ≤ 1) :
    ‖evalOp p X‖ ≤ evalReal p 1 := by
  induction p with
  | nil => simp [evalOp, evalReal]
  | cons a p ih =>
    have ha : 0 ≤ a := hp a (by simp)
    have hp' : polyNonneg p := fun x hx => hp x (by simp [hx])
    have h1 : ‖(a : ℂ) • (1 : H →L[ℂ] H)‖ ≤ a := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
      exact mul_le_of_le_one_right ha ContinuousLinearMap.norm_id_le
    have h2 : ‖X * evalOp p X‖ ≤ evalReal p 1 := by
      calc ‖X * evalOp p X‖ ≤ ‖X‖ * ‖evalOp p X‖ := ContinuousLinearMap.opNorm_comp_le X _
        _ ≤ 1 * evalReal p 1 := mul_le_mul hX (ih hp') (norm_nonneg _) zero_le_one
        _ = evalReal p 1 := one_mul _
    simp only [evalOp, evalReal, one_mul]
    exact le_trans (norm_add_le _ _) (add_le_add h1 h2)

end OpPoly

/-! ### 2. Monotone Fixed-Point Polynomial Sequence `p_{n+1}(t) = (t + p_n(t)²) / 2` -/

def pList : ℕ → List ℝ
  | 0 => []
  | n + 1 => polyScale (1 / 2) (polyAdd [0, 1] (polyMul (pList n) (pList n)))

private def dList : ℕ → List ℝ
  | 0 => [0, 1 / 2]
  | n + 1 => polyScale (1 / 2) (polyMul (polyAdd (pList (n + 1)) (pList n)) (dList n))

private lemma polyNonneg_pList (n : ℕ) : polyNonneg (pList n) := by
  induction n with
  | zero => intro _ h; cases h
  | succ n ih =>
    apply polyNonneg_scale (by norm_num)
    apply polyNonneg_add
    · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> norm_num
    · exact polyNonneg_mul ih ih

private lemma polyNonneg_dList (n : ℕ) : polyNonneg (dList n) := by
  induction n with
  | zero =>
    intro c hc; simp only [dList, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num
  | succ n ih =>
    apply polyNonneg_scale (by norm_num)
    exact polyNonneg_mul (polyNonneg_add (polyNonneg_pList (n + 1)) (polyNonneg_pList n)) ih

private lemma evalReal_pList_zero : evalReal (pList 0) 1 = 0 := rfl

private lemma evalReal_pList_succ (n : ℕ) :
    evalReal (pList (n + 1)) 1 = (1 + (evalReal (pList n) 1) ^ 2) / 2 := by
  simp only [pList, evalReal_scale, evalReal_add, evalReal_mul, evalReal]
  ring

private lemma evalReal_dList (n : ℕ) :
    evalReal (dList n) 1 = evalReal (pList (n + 1)) 1 - evalReal (pList n) 1 := by
  induction n with
  | zero => simp [dList, pList, evalReal, evalReal_scale, evalReal_add, evalReal_mul]
  | succ n ih =>
    simp only [dList, evalReal_scale, evalReal_mul, evalReal_add, ih, evalReal_pList_succ]
    ring

private lemma evalReal_pList_bounds (n : ℕ) :
    0 ≤ evalReal (pList n) 1 ∧ evalReal (pList n) 1 ≤ 1 := by
  induction n with
  | zero => simp [evalReal_pList_zero]
  | succ n ih =>
    rw [evalReal_pList_succ]
    constructor <;> nlinarith [ih.1, ih.2]

private lemma evalReal_pList_mono : Monotone (fun n => evalReal (pList n) 1) := by
  apply monotone_nat_of_le_succ
  intro n
  have hnn : 0 ≤ evalReal (dList n) 1 := by
    have h := polyNonneg_dList n
    have hgen : ∀ l : List ℝ, polyNonneg l → 0 ≤ evalReal l 1 := by
      intro l hl
      induction l with
      | nil => simp [evalReal]
      | cons a l ihl =>
        simp only [evalReal, one_mul]
        exact add_nonneg (hl a (by simp)) (ihl fun x hx => hl x (by simp [hx]))
    exact hgen _ h
  rw [evalReal_dList] at hnn
  linarith

private lemma evalOp_dList {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : H →L[ℂ] H) (n : ℕ) :
    evalOp (dList n) X = evalOp (pList (n + 1)) X - evalOp (pList n) X := by
  induction n with
  | zero =>
    simp only [dList, pList, evalOp, evalOp_scale, evalOp_add, evalOp_mul, Complex.ofReal_zero,
      zero_smul, zero_add, mul_zero, add_zero, Complex.ofReal_one, one_smul, mul_one, sub_zero]
    rw [mul_smul_comm, mul_one]
  | succ n ih =>
    simp only [dList, evalOp_scale, evalOp_mul, evalOp_add, ih]
    have hcomm : evalOp (pList (n + 1)) X * evalOp (pList n) X =
        evalOp (pList n) X * evalOp (pList (n + 1)) X := by
      have hcomm_aux : ∀ p q : List ℝ, evalOp p X * evalOp q X = evalOp q X * evalOp p X := by
        intro p q
        induction p with
        | nil => simp [evalOp]
        | cons a p ihp =>
          simp only [evalOp, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          rw [mul_assoc, ihp, ← mul_assoc, evalOp_comm_self, mul_assoc]
      exact hcomm_aux _ _
    have hdiff : (evalOp (pList (n + 1)) X + evalOp (pList n) X) *
        (evalOp (pList (n + 1)) X - evalOp (pList n) X) =
        evalOp (pList (n + 1)) X * evalOp (pList (n + 1)) X -
        evalOp (pList n) X * evalOp (pList n) X := by
      rw [add_mul, mul_sub, mul_sub, hcomm]; abel
    have hstep1 : evalOp (pList (n + 2)) X =
        ((1 / 2 : ℝ) : ℂ) • (X + evalOp (pList (n + 1)) X * evalOp (pList (n + 1)) X) := by
      simp only [pList, evalOp_scale, evalOp_add, evalOp_mul, evalOp, Complex.ofReal_zero,
        zero_smul, zero_add, Complex.ofReal_one, one_smul, mul_zero, add_zero, mul_one]
    have hstep2 : evalOp (pList (n + 1)) X =
        ((1 / 2 : ℝ) : ℂ) • (X + evalOp (pList n) X * evalOp (pList n) X) := by
      simp only [pList, evalOp_scale, evalOp_add, evalOp_mul, evalOp, Complex.ofReal_zero,
        zero_smul, zero_add, Complex.ofReal_one, one_smul, mul_zero, add_zero, mul_one]
    rw [hdiff, hstep1, hstep2, ← smul_sub]
    congr 1; abel

/-! ### 3. Self-Adjoint Numerical Radius Bound and `sqrtOp` -/

section SelfAdjointBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma inner_self_re_eq_norm_sq (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, sq, sq]; simp

/-- If `M ≥ 0`, `A` is self-adjoint and `|⟪x, A x⟫.re| ≤ M * ‖x‖²` for all `x`, then `‖A‖ ≤ M`. -/
lemma opNorm_le_of_selfAdjoint_quad {A : H →L[ℂ] H}
    (hAsa : ContinuousLinearMap.adjoint A = A) {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ x : H, |(⟪x, A x⟫_ℂ).re| ≤ M * ‖x‖ ^ 2) : ‖A‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  by_cases hAx : A x = 0
  · rw [hAx, norm_zero]; positivity
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero, mul_zero]
  set y : H := ((‖x‖ / ‖A x‖ : ℝ) : ℂ) • A x
  have hy_norm : ‖y‖ = ‖x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (norm_nonneg x) (norm_nonneg (A x)))]
    exact div_mul_cancel₀ (‖x‖) (norm_ne_zero_iff.mpr hAx)
  have hinner_xy : (⟪y, A x⟫_ℂ).re = ‖x‖ * ‖A x‖ := by
    simp only [y, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, inner_self_re_eq_norm_sq]
    have hne : ‖A x‖ ≠ 0 := norm_ne_zero_iff.mpr hAx
    field_simp [hne]
  have hpol : 4 * (⟪y, A x⟫_ℂ).re =
      (⟪x + y, A (x + y)⟫_ℂ).re - (⟪x - y, A (x - y)⟫_ℂ).re := by
    have hsym : (⟪x, A y⟫_ℂ).re = (⟪y, A x⟫_ℂ).re := by
      have : ⟪x, A y⟫_ℂ = starRingEnd ℂ ⟪y, A x⟫_ℂ := by
        rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hAsa]
      rw [this, Complex.conj_re]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      Complex.add_re, Complex.sub_re, hsym]
    ring
  have h1 := (abs_le.mp (hquad (x + y))).2
  have h2 := (abs_le.mp (hquad (x - y))).1
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have hp := parallelogram_law_with_norm (𝕜 := ℂ) x y
    nlinarith
  have h4 : 4 * (‖x‖ * ‖A x‖) ≤ 4 * (M * ‖x‖ ^ 2) := by
    have hsum : (⟪x + y, A (x + y)⟫_ℂ).re - (⟪x - y, A (x - y)⟫_ℂ).re ≤
        M * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by linarith
    rw [hpar, hy_norm] at hsum
    linarith [hinner_xy, hpol]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmul : ‖x‖ * ‖A x‖ ≤ ‖x‖ * (M * ‖x‖) := by linarith
  exact le_of_mul_le_mul_left hmul hxpos

/-- If `T` is self-adjoint, positive, and `‖T‖ ≤ 1`, then `‖1 - T‖ ≤ 1`. -/
lemma norm_one_sub_le_one_of_pos {T : H →L[ℂ] H}
    (hTsa : ContinuousLinearMap.adjoint T = T)
    (hTpos : ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re)
    (hTle : ‖T‖ ≤ 1) : ‖(1 : H →L[ℂ] H) - T‖ ≤ 1 := by
  apply opNorm_le_of_selfAdjoint_quad (by simp [map_sub, adjoint_one_eq, hTsa]) zero_le_one
  intro x
  have h1 : (⟪x, ((1 : H →L[ℂ] H) - T) x⟫_ℂ).re = ‖x‖ ^ 2 - (⟪x, T x⟫_ℂ).re := by
    simp only [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re,
      inner_self_re_eq_norm_sq]
  have h2 : (⟪x, T x⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
    calc (⟪x, T x⟫_ℂ).re ≤ ‖⟪x, T x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm (𝕜 := ℂ) x (T x)
      _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x)
      _ ≤ ‖x‖ * (1 * ‖x‖) := by gcongr
      _ = ‖x‖ ^ 2 := by ring
  rw [h1, abs_le, one_mul]
  constructor <;> linarith [hTpos x, sq_nonneg ‖x‖]

private lemma cauchySeq_evalOp_pList {X : H →L[ℂ] H} (hX : ‖X‖ ≤ 1) :
    CauchySeq (fun n => evalOp (pList n) X) := by
  have hcauchy_real : CauchySeq (fun n => evalReal (pList n) 1) :=
    (tendsto_atTop_ciSup evalReal_pList_mono
      ⟨1, fun _ ⟨_, hn⟩ => hn ▸ (evalReal_pList_bounds _).2⟩).cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy_real ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hcauchy_real ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  have hbound : ∀ a b, a ≤ b →
      dist (evalOp (pList b) X) (evalOp (pList a) X) ≤
        evalReal (pList b) 1 - evalReal (pList a) 1 := by
    intro a b hab
    rw [dist_eq_norm]
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      have htri : ‖evalOp (pList (k + 1)) X - evalOp (pList a) X‖ ≤
          ‖evalOp (pList (k + 1)) X - evalOp (pList k) X‖ +
          ‖evalOp (pList k) X - evalOp (pList a) X‖ := by
        have hsp : evalOp (pList (k + 1)) X - evalOp (pList a) X =
            (evalOp (pList (k + 1)) X - evalOp (pList k) X) +
            (evalOp (pList k) X - evalOp (pList a) X) := by abel
        rw [hsp]; exact norm_add_le _ _
      have hstep : ‖evalOp (pList (k + 1)) X - evalOp (pList k) X‖ ≤
          evalReal (pList (k + 1)) 1 - evalReal (pList k) 1 := by
        rw [← evalOp_dList X k, ← evalReal_dList k]
        exact norm_evalOp_le (polyNonneg_dList k) hX
      linarith
  rcases le_total m n with hmn | hnm
  · rw [dist_comm]
    have h1 := hbound m n hmn
    have h2 := hN n hn m hm
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (evalReal_pList_mono hmn))] at h2
    linarith
  · have h1 := hbound n m hnm
    have h2 := hN m hm n hn
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (evalReal_pList_mono hnm))] at h2
    linarith

open scoped Classical in
/-- Auxiliary fixed-point limit `Z = lim_n evalOp (pList n) X` for `‖X‖ ≤ 1`. -/
def sqrtSubLimit (X : H →L[ℂ] H) : H →L[ℂ] H :=
  if h : ∃ Z, Filter.Tendsto (fun n => evalOp (pList n) X) Filter.atTop (nhds Z) then
    Classical.choose h
  else 0

private lemma tendsto_evalOp_pList {X : H →L[ℂ] H} (hX : ‖X‖ ≤ 1) :
    Filter.Tendsto (fun n => evalOp (pList n) X) Filter.atTop (nhds (sqrtSubLimit X)) := by
  have hex : ∃ Z, Filter.Tendsto (fun n => evalOp (pList n) X) Filter.atTop (nhds Z) :=
    cauchySeq_tendsto_of_complete (cauchySeq_evalOp_pList hX)
  have heq : sqrtSubLimit X = Classical.choose hex := by
    simp only [sqrtSubLimit, hex, ↓reduceDIte]
  rw [heq]
  exact Classical.choose_spec hex

private lemma sqrtSubLimit_eq_fixed {X : H →L[ℂ] H} (hX : ‖X‖ ≤ 1) :
    sqrtSubLimit X = ((1 / 2 : ℝ) : ℂ) • (X + sqrtSubLimit X * sqrtSubLimit X) := by
  have ht := tendsto_evalOp_pList hX
  have ht_succ : Filter.Tendsto (fun n => evalOp (pList (n + 1)) X) Filter.atTop
      (nhds (sqrtSubLimit X)) := ht.comp (Filter.tendsto_add_atTop_nat 1)
  have ht_rhs : Filter.Tendsto (fun n => ((1 / 2 : ℝ) : ℂ) • (X + evalOp (pList n) X * evalOp (pList n) X))
      Filter.atTop (nhds (((1 / 2 : ℝ) : ℂ) • (X + sqrtSubLimit X * sqrtSubLimit X))) := by
    have hmul : Filter.Tendsto (fun n => evalOp (pList n) X * evalOp (pList n) X) Filter.atTop
        (nhds (sqrtSubLimit X * sqrtSubLimit X)) := ht.mul ht
    exact (tendsto_const_nhds.add hmul).const_smul _
  have hfun : (fun n => evalOp (pList (n + 1)) X) =
      (fun n => ((1 / 2 : ℝ) : ℂ) • (X + evalOp (pList n) X * evalOp (pList n) X)) := by
    ext n
    simp only [pList, evalOp_scale, evalOp_add, evalOp_mul, evalOp, Complex.ofReal_zero,
      zero_smul, zero_add, Complex.ofReal_one, one_smul, mul_zero, add_zero, mul_one]
  rw [hfun] at ht_succ
  exact tendsto_nhds_unique ht_succ ht_rhs

private lemma norm_sqrtSubLimit_le_one {X : H →L[ℂ] H} (hX : ‖X‖ ≤ 1) :
    ‖sqrtSubLimit X‖ ≤ 1 := by
  have ht := (tendsto_evalOp_pList hX).norm
  exact le_of_tendsto ht (Filter.Eventually.of_forall fun n =>
    le_trans (norm_evalOp_le (polyNonneg_pList n) hX) (evalReal_pList_bounds n).2)

private lemma adjoint_sqrtSubLimit {X : H →L[ℂ] H} (hX : ‖X‖ ≤ 1)
    (hXsa : ContinuousLinearMap.adjoint X = X) :
    ContinuousLinearMap.adjoint (sqrtSubLimit X) = sqrtSubLimit X := by
  have ht := tendsto_evalOp_pList hX
  have ht_adj := (ContinuousLinearMap.adjoint.continuous.tendsto _).comp ht
  have hfun : (fun n => ContinuousLinearMap.adjoint (evalOp (pList n) X)) =
      (fun n => evalOp (pList n) X) := funext fun n => evalOp_adjoint hXsa (pList n)
  exact tendsto_nhds_unique (by simpa [Function.comp_def, hfun] using ht_adj) ht

private lemma comm_sqrtSubLimit {C X : H →L[ℂ] H} (hX : ‖X‖ ≤ 1) (hCX : C * X = X * C) :
    C * sqrtSubLimit X = sqrtSubLimit X * C := by
  have ht := tendsto_evalOp_pList hX
  have hL : Filter.Tendsto (fun n => C * evalOp (pList n) X) Filter.atTop (nhds (C * sqrtSubLimit X)) :=
    tendsto_const_nhds.mul ht
  have hR : Filter.Tendsto (fun n => evalOp (pList n) X * C) Filter.atTop (nhds (sqrtSubLimit X * C)) :=
    ht.mul tendsto_const_nhds
  have hfun : (fun n => C * evalOp (pList n) X) = (fun n => evalOp (pList n) X * C) :=
    funext fun n => evalOp_comm hCX (pList n)
  rw [hfun] at hL
  exact tendsto_nhds_unique hL hR

/-- Positive square root of any bounded positive self-adjoint operator `T : H →L[ℂ] H`. -/
def sqrtOp (T : H →L[ℂ] H) : H →L[ℂ] H :=
  let M : ℝ := ‖T‖ + 1
  let X : H →L[ℂ] H := (1 : H →L[ℂ] H) - ((M⁻¹ : ℝ) : ℂ) • T
  ((Real.sqrt M : ℝ) : ℂ) • ((1 : H →L[ℂ] H) - sqrtSubLimit X)

lemma sqrtOp_mul_self {T : H →L[ℂ] H}
    (hTsa : ContinuousLinearMap.adjoint T = T)
    (hTpos : ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re) :
    sqrtOp T * sqrtOp T = T := by
  set M : ℝ := ‖T‖ + 1
  have hMpos : 0 < M := by positivity
  set T' : H →L[ℂ] H := ((M⁻¹ : ℝ) : ℂ) • T
  set X : H →L[ℂ] H := (1 : H →L[ℂ] H) - T'
  have hT'sa : ContinuousLinearMap.adjoint T' = T' := by
    simp only [T', map_smulₛₗ, Complex.conj_ofReal, hTsa]
  have hT'pos : ∀ x : H, 0 ≤ (⟪x, T' x⟫_ℂ).re := fun x => by
    simp only [T', smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hMpos)) (hTpos x)
  have hT'le : ‖T'‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMpos)]
    rw [inv_mul_le_iff₀ hMpos, mul_one]
    linarith
  have hXle : ‖X‖ ≤ 1 := norm_one_sub_le_one_of_pos hT'sa hT'pos hT'le
  have hfix := sqrtSubLimit_eq_fixed hXle
  set Z := sqrtSubLimit X
  have hZ2 : ((1 : H →L[ℂ] H) - Z) * ((1 : H →L[ℂ] H) - Z) = T' := by
    have h2Z : (2 : ℂ) • Z = X + Z * Z := by
      have := congrArg ((2 : ℂ) • ·) hfix
      simp only [smul_smul] at this
      have h21 : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by push_cast; norm_num
      rw [h21, one_smul] at this
      exact this
    have hsub : ((1 : H →L[ℂ] H) - Z) * ((1 : H →L[ℂ] H) - Z) = 1 - (2 : ℂ) • Z + Z * Z := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, two_smul]
      abel
    rw [hsub, h2Z]
    simp only [X]
    abel
  change (((Real.sqrt M : ℝ) : ℂ) • ((1 : H →L[ℂ] H) - Z)) *
      (((Real.sqrt M : ℝ) : ℂ) • ((1 : H →L[ℂ] H) - Z)) = T
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hZ2]
  simp only [T', smul_smul]
  have hcoef : ((Real.sqrt M : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ) * ((M⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hMpos), ← Complex.ofReal_mul,
        mul_inv_cancel₀ (ne_of_gt hMpos), Complex.ofReal_one]
  rw [hcoef, one_smul]

lemma sqrtOp_selfAdjoint {T : H →L[ℂ] H}
    (hTsa : ContinuousLinearMap.adjoint T = T)
    (hTpos : ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re) :
    ContinuousLinearMap.adjoint (sqrtOp T) = sqrtOp T := by
  set M : ℝ := ‖T‖ + 1
  have hMpos : 0 < M := by positivity
  set T' : H →L[ℂ] H := ((M⁻¹ : ℝ) : ℂ) • T
  set X : H →L[ℂ] H := (1 : H →L[ℂ] H) - T'
  have hT'sa : ContinuousLinearMap.adjoint T' = T' := by
    simp only [T', map_smulₛₗ, Complex.conj_ofReal, hTsa]
  have hT'pos : ∀ x : H, 0 ≤ (⟪x, T' x⟫_ℂ).re := fun x => by
    simp only [T', smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hMpos)) (hTpos x)
  have hT'le : ‖T'‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMpos),
        inv_mul_le_iff₀ hMpos, mul_one]; linarith
  have hXle : ‖X‖ ≤ 1 := norm_one_sub_le_one_of_pos hT'sa hT'pos hT'le
  have hXsa : ContinuousLinearMap.adjoint X = X := by
    simp only [X, map_sub, adjoint_one_eq, hT'sa]
  unfold sqrtOp
  simp only [map_smulₛₗ, Complex.conj_ofReal, map_sub, adjoint_one_eq]
  rw [adjoint_sqrtSubLimit hXle hXsa]

lemma sqrtOp_pos {T : H →L[ℂ] H}
    (hTsa : ContinuousLinearMap.adjoint T = T)
    (hTpos : ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re) (x : H) :
    0 ≤ (⟪x, sqrtOp T x⟫_ℂ).re := by
  set M : ℝ := ‖T‖ + 1
  have hMpos : 0 < M := by positivity
  set T' : H →L[ℂ] H := ((M⁻¹ : ℝ) : ℂ) • T
  set X : H →L[ℂ] H := (1 : H →L[ℂ] H) - T'
  have hT'sa : ContinuousLinearMap.adjoint T' = T' := by
    simp only [T', map_smulₛₗ, Complex.conj_ofReal, hTsa]
  have hT'pos : ∀ y : H, 0 ≤ (⟪y, T' y⟫_ℂ).re := fun y => by
    simp only [T', smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hMpos)) (hTpos y)
  have hT'le : ‖T'‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMpos),
        inv_mul_le_iff₀ hMpos, mul_one]; linarith
  have hXle : ‖X‖ ≤ 1 := norm_one_sub_le_one_of_pos hT'sa hT'pos hT'le
  have hZle : ‖sqrtSubLimit X‖ ≤ 1 := norm_sqrtSubLimit_le_one hXle
  have hZx : (⟪x, sqrtSubLimit X x⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
    calc (⟪x, sqrtSubLimit X x⟫_ℂ).re ≤ ‖⟪x, sqrtSubLimit X x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖sqrtSubLimit X x‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖x‖ * (‖sqrtSubLimit X‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((sqrtSubLimit X).le_opNorm x) (norm_nonneg x)
      _ ≤ ‖x‖ * (1 * ‖x‖) := by gcongr
      _ = ‖x‖ ^ 2 := by ring
  change 0 ≤ (⟪x, (((Real.sqrt M : ℝ) : ℂ) • ((1 : H →L[ℂ] H) - sqrtSubLimit X)) x⟫_ℂ).re
  simp only [smul_apply, sub_apply, one_apply_eq_self, inner_smul_right,
    inner_sub_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, inner_self_re_eq_norm_sq]
  exact mul_nonneg (Real.sqrt_nonneg M) (by linarith)

lemma sqrtOp_comm {C T : H →L[ℂ] H}
    (hTsa : ContinuousLinearMap.adjoint T = T)
    (hTpos : ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re)
    (hCT : C * T = T * C) : C * sqrtOp T = sqrtOp T * C := by
  set M : ℝ := ‖T‖ + 1
  have hMpos : 0 < M := by positivity
  set T' : H →L[ℂ] H := ((M⁻¹ : ℝ) : ℂ) • T
  set X : H →L[ℂ] H := (1 : H →L[ℂ] H) - T'
  have hT'sa : ContinuousLinearMap.adjoint T' = T' := by
    simp only [T', map_smulₛₗ, Complex.conj_ofReal, hTsa]
  have hT'pos : ∀ y : H, 0 ≤ (⟪y, T' y⟫_ℂ).re := fun y => by
    simp only [T', smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hMpos)) (hTpos y)
  have hT'le : ‖T'‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMpos),
        inv_mul_le_iff₀ hMpos, mul_one]; linarith
  have hXle : ‖X‖ ≤ 1 := norm_one_sub_le_one_of_pos hT'sa hT'pos hT'le
  have hCX : C * X = X * C := by
    simp only [X, T', mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hCT]
  unfold sqrtOp
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul]
  change (((Real.sqrt M : ℝ) : ℂ) • (C - C * sqrtSubLimit X)) =
      (((Real.sqrt M : ℝ) : ℂ) • (C - sqrtSubLimit X * C))
  rw [comm_sqrtSubLimit hXle hCX]

/-! ### 4. `absOp`, `posProj`, `signOp`, and Section-7 Spectral Distance Bounds -/

/-- Positive operator absolute value `|S| = √(S²)` for self-adjoint `S`. -/
def absOp (S : H →L[ℂ] H) : H →L[ℂ] H :=
  sqrtOp (S * S)

lemma mul_self_selfAdjoint {S : H →L[ℂ] H} (hS : ContinuousLinearMap.adjoint S = S) :
    ContinuousLinearMap.adjoint (S * S) = S * S := by
  rw [adjoint_mul_eq, hS]

lemma mul_self_pos {S : H →L[ℂ] H} (hS : ContinuousLinearMap.adjoint S = S) (x : H) :
    0 ≤ (⟪x, (S * S) x⟫_ℂ).re := by
  have h : ⟪x, (S * S) x⟫_ℂ = ⟪S x, S x⟫_ℂ := by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, hS]
  rw [h, inner_self_re_eq_norm_sq]
  exact sq_nonneg _

lemma absOp_sq {S : H →L[ℂ] H} (hS : ContinuousLinearMap.adjoint S = S) :
    absOp S * absOp S = S * S :=
  sqrtOp_mul_self (mul_self_selfAdjoint hS) (mul_self_pos hS)

lemma absOp_selfAdjoint {S : H →L[ℂ] H} (hS : ContinuousLinearMap.adjoint S = S) :
    ContinuousLinearMap.adjoint (absOp S) = absOp S :=
  sqrtOp_selfAdjoint (mul_self_selfAdjoint hS) (mul_self_pos hS)

lemma absOp_pos {S : H →L[ℂ] H} (hS : ContinuousLinearMap.adjoint S = S) (x : H) :
    0 ≤ (⟪x, absOp S x⟫_ℂ).re :=
  sqrtOp_pos (mul_self_selfAdjoint hS) (mul_self_pos hS) x

lemma absOp_comm_self {S : H →L[ℂ] H} (hS : ContinuousLinearMap.adjoint S = S) :
    S * absOp S = absOp S * S :=
  sqrtOp_comm (mul_self_selfAdjoint hS) (mul_self_pos hS) (by rw [mul_assoc])

/-- Strictly positive spectral subspace `closure(range(|S| + S))` of self-adjoint `S`. -/
def posSubspace (S : H →L[ℂ] H) : Submodule ℂ H :=
  (LinearMap.range (absOp S + S).toLinearMap).topologicalClosure

lemma hasOrthogonalProjection_posSubspace (S : H →L[ℂ] H) :
    (posSubspace S).HasOrthogonalProjection :=
  have : CompleteSpace (posSubspace S) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace (posSubspace S)

/-- Orthogonal projection onto `posSubspace S`, the spectral subspace for `(0, ∞)` when `S` is self-adjoint. -/
def posProj (S : H →L[ℂ] H) : H →L[ℂ] H :=
  have := hasOrthogonalProjection_posSubspace S
  (posSubspace S).subtypeL.comp (posSubspace S).orthogonalProjectionOnto

/-- For self-adjoint `S`, the spectral sign reflection `2 P_+ - I` acts by `-1` at zero. -/
def signOp (S : H →L[ℂ] H) : H →L[ℂ] H :=
  (2 : ℂ) • posProj S - 1

lemma posProj_mem (S : H →L[ℂ] H) (x : H) : posProj S x ∈ posSubspace S := by
  have := hasOrthogonalProjection_posSubspace S
  exact ((posSubspace S).orthogonalProjectionOnto x).2

lemma posProj_selfAdjoint (S : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (posProj S) = posProj S := by
  have := hasOrthogonalProjection_posSubspace S
  ext x; apply ext_inner_left ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hx_orth : x - posProj S x ∈ (posSubspace S)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  have hy_orth : y - posProj S y ∈ (posSubspace S)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal y
  have h1 : ⟪posProj S y, x - posProj S x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hx_orth (posProj S y) (posProj_mem S y)
  have h2 : ⟪y - posProj S y, posProj S x⟫_ℂ = 0 := by
    rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hy_orth (posProj S x) (posProj_mem S x),
        map_zero]
  calc ⟪posProj S y, x⟫_ℂ
      = ⟪posProj S y, posProj S x + (x - posProj S x)⟫_ℂ := by congr 1; abel
    _ = ⟪posProj S y, posProj S x⟫_ℂ := by rw [inner_add_right, h1, add_zero]
    _ = ⟪posProj S y + (y - posProj S y), posProj S x⟫_ℂ := by rw [inner_add_left, h2, add_zero]
    _ = ⟪y, posProj S x⟫_ℂ := by congr 1; abel

lemma posProj_idem (S : H →L[ℂ] H) :
    posProj S * posProj S = posProj S := by
  have := hasOrthogonalProjection_posSubspace S
  ext x
  unfold posProj
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

lemma posProj_norm_le_one (S : H →L[ℂ] H) (x : H) : ‖posProj S x‖ ≤ ‖x‖ := by
  have hsq : ‖posProj S x‖ ^ 2 ≤ ‖x‖ * ‖posProj S x‖ := by
    have h1 : ⟪posProj S x, posProj S x⟫_ℂ = ⟪x, posProj S x⟫_ℂ := by
      calc ⟪posProj S x, posProj S x⟫_ℂ
          = ⟪x, (ContinuousLinearMap.adjoint (posProj S) * posProj S) x⟫_ℂ := by
              rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪x, posProj S x⟫_ℂ := by rw [posProj_selfAdjoint, posProj_idem]
    have hre := congrArg Complex.re h1
    rw [inner_self_re_eq_norm_sq] at hre
    rw [hre]
    exact le_trans (Complex.re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) x (posProj S x))
  by_cases h0 : ‖posProj S x‖ = 0
  · rw [h0]; exact norm_nonneg x
  have hpos : 0 < ‖posProj S x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  nlinarith

lemma one_sub_posProj_norm_le (S : H →L[ℂ] H) (x : H) :
    ‖((1 : H →L[ℂ] H) - posProj S) x‖ ≤ ‖x‖ := by
  have hsq : ‖((1 : H →L[ℂ] H) - posProj S) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 : ⟪x, ((1 : H →L[ℂ] H) - posProj S) x⟫_ℂ =
        ⟪((1 : H →L[ℂ] H) - posProj S) x, ((1 : H →L[ℂ] H) - posProj S) x⟫_ℂ := by
      have hsa : ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) - posProj S) = 1 - posProj S := by
        simp [map_sub, adjoint_one_eq, posProj_selfAdjoint]
      have hid : ((1 : H →L[ℂ] H) - posProj S) * ((1 : H →L[ℂ] H) - posProj S) = 1 - posProj S := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, posProj_idem]; abel
      calc ⟪x, ((1 : H →L[ℂ] H) - posProj S) x⟫_ℂ
          = ⟪x, (((1 : H →L[ℂ] H) - posProj S) * ((1 : H →L[ℂ] H) - posProj S)) x⟫_ℂ := by rw [hid]
        _ = ⟪((1 : H →L[ℂ] H) - posProj S) x, ((1 : H →L[ℂ] H) - posProj S) x⟫_ℂ := by
            rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, hsa]
    have h2 : ⟪x, posProj S x⟫_ℂ = ⟪posProj S x, posProj S x⟫_ℂ := by
      calc ⟪x, posProj S x⟫_ℂ = ⟪x, (posProj S * posProj S) x⟫_ℂ := by rw [posProj_idem]
        _ = ⟪posProj S x, posProj S x⟫_ℂ := by
            rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, posProj_selfAdjoint]
    have hre : ‖((1 : H →L[ℂ] H) - posProj S) x‖ ^ 2 + ‖posProj S x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hadd := congrArg Complex.re (show ⟪x, ((1 : H →L[ℂ] H) - posProj S) x⟫_ℂ + ⟪x, posProj S x⟫_ℂ = ⟪x, x⟫_ℂ by
        rw [← inner_add_right]; simp)
      rw [h1, h2] at hadd
      simp only [Complex.add_re, inner_self_re_eq_norm_sq] at hadd
      exact hadd
    linarith [sq_nonneg ‖posProj S x‖]
  nlinarith [norm_nonneg (((1 : H →L[ℂ] H) - posProj S) x), norm_nonneg x]

lemma absOp_sub_mul_posProj {S : H →L[ℂ] H} (hS : ContinuousLinearMap.adjoint S = S) :
    (absOp S - S) * posProj S = 0 := by
  have hvanish : ∀ y ∈ posSubspace S, (absOp S - S) y = 0 := by
    have hclosed : IsClosed {y : H | (absOp S - S) y = 0} :=
      isClosed_eq (absOp S - S).continuous continuous_const
    have hsub : (LinearMap.range (absOp S + S).toLinearMap : Set H) ⊆ {y : H | (absOp S - S) y = 0} := by
      rintro y ⟨x, rfl⟩
      change ((absOp S - S) * (absOp S + S)) x = 0
      have hprod : (absOp S - S) * (absOp S + S) = 0 := by
        rw [sub_mul, mul_add, mul_add, absOp_sq hS, absOp_comm_self hS]; abel
      rw [hprod]; simp
    exact fun y hy => closure_minimal hsub hclosed hy
  ext x
  exact hvanish (posProj S x) (posProj_mem S x)

lemma posProj_mul_absOp_sub {S : H →L[ℂ] H} (hS : ContinuousLinearMap.adjoint S = S) :
    posProj S * (absOp S - S) = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (absOp_sub_mul_posProj hS)
  rw [adjoint_mul_eq, posProj_selfAdjoint, map_sub, absOp_selfAdjoint hS, hS, map_zero] at h
  exact h

lemma posProj_mul_absOp_add {S : H →L[ℂ] H} :
    posProj S * (absOp S + S) = absOp S + S := by
  have := hasOrthogonalProjection_posSubspace S
  ext x
  have hmem : (absOp S + S) x ∈ posSubspace S :=
    Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  unfold posProj
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype]
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨(absOp S + S) x, hmem⟩)

lemma absOp_add_mul_posProj {S : H →L[ℂ] H} (hS : ContinuousLinearMap.adjoint S = S) :
    (absOp S + S) * posProj S = absOp S + S := by
  have h := congrArg ContinuousLinearMap.adjoint (posProj_mul_absOp_add (S := S))
  rw [adjoint_mul_eq, posProj_selfAdjoint, map_add, absOp_selfAdjoint hS, hS] at h
  exact h

lemma posProj_comm_self {S : H →L[ℂ] H} (hS : ContinuousLinearMap.adjoint S = S) :
    posProj S * S = S * posProj S := by
  have h1 : (2 : ℂ) • (S * posProj S) = absOp S + S := by
    have ha := absOp_add_mul_posProj hS
    have hb := absOp_sub_mul_posProj hS
    rw [add_mul] at ha
    rw [sub_mul] at hb
    rw [two_smul]
    calc S * posProj S + S * posProj S
        = (absOp S * posProj S + S * posProj S) - (absOp S * posProj S - S * posProj S) := by abel
      _ = (absOp S + S) - 0 := by rw [ha, hb]
      _ = absOp S + S := sub_zero _
  have h2 : (2 : ℂ) • (posProj S * S) = absOp S + S := by
    have ha := posProj_mul_absOp_add (S := S)
    have hb := posProj_mul_absOp_sub hS
    rw [mul_add] at ha
    rw [mul_sub] at hb
    rw [two_smul]
    calc posProj S * S + posProj S * S
        = (posProj S * absOp S + posProj S * S) - (posProj S * absOp S - posProj S * S) := by abel
      _ = (absOp S + S) - 0 := by rw [ha, hb]
      _ = absOp S + S := sub_zero _
  have h3 : (2 : ℂ) • (posProj S * S) = (2 : ℂ) • (S * posProj S) := h2.trans h1.symm
  exact smul_right_injective (H →L[ℂ] H) (by norm_num : (2 : ℂ) ≠ 0) h3

lemma signOp_selfAdjoint (S : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (signOp S) = signOp S := by
  unfold signOp
  rw [map_sub, map_smulₛₗ, posProj_selfAdjoint, adjoint_one_eq, map_ofNat]

lemma signOp_mul_self (S : H →L[ℂ] H) :
    signOp S * signOp S = 1 := by
  unfold signOp
  have h2 : ((2 : ℂ) • posProj S) * ((2 : ℂ) • posProj S) = (4 : ℂ) • posProj S := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, posProj_idem]
    norm_num
  simp only [sub_mul, mul_sub, one_mul, mul_one, h2]
  ext x; simp only [sub_apply, smul_apply, one_apply_eq_self]
  module

lemma signOp_mul_self_op {S : H →L[ℂ] H} (hS : ContinuousLinearMap.adjoint S = S) :
    signOp S * S = absOp S := by
  unfold signOp
  rw [sub_mul, one_mul, smul_mul_assoc]
  have h2 : (2 : ℂ) • (posProj S * S) = absOp S + S := by
    have ha := posProj_mul_absOp_add (S := S)
    have hb := posProj_mul_absOp_sub hS
    rw [mul_add] at ha; rw [mul_sub] at hb; rw [two_smul]
    calc posProj S * S + posProj S * S
        = (posProj S * absOp S + posProj S * S) - (posProj S * absOp S - posProj S * S) := by abel
      _ = (absOp S + S) - 0 := by rw [ha, hb]
      _ = absOp S + S := sub_zero _
  rw [h2]; abel

lemma signOp_norm_apply (S : H →L[ℂ] H) (v : H) : ‖signOp S v‖ = ‖v‖ := by
  have hsq : ‖signOp S v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h : ⟪signOp S v, signOp S v⟫_ℂ = ⟪v, v⟫_ℂ := by
      calc ⟪signOp S v, signOp S v⟫_ℂ = ⟪v, (ContinuousLinearMap.adjoint (signOp S) * signOp S) v⟫_ℂ := by
            rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪v, v⟫_ℂ := by rw [signOp_selfAdjoint, signOp_mul_self]; simp
    have hre := congrArg Complex.re h
    simp only [inner_self_re_eq_norm_sq] at hre
    exact hre
  nlinarith [norm_nonneg (signOp S v), norm_nonneg v]

/-- Section-7 sign bound: for self-adjoint `D` and `k > 0`,
`k * ‖(D - k • signOp D) v‖ ≤ ‖(D² - k² • 1) v‖`. -/
lemma spectral_sign_dist_bound {D : H →L[ℂ] H} (hD : ContinuousLinearMap.adjoint D = D)
    {k : ℝ} (hk : 0 < k) (v : H) :
    k * ‖(D - (k : ℂ) • signOp D) v‖ ≤ ‖(D * D - ((k ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v‖ := by
  set w : H := (absOp D - (k : ℂ) • (1 : H →L[ℂ] H)) v
  have hnorm_w : ‖(D - (k : ℂ) • signOp D) v‖ = ‖w‖ := by
    rw [← signOp_norm_apply D]
    have hact : signOp D ((D - (k : ℂ) • signOp D) v) = w := by
      change (signOp D * (D - (k : ℂ) • signOp D)) v = w
      rw [mul_sub, signOp_mul_self_op hD, mul_smul_comm, signOp_mul_self]
    rw [hact]
  rw [hnorm_w]
  have hpos_inner : 0 ≤ (⟪w, absOp D w⟫_ℂ).re := absOp_pos hD w
  have hsq_ge : (k * ‖w‖) ^ 2 ≤ ‖(absOp D + (k : ℂ) • (1 : H →L[ℂ] H)) w‖ ^ 2 := by
    have hexp : ‖(absOp D + (k : ℂ) • (1 : H →L[ℂ] H)) w‖ ^ 2 =
        ‖absOp D w‖ ^ 2 + 2 * k * (⟪w, absOp D w⟫_ℂ).re + k ^ 2 * ‖w‖ ^ 2 := by
      have h1 : ⟪(absOp D + (k : ℂ) • (1 : H →L[ℂ] H)) w, (absOp D + (k : ℂ) • (1 : H →L[ℂ] H)) w⟫_ℂ =
          ⟪absOp D w, absOp D w⟫_ℂ + (k : ℂ) * ⟪absOp D w, w⟫_ℂ +
          (k : ℂ) * ⟪w, absOp D w⟫_ℂ + ((k ^ 2 : ℝ) : ℂ) * ⟪w, w⟫_ℂ := by
        simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left,
          inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_pow]
        ring
      have hsym : (⟪absOp D w, w⟫_ℂ).re = (⟪w, absOp D w⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have hre := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, inner_self_re_eq_norm_sq, hsym] at hre
      linarith
    rw [hexp]
    nlinarith [sq_nonneg ‖absOp D w‖, mul_nonneg (le_of_lt hk) hpos_inner]
  have hprod : (absOp D + (k : ℂ) • (1 : H →L[ℂ] H)) w =
      (D * D - ((k ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v := by
    change ((absOp D + (k : ℂ) • (1 : H →L[ℂ] H)) * (absOp D - (k : ℂ) • (1 : H →L[ℂ] H))) v = _
    have hmul : (absOp D + (k : ℂ) • (1 : H →L[ℂ] H)) * (absOp D - (k : ℂ) • (1 : H →L[ℂ] H)) =
        D * D - ((k ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
      simp only [add_mul, mul_sub, absOp_sq hD, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
          one_mul, mul_one, Complex.ofReal_pow, ← sq]
      abel
    rw [hmul]
  rw [hprod] at hsq_ge
  nlinarith [mul_nonneg (le_of_lt hk) (norm_nonneg w),
    norm_nonneg ((D * D - ((k ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v)]

/-- Section-7 positive-projection error bound (`+b` side):
`b * ‖(1 - posProj S) v‖ ≤ ‖(S - b • 1) v‖`. -/
lemma spectral_posProj_neg_bound {S : H →L[ℂ] H} (hS : ContinuousLinearMap.adjoint S = S)
    {b : ℝ} (hb : 0 < b) (v : H) :
    b * ‖((1 : H →L[ℂ] H) - posProj S) v‖ ≤ ‖(S - (b : ℂ) • (1 : H →L[ℂ] H)) v‖ := by
  set w : H := ((1 : H →L[ℂ] H) - posProj S) v
  have hSw : S w = -(absOp S w) := by
    have h0 : ((absOp S + S) * ((1 : H →L[ℂ] H) - posProj S)) = 0 := by
      rw [mul_sub, mul_one, absOp_add_mul_posProj hS, sub_self]
    have hx := congrArg (fun T : H →L[ℂ] H => T v) h0
    simp only [mul_apply_eq_comp, add_apply, zero_apply] at hx
    exact eq_neg_of_add_eq_zero_right hx
  have hneg_inner : 0 ≤ (⟪w, (-S) w⟫_ℂ).re := by
    simp only [neg_apply, hSw, neg_neg]
    exact absOp_pos hS w
  have hsq_ge : (b * ‖w‖) ^ 2 ≤ ‖(S - (b : ℂ) • (1 : H →L[ℂ] H)) w‖ ^ 2 := by
    have hnorm_neg : ‖(S - (b : ℂ) • (1 : H →L[ℂ] H)) w‖ = ‖(-S w) + (b : ℂ) • w‖ := by
      rw [← norm_neg]
      congr 1
      simp only [sub_apply, smul_apply, one_apply_eq_self]
      abel
    rw [hnorm_neg]
    have hexp : ‖(-S w) + (b : ℂ) • w‖ ^ 2 =
        ‖S w‖ ^ 2 + 2 * b * (⟪w, (-S) w⟫_ℂ).re + b ^ 2 * ‖w‖ ^ 2 := by
      have h1 : ⟪(-S w) + (b : ℂ) • w, (-S w) + (b : ℂ) • w⟫_ℂ =
          ⟪S w, S w⟫_ℂ + (b : ℂ) * ⟪-S w, w⟫_ℂ +
          (b : ℂ) * ⟪w, -S w⟫_ℂ + ((b ^ 2 : ℝ) : ℂ) * ⟪w, w⟫_ℂ := by
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          inner_neg_left, inner_neg_right, Complex.conj_ofReal, Complex.ofReal_pow]
        ring
      have hsym : (⟪-S w, w⟫_ℂ).re = (⟪w, (-S) w⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]; rfl
      have hre := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, inner_self_re_eq_norm_sq, hsym] at hre
      change ‖-S w + (b : ℂ) • w‖ ^ 2 = ‖S w‖ ^ 2 + b * (⟪w, (-S) w⟫_ℂ).re +
        b * (⟪w, (-S) w⟫_ℂ).re + b ^ 2 * ‖w‖ ^ 2 at hre
      linarith
    rw [hexp]
    nlinarith [sq_nonneg ‖S w‖, mul_nonneg (le_of_lt hb) hneg_inner]
  have hcomm_w : (S - (b : ℂ) • (1 : H →L[ℂ] H)) w =
      ((1 : H →L[ℂ] H) - posProj S) ((S - (b : ℂ) • (1 : H →L[ℂ] H)) v) := by
    change ((S - (b : ℂ) • (1 : H →L[ℂ] H)) * ((1 : H →L[ℂ] H) - posProj S)) v =
      (((1 : H →L[ℂ] H) - posProj S) * (S - (b : ℂ) • (1 : H →L[ℂ] H))) v
    congr 1
    simp only [sub_mul, mul_sub, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
      posProj_comm_self hS]
    abel
  have hle_v : ‖(S - (b : ℂ) • (1 : H →L[ℂ] H)) w‖ ≤ ‖(S - (b : ℂ) • (1 : H →L[ℂ] H)) v‖ := by
    rw [hcomm_w]; exact one_sub_posProj_norm_le S _
  have hbw : b * ‖w‖ ≤ ‖(S - (b : ℂ) • (1 : H →L[ℂ] H)) w‖ := by
    nlinarith [mul_nonneg (le_of_lt hb) (norm_nonneg w), norm_nonneg ((S - (b : ℂ) • (1 : H →L[ℂ] H)) w)]
  exact le_trans hbw hle_v

/-- Section-7 positive-projection error bound (`-b` side):
`b * ‖posProj S v‖ ≤ ‖(S + b • 1) v‖`. -/
lemma spectral_posProj_pos_bound {S : H →L[ℂ] H} (hS : ContinuousLinearMap.adjoint S = S)
    {b : ℝ} (hb : 0 < b) (v : H) :
    b * ‖posProj S v‖ ≤ ‖(S + (b : ℂ) • (1 : H →L[ℂ] H)) v‖ := by
  set w : H := posProj S v
  have hSw : S w = absOp S w := by
    have h0 := congrArg (fun T : H →L[ℂ] H => T v) (absOp_sub_mul_posProj hS)
    simp only [mul_apply_eq_comp, sub_apply, zero_apply] at h0
    exact (sub_eq_zero.mp h0).symm
  have hpos_inner : 0 ≤ (⟪w, S w⟫_ℂ).re := by rw [hSw]; exact absOp_pos hS w
  have hsq_ge : (b * ‖w‖) ^ 2 ≤ ‖(S + (b : ℂ) • (1 : H →L[ℂ] H)) w‖ ^ 2 := by
    have hexp : ‖(S + (b : ℂ) • (1 : H →L[ℂ] H)) w‖ ^ 2 =
        ‖S w‖ ^ 2 + 2 * b * (⟪w, S w⟫_ℂ).re + b ^ 2 * ‖w‖ ^ 2 := by
      have h1 : ⟪(S + (b : ℂ) • (1 : H →L[ℂ] H)) w, (S + (b : ℂ) • (1 : H →L[ℂ] H)) w⟫_ℂ =
          ⟪S w, S w⟫_ℂ + (b : ℂ) * ⟪S w, w⟫_ℂ +
          (b : ℂ) * ⟪w, S w⟫_ℂ + ((b ^ 2 : ℝ) : ℂ) * ⟪w, w⟫_ℂ := by
        simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left,
          inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_pow]
        ring
      have hsym : (⟪S w, w⟫_ℂ).re = (⟪w, S w⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have hre := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, inner_self_re_eq_norm_sq, hsym] at hre
      linarith
    rw [hexp]
    nlinarith [sq_nonneg ‖S w‖, mul_nonneg (le_of_lt hb) hpos_inner]
  have hcomm_w : (S + (b : ℂ) • (1 : H →L[ℂ] H)) w =
      posProj S ((S + (b : ℂ) • (1 : H →L[ℂ] H)) v) := by
    change ((S + (b : ℂ) • (1 : H →L[ℂ] H)) * posProj S) v =
      (posProj S * (S + (b : ℂ) • (1 : H →L[ℂ] H))) v
    congr 1
    rw [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, posProj_comm_self hS]
  have hle_v : ‖(S + (b : ℂ) • (1 : H →L[ℂ] H)) w‖ ≤ ‖(S + (b : ℂ) • (1 : H →L[ℂ] H)) v‖ := by
    rw [hcomm_w]; exact posProj_norm_le_one S _
  have hbw : b * ‖w‖ ≤ ‖(S + (b : ℂ) • (1 : H →L[ℂ] H)) w‖ := by
    nlinarith [mul_nonneg (le_of_lt hb) (norm_nonneg w), norm_nonneg ((S + (b : ℂ) • (1 : H →L[ℂ] H)) w)]
  exact le_trans hbw hle_v

end SelfAdjointBounds

end ColadangeloCHSHNoCross
