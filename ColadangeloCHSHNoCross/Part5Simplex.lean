/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ColadangeloCHSHNoCross.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

/-!
# Simplex Analysis for Arbitrary Tilts (`Part5Simplex.lean`)

Proves the printed tilt equivalence (Part 4.1) and the complete Section 5 simplex
analysis for Part 5 on even cycles `d ≥ 4`:
- exact algebraic Legendre dual `2 √((x + y)² + 4 x y) ≤ J(a)(x + y) - a(x - y)` with
  exact equality characterization `2 a (x + y) = J(a)(x - y)`;
- compactness existence, strict positivity (`z* > 0`), and uniqueness of the maximizer `z*`;
- exact `M = 2` product criterion and `M < 2` for nonuniform printed coefficients;
- supporting linear form at `z*` yielding equation (4) for any strategy.
-/

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators

/-! ### 1. Basic `tiltJ`, `cycleEdge`, and Printed Tilt Identities -/

lemma tiltJ_pos (u : ℝ) : 0 < tiltJ u := by
  unfold tiltJ
  exact Real.sqrt_pos.mpr (by positivity)

lemma tiltJ_sq (u : ℝ) : (tiltJ u) ^ 2 = 8 + 2 * u ^ 2 := by
  unfold tiltJ
  exact Real.sq_sqrt (by positivity)

lemma sqrt_eight_le_tiltJ (u : ℝ) : Real.sqrt 8 ≤ tiltJ u := by
  unfold tiltJ
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])

lemma tiltJ_lt_four {u : ℝ} (hu : |u| < 2) : tiltJ u < 4 := by
  have hu2 : u ^ 2 < 4 := by
    have := sq_lt_sq.mpr (show |u| < |2| by simpa using hu)
    linarith
  unfold tiltJ
  calc Real.sqrt (8 + 2 * u ^ 2) < Real.sqrt 16 := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma tiltJ_le_four {u : ℝ} (hu : |u| ≤ 2) : tiltJ u ≤ 4 := by
  have hu2 : u ^ 2 ≤ 4 := by
    have := sq_le_sq.mpr (show |u| ≤ |2| by simpa using hu)
    linarith
  unfold tiltJ
  calc Real.sqrt (8 + 2 * u ^ 2) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by linarith)
    _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma tiltJ_div_le_sqrt_two {a u : ℝ} (ha : |a| ≤ 2) :
    tiltJ a / tiltJ u ≤ Real.sqrt 2 := by
  have h1 : tiltJ a ≤ 4 := tiltJ_le_four ha
  have h2 : Real.sqrt 8 ≤ tiltJ u := sqrt_eight_le_tiltJ u
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  calc tiltJ a / tiltJ u ≤ 4 / (2 * Real.sqrt 2) := by
        gcongr; linarith
    _ = Real.sqrt 2 := by
        field_simp [ne_of_gt hpos]
        rw [Real.sq_sqrt (by norm_num)]
        ring

lemma tiltJ_div_ge_quarter {a u : ℝ} (hu : |u| < 2) :
    tiltJ a / 4 ≤ tiltJ a / tiltJ u := by
  gcongr
  · exact le_of_lt (tiltJ_pos a)
  · exact tiltJ_pos u
  · exact le_of_lt (tiltJ_lt_four hu)

/-- Normalized bias `b(u) = 2 u / J(u)` lies in `(-1, 1)` when `|u| < 2`. -/
lemma abs_two_mul_div_tiltJ_lt_one {u : ℝ} (hu : |u| < 2) :
    |2 * u / tiltJ u| < 1 := by
  have hJ := tiltJ_pos u
  rw [abs_div, abs_of_pos hJ, div_lt_one hJ]
  have hu2 : u ^ 2 < 4 := by
    have := sq_lt_sq.mpr (show |u| < |2| by simpa using hu)
    linarith
  have hsq : |2 * u| ^ 2 < (tiltJ u) ^ 2 := by
    rw [sq_abs, tiltJ_sq]; nlinarith
  nlinarith [abs_nonneg (2 * u), hJ]

lemma one_sub_two_mul_div_tiltJ_pos {u : ℝ} (hu : |u| < 2) :
    0 < 1 - 2 * u / tiltJ u := by
  linarith [(abs_lt.mp (abs_two_mul_div_tiltJ_lt_one hu)).2]

lemma one_add_two_mul_div_tiltJ_pos {u : ℝ} (hu : |u| < 2) :
    0 < 1 + 2 * u / tiltJ u := by
  linarith [(abs_lt.mp (abs_two_mul_div_tiltJ_lt_one hu)).1]

/-- Inverse map `t ↦ 2 t / √(2 - t²)` sending `t ∈ [-1, 1]` to `a ∈ [-2, 2]` with `2a / J(a) = t`. -/
def invTilt (t : ℝ) : ℝ :=
  2 * t / Real.sqrt (2 - t ^ 2)

lemma invTilt_abs_le_two {t : ℝ} (ht : |t| ≤ 1) : |invTilt t| ≤ 2 := by
  have ht2 : t ^ 2 ≤ 1 := by
    have := sq_le_sq.mpr (show |t| ≤ |1| by simpa using ht); linarith
  have hden : 1 ≤ Real.sqrt (2 - t ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt (2 - t ^ 2) := Real.sqrt_le_sqrt (by linarith)
  unfold invTilt
  rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)]
  nlinarith [abs_nonneg t]

lemma invTilt_abs_lt_two {t : ℝ} (ht : |t| < 1) : |invTilt t| < 2 := by
  have ht2 : t ^ 2 < 1 := by
    have := sq_lt_sq.mpr (show |t| < |1| by simpa using ht); linarith
  have hden : 1 < Real.sqrt (2 - t ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ < Real.sqrt (2 - t ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  unfold invTilt
  rw [abs_div, abs_of_pos (lt_trans zero_lt_one hden), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ (lt_trans zero_lt_one hden)]
  nlinarith [abs_nonneg t]

lemma tiltJ_invTilt {t : ℝ} (ht : t ^ 2 < 2) :
    tiltJ (invTilt t) = 4 / Real.sqrt (2 - t ^ 2) := by
  have hden_pos : 0 < 2 - t ^ 2 := by linarith
  have hsq_pos : 0 < Real.sqrt (2 - t ^ 2) := Real.sqrt_pos.mpr hden_pos
  unfold tiltJ invTilt
  have hcalc : 8 + 2 * (2 * t / Real.sqrt (2 - t ^ 2)) ^ 2 = (4 / Real.sqrt (2 - t ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hden_pos)]
    field_simp [ne_of_gt hden_pos]
    ring
  rw [hcalc, Real.sqrt_sq (by positivity)]

lemma two_mul_invTilt_div_tiltJ {t : ℝ} (ht : t ^ 2 < 2) :
    2 * invTilt t / tiltJ (invTilt t) = t := by
  have hden_pos : 0 < 2 - t ^ 2 := by linarith
  have hsq_pos : 0 < Real.sqrt (2 - t ^ 2) := Real.sqrt_pos.mpr hden_pos
  rw [tiltJ_invTilt ht]
  unfold invTilt
  field_simp [ne_of_gt hsq_pos]
  ring

/-- Part 4.1: For positive `c`, `|printedU c k| < 2` and the sine-arctan identity holds. -/
lemma printedU_lt_two_and_sin_arctan {d : ℕ} {c : Fin d → ℝ}
    (hc : ∀ i, 0 < c i) (k : Fin d) :
    |printedU c k| < 2 ∧
    Real.sin (2 * Real.arctan (c (cycleEdge k).2 / c (cycleEdge k).1)) =
      Real.sqrt ((4 - (printedU c k) ^ 2) / (4 + (printedU c k) ^ 2)) := by
  set ci := c (cycleEdge k).1
  set cj := c (cycleEdge k).2
  have hci : 0 < ci := hc _
  have hcj : 0 < cj := hc _
  set t := printedT c k
  have ht_def : t = (ci ^ 2 - cj ^ 2) / (ci ^ 2 + cj ^ 2) := rfl
  have hden : 0 < ci ^ 2 + cj ^ 2 := by positivity
  have ht_abs : |t| < 1 := by
    rw [ht_def, abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
    constructor <;> nlinarith [sq_pos_of_pos hci, sq_pos_of_pos hcj]
  have ht2 : t ^ 2 < 1 := by
    have := sq_lt_sq.mpr (show |t| < |1| by simpa using ht_abs); linarith
  have h2mt2 : 0 < 2 - t ^ 2 := by linarith
  have hu_eq : printedU c k = invTilt |t| := by
    unfold printedU invTilt
    simp [t, sq_abs]
  have hu_lt : |printedU c k| < 2 := by
    rw [hu_eq]
    exact invTilt_abs_lt_two (by simpa using ht_abs)
  refine ⟨hu_lt, ?_⟩
  have hratio : (4 - (printedU c k) ^ 2) / (4 + (printedU c k) ^ 2) = 1 - t ^ 2 := by
    unfold printedU
    change (4 - (2 * |t| / Real.sqrt (2 - t ^ 2)) ^ 2) /
      (4 + (2 * |t| / Real.sqrt (2 - t ^ 2)) ^ 2) = 1 - t ^ 2
    rw [div_pow, Real.sq_sqrt (le_of_lt h2mt2), mul_pow, sq_abs]
    field_simp [ne_of_gt h2mt2]
    ring
  have h1mt2 : 1 - t ^ 2 = (2 * ci * cj / (ci ^ 2 + cj ^ 2)) ^ 2 := by
    rw [ht_def]
    field_simp [ne_of_gt hden]
    ring
  rw [hratio, h1mt2, Real.sqrt_sq (by positivity)]
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hr : 0 < 1 + (cj / ci) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + (cj / ci) ^ 2) * Real.sqrt (1 + (cj / ci) ^ 2) = 1 + (cj / ci) ^ 2 :=
    Real.mul_self_sqrt (le_of_lt hr)
  calc 2 * (cj / ci / Real.sqrt (1 + (cj / ci) ^ 2)) * (1 / Real.sqrt (1 + (cj / ci) ^ 2))
      = 2 * (cj / ci) / (Real.sqrt (1 + (cj / ci) ^ 2) * Real.sqrt (1 + (cj / ci) ^ 2)) := by ring
    _ = 2 * (cj / ci) / (1 + (cj / ci) ^ 2) := by rw [hsq]
    _ = 2 * ci * cj / (ci ^ 2 + cj ^ 2) := by
        field_simp [ne_of_gt hci, ne_of_gt hden]

/-- Cycle shift bijection on `Fin d`. -/
def cycleShift (d : ℕ) : Fin d ≃ Fin d where
  toFun k := ⟨(k.val + 1) % d, Nat.mod_lt _ (Fin.pos k)⟩
  invFun k := ⟨(k.val + (d - 1)) % d, Nat.mod_lt _ (Fin.pos k)⟩
  left_inv k := by
    ext
    have hd : 0 < d := Fin.pos k
    have hk : k.val < d := k.isLt
    change ((k.val + 1) % d + (d - 1)) % d = k.val
    rw [Nat.mod_add_mod]
    have h1 : k.val + 1 + (d - 1) = k.val + d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  right_inv k := by
    ext
    have hd : 0 < d := Fin.pos k
    have hk : k.val < d := k.isLt
    change ((k.val + (d - 1)) % d + 1) % d = k.val
    rw [Nat.mod_add_mod]
    have h1 : k.val + (d - 1) + 1 = k.val + d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

lemma sum_cycleEdge_snd {d : ℕ} (f : Fin d → ℝ) :
    ∑ k : Fin d, f (cycleEdge k).2 = ∑ k : Fin d, f k :=
  Equiv.sum_comp (cycleShift d) f

/-! ### 2. Exact Legendre Dual for the Edge Nonlinearity `edgeF` -/

/-- Edge nonlinearity `f(x, y) = 2 √((x + y)² + 4 x y) = 2 √(2(x+y)² - (x-y)²)`. -/
def edgeF (x y : ℝ) : ℝ :=
  2 * Real.sqrt ((x + y) ^ 2 + 4 * x * y)

lemma edgeF_nonneg (x y : ℝ) : 0 ≤ edgeF x y := by
  unfold edgeF; positivity

lemma edgeF_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (edgeF x y) ^ 2 = 4 * ((x + y) ^ 2 + 4 * x * y) := by
  unfold edgeF
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Core algebraic identity:
`(J(a)(x + y) - a(x - y))² - f(x, y)² = (1/2) (2 a (x + y) - J(a)(x - y))²`. -/
lemma legendre_sq_diff (a x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (tiltJ a * (x + y) - a * (x - y)) ^ 2 - (edgeF x y) ^ 2 =
      (1 / 2 : ℝ) * (2 * a * (x + y) - tiltJ a * (x - y)) ^ 2 := by
  rw [edgeF_sq hx hy]
  have hJ2 : (tiltJ a) ^ 2 = 8 + 2 * a ^ 2 := tiltJ_sq a
  nlinarith [hJ2]

lemma tiltJ_linear_nonneg (a : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ tiltJ a * (x + y) - a * (x - y) := by
  have ha : |a| ≤ tiltJ a := by
    have hsq : |a| ^ 2 ≤ (tiltJ a) ^ 2 := by rw [sq_abs, tiltJ_sq]; nlinarith
    nlinarith [abs_nonneg a, tiltJ_pos a]
  have hq : |x - y| ≤ x + y := by rw [abs_le]; constructor <;> linarith
  have hmul : a * (x - y) ≤ |a| * |x - y| := by
    rw [← abs_mul]; exact le_abs_self _
  have hmul2 : |a| * |x - y| ≤ tiltJ a * (x + y) :=
    mul_le_mul ha hq (abs_nonneg _) (le_of_lt (tiltJ_pos a))
  linarith

/-- Universal Legendre upper bound: `f(x, y) ≤ J(a)(x + y) - a(x - y)` for all `a ∈ ℝ`, `x, y ≥ 0`. -/
lemma edgeF_le_legendre (a : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    edgeF x y ≤ tiltJ a * (x + y) - a * (x - y) := by
  have hdiff := legendre_sq_diff a x y hx hy
  have hsq : (edgeF x y) ^ 2 ≤ (tiltJ a * (x + y) - a * (x - y)) ^ 2 := by
    nlinarith [sq_nonneg (2 * a * (x + y) - tiltJ a * (x - y))]
  nlinarith [edgeF_nonneg x y, tiltJ_linear_nonneg a hx hy]

/-- Exact equality characterization in the Legendre bound. -/
lemma edgeF_eq_legendre_iff (a : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    edgeF x y = tiltJ a * (x + y) - a * (x - y) ↔
      2 * a * (x + y) = tiltJ a * (x - y) := by
  have hdiff := legendre_sq_diff a x y hx hy
  constructor
  · intro heq
    rw [heq, sub_self] at hdiff
    have hsq : (2 * a * (x + y) - tiltJ a * (x - y)) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hrel
    rw [hrel, sub_self, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hdiff
    nlinarith [edgeF_nonneg x y, tiltJ_linear_nonneg a hx hy]

/-- Minimizing tilt for nonnegative `x, y` with `x + y > 0`. -/
def optEdgeTilt (x y : ℝ) : ℝ :=
  invTilt ((x - y) / (x + y))

lemma optEdgeTilt_abs_lt_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |optEdgeTilt x y| < 2 := by
  apply invTilt_abs_lt_two
  have hxy : 0 < x + y := by linarith
  rw [abs_div, abs_of_pos hxy, div_lt_one hxy, abs_lt]
  constructor <;> linarith

lemma optEdgeTilt_abs_le_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    |optEdgeTilt x y| ≤ 2 := by
  apply invTilt_abs_le_two
  rw [abs_div, abs_of_pos hxy, div_le_one hxy, abs_le]
  constructor <;> linarith

lemma edgeF_eq_optEdgeTilt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    edgeF x y = tiltJ (optEdgeTilt x y) * (x + y) - optEdgeTilt x y * (x - y) := by
  rw [edgeF_eq_legendre_iff _ hx hy]
  have ht_abs : |(x - y) / (x + y)| ≤ 1 := by
    rw [abs_div, abs_of_pos hxy, div_le_one hxy, abs_le]; constructor <;> linarith
  have ht2 : ((x - y) / (x + y)) ^ 2 < 2 := by
    have : ((x - y) / (x + y)) ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (show |(x - y) / (x + y)| ≤ |1| by simpa using ht_abs); linarith
    linarith
  have hrel := two_mul_invTilt_div_tiltJ ht2
  change 2 * optEdgeTilt x y / tiltJ (optEdgeTilt x y) = (x - y) / (x + y) at hrel
  have hJ := tiltJ_pos (optEdgeTilt x y)
  field_simp [ne_of_gt hJ, ne_of_gt hxy] at hrel
  linarith

/-- Midpoint concavity of `edgeF` on nonnegative inputs. For positive inputs with
`x₁ y₂ ≠ x₂ y₁`, `edgeF_midpoint_strict` gives the strict inequality. -/
lemma edgeF_midpoint_ge {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁)
    (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) :
    (edgeF x₁ y₁ + edgeF x₂ y₂) / 2 ≤ edgeF ((x₁ + x₂) / 2) ((y₁ + y₂) / 2) := by
  by_cases hm : (x₁ + x₂) / 2 + (y₁ + y₂) / 2 = 0
  · have h1 : x₁ = 0 := by linarith
    have h2 : x₂ = 0 := by linarith
    have h3 : y₁ = 0 := by linarith
    have h4 : y₂ = 0 := by linarith
    subst h1 h2 h3 h4; simp [edgeF]
  · have hmpos : 0 < (x₁ + x₂) / 2 + (y₁ + y₂) / 2 :=
      lt_of_le_of_ne (by linarith) (Ne.symm hm)
    let a := optEdgeTilt ((x₁ + x₂) / 2) ((y₁ + y₂) / 2)
    have heq := edgeF_eq_optEdgeTilt (x := (x₁ + x₂) / 2) (y := (y₁ + y₂) / 2)
      (by linarith) (by linarith) hmpos
    have h1 := edgeF_le_legendre a hx₁ hy₁
    have h2 := edgeF_le_legendre a hx₂ hy₂
    linarith

lemma edgeF_midpoint_strict {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁)
    (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) (hneq : x₁ * y₂ ≠ x₂ * y₁) :
    (edgeF x₁ y₁ + edgeF x₂ y₂) / 2 < edgeF ((x₁ + x₂) / 2) ((y₁ + y₂) / 2) := by
  have hmpos : 0 < (x₁ + x₂) / 2 + (y₁ + y₂) / 2 := by linarith
  let a := optEdgeTilt ((x₁ + x₂) / 2) ((y₁ + y₂) / 2)
  have heq := edgeF_eq_optEdgeTilt (x := (x₁ + x₂) / 2) (y := (y₁ + y₂) / 2)
    (by linarith) (by linarith) hmpos
  have h1 := edgeF_le_legendre a (le_of_lt hx₁) (le_of_lt hy₁)
  have h2 := edgeF_le_legendre a (le_of_lt hx₂) (le_of_lt hy₂)
  by_contra hle
  push Not at hle
  have he1 : edgeF x₁ y₁ = tiltJ a * (x₁ + y₁) - a * (x₁ - y₁) := by linarith
  have he2 : edgeF x₂ y₂ = tiltJ a * (x₂ + y₂) - a * (x₂ - y₂) := by linarith
  have hr1 := (edgeF_eq_legendre_iff a (le_of_lt hx₁) (le_of_lt hy₁)).mp he1
  have hr2 := (edgeF_eq_legendre_iff a (le_of_lt hx₂) (le_of_lt hy₂)).mp he2
  have hJ : tiltJ a ≠ 0 := ne_of_gt (tiltJ_pos a)
  have hcross : tiltJ a * ((x₁ - y₁) * (x₂ + y₂) - (x₂ - y₂) * (x₁ + y₁)) = 0 := by
    calc tiltJ a * ((x₁ - y₁) * (x₂ + y₂) - (x₂ - y₂) * (x₁ + y₁))
        = (tiltJ a * (x₁ - y₁)) * (x₂ + y₂) - (tiltJ a * (x₂ - y₂)) * (x₁ + y₁) := by ring
      _ = (2 * a * (x₁ + y₁)) * (x₂ + y₂) - (2 * a * (x₂ + y₂)) * (x₁ + y₁) := by rw [← hr1, ← hr2]
      _ = 0 := by ring
  have hzero : (x₁ - y₁) * (x₂ + y₂) - (x₂ - y₂) * (x₁ + y₁) = 0 :=
    (mul_eq_zero.mp hcross).resolve_left hJ
  apply hneq
  linarith

/-! ### 3. `objW` Upper Bound, `M = 2` Product Criterion, Homogeneity, and Continuity -/

lemma objW_eq_sum_edgeF {d : ℕ} (u z : Fin d → ℝ) :
    objW u z = ∑ k : Fin d, (edgeF (z (cycleEdge k).1) (z (cycleEdge k).2) +
      u k * (z (cycleEdge k).1 - z (cycleEdge k).2)) / tiltJ (u k) := rfl

lemma objW_smul_nonneg {d : ℕ} (u z : Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    objW u (c • z) = c * objW u z := by
  unfold objW
  rw [Finset.mul_sum]
  congr 1; ext k
  have hsq : Real.sqrt ((c * z (cycleEdge k).1 + c * z (cycleEdge k).2) ^ 2 +
      4 * (c * z (cycleEdge k).1) * (c * z (cycleEdge k).2)) =
      c * Real.sqrt ((z (cycleEdge k).1 + z (cycleEdge k).2) ^ 2 +
        4 * z (cycleEdge k).1 * z (cycleEdge k).2) := by
    rw [show (c * z (cycleEdge k).1 + c * z (cycleEdge k).2) ^ 2 +
          4 * (c * z (cycleEdge k).1) * (c * z (cycleEdge k).2) =
        c ^ 2 * ((z (cycleEdge k).1 + z (cycleEdge k).2) ^ 2 +
          4 * z (cycleEdge k).1 * z (cycleEdge k).2) by ring,
        Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  simp only [Pi.smul_apply, smul_eq_mul, hsq]
  ring

lemma objW_le_two_mul_sum {d : ℕ} (u : Fin d → ℝ) {z : Fin d → ℝ} (hz : ∀ i, 0 ≤ z i) :
    objW u z ≤ 2 * ∑ i : Fin d, z i := by
  rw [objW_eq_sum_edgeF]
  calc ∑ k : Fin d, (edgeF (z (cycleEdge k).1) (z (cycleEdge k).2) +
        u k * (z (cycleEdge k).1 - z (cycleEdge k).2)) / tiltJ (u k)
      ≤ ∑ k : Fin d, (z (cycleEdge k).1 + z (cycleEdge k).2) := by
        apply Finset.sum_le_sum; intro k _
        have hJ := tiltJ_pos (u k)
        have hle := edgeF_le_legendre (u k) (hz (cycleEdge k).1) (hz (cycleEdge k).2)
        rw [div_le_iff₀ hJ]
        linarith
    _ = (∑ k : Fin d, z k) + (∑ k : Fin d, z (cycleEdge k).2) := by
        rw [Finset.sum_add_distrib]; rfl
    _ = 2 * ∑ i : Fin d, z i := by
        rw [sum_cycleEdge_snd]; ring

lemma objW_le_two {d : ℕ} (u : Fin d → ℝ) {z : Fin d → ℝ} (hz : IsProbSimplex z) :
    objW u z ≤ 2 := by
  simpa [hz.2] using objW_le_two_mul_sum u hz.1

lemma continuous_objW {d : ℕ} (u : Fin d → ℝ) : Continuous (objW u) := by
  unfold objW
  refine continuous_finsetSum _ fun k _ => ?_
  have h1 : Continuous (fun z : Fin d → ℝ => z (cycleEdge k).1) := continuous_apply _
  have h2 : Continuous (fun z : Fin d → ℝ => z (cycleEdge k).2) := continuous_apply _
  fun_prop

/-- Exact characterization of `objW u z = 2` on the simplex when `|u_k| < 2`. -/
lemma objW_eq_two_iff_ratios {d : ℕ} {u : Fin d → ℝ} (hu : ∀ k, |u k| < 2)
    {z : Fin d → ℝ} (hz : IsProbSimplex z) :
    objW u z = 2 ↔
      ∀ k : Fin d,
        z (cycleEdge k).2 =
          ((1 - 2 * u k / tiltJ (u k)) / (1 + 2 * u k / tiltJ (u k))) * z (cycleEdge k).1 := by
  have hterm : ∀ k : Fin d,
      (edgeF (z (cycleEdge k).1) (z (cycleEdge k).2) +
        u k * (z (cycleEdge k).1 - z (cycleEdge k).2)) / tiltJ (u k) ≤
      z (cycleEdge k).1 + z (cycleEdge k).2 := by
    intro k
    rw [div_le_iff₀ (tiltJ_pos (u k))]
    linarith [edgeF_le_legendre (u k) (hz.1 (cycleEdge k).1) (hz.1 (cycleEdge k).2)]
  have hsum : ∑ k : Fin d, (z (cycleEdge k).1 + z (cycleEdge k).2) = 2 := by
    rw [Finset.sum_add_distrib]
    change (∑ k : Fin d, z k) + (∑ k : Fin d, z (cycleEdge k).2) = 2
    rw [sum_cycleEdge_snd, hz.2]; ring
  have hiff : objW u z = 2 ↔
      ∀ k ∈ (Finset.univ : Finset (Fin d)),
        (edgeF (z (cycleEdge k).1) (z (cycleEdge k).2) +
          u k * (z (cycleEdge k).1 - z (cycleEdge k).2)) / tiltJ (u k) =
        z (cycleEdge k).1 + z (cycleEdge k).2 := by
    calc objW u z = 2
        ↔ objW u z = ∑ k : Fin d, (z (cycleEdge k).1 + z (cycleEdge k).2) := by rw [hsum]
      _ ↔ _ := Finset.sum_eq_sum_iff_of_le (fun k _ => hterm k)
  rw [hiff]
  constructor
  · intro hall k
    have heq := hall k (Finset.mem_univ k)
    have hJ := tiltJ_pos (u k)
    rw [div_eq_iff (ne_of_gt hJ)] at heq
    have hleg : edgeF (z (cycleEdge k).1) (z (cycleEdge k).2) =
        tiltJ (u k) * (z (cycleEdge k).1 + z (cycleEdge k).2) -
        u k * (z (cycleEdge k).1 - z (cycleEdge k).2) := by linarith
    have hrel := (edgeF_eq_legendre_iff (u k) (hz.1 (cycleEdge k).1) (hz.1 (cycleEdge k).2)).mp hleg
    have hpos := one_add_two_mul_div_tiltJ_pos (hu k)
    have hJadd : tiltJ (u k) + 2 * u k ≠ 0 := by
      have : 0 < tiltJ (u k) + 2 * u k := by
        have := mul_pos hpos hJ
        field_simp [ne_of_gt hJ] at this
        linarith
      exact ne_of_gt this
    field_simp [ne_of_gt hJ, ne_of_gt hpos, hJadd]
    linarith
  · intro hall k _
    have hrel := hall k
    have hJ := tiltJ_pos (u k)
    have hpos := one_add_two_mul_div_tiltJ_pos (hu k)
    have hJadd : tiltJ (u k) + 2 * u k ≠ 0 := by
      have : 0 < tiltJ (u k) + 2 * u k := by
        have := mul_pos hpos hJ
        field_simp [ne_of_gt hJ] at this
        linarith
      exact ne_of_gt this
    have h2 : 2 * u k * (z (cycleEdge k).1 + z (cycleEdge k).2) =
        tiltJ (u k) * (z (cycleEdge k).1 - z (cycleEdge k).2) := by
      field_simp [ne_of_gt hJ, ne_of_gt hpos, hJadd] at hrel
      linarith
    have hleg := (edgeF_eq_legendre_iff (u k) (hz.1 (cycleEdge k).1) (hz.1 (cycleEdge k).2)).mpr h2
    rw [div_eq_iff (ne_of_gt hJ)]
    linarith

/-- Product criterion for attaining `M = 2` on the probability simplex. -/
lemma exists_simplex_objW_eq_two_iff {d : ℕ} (hd : 0 < d) {u : Fin d → ℝ}
    (hu : ∀ k, |u k| < 2) :
    (∃ z : Fin d → ℝ, IsProbSimplex z ∧ objW u z = 2) ↔
      ∏ k : Fin d, (1 - 2 * u k / tiltJ (u k)) / (1 + 2 * u k / tiltJ (u k)) = 1 := by
  let r : Fin d → ℝ := fun k => (1 - 2 * u k / tiltJ (u k)) / (1 + 2 * u k / tiltJ (u k))
  have hr_pos : ∀ k, 0 < r k := fun k =>
    div_pos (one_sub_two_mul_div_tiltJ_pos (hu k)) (one_add_two_mul_div_tiltJ_pos (hu k))
  let rNat : ℕ → ℝ := fun k => if hk : k < d then r ⟨k, hk⟩ else 1
  have hprod_d : (∏ k ∈ Finset.range d, rNat k) = ∏ k : Fin d, r k := by
    refine Finset.prod_bij (fun j hj => ⟨j, Finset.mem_range.mp hj⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => congrArg Fin.val hab)
      (fun j _ => ⟨j.val, Finset.mem_range.mpr j.isLt, by ext; rfl⟩)
      (fun j hj => by simp [rNat, Finset.mem_range.mp hj])
  constructor
  · rintro ⟨z, hz, h2⟩
    have hrat := (objW_eq_two_iff_ratios hu hz).mp h2
    have hind : ∀ m : ℕ, m ≤ d →
        z ⟨m % d, Nat.mod_lt _ hd⟩ = (∏ k ∈ Finset.range m, rNat k) * z ⟨0, hd⟩ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : m < d := hm
        have hstep := hrat ⟨m, hm'⟩
        have he1 : (cycleEdge ⟨m, hm'⟩).1 = ⟨m % d, Nat.mod_lt _ hd⟩ := by
          ext; exact (Nat.mod_eq_of_lt hm').symm
        have he2 : (cycleEdge ⟨m, hm'⟩).2 = ⟨(m + 1) % d, Nat.mod_lt _ hd⟩ := rfl
        rw [he1, he2] at hstep
        rw [hstep, ih (Nat.le_of_lt hm'), Finset.prod_range_succ]
        simp only [rNat, hm', ↓reduceDIte]
        ring
    have hz0_pos : 0 < z ⟨0, hd⟩ := by
      by_contra hle
      have hz0 : z ⟨0, hd⟩ = 0 := le_antisymm (not_lt.mp hle) (hz.1 _)
      have hall0 : ∀ i : Fin d, z i = 0 := by
        intro i
        have hi := hind i.val (Nat.le_of_lt i.isLt)
        have hmod : (⟨i.val % d, Nat.mod_lt _ hd⟩ : Fin d) = i := by
          ext; exact Nat.mod_eq_of_lt i.isLt
        rw [hmod, hz0, mul_zero] at hi
        exact hi
      have hsum0 : ∑ i : Fin d, z i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
      linarith [hz.2]
    have hfull := hind d le_rfl
    have hmod0 : (⟨d % d, Nat.mod_lt _ hd⟩ : Fin d) = ⟨0, hd⟩ := by ext; simp
    rw [hmod0, hprod_d] at hfull
    exact mul_right_cancel₀ (ne_of_gt hz0_pos) (by linarith)
  · intro hprod1
    let w : Fin d → ℝ := fun i => ∏ k ∈ Finset.range i.val, rNat k
    have hw_pos : ∀ i : Fin d, 0 < w i := fun i =>
      Finset.prod_pos fun k _ => by
        simp only [rNat]; split_ifs with hk; exact hr_pos _; exact zero_lt_one
    have hW_pos : 0 < ∑ i : Fin d, w i :=
      Finset.sum_pos (fun i _ => hw_pos i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    let z : Fin d → ℝ := fun i => w i / ∑ j : Fin d, w j
    have hz : IsProbSimplex z := by
      refine ⟨fun i => div_nonneg (le_of_lt (hw_pos i)) (le_of_lt hW_pos), ?_⟩
      simp only [z, ← Finset.sum_div, div_self (ne_of_gt hW_pos)]
    refine ⟨z, hz, (objW_eq_two_iff_ratios hu hz).mpr fun k => ?_⟩
    change w (cycleEdge k).2 / ∑ j : Fin d, w j = r k * (w k / ∑ j : Fin d, w j)
    rw [← mul_div_assoc]
    congr 1
    by_cases hlast : k.val + 1 < d
    · have hval : ((cycleEdge k).2).val = k.val + 1 := Nat.mod_eq_of_lt hlast
      simp only [w, hval, Finset.prod_range_succ, rNat, k.isLt, ↓reduceDIte, mul_comm]
    · have hk : k.val + 1 = d := by omega
      have hval : ((cycleEdge k).2).val = 0 := by
        change (k.val + 1) % d = 0; rw [hk, Nat.mod_self]
      have hstep : r k * w k = 1 := by
        calc r k * w k = w k * rNat k.val := by simp only [rNat, k.isLt, ↓reduceDIte]; ring
          _ = ∏ j ∈ Finset.range (k.val + 1), rNat j := by rw [Finset.prod_range_succ]
          _ = ∏ j ∈ Finset.range d, rNat j := by rw [hk]
          _ = ∏ j : Fin d, r j := hprod_d
          _ = 1 := hprod1
      simp only [w, hval, Finset.range_zero, Finset.prod_empty, hstep]

private lemma finset_prod_le_one_of_nonneg_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith [Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))]

/-- For nonuniform positive `c`, the printed nonnegative tilts satisfy `∏ (1-b_k)/(1+b_k) < 1`. -/
lemma printedU_prod_lt_one {d : ℕ} (hd : 0 < d) {c : Fin d → ℝ}
    (hc : ∀ i, 0 < c i) (hne : ∃ i j, c i ≠ c j) :
    ∏ k : Fin d,
      (1 - 2 * printedU c k / tiltJ (printedU c k)) /
      (1 + 2 * printedU c k / tiltJ (printedU c k)) < 1 := by
  have hu_nonneg : ∀ k : Fin d, 0 ≤ printedU c k := fun k => by
    unfold printedU; positivity
  have hu_lt : ∀ k : Fin d, |printedU c k| < 2 := fun k => (printedU_lt_two_and_sin_arctan hc k).1
  have hle : ∀ k : Fin d,
      (1 - 2 * printedU c k / tiltJ (printedU c k)) /
      (1 + 2 * printedU c k / tiltJ (printedU c k)) ≤ 1 := by
    intro k
    have hpos := one_add_two_mul_div_tiltJ_pos (hu_lt k)
    have hnn : 0 ≤ 2 * printedU c k / tiltJ (printedU c k) :=
      div_nonneg (mul_nonneg zero_le_two (hu_nonneg k)) (le_of_lt (tiltJ_pos _))
    rw [div_le_one hpos]; linarith
  have hpos_term : ∀ k : Fin d,
      0 < (1 - 2 * printedU c k / tiltJ (printedU c k)) /
          (1 + 2 * printedU c k / tiltJ (printedU c k)) := fun k =>
    div_pos (one_sub_two_mul_div_tiltJ_pos (hu_lt k)) (one_add_two_mul_div_tiltJ_pos (hu_lt k))
  have hex : ∃ k₀ : Fin d, c (cycleEdge k₀).1 ≠ c (cycleEdge k₀).2 := by
    by_contra hall
    push Not at hall
    have hconst : ∀ m (hm : m < d), c ⟨m, hm⟩ = c ⟨0, hd⟩ := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hm' : m < d := Nat.lt_of_succ_lt hm
        have hstep := hall ⟨m, hm'⟩
        have h2 : (cycleEdge ⟨m, hm'⟩).2 = ⟨m + 1, hm⟩ := by
          ext; exact Nat.mod_eq_of_lt hm
        rw [h2] at hstep
        exact hstep.symm.trans (ih hm')
    obtain ⟨i, j, hij⟩ := hne
    exact hij ((hconst i.val i.isLt).trans (hconst j.val j.isLt).symm)
  obtain ⟨k₀, hk₀⟩ := hex
  have hlt_k0 :
      (1 - 2 * printedU c k₀ / tiltJ (printedU c k₀)) /
      (1 + 2 * printedU c k₀ / tiltJ (printedU c k₀)) < 1 := by
    have hpos := one_add_two_mul_div_tiltJ_pos (hu_lt k₀)
    have hden_pos : 0 < (c (cycleEdge k₀).1) ^ 2 + (c (cycleEdge k₀).2) ^ 2 :=
      add_pos (sq_pos_of_pos (hc (cycleEdge k₀).1)) (sq_pos_of_pos (hc (cycleEdge k₀).2))
    have ht_ne : printedT c k₀ ≠ 0 := by
      unfold printedT
      rw [div_ne_zero_iff]
      refine ⟨?_, ne_of_gt hden_pos⟩
      intro hsq
      have h1 : (c (cycleEdge k₀).1) ^ 2 = (c (cycleEdge k₀).2) ^ 2 := sub_eq_zero.mp hsq
      exact hk₀ (by nlinarith [hc (cycleEdge k₀).1, hc (cycleEdge k₀).2])
    have hu_pos : 0 < printedU c k₀ := by
      unfold printedU
      have ht_abs : |printedT c k₀| < 1 := by
        unfold printedT
        rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos, abs_lt]
        constructor <;> nlinarith [sq_pos_of_pos (hc (cycleEdge k₀).1), sq_pos_of_pos (hc (cycleEdge k₀).2)]
      have ht2 : (printedT c k₀) ^ 2 < 1 := by
        have := sq_lt_sq.mpr (show |printedT c k₀| < |1| by simpa using ht_abs); linarith
      exact div_pos (mul_pos zero_lt_two (abs_pos.mpr ht_ne)) (Real.sqrt_pos.mpr (by linarith))
    have hb_pos : 0 < 2 * printedU c k₀ / tiltJ (printedU c k₀) :=
      div_pos (mul_pos zero_lt_two hu_pos) (tiltJ_pos _)
    rw [div_lt_one hpos]; linarith
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hrest_le := finset_prod_le_one_of_nonneg_le_one (Finset.univ.erase k₀)
    (fun k => (1 - 2 * printedU c k / tiltJ (printedU c k)) /
              (1 + 2 * printedU c k / tiltJ (printedU c k)))
    (fun k _ => le_of_lt (hpos_term k)) (fun k _ => hle k)
  calc ((1 - 2 * printedU c k₀ / tiltJ (printedU c k₀)) /
          (1 + 2 * printedU c k₀ / tiltJ (printedU c k₀))) *
        (∏ k ∈ Finset.univ.erase k₀,
          (1 - 2 * printedU c k / tiltJ (printedU c k)) /
          (1 + 2 * printedU c k / tiltJ (printedU c k)))
      ≤ ((1 - 2 * printedU c k₀ / tiltJ (printedU c k₀)) /
          (1 + 2 * printedU c k₀ / tiltJ (printedU c k₀))) * 1 :=
        mul_le_mul_of_nonneg_left hrest_le (le_of_lt (hpos_term k₀))
    _ < 1 := by linarith

/-! ### 4. Existence, Strict Positivity, and Uniqueness of `z*` -/

lemma isCompact_probSimplex (d : ℕ) : IsCompact {z : Fin d → ℝ | IsProbSimplex z} := by
  have hclosed : IsClosed {z : Fin d → ℝ | IsProbSimplex z} := by
    have h1 : IsClosed {z : Fin d → ℝ | ∀ i : Fin d, 0 ≤ z i} := by
      have : {z : Fin d → ℝ | ∀ i : Fin d, 0 ≤ z i} =
          ⋂ i : Fin d, (fun z : Fin d → ℝ => z i) ⁻¹' Set.Ici 0 := by ext z; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)
    have h2 : IsClosed {z : Fin d → ℝ | ∑ i : Fin d, z i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hbdd : Bornology.IsBounded {z : Fin d → ℝ | IsProbSimplex z} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)]
    refine ⟨1, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hz.1 i)]
    calc z i ≤ ∑ j : Fin d, z j := Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ i)
      _ = 1 := hz.2
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

lemma exists_max_objW {d : ℕ} (hd : 0 < d) (u : Fin d → ℝ) :
    ∃ zStar : Fin d → ℝ, IsProbSimplex zStar ∧
      ∀ z : Fin d → ℝ, IsProbSimplex z → objW u z ≤ objW u zStar := by
  have hne : ({z : Fin d → ℝ | IsProbSimplex z}).Nonempty := by
    refine ⟨fun _ => 1 / (d : ℝ), ?_⟩
    refine ⟨fun _ => by positivity, ?_⟩
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
    simp [Finset.sum_const, nsmul_eq_mul, hdR]
  obtain ⟨zStar, hzStar, hmax⟩ := (isCompact_probSimplex d).exists_isMaxOn hne (continuous_objW u).continuousOn
  exact ⟨zStar, hzStar, fun z hz => hmax hz⟩

lemma six_sub_div_tiltJ_gt_one {u : ℝ} (hu : |u| < 2) :
    1 < (6 - u) / tiltJ u := by
  have hJ := tiltJ_pos u
  rw [one_lt_div hJ]
  have hu_le : -2 < u ∧ u < 2 := abs_lt.mp hu
  have hsq : (tiltJ u) ^ 2 < (6 - u) ^ 2 := by rw [tiltJ_sq]; nlinarith
  nlinarith [hJ]

lemma six_add_div_tiltJ_gt_one {u : ℝ} (hu : |u| < 2) :
    1 < (6 + u) / tiltJ u := by
  have hJ := tiltJ_pos u
  rw [one_lt_div hJ]
  have hu_le : -2 < u ∧ u < 2 := abs_lt.mp hu
  have hsq : (tiltJ u) ^ 2 < (6 + u) ^ 2 := by rw [tiltJ_sq]; nlinarith
  nlinarith [hJ]

lemma edgeF_boundary_gain_right {x α ε : ℝ} (hx : 0 < x) (hα : 0 < α) (hε : 0 < ε) :
    2 * (6 * ε * α) / (Real.sqrt (1 + 6 * (ε * α / x) + (ε * α / x) ^ 2) + 1) ≤
      edgeF x (ε * α) - edgeF x 0 := by
  unfold edgeF
  have h0 : 2 * Real.sqrt ((x + 0) ^ 2 + 4 * x * 0) = 2 * x := by
    rw [add_zero, mul_zero, add_zero, Real.sqrt_sq (le_of_lt hx)]
  rw [h0]
  set r := ε * α / x
  have hr : 0 < r := by positivity
  have hεα : ε * α = x * r := by simp only [r]; field_simp [ne_of_gt hx]
  have hrad : (x + ε * α) ^ 2 + 4 * x * (ε * α) = x ^ 2 * (1 + 6 * r + r ^ 2) := by
    rw [hεα]; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq (le_of_lt hx)]
  set s := Real.sqrt (1 + 6 * r + r ^ 2)
  have hs_pos : 0 < s + 1 := by positivity
  have hs2 : s ^ 2 = 1 + 6 * r + r ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff : (s - 1) * (s + 1) = 6 * r + r ^ 2 := by linarith
  have hstep : s - 1 = (6 * r + r ^ 2) / (s + 1) := by
    rw [eq_div_iff (ne_of_gt hs_pos)]; exact hdiff
  calc 2 * (6 * ε * α) / (s + 1) = 2 * x * (6 * r) / (s + 1) := by
        have : 6 * ε * α = 6 * (x * r) := by linarith
        rw [this]; ring
    _ ≤ 2 * x * (6 * r + r ^ 2) / (s + 1) := by
        gcongr; nlinarith [sq_nonneg r]
    _ = 2 * x * (s - 1) := by rw [hstep]; ring
    _ = 2 * (x * s) - 2 * x := by ring

lemma edgeF_comm (x y : ℝ) : edgeF x y = edgeF y x := by
  unfold edgeF; ring_nf

private lemma nat_mod_add_inj {d s a b : ℕ} (ha : a < d) (hb : b < d)
    (heq : (s + a) % d = (s + b) % d) : a = b := by
  have hd : 0 < d := by omega
  have h1 : (s % d + a) % d = (s % d + b) % d := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact heq
  set r := s % d
  have hr : r < d := Nat.mod_lt s hd
  have hmod : ∀ t < d, (r + t) % d = if r + t < d then r + t else r + t - d := by
    intro t ht
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod a ha, hmod b hb] at h1
  split_ifs at h1 <;> omega

private lemma internal_edge_gain {u x y ε : ℝ} (hu : |u| < 2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hε : 0 < ε) (hrat : y = ((1 - 2 * u / tiltJ u) / (1 + 2 * u / tiltJ u)) * x) :
    (edgeF (ε * x) (ε * y) + u * (ε * x - ε * y)) / tiltJ u = ε * (x + y) := by
  have hJ := tiltJ_pos u
  have hpos_den := one_add_two_mul_div_tiltJ_pos hu
  have hJadd : tiltJ u + 2 * u ≠ 0 := by
    have : 0 < tiltJ u + 2 * u := by
      have := mul_pos hpos_den hJ
      field_simp [ne_of_gt hJ] at this
      linarith
    exact ne_of_gt this
  have hrel : 2 * u * (ε * x + ε * y) = tiltJ u * (ε * x - ε * y) := by
    have hr1 : 2 * u * (x + y) = tiltJ u * (x - y) := by
      field_simp [ne_of_gt hJ, ne_of_gt hpos_den, hJadd] at hrat
      linarith
    nlinarith
  have hleg := (edgeF_eq_legendre_iff u (mul_nonneg (le_of_lt hε) hx)
    (mul_nonneg (le_of_lt hε) hy)).mpr hrel
  rw [hleg]
  field_simp [ne_of_gt hJ]
  ring

/-- Every maximizer of `objW u` on the probability simplex (`d ≥ 4`, `|u_k| < 2`) is strictly positive. -/
lemma max_objW_strict_pos {d : ℕ} (hd : 4 ≤ d) {u : Fin d → ℝ} (hu : ∀ k, |u k| < 2)
    {zStar : Fin d → ℝ} (hzStar : IsProbSimplex zStar)
    (hmax : ∀ z : Fin d → ℝ, IsProbSimplex z → objW u z ≤ objW u zStar) :
    ∀ i : Fin d, 0 < zStar i := by
  have hd0 : 0 < d := by omega
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀_le⟩ := hnot
  have hi₀ : zStar i₀ = 0 := le_antisymm hi₀_le (hzStar.1 i₀)
  have hex_pos : ∃ p : Fin d, 0 < zStar p := by
    by_contra hall0
    push Not at hall0
    have h0 : ∑ i : Fin d, zStar i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hall0 i) (hzStar.1 i)
    linarith [hzStar.2]
  obtain ⟨p, hp⟩ := hex_pos
  have hiter_fwd : ∀ (a : Fin d) (n : ℕ), ((cycleShift d)^[n] a).val = (a.val + n) % d := by
    intro a n
    induction n with
    | zero => simp [Nat.mod_eq_of_lt a.isLt]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (((cycleShift d)^[n] a).val + 1) % d = _
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]
  have hiter_bwd_fwd : ∀ (a : Fin d) (m : ℕ), m ≤ d →
      ((cycleShift d).symm)^[m] a = (cycleShift d)^[d - m] a := by
    intro a m hm
    have h1 : ∀ n (x : Fin d), (cycleShift d)^[n] (((cycleShift d).symm)^[n] x) = x := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
    have h1a := h1 m a
    have h2 : (cycleShift d)^[m] ((cycleShift d)^[d - m] a) = a := by
      rw [← Function.iterate_add_apply, show m + (d - m) = d by omega]
      ext; rw [hiter_fwd, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    exact (cycleShift d).bijective.injective.iterate m (h1a.trans h2.symm)
  have hex_start : ∃ s : Fin d, zStar s = 0 ∧ 0 < zStar ((cycleShift d).symm s) := by
    have hhit : ∃ m : ℕ, 0 < zStar (((cycleShift d).symm)^[m] i₀) := by
      let m := (i₀.val + d - p.val) % d
      have hm_le : m ≤ d := Nat.le_of_lt (Nat.mod_lt _ hd0)
      refine ⟨m, ?_⟩
      rw [hiter_bwd_fwd i₀ m hm_le]
      have heq : (cycleShift d)^[d - m] i₀ = p := by
        ext
        rw [hiter_fwd]
        have hm_lt : m < d := Nat.mod_lt _ hd0
        have hp_lt : p.val < d := p.isLt
        have hi_lt : i₀.val < d := i₀.isLt
        have hpm : (p.val + m) % d = i₀.val := by
          have : (p.val + (i₀.val + d - p.val) % d) % d = (p.val + (i₀.val + d - p.val)) % d :=
            Nat.add_mod_mod _ _ _
          rw [show m = (i₀.val + d - p.val) % d from rfl, this,
              show p.val + (i₀.val + d - p.val) = i₀.val + d by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
        have hadd : (i₀.val + (d - m) + m) % d = i₀.val := by
          rw [show i₀.val + (d - m) + m = i₀.val + d by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
        have h1 : (m + (i₀.val + (d - m)) % d) % d = (m + p.val) % d := by
          rw [Nat.add_mod_mod, Nat.add_comm m, hadd, Nat.add_comm m, hpm]
        exact nat_mod_add_inj (Nat.mod_lt _ hd0) hp_lt h1
      rw [heq]; exact hp
    classical
    let m0 := Nat.find hhit
    have hm0_pos : 0 < zStar (((cycleShift d).symm)^[m0] i₀) := Nat.find_spec hhit
    have hm0_ne : m0 ≠ 0 := by intro h0; simp [h0, hi₀] at hm0_pos
    let m1 := m0 - 1
    have hm1_lt : m1 < m0 := Nat.sub_lt (Nat.pos_of_ne_zero hm0_ne) Nat.zero_lt_one
    have hm1_zero : zStar (((cycleShift d).symm)^[m1] i₀) = 0 :=
      le_antisymm (not_lt.mp (Nat.find_min hhit hm1_lt)) (hzStar.1 _)
    refine ⟨((cycleShift d).symm)^[m1] i₀, hm1_zero, ?_⟩
    rw [← Function.iterate_succ_apply' (cycleShift d).symm m1 i₀,
        show m1.succ = m0 by omega]
    exact hm0_pos
  obtain ⟨s, hs_zero, hprev_pos⟩ := hex_start
  have hprev_eq : (cycleShift d)^[d - 1] s = (cycleShift d).symm s := by
    ext; rw [hiter_fwd]; rfl
  have hhit_fwd : ∃ m : ℕ, 0 < zStar ((cycleShift d)^[m] s) := ⟨d - 1, by rw [hprev_eq]; exact hprev_pos⟩
  classical
  let r := Nat.find hhit_fwd
  have hr_pos_end : 0 < zStar ((cycleShift d)^[r] s) := Nat.find_spec hhit_fwd
  have hr_ge1 : 1 ≤ r := by
    by_contra hlt; have h0 : r = 0 := by omega
    simp [h0, hs_zero] at hr_pos_end
  have hr_lt_d : r < d := by
    have hle : r ≤ d - 1 := Nat.find_min' hhit_fwd (by rw [hprev_eq]; exact hprev_pos)
    omega
  let vert : ℕ → Fin d := fun m => (cycleShift d)^[m] s
  have hvert_zero : ∀ m < r, zStar (vert m) = 0 := fun m hm =>
    le_antisymm (not_lt.mp (Nat.find_min hhit_fwd hm)) (hzStar.1 _)
  have hvert_inj : ∀ a b, a < d → b < d → vert a = vert b → a = b := by
    intro a b ha hb hab
    have hval := congrArg Fin.val hab
    simp only [vert, hiter_fwd] at hval
    exact nat_mod_add_inj ha hb hval
  let ratio : Fin d → ℝ := fun k => (1 - 2 * u k / tiltJ (u k)) / (1 + 2 * u k / tiltJ (u k))
  have hratio_pos : ∀ k, 0 < ratio k := fun k =>
    div_pos (one_sub_two_mul_div_tiltJ_pos (hu k)) (one_add_two_mul_div_tiltJ_pos (hu k))
  let wRun : ℕ → ℝ := fun m => ∏ t ∈ Finset.range m, ratio (vert t)
  have hwRun_pos : ∀ m, 0 < wRun m := fun m => Finset.prod_pos fun t _ => hratio_pos _
  have hwRun_succ : ∀ m, wRun (m + 1) = ratio (vert m) * wRun m := fun m => by
    simp only [wRun, Finset.prod_range_succ, mul_comm]
  let Wsum : ℝ := ∑ m ∈ Finset.range r, wRun m
  have hWsum_pos : 0 < Wsum :=
    Finset.sum_pos (fun m _ => hwRun_pos m) ⟨0, Finset.mem_range.mpr (by omega)⟩
  let idxOf : Fin d → ℕ := fun i => (i.val + d - s.val) % d
  have hidx_vert : ∀ m < d, idxOf (vert m) = m := by
    intro m hm
    simp only [idxOf, vert, hiter_fwd]
    have hs_lt : s.val < d := s.isLt
    by_cases hsm : s.val + m < d
    · rw [Nat.mod_eq_of_lt hsm, show s.val + m + d - s.val = m + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    · have hmod : (s.val + m) % d = s.val + m - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show s.val + m - d + d - s.val = m by omega, Nat.mod_eq_of_lt hm]
  have hvert_idx : ∀ i : Fin d, vert (idxOf i) = i := by
    intro i; ext
    simp only [vert, hiter_fwd, idxOf]
    have hi : i.val < d := i.isLt
    have hs_lt : s.val < d := s.isLt
    rw [Nat.add_mod_mod, show s.val + (i.val + d - s.val) = i.val + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  let v : Fin d → ℝ := fun i => if idxOf i < r then wRun (idxOf i) / Wsum else 0
  have hv_nonneg : ∀ i, 0 ≤ v i := by
    intro i; simp only [v]; split_ifs
    · exact div_nonneg (le_of_lt (hwRun_pos _)) (le_of_lt hWsum_pos)
    · exact le_rfl
  have hv_vert : ∀ m < r, v (vert m) = wRun m / Wsum := by
    intro m hm
    simp only [v, hidx_vert m (lt_trans hm hr_lt_d), hm, ↓reduceIte]
  have hv_out : ∀ i : Fin d, r ≤ idxOf i → v i = 0 := by
    intro i hi
    simp only [v, not_lt.mpr hi, ↓reduceIte]
  have hv_sum_range : ∑ m ∈ Finset.range r, v (vert m) = 1 := by
    have hcongr : ∑ m ∈ Finset.range r, v (vert m) = ∑ m ∈ Finset.range r, wRun m / Wsum :=
      Finset.sum_congr rfl fun m hm => hv_vert m (Finset.mem_range.mp hm)
    rw [hcongr, ← Finset.sum_div, div_self (ne_of_gt hWsum_pos)]
  have hv_sum : ∑ i : Fin d, v i = 1 := by
    have hbij : ∑ i : Fin d, v i = ∑ m ∈ Finset.range d, v (vert m) := by
      refine Finset.sum_bij (fun i _ => idxOf i)
        (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ hd0))
        (fun a _ b _ hab => by rw [← hvert_idx a, ← hvert_idx b, hab])
        (fun m hm => ⟨vert m, Finset.mem_univ _, hidx_vert m (Finset.mem_range.mp hm)⟩)
        (fun i _ => by rw [hvert_idx i])
    rw [hbij]
    have hsplit : ∑ m ∈ Finset.range r, v (vert m) = ∑ m ∈ Finset.range d, v (vert m) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.le_of_lt hr_lt_d)) fun m hm hmr => ?_
      exact hv_out (vert m) (by rw [hidx_vert m (Finset.mem_range.mp hm)]; exact not_lt.mp (Finset.mem_range.not.mp hmr))
    rw [← hsplit, hv_sum_range]
  let kL : Fin d := vert (d - 1)
  let kR : Fin d := vert (r - 1)
  have hkL_ne_kR : kL ≠ kR := by
    intro heq
    have := hvert_inj (d - 1) (r - 1) (by omega) (by omega) heq
    omega
  have hkL_e1 : (cycleEdge kL).1 = (cycleShift d).symm s := hprev_eq
  have hkL_e2 : (cycleEdge kL).2 = s := by
    change cycleShift d kL = s
    rw [show kL = (cycleShift d).symm s from hprev_eq, Equiv.apply_symm_apply]
  have hkR_e2 : (cycleEdge kR).2 = vert r := by
    change cycleShift d ((cycleShift d)^[r - 1] s) = (cycleShift d)^[r] s
    rw [← Function.iterate_succ_apply' (cycleShift d) (r - 1) s, show (r - 1).succ = r by omega]
  let xL : ℝ := zStar (cycleEdge kL).1
  let yR : ℝ := zStar (cycleEdge kR).2
  let α : ℝ := v s
  let β : ℝ := v (vert (r - 1))
  have hxL : 0 < xL := by dsimp only [xL]; rw [hkL_e1]; exact hprev_pos
  have hyR : 0 < yR := by dsimp only [yR]; rw [hkR_e2]; exact hr_pos_end
  have hα : 0 < α := by
    dsimp only [α]
    rw [show s = vert 0 from rfl, hv_vert 0 (by omega)]
    exact div_pos (hwRun_pos 0) hWsum_pos
  have hβ : 0 < β := by
    dsimp only [β]
    rw [hv_vert (r - 1) (by omega)]
    exact div_pos (hwRun_pos (r - 1)) hWsum_pos
  let ηL : ℝ := ((6 - u kL) - tiltJ (u kL)) / 2
  let ηR : ℝ := ((6 + u kR) - tiltJ (u kR)) / 2
  have hηL : 0 < ηL := by
    dsimp only [ηL]
    have h1 := (one_lt_div (tiltJ_pos (u kL))).mp (six_sub_div_tiltJ_gt_one (hu kL))
    linarith
  have hηR : 0 < ηR := by
    dsimp only [ηR]
    have h1 := (one_lt_div (tiltJ_pos (u kR))).mp (six_add_div_tiltJ_gt_one (hu kR))
    linarith
  let η : ℝ := min (min ηL ηR) 1
  have hη : 0 < η := lt_min (lt_min hηL hηR) zero_lt_one
  have hη_le1 : η ≤ 1 := min_le_right _ _
  let t0 : ℝ := min (η / 24) 1
  have ht0_pos : 0 < t0 := lt_min (by positivity) zero_lt_one
  have ht0_le1 : t0 ≤ 1 := min_le_right _ _
  have ht0_le : t0 ≤ η / 24 := min_le_left _ _
  let ε : ℝ := min (t0 * xL / α) (t0 * yR / β)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hεL : ε * α / xL ≤ t0 := by
    have hle : ε ≤ t0 * xL / α := min_le_left _ _
    rw [div_le_iff₀ hxL]
    have := mul_le_mul_of_nonneg_right hle (le_of_lt hα)
    rw [div_mul_cancel₀ _ (ne_of_gt hα)] at this
    exact this
  have hεR : ε * β / yR ≤ t0 := by
    have hle : ε ≤ t0 * yR / β := min_le_right _ _
    rw [div_le_iff₀ hyR]
    have := mul_le_mul_of_nonneg_right hle (le_of_lt hβ)
    rw [div_mul_cancel₀ _ (ne_of_gt hβ)] at this
    exact this
  have hsqrt_bound : ∀ r' : ℝ, 0 < r' → r' ≤ t0 →
      6 - η < 12 / (Real.sqrt (1 + 6 * r' + r' ^ 2) + 1) := by
    intro r' hr' hr'le
    have hr'1 : r' ≤ 1 := le_trans hr'le ht0_le1
    have hpoly : 1 + 6 * r' + r' ^ 2 ≤ (1 + η / 6) ^ 2 := by
      have : 6 * r' + r' ^ 2 ≤ 7 * r' := by nlinarith
      have : 7 * r' ≤ 7 * (η / 24) := by linarith
      nlinarith [sq_nonneg η]
    have hsq_le : Real.sqrt (1 + 6 * r' + r' ^ 2) ≤ 1 + η / 6 := by
      calc Real.sqrt (1 + 6 * r' + r' ^ 2) ≤ Real.sqrt ((1 + η / 6) ^ 2) := Real.sqrt_le_sqrt hpoly
        _ = 1 + η / 6 := Real.sqrt_sq (by linarith)
    have hden_pos : 0 < Real.sqrt (1 + 6 * r' + r' ^ 2) + 1 := by positivity
    rw [lt_div_iff₀ hden_pos]
    nlinarith [hη, hη_le1]
  let edgeTerm : Fin d → (Fin d → ℝ) → ℝ := fun k z =>
    (edgeF (z (cycleEdge k).1) (z (cycleEdge k).2) +
      u k * (z (cycleEdge k).1 - z (cycleEdge k).2)) / tiltJ (u k)
  have hdiff_sum : objW u (zStar + ε • v) - objW u zStar =
      ∑ k : Fin d, (edgeTerm k (zStar + ε • v) - edgeTerm k zStar) := by
    simp only [objW_eq_sum_edgeF, edgeTerm, Finset.sum_sub_distrib]
  have hedge_bound : ∀ k : Fin d,
      (if k = kL then ε * α * ((6 - η - u kL) / tiltJ (u kL)) else 0) +
      (if k = kR then ε * β * ((6 - η + u kR) / tiltJ (u kR)) else 0) +
      (if idxOf k < r - 1 then ε * (v (cycleEdge k).1 + v (cycleEdge k).2) else 0) ≤
      edgeTerm k (zStar + ε • v) - edgeTerm k zStar := by
    intro k
    have hkL_not_int : ¬ (idxOf kL < r - 1) := by
      rw [show idxOf kL = d - 1 from hidx_vert (d - 1) (by omega)]; omega
    have hkR_not_int : ¬ (idxOf kR < r - 1) := by
      rw [show idxOf kR = r - 1 from hidx_vert (r - 1) (by omega)]; omega
    by_cases hkL : k = kL
    · subst hkL
      simp only [↓reduceIte, hkL_ne_kR, hkL_not_int, add_zero]
      have hv_e1 : v (cycleEdge kL).1 = 0 := by
        apply hv_out
        rw [show (cycleEdge kL).1 = vert (d - 1) from rfl, hidx_vert (d - 1) (by omega)]; omega
      have hz_e2 : zStar (cycleEdge kL).2 = 0 := by rw [hkL_e2]; exact hs_zero
      have hv_e2 : v (cycleEdge kL).2 = α := by rw [hkL_e2]
      have hgain := edgeF_boundary_gain_right hxL hα hε_pos
      have h12 := hsqrt_bound (ε * α / xL) (by positivity) hεL
      have hgain2 : ε * α * (6 - η) ≤ edgeF xL (ε * α) - edgeF xL 0 := by
        have hmul : ε * α * (6 - η) <
            ε * α * (12 / (Real.sqrt (1 + 6 * (ε * α / xL) + (ε * α / xL) ^ 2) + 1)) :=
          mul_lt_mul_of_pos_left h12 (by positivity)
        have heq : ε * α * (12 / (Real.sqrt (1 + 6 * (ε * α / xL) + (ε * α / xL) ^ 2) + 1)) =
            2 * (6 * ε * α) / (Real.sqrt (1 + 6 * (ε * α / xL) + (ε * α / xL) ^ 2) + 1) := by ring
        linarith
      have hJ := tiltJ_pos (u kL)
      change ε * α * ((6 - η - u kL) / tiltJ (u kL)) ≤
        (edgeF (zStar (cycleEdge kL).1 + ε * v (cycleEdge kL).1)
               (zStar (cycleEdge kL).2 + ε * v (cycleEdge kL).2) +
          u kL * ((zStar (cycleEdge kL).1 + ε * v (cycleEdge kL).1) -
                  (zStar (cycleEdge kL).2 + ε * v (cycleEdge kL).2))) / tiltJ (u kL) -
        (edgeF (zStar (cycleEdge kL).1) (zStar (cycleEdge kL).2) +
          u kL * (zStar (cycleEdge kL).1 - zStar (cycleEdge kL).2)) / tiltJ (u kL)
      rw [hv_e1, hz_e2, hv_e2, mul_zero, add_zero, zero_add]
      change ε * α * ((6 - η - u kL) / tiltJ (u kL)) ≤
        (edgeF xL (ε * α) + u kL * (xL - ε * α)) / tiltJ (u kL) -
        (edgeF xL 0 + u kL * (xL - 0)) / tiltJ (u kL)
      have hsub :
          (edgeF xL (ε * α) + u kL * (xL - ε * α)) / tiltJ (u kL) -
          (edgeF xL 0 + u kL * (xL - 0)) / tiltJ (u kL) =
          (edgeF xL (ε * α) - edgeF xL 0 - u kL * (ε * α)) / tiltJ (u kL) := by ring
      rw [hsub, show ε * α * ((6 - η - u kL) / tiltJ (u kL)) =
          (ε * α * (6 - η) - u kL * (ε * α)) / tiltJ (u kL) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hJ)
    · by_cases hkR : k = kR
      · subst hkR
        simp only [hkL, ↓reduceIte, hkR_not_int, zero_add, add_zero]
        have hz_e1 : zStar (cycleEdge kR).1 = 0 := hvert_zero (r - 1) (by omega)
        have hv_e1 : v (cycleEdge kR).1 = β := rfl
        have hv_e2 : v (cycleEdge kR).2 = 0 := by
          apply hv_out; rw [hkR_e2, hidx_vert r hr_lt_d]
        have hgain := edgeF_boundary_gain_right hyR hβ hε_pos
        have h12 := hsqrt_bound (ε * β / yR) (by positivity) hεR
        have hgain2 : ε * β * (6 - η) ≤ edgeF (ε * β) yR - edgeF 0 yR := by
          rw [edgeF_comm (ε * β) yR, edgeF_comm 0 yR]
          have hmul : ε * β * (6 - η) <
              ε * β * (12 / (Real.sqrt (1 + 6 * (ε * β / yR) + (ε * β / yR) ^ 2) + 1)) :=
            mul_lt_mul_of_pos_left h12 (by positivity)
          have heq : ε * β * (12 / (Real.sqrt (1 + 6 * (ε * β / yR) + (ε * β / yR) ^ 2) + 1)) =
              2 * (6 * ε * β) / (Real.sqrt (1 + 6 * (ε * β / yR) + (ε * β / yR) ^ 2) + 1) := by ring
          linarith
        have hJ := tiltJ_pos (u kR)
        change ε * β * ((6 - η + u kR) / tiltJ (u kR)) ≤
          (edgeF (zStar (cycleEdge kR).1 + ε * v (cycleEdge kR).1)
                 (zStar (cycleEdge kR).2 + ε * v (cycleEdge kR).2) +
            u kR * ((zStar (cycleEdge kR).1 + ε * v (cycleEdge kR).1) -
                    (zStar (cycleEdge kR).2 + ε * v (cycleEdge kR).2))) / tiltJ (u kR) -
          (edgeF (zStar (cycleEdge kR).1) (zStar (cycleEdge kR).2) +
            u kR * (zStar (cycleEdge kR).1 - zStar (cycleEdge kR).2)) / tiltJ (u kR)
        rw [hz_e1, hv_e1, hv_e2, mul_zero, add_zero, zero_add]
        change ε * β * ((6 - η + u kR) / tiltJ (u kR)) ≤
          (edgeF (ε * β) yR + u kR * (ε * β - yR)) / tiltJ (u kR) -
          (edgeF 0 yR + u kR * (0 - yR)) / tiltJ (u kR)
        have hsub :
            (edgeF (ε * β) yR + u kR * (ε * β - yR)) / tiltJ (u kR) -
            (edgeF 0 yR + u kR * (0 - yR)) / tiltJ (u kR) =
            (edgeF (ε * β) yR - edgeF 0 yR + u kR * (ε * β)) / tiltJ (u kR) := by ring
        rw [hsub, show ε * β * ((6 - η + u kR) / tiltJ (u kR)) =
            (ε * β * (6 - η) + u kR * (ε * β)) / tiltJ (u kR) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hJ)
      · by_cases hint : idxOf k < r - 1
        · simp only [hkL, hkR, hint, ↓reduceIte, zero_add]
          set m := idxOf k
          have hk_eq : k = vert m := (hvert_idx k).symm
          have he1_eq : (cycleEdge k).1 = vert m := hk_eq
          have he2_eq : (cycleEdge k).2 = vert (m + 1) := by
            change cycleShift d k = (cycleShift d)^[m + 1] s
            rw [hk_eq, Function.iterate_succ_apply']
          have hz1 : zStar (cycleEdge k).1 = 0 := by rw [he1_eq]; exact hvert_zero m (by omega)
          have hz2 : zStar (cycleEdge k).2 = 0 := by rw [he2_eq]; exact hvert_zero (m + 1) (by omega)
          have hrat : v (cycleEdge k).2 = ratio k * v (cycleEdge k).1 := by
            rw [he1_eq, he2_eq, hv_vert m (by omega), hv_vert (m + 1) (by omega),
                hwRun_succ m, ← hk_eq]; ring
          have hgain := internal_edge_gain (hu k) (hv_nonneg (cycleEdge k).1)
            (hv_nonneg (cycleEdge k).2) hε_pos hrat
          change ε * (v (cycleEdge k).1 + v (cycleEdge k).2) ≤
            (edgeF (zStar (cycleEdge k).1 + ε * v (cycleEdge k).1)
                   (zStar (cycleEdge k).2 + ε * v (cycleEdge k).2) +
              u k * ((zStar (cycleEdge k).1 + ε * v (cycleEdge k).1) -
                     (zStar (cycleEdge k).2 + ε * v (cycleEdge k).2))) / tiltJ (u k) -
            (edgeF (zStar (cycleEdge k).1) (zStar (cycleEdge k).2) +
              u k * (zStar (cycleEdge k).1 - zStar (cycleEdge k).2)) / tiltJ (u k)
          rw [hz1, hz2, zero_add, zero_add, show edgeF 0 0 = 0 by simp [edgeF]]
          simp only [sub_self, mul_zero, add_zero, zero_div, sub_zero, hgain, le_rfl]
        · simp only [hkL, hkR, hint, ↓reduceIte, add_zero]
          have hidx_ge : r ≤ idxOf k := by
            by_contra hlt; push Not at hlt
            have heq : idxOf k = r - 1 := by omega
            apply hkR; rw [← hvert_idx k, heq]
          have hv1 : v (cycleEdge k).1 = 0 := hv_out k hidx_ge
          have hv2 : v (cycleEdge k).2 = 0 := by
            apply hv_out
            have hlt_d : idxOf k < d := Nat.mod_lt _ hd0
            have hne_d1 : idxOf k ≠ d - 1 := by
              intro hd1; apply hkL; rw [← hvert_idx k, hd1]
            have hnext : (cycleEdge k).2 = vert (idxOf k + 1) := by
              change cycleShift d k = (cycleShift d)^[idxOf k + 1] s
              rw [Function.iterate_succ_apply']
              exact congrArg (cycleShift d) (hvert_idx k).symm
            rw [hnext, hidx_vert (idxOf k + 1) (by omega)]; omega
          simp [edgeTerm, hv1, hv2]
  have hsum_ge := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hedge_bound k
  rw [← hdiff_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_ge
  have hsum_kL :
      ∑ k : Fin d, (if k = kL then ε * α * ((6 - η - u kL) / tiltJ (u kL)) else 0) =
      ε * α * ((6 - η - u kL) / tiltJ (u kL)) := by
    simp
  have hsum_kR :
      ∑ k : Fin d, (if k = kR then ε * β * ((6 - η + u kR) / tiltJ (u kR)) else 0) =
      ε * β * ((6 - η + u kR) / tiltJ (u kR)) := by
    simp
  have hinternal_sum :
      ∑ k : Fin d, (if idxOf k < r - 1 then ε * (v (cycleEdge k).1 + v (cycleEdge k).2) else 0) =
      ε * (2 - α - β) := by
    have hbij :
        ∑ k : Fin d, (if idxOf k < r - 1 then ε * (v (cycleEdge k).1 + v (cycleEdge k).2) else 0) =
        ∑ m ∈ Finset.range (r - 1), ε * (v (vert m) + v (vert (m + 1))) := by
      have h1 :
          ∑ k : Fin d, (if idxOf k < r - 1 then ε * (v (cycleEdge k).1 + v (cycleEdge k).2) else 0) =
          ∑ m ∈ Finset.range d, if m < r - 1 then ε * (v (vert m) + v (vert (m + 1))) else 0 := by
        refine Finset.sum_bij (fun k _ => idxOf k)
          (fun k _ => Finset.mem_range.mpr (Nat.mod_lt _ hd0))
          (fun a _ b _ hab => by rw [← hvert_idx a, ← hvert_idx b, hab])
          (fun m hm => ⟨vert m, Finset.mem_univ _, hidx_vert m (Finset.mem_range.mp hm)⟩)
          (fun k _ => ?_)
        have hk_eq : k = vert (idxOf k) := (hvert_idx k).symm
        have he2 : (cycleEdge k).2 = vert (idxOf k + 1) := by
          change cycleShift d k = (cycleShift d)^[idxOf k + 1] s
          rw [Function.iterate_succ_apply']
          exact congrArg (cycleShift d) hk_eq
        rw [show (cycleEdge k).1 = vert (idxOf k) from hk_eq, he2]
      rw [h1, ← Finset.sum_filter,
        show (Finset.range d).filter (fun m => m < r - 1) = Finset.range (r - 1) by
          ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    rw [hbij, ← Finset.mul_sum]
    congr 1
    have hfirst : ∑ m ∈ Finset.range (r - 1), v (vert m) = 1 - β := by
      have hsplit : ∑ m ∈ Finset.range r, v (vert m) =
          (∑ m ∈ Finset.range (r - 1), v (vert m)) + v (vert (r - 1)) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.sum_range_succ]
      linarith [hv_sum_range]
    have hsecond : ∑ m ∈ Finset.range (r - 1), v (vert (m + 1)) = 1 - α := by
      have hsplit : ∑ m ∈ Finset.range r, v (vert m) =
          v (vert 0) + ∑ m ∈ Finset.range (r - 1), v (vert (m + 1)) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.sum_range_succ']
        ring
      have hv0 : v (vert 0) = α := rfl
      linarith [hv_sum_range]
    rw [Finset.sum_add_distrib, hfirst, hsecond]
    ring
  rw [hsum_kL, hsum_kR, hinternal_sum] at hsum_ge
  have h1L : 1 < (6 - η - u kL) / tiltJ (u kL) := by
    rw [one_lt_div (tiltJ_pos _)]
    have hηle : η ≤ ηL := le_trans (min_le_left _ _) (min_le_left _ _)
    have hηL_def : ηL = ((6 - u kL) - tiltJ (u kL)) / 2 := rfl
    linarith [hηL]
  have h1R : 1 < (6 - η + u kR) / tiltJ (u kR) := by
    rw [one_lt_div (tiltJ_pos _)]
    have hηle : η ≤ ηR := le_trans (min_le_left _ _) (min_le_right _ _)
    have hηR_def : ηR = ((6 + u kR) - tiltJ (u kR)) / 2 := rfl
    linarith [hηR]
  have hstrict : 2 * ε < objW u (zStar + ε • v) - objW u zStar := by
    have hLgt : ε * α < ε * α * ((6 - η - u kL) / tiltJ (u kL)) :=
      lt_mul_of_one_lt_right (by positivity) h1L
    have hRgt : ε * β < ε * β * ((6 - η + u kR) / tiltJ (u kR)) :=
      lt_mul_of_one_lt_right (by positivity) h1R
    linarith
  have h1e_pos : 0 < 1 + ε := by linarith
  let zε : Fin d → ℝ := (1 + ε)⁻¹ • (zStar + ε • v)
  have hzε : IsProbSimplex zε := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr (le_of_lt h1e_pos))
      (add_nonneg (hzStar.1 i) (mul_nonneg (le_of_lt hε_pos) (hv_nonneg i))), ?_⟩
    simp only [zε, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, hzStar.2, hv_sum]
    field_simp [ne_of_gt h1e_pos]
  have hle_max := hmax zε hzε
  have hhom : objW u zε = (1 + ε)⁻¹ * objW u (zStar + ε • v) :=
    objW_smul_nonneg u (zStar + ε • v) (inv_nonneg.mpr (le_of_lt h1e_pos))
  rw [hhom, inv_mul_le_iff₀ h1e_pos] at hle_max
  have hMle2 : objW u zStar ≤ 2 := objW_le_two u hzStar
  nlinarith

/-- Uniqueness of the maximizer `z*` of `objW u` on the probability simplex (`d ≥ 4`, `|u_k| < 2`). -/
lemma max_objW_unique {d : ℕ} (hd : 4 ≤ d) {u : Fin d → ℝ} (hu : ∀ k, |u k| < 2)
    {z₁ z₂ : Fin d → ℝ} (hz₁ : IsProbSimplex z₁) (hz₂ : IsProbSimplex z₂)
    (hmax₁ : ∀ z : Fin d → ℝ, IsProbSimplex z → objW u z ≤ objW u z₁)
    (heq : objW u z₂ = objW u z₁) : z₂ = z₁ := by
  have hd0 : 0 < d := by omega
  have hmax₂ : ∀ z : Fin d → ℝ, IsProbSimplex z → objW u z ≤ objW u z₂ := fun z hz => by
    rw [heq]; exact hmax₁ z hz
  have hp₁ : ∀ i, 0 < z₁ i := max_objW_strict_pos hd hu hz₁ hmax₁
  have hp₂ : ∀ i, 0 < z₂ i := max_objW_strict_pos hd hu hz₂ hmax₂
  let zM : Fin d → ℝ := fun i => (z₁ i + z₂ i) / 2
  have hzM : IsProbSimplex zM := by
    refine ⟨fun i => by dsimp only [zM]; linarith [hz₁.1 i, hz₂.1 i], ?_⟩
    simp only [zM, ← Finset.sum_div, Finset.sum_add_distrib, hz₁.2, hz₂.2]; norm_num
  have hMle : objW u zM ≤ (objW u z₁ + objW u z₂) / 2 := by
    linarith [hmax₁ zM hzM]
  have hcross : ∀ k : Fin d, z₁ (cycleEdge k).1 * z₂ (cycleEdge k).2 =
      z₂ (cycleEdge k).1 * z₁ (cycleEdge k).2 := by
    intro k
    by_contra hneq
    have hlt_k := edgeF_midpoint_strict (hp₁ (cycleEdge k).1) (hp₁ (cycleEdge k).2)
      (hp₂ (cycleEdge k).1) (hp₂ (cycleEdge k).2) hneq
    have hle_all : ∀ j : Fin d,
        ((edgeF (z₁ (cycleEdge j).1) (z₁ (cycleEdge j).2) +
          u j * (z₁ (cycleEdge j).1 - z₁ (cycleEdge j).2)) / tiltJ (u j) +
         (edgeF (z₂ (cycleEdge j).1) (z₂ (cycleEdge j).2) +
          u j * (z₂ (cycleEdge j).1 - z₂ (cycleEdge j).2)) / tiltJ (u j)) / 2 ≤
        (edgeF (zM (cycleEdge j).1) (zM (cycleEdge j).2) +
          u j * (zM (cycleEdge j).1 - zM (cycleEdge j).2)) / tiltJ (u j) := by
      intro j
      have hJ := tiltJ_pos (u j)
      have hge := edgeF_midpoint_ge (hz₁.1 (cycleEdge j).1) (hz₁.1 (cycleEdge j).2)
        (hz₂.1 (cycleEdge j).1) (hz₂.1 (cycleEdge j).2)
      change _ ≤ (edgeF ((z₁ (cycleEdge j).1 + z₂ (cycleEdge j).1) / 2)
        ((z₁ (cycleEdge j).2 + z₂ (cycleEdge j).2) / 2) +
        u j * ((z₁ (cycleEdge j).1 + z₂ (cycleEdge j).1) / 2 -
               (z₁ (cycleEdge j).2 + z₂ (cycleEdge j).2) / 2)) / tiltJ (u j)
      rw [show (((edgeF (z₁ (cycleEdge j).1) (z₁ (cycleEdge j).2) +
            u j * (z₁ (cycleEdge j).1 - z₁ (cycleEdge j).2)) / tiltJ (u j) +
           (edgeF (z₂ (cycleEdge j).1) (z₂ (cycleEdge j).2) +
            u j * (z₂ (cycleEdge j).1 - z₂ (cycleEdge j).2)) / tiltJ (u j)) / 2) =
          ((edgeF (z₁ (cycleEdge j).1) (z₁ (cycleEdge j).2) +
            edgeF (z₂ (cycleEdge j).1) (z₂ (cycleEdge j).2)) / 2 +
            u j * ((z₁ (cycleEdge j).1 + z₂ (cycleEdge j).1) / 2 -
                   (z₁ (cycleEdge j).2 + z₂ (cycleEdge j).2) / 2)) / tiltJ (u j) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hJ)
    have hlt_k' :
        ((edgeF (z₁ (cycleEdge k).1) (z₁ (cycleEdge k).2) +
          u k * (z₁ (cycleEdge k).1 - z₁ (cycleEdge k).2)) / tiltJ (u k) +
         (edgeF (z₂ (cycleEdge k).1) (z₂ (cycleEdge k).2) +
          u k * (z₂ (cycleEdge k).1 - z₂ (cycleEdge k).2)) / tiltJ (u k)) / 2 <
        (edgeF (zM (cycleEdge k).1) (zM (cycleEdge k).2) +
          u k * (zM (cycleEdge k).1 - zM (cycleEdge k).2)) / tiltJ (u k) := by
      have hJ := tiltJ_pos (u k)
      change _ < (edgeF ((z₁ (cycleEdge k).1 + z₂ (cycleEdge k).1) / 2)
        ((z₁ (cycleEdge k).2 + z₂ (cycleEdge k).2) / 2) +
        u k * ((z₁ (cycleEdge k).1 + z₂ (cycleEdge k).1) / 2 -
               (z₁ (cycleEdge k).2 + z₂ (cycleEdge k).2) / 2)) / tiltJ (u k)
      rw [show (((edgeF (z₁ (cycleEdge k).1) (z₁ (cycleEdge k).2) +
            u k * (z₁ (cycleEdge k).1 - z₁ (cycleEdge k).2)) / tiltJ (u k) +
           (edgeF (z₂ (cycleEdge k).1) (z₂ (cycleEdge k).2) +
            u k * (z₂ (cycleEdge k).1 - z₂ (cycleEdge k).2)) / tiltJ (u k)) / 2) =
          ((edgeF (z₁ (cycleEdge k).1) (z₁ (cycleEdge k).2) +
            edgeF (z₂ (cycleEdge k).1) (z₂ (cycleEdge k).2)) / 2 +
            u k * ((z₁ (cycleEdge k).1 + z₂ (cycleEdge k).1) / 2 -
                   (z₁ (cycleEdge k).2 + z₂ (cycleEdge k).2) / 2)) / tiltJ (u k) by ring]
      exact div_lt_div_of_pos_right (by linarith) hJ
    have hsum_lt := Finset.sum_lt_sum (fun j _ => hle_all j) ⟨k, Finset.mem_univ k, hlt_k'⟩
    have hlhs : ∑ j : Fin d,
        ((edgeF (z₁ (cycleEdge j).1) (z₁ (cycleEdge j).2) +
          u j * (z₁ (cycleEdge j).1 - z₁ (cycleEdge j).2)) / tiltJ (u j) +
         (edgeF (z₂ (cycleEdge j).1) (z₂ (cycleEdge j).2) +
          u j * (z₂ (cycleEdge j).1 - z₂ (cycleEdge j).2)) / tiltJ (u j)) / 2 =
        (objW u z₁ + objW u z₂) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]; rfl
    rw [hlhs] at hsum_lt
    exact not_lt.mpr hMle hsum_lt
  let c0 : ℝ := z₂ ⟨0, hd0⟩ / z₁ ⟨0, hd0⟩
  have hprop : ∀ m (hm : m < d), z₂ ⟨m, hm⟩ = c0 * z₁ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro _; simp only [c0]; exact (div_mul_cancel₀ _ (ne_of_gt (hp₁ _))).symm
    | succ m ih =>
      intro hm
      have hm' : m < d := Nat.lt_of_succ_lt hm
      have hstep := hcross ⟨m, hm'⟩
      have he2 : (cycleEdge ⟨m, hm'⟩).2 = ⟨m + 1, hm⟩ := by ext; exact Nat.mod_eq_of_lt hm
      rw [he2] at hstep
      have ihm := ih hm'
      have hpos1 : z₁ ⟨m, hm'⟩ ≠ 0 := ne_of_gt (hp₁ _)
      apply mul_left_cancel₀ hpos1
      calc z₁ ⟨m, hm'⟩ * z₂ ⟨m + 1, hm⟩ = z₂ ⟨m, hm'⟩ * z₁ ⟨m + 1, hm⟩ := hstep
        _ = (c0 * z₁ ⟨m, hm'⟩) * z₁ ⟨m + 1, hm⟩ := by rw [ihm]
        _ = z₁ ⟨m, hm'⟩ * (c0 * z₁ ⟨m + 1, hm⟩) := by ring
  have hall : ∀ i : Fin d, z₂ i = c0 * z₁ i := fun i => hprop i.val i.isLt
  have hc0 : c0 = 1 := by
    have hsum : ∑ i : Fin d, z₂ i = c0 * ∑ i : Fin d, z₁ i := by
      simp_rw [hall, ← Finset.mul_sum]
    rw [hz₁.2, hz₂.2, mul_one] at hsum
    exact hsum.symm
  ext i
  rw [hall i, hc0, one_mul]

/-! ### 5. Supporting Linear Form at `z*` (Equation (4)) -/

private lemma hasDerivAt_edgeF_line {x y dx dy : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t => edgeF (x + t * dx) (y + t * dy))
      (tiltJ (optEdgeTilt x y) * (dx + dy) - optEdgeTilt x y * (dx - dy)) 0 := by
  let a := optEdgeTilt x y
  let f : ℝ → ℝ := fun t => edgeF (x + t * dx) (y + t * dy)
  let L : ℝ → ℝ := fun t => tiltJ a * ((x + t * dx) + (y + t * dy)) - a * ((x + t * dx) - (y + t * dy))
  let g : ℝ → ℝ := fun t => f t - L t
  have hrad_pos : 0 < (x + y) ^ 2 + 4 * x * y := by positivity
  have h1 : HasDerivAt (fun t => x + t * dx) dx 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dx).const_add x
  have h2 : HasDerivAt (fun t => y + t * dy) dy 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dy).const_add y
  have hrad : HasDerivAt (fun t => ((x + t * dx) + (y + t * dy)) ^ 2 +
      4 * (x + t * dx) * (y + t * dy))
      (2 * ((x + 0 * dx) + (y + 0 * dy)) ^ (2 - 1) * (dx + dy) +
        (4 * dx * (y + 0 * dy) + 4 * (x + 0 * dx) * dy)) 0 :=
    ((h1.add h2).pow 2).add ((h1.const_mul 4).mul h2)
  have hf_diff : DifferentiableAt ℝ f 0 := by
    have hsqrt_at : ∀ y : ℝ, 0 < y → HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := by
      intro y hy
      rw [hasDerivAt_iff_tendsto_slope]
      have hcont : Filter.Tendsto (fun z => 1 / (Real.sqrt z + Real.sqrt y)) (nhdsWithin y {y}ᶜ)
          (nhds (1 / (2 * Real.sqrt y))) := by
        have h1 : Filter.Tendsto (fun z => 1 / (Real.sqrt z + Real.sqrt y)) (nhds y)
            (nhds (1 / (Real.sqrt y + Real.sqrt y))) :=
          (continuousAt_const.div (Real.continuous_sqrt.continuousAt.add continuousAt_const)
            (ne_of_gt (add_pos (Real.sqrt_pos.mpr hy) (Real.sqrt_pos.mpr hy)))).tendsto
        rw [show Real.sqrt y + Real.sqrt y = 2 * Real.sqrt y by ring] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      refine hcont.congr' ?_
      have hopen : IsOpen {z : ℝ | 0 < z} := isOpen_lt continuous_const continuous_id
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hy), self_mem_nhdsWithin] with z hz hzy
      have hne : z - y ≠ 0 := sub_ne_zero.mpr hzy
      have hden : Real.sqrt z + Real.sqrt y ≠ 0 := by positivity
      rw [slope_def_field]
      have hsq : (Real.sqrt z - Real.sqrt y) * (Real.sqrt z + Real.sqrt y) = z - y := by
        calc (Real.sqrt z - Real.sqrt y) * (Real.sqrt z + Real.sqrt y)
            = Real.sqrt z ^ 2 - Real.sqrt y ^ 2 := by ring
          _ = z - y := by rw [Real.sq_sqrt (le_of_lt hz), Real.sq_sqrt (le_of_lt hy)]
      field_simp [hne, hden]
      linarith
    have hsqrt : HasDerivAt (fun t => Real.sqrt (((x + t * dx) + (y + t * dy)) ^ 2 +
        4 * (x + t * dx) * (y + t * dy))) _ 0 :=
      (hsqrt_at _ (by simpa using hrad_pos)).comp 0 hrad
    exact (hsqrt.const_mul 2).differentiableAt
  have hL : HasDerivAt L (tiltJ a * (dx + dy) - a * (dx - dy)) 0 :=
    ((h1.add h2).const_mul (tiltJ a)).sub ((h1.sub h2).const_mul a)
  have hg_deriv : HasDerivAt g (deriv f 0 - (tiltJ a * (dx + dy) - a * (dx - dy))) 0 :=
    hf_diff.hasDerivAt.sub hL
  have hg_max : IsLocalMax g 0 := by
    have hopen : IsOpen {t : ℝ | 0 < x + t * dx ∧ 0 < y + t * dy} :=
      (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).inter
      (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const)))
    have hmem : (0 : ℝ) ∈ {t : ℝ | 0 < x + t * dx ∧ 0 < y + t * dy} := by simp [hx, hy]
    filter_upwards [hopen.mem_nhds hmem] with t ⟨hxt, hyt⟩
    have hg0 : g 0 = 0 := by
      simp only [g, f, L, zero_mul, add_zero]
      exact sub_eq_zero.mpr (edgeF_eq_optEdgeTilt (le_of_lt hx) (le_of_lt hy) (by linarith))
    rw [hg0]
    exact sub_nonpos.mpr (edgeF_le_legendre a (le_of_lt hxt) (le_of_lt hyt))
  have hzero := hg_max.hasDerivAt_eq_zero hg_deriv
  have hfeq : deriv f 0 = tiltJ a * (dx + dy) - a * (dx - dy) := sub_eq_zero.mp hzero
  rw [← hfeq]
  exact hf_diff.hasDerivAt

/-- Supporting linear form identity at the strictly positive simplex maximizer `z*`:
for EVERY `p : Fin d → ℝ`,
`∑_k (J(a_k)(p_i + p_j) + (u_k - a_k)(p_i - p_j)) / J(u_k) = objW u z* * ∑_i p_i`,
where `a_k = optEdgeTilt (z* i) (z* j)`. -/
lemma supporting_linear_form_eq {d : ℕ} (hd : 4 ≤ d) {u : Fin d → ℝ} (hu : ∀ k, |u k| < 2)
    {zStar : Fin d → ℝ} (hzStar : IsProbSimplex zStar)
    (hmax : ∀ z : Fin d → ℝ, IsProbSimplex z → objW u z ≤ objW u zStar)
    (p : Fin d → ℝ) :
    ∑ k : Fin d,
      (tiltJ (optEdgeTilt (zStar (cycleEdge k).1) (zStar (cycleEdge k).2)) *
          (p (cycleEdge k).1 + p (cycleEdge k).2) +
        (u k - optEdgeTilt (zStar (cycleEdge k).1) (zStar (cycleEdge k).2)) *
          (p (cycleEdge k).1 - p (cycleEdge k).2)) / tiltJ (u k) =
      objW u zStar * ∑ i : Fin d, p i := by
  have hpStar : ∀ i, 0 < zStar i := max_objW_strict_pos hd hu hzStar hmax
  let a : Fin d → ℝ := fun k => optEdgeTilt (zStar (cycleEdge k).1) (zStar (cycleEdge k).2)
  let L : (Fin d → ℝ) → ℝ := fun q =>
    ∑ k : Fin d,
      (tiltJ (a k) * (q (cycleEdge k).1 + q (cycleEdge k).2) +
        (u k - a k) * (q (cycleEdge k).1 - q (cycleEdge k).2)) / tiltJ (u k)
  have hL_zero : ∀ v : Fin d → ℝ, ∑ i : Fin d, v i = 0 → L v = 0 := by
    intro v hv0
    have hderiv : HasDerivAt (fun t => objW u (fun i => zStar i + t * v i)) (L v) 0 := by
      unfold objW
      change HasDerivAt (fun t => ∑ k : Fin d,
          (edgeF (zStar (cycleEdge k).1 + t * v (cycleEdge k).1)
                 (zStar (cycleEdge k).2 + t * v (cycleEdge k).2) +
            u k * ((zStar (cycleEdge k).1 + t * v (cycleEdge k).1) -
                   (zStar (cycleEdge k).2 + t * v (cycleEdge k).2))) / tiltJ (u k)) (L v) 0
      refine HasDerivAt.fun_sum fun k _ => ?_
      have hF := hasDerivAt_edgeF_line (hpStar (cycleEdge k).1) (hpStar (cycleEdge k).2)
        (dx := v (cycleEdge k).1) (dy := v (cycleEdge k).2)
      have h1 : HasDerivAt (fun t => zStar (cycleEdge k).1 + t * v (cycleEdge k).1)
          (v (cycleEdge k).1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v (cycleEdge k).1)).const_add (zStar (cycleEdge k).1)
      have h2 : HasDerivAt (fun t => zStar (cycleEdge k).2 + t * v (cycleEdge k).2)
          (v (cycleEdge k).2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v (cycleEdge k).2)).const_add (zStar (cycleEdge k).2)
      have hlin := (h1.sub h2).const_mul (u k)
      have hdiv := (hF.add hlin).div_const (tiltJ (u k))
      have hval : ((tiltJ (a k) * (v (cycleEdge k).1 + v (cycleEdge k).2) -
            a k * (v (cycleEdge k).1 - v (cycleEdge k).2)) +
          u k * (v (cycleEdge k).1 - v (cycleEdge k).2)) / tiltJ (u k) =
          (tiltJ (a k) * (v (cycleEdge k).1 + v (cycleEdge k).2) +
            (u k - a k) * (v (cycleEdge k).1 - v (cycleEdge k).2)) / tiltJ (u k) := by ring
      rwa [hval] at hdiv
    have hloc : IsLocalMax (fun t => objW u (fun i => zStar i + t * v i)) 0 := by
      have hopen : IsOpen {t : ℝ | ∀ i : Fin d, 0 < zStar i + t * v i} := by
        have : {t : ℝ | ∀ i : Fin d, 0 < zStar i + t * v i} =
            ⋂ i : Fin d, {t : ℝ | 0 < zStar i + t * v i} := by ext t; simp
        rw [this]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      have hmem : (0 : ℝ) ∈ {t : ℝ | ∀ i : Fin d, 0 < zStar i + t * v i} := by
        intro i; simpa using hpStar i
      filter_upwards [hopen.mem_nhds hmem] with t ht
      have hsimp : IsProbSimplex (fun i => zStar i + t * v i) := by
        refine ⟨fun i => le_of_lt (ht i), ?_⟩
        rw [Finset.sum_add_distrib, hzStar.2, ← Finset.mul_sum, hv0, mul_zero, add_zero]
      simpa using hmax _ hsimp
    exact hloc.hasDerivAt_eq_zero hderiv
  have hL_add : ∀ q₁ q₂, L (fun i => q₁ i + q₂ i) = L q₁ + L q₂ := by
    intro q₁ q₂
    simp only [L, ← Finset.sum_add_distrib]
    congr 1; ext k; ring
  have hL_smul : ∀ (c : ℝ) q, L (fun i => c * q i) = c * L q := by
    intro c q
    simp only [L, Finset.mul_sum]
    congr 1; ext k; ring
  have hL_zStar : L zStar = objW u zStar := by
    simp only [L, objW_eq_sum_edgeF]
    congr 1; ext k
    have hleg := edgeF_eq_optEdgeTilt (hzStar.1 (cycleEdge k).1) (hzStar.1 (cycleEdge k).2)
      (by linarith [hpStar (cycleEdge k).1, hpStar (cycleEdge k).2])
    change (tiltJ (a k) * (zStar (cycleEdge k).1 + zStar (cycleEdge k).2) +
        (u k - a k) * (zStar (cycleEdge k).1 - zStar (cycleEdge k).2)) / tiltJ (u k) = _
    rw [hleg]; ring
  set S := ∑ i : Fin d, p i
  let v : Fin d → ℝ := fun i => p i + (-S) * zStar i
  have hv0 : ∑ i : Fin d, v i = 0 := by
    simp only [v, Finset.sum_add_distrib, ← Finset.mul_sum, hzStar.2]
    ring
  have h0 := hL_zero v hv0
  have hdecomp : L v = L p + (-S) * L zStar := by
    change L (fun i => p i + (-S) * zStar i) = L p + (-S) * L zStar
    rw [hL_add p (fun i => -S * zStar i), hL_smul (-S) zStar]
  rw [hdecomp, hL_zStar] at h0
  change L p = objW u zStar * S
  linarith

end ColadangeloCHSHNoCross
