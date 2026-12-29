/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Logic.Relation

set_option autoImplicit false

/-!
# Coladangelo's Generalized CHSH Test Without Cross Penalties: Core Definitions (`Defs.lean`)

Formalizes all five main results on Coladangelo's generalized CHSH inequality
(`arXiv:1803.05904v2`, Phys. Rev. A 98, 052115, 2018, §3, p. 9):
1. Quantum maximum `L`, robust zero-penalty self-testing of `Φ_d` iff graph connectivity,
   and extraction error `≤ 24 * d * √ε` over arbitrary complex Hilbert spaces;
2. Optimality of the `d * √ε` scaling rate (`≥ d * √ε / (2 * √2 * π)`) for `d ≥ 3`;
3. Non-uniqueness of maximizing correlations at zero penalty for every `d ≥ 4`
   (probability `0` vs `1 / d` of outcomes in different layer-0 blocks at `(x, y) = (0, 0)`);
4. For even `d ≥ 4`, the printed tilt identity for positive unit amplitudes and the attained
   bound `2 * √8 / J(u)` with robust `Φ_d` extraction for common `|u| < 2` and `δ ≥ 0`.
   For every `δ ≥ 0`, normalized printed amplitudes proportional to `(1, r, …, 1, r)` with
   `0 < r < 1` give a maximizing strategy that cannot extract the specified state exactly.
5. Arbitrary tilts `|u_e| < 2` on the even cycle (`d ≥ 4`) at `δ ≥ 1/2`: unique strictly
   positive simplex maximizer `z*` of `W`, exact `M = 2` product criterion (`M < 2` for
   nonuniform printed coefficients), unique full `3 × 4` maximizing correlation table,
   `C = 0`, `p_i = z*_i`, and uniform robust extraction `≤ K(d, u) * √(M - F)`.
-/

@[expose] public noncomputable section

namespace ColadangeloCHSHNoCross

open scoped BigOperators InnerProductSpace

universe uA uB uA' uB'

/-! ### 1. Bipartite Hilbert Tensor Product via Hilbert–Schmidt Operators -/

/-- Canonical choice of Hilbert basis of a complex Hilbert space `H` (used to evaluate
basis-independent Hilbert–Schmidt inner products and norms). -/
def chosenHilbertBasis (H : Type uB) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    HilbertBasis (exists_hilbertBasis ℂ H).choose ℂ H :=
  (exists_hilbertBasis ℂ H).choose_spec.choose

/-- Hilbert–Schmidt predicate for a bounded operator `Ψ : StrongDual ℂ H_B →L[ℂ] H_A`,
canonically representing vectors in the completed Hilbert space tensor product `H_A ⊗₂ H_B`. -/
def IsHilbertSchmidt {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) : Prop :=
  Summable fun i : (exists_hilbertBasis ℂ H_B).choose =>
    ‖Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i))‖ ^ 2

/-- Squared Hilbert–Schmidt norm `‖Ψ‖_HS²` (basis-independent). -/
def hsNormSq {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) : ℝ :=
  ∑' i : (exists_hilbertBasis ℂ H_B).choose,
    ‖Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i))‖ ^ 2

/-- Hilbert–Schmidt inner product `⟪Ψ, Φ⟫_HS` (conjugate-linear in `Ψ`, linear in `Φ`,
basis-independent). -/
def hsInner {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (Ψ Φ : StrongDual ℂ H_B →L[ℂ] H_A) : ℂ :=
  ∑' i : (exists_hilbertBasis ℂ H_B).choose,
    ⟪Ψ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i)),
     Φ (InnerProductSpace.toDual ℂ H_B (chosenHilbertBasis H_B i))⟫_ℂ

/-- Unit bipartite pure state in `H_A ⊗₂ H_B`. -/
def IsUnitBipartiteState {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) : Prop :=
  IsHilbertSchmidt Ψ ∧ hsNormSq Ψ = 1

/-- Bilinear tensor operator action `(A ⊗ B)(Ψ)(φ) = A (Ψ (φ ∘ B))` on `H_A ⊗₂ H_B`. -/
def tensorAct {H_A : Type uA} {H_B : Type uB} {H'_A : Type uA'} {H'_B : Type uB'}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    [NormedAddCommGroup H'_A] [InnerProductSpace ℂ H'_A] [CompleteSpace H'_A]
    [NormedAddCommGroup H'_B] [InnerProductSpace ℂ H'_B] [CompleteSpace H'_B]
    (A : H_A →L[ℂ] H'_A) (B : H_B →L[ℂ] H'_B)
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) : StrongDual ℂ H'_B →L[ℂ] H'_A :=
  A.comp (Ψ.comp ((ContinuousLinearMap.compL ℂ H_B H'_B ℂ).flip B))

/-- Born-rule expectation `Re ⟪Ψ, (A ⊗ B) Ψ⟫_HS`. -/
def bornProb {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (Ψ : StrongDual ℂ H_B →L[ℂ] H_A) (A : H_A →L[ℂ] H_A) (B : H_B →L[ℂ] H_B) : ℝ :=
  (hsInner Ψ (tensorAct A B Ψ)).re

/-- `i`-th coordinate projection from `ℂ^d ⊗ H' ≅ PiLp 2 (fun _ : Fin d => H')` onto `H'`. -/
def piLpCoordProj {d : ℕ} {H' : Type uA}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (i : Fin d) : PiLp 2 (fun _ : Fin d => H') →L[ℂ] H' :=
  PiLp.proj 2 (fun _ : Fin d => H') i

/-- Hilbert norm extraction error `‖(V_A ⊗ V_B) ψ - (∑_i c_i |ii⟩) ⊗ ξ‖` with target
register `ℂ^d ⊗ ℂ^d` regrouped over `Fin d × Fin d`. -/
def extractionError {d : ℕ} {H_A : Type uA} {H_B : Type uB} {H'_A : Type uA'} {H'_B : Type uB'}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    [NormedAddCommGroup H'_A] [InnerProductSpace ℂ H'_A] [CompleteSpace H'_A]
    [NormedAddCommGroup H'_B] [InnerProductSpace ℂ H'_B] [CompleteSpace H'_B]
    (c : Fin d → ℝ) (ψ : StrongDual ℂ H_B →L[ℂ] H_A)
    (V_A : H_A →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_A))
    (V_B : H_B →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin d => H'_B))
    (ξ : StrongDual ℂ H'_B →L[ℂ] H'_A) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
    hsNormSq (tensorAct ((piLpCoordProj i).comp V_A.toContinuousLinearMap)
                        ((piLpCoordProj j).comp V_B.toContinuousLinearMap) ψ -
              if i = j then (c i : ℂ) • ξ else 0))

/-- Maximally entangled state coefficients `d^(-1/2)` for `Φ_d = d^(-1/2) ∑_i |ii⟩`. -/
def maxEntCoeff (d : ℕ) : Fin d → ℝ :=
  fun _ => 1 / Real.sqrt (d : ℝ)

/-! ### 2. Projective Measurements, Strategies, Layers, and Scores -/

/-- Projective measurement (PVM) with `d` outcomes on a complex Hilbert space `H`:
pairwise orthogonal self-adjoint projections summing to the identity. -/
def IsPVM {d : ℕ} {H : Type uA} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Fin d → (H →L[ℂ] H)) : Prop :=
  (∀ a, ContinuousLinearMap.adjoint (M a) = M a) ∧
  (∀ a, M a * M a = M a) ∧
  (∀ a b, a ≠ b → M a * M b = 0) ∧
  (∑ a : Fin d, M a = 1)

/-- Bipartite quantum strategy for an `L`-layer test with `d` answers:
Alice has `L + 1` questions (`0` and `l + 1`), Bob has `2 L` questions (`2 l + s`). -/
structure QuantumStrategy (d L : ℕ) (H_A : Type uA) (H_B : Type uB)
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B] where
  psi : StrongDual ℂ H_B →L[ℂ] H_A
  psi_unit : IsUnitBipartiteState psi
  A : Fin (L + 1) → Fin d → (H_A →L[ℂ] H_A)
  B : Fin (2 * L) → Fin d → (H_B →L[ℂ] H_B)
  A_pvm : ∀ x, IsPVM (A x)
  B_pvm : ∀ y, IsPVM (B y)

/-- Correlation probability `p(a, b | x, y) = ⟨ψ, (A_x^a ⊗ B_y^b) ψ⟩`. -/
def stratProb {d L : ℕ} {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (S : QuantumStrategy d L H_A H_B)
    (x : Fin (L + 1)) (y : Fin (2 * L)) (a b : Fin d) : ℝ :=
  bornProb S.psi (S.A x a) (S.B y b)

/-- Alice's marginal `p_i = ∑_b p(i, b | 0, y) = ⟨ψ, (A_0^i ⊗ I) ψ⟩` at common input `x = 0`. -/
def stratMargA {d L : ℕ} {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (S : QuantumStrategy d L H_A H_B) (i : Fin d) : ℝ :=
  bornProb S.psi (S.A 0 i) 1

/-- Partition of `Fin d` into ordered pairs and singletons for one layer. -/
structure LayerPartition (d : ℕ) where
  pairs : List (Fin d × Fin d)
  singletons : List (Fin d)

/-- Validity of a layer partition: every label in `Fin d` appears exactly once across
all pair endpoints and singletons. -/
def IsValidLayerPartition {d : ℕ} (P : LayerPartition d) : Prop :=
  let verts := P.pairs.flatMap (fun e => [e.1, e.2]) ++ P.singletons
  verts.Nodup ∧ ∀ v : Fin d, v ∈ verts

/-- Undirected pair adjacency across a family of `L` layers. -/
def layerAdj {d L : ℕ} (layers : Fin L → LayerPartition d) (u v : Fin d) : Prop :=
  ∃ l : Fin L, (u, v) ∈ (layers l).pairs ∨ (v, u) ∈ (layers l).pairs

/-- Connectivity of the undirected pair graph on `Fin d` induced by `layers`. -/
def IsConnectedLayerGraph {d L : ℕ} (layers : Fin L → LayerPartition d) : Prop :=
  ∀ u v : Fin d, Relation.ReflTransGen (layerAdj layers) u v

/-- Alice's question index `x_r` in layer `l`: `x_0 = 0`, `x_1 = l + 1`. -/
def layerAliceQ {L : ℕ} (l : Fin L) (r : Fin 2) : Fin (L + 1) :=
  if r.val = 0 then 0 else ⟨l.val + 1, Nat.add_lt_add_right l.isLt 1⟩

/-- Bob's question index `y_s = 2 l + s` in layer `l`. -/
def layerBobQ {L : ℕ} (l : Fin L) (s : Fin 2) : Fin (2 * L) :=
  ⟨2 * l.val + s.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left s.isLt (2 * l.val))
      (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt l.isLt))⟩

/-- Signed indicator `s_e = 1_{e.1} - 1_{e.2}` on a pair `e`. -/
def pairSign {d : ℕ} (e : Fin d × Fin d) (a : Fin d) : ℝ :=
  (if a = e.1 then 1 else 0) - (if a = e.2 then 1 else 0)

/-- Binary CHSH score `H_e` on pair `e` in layer `l`. -/
def pairCHSH {d L : ℕ} {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (S : QuantumStrategy d L H_A H_B) (l : Fin L) (e : Fin d × Fin d) : ℝ :=
  ∑ r : Fin 2, ∑ s : Fin 2,
    ((-1 : ℝ) ^ (r.val * s.val)) *
      ∑ a : Fin d, ∑ b : Fin d,
        pairSign e a * pairSign e b * stratProb S (layerAliceQ l r) (layerBobQ l s) a b

/-- Singleton diagonal score `D_i = (1/4) ∑_{r,s} p(i, i | x_r, y_s)` in layer `l`. -/
def singletonDiag {d L : ℕ} {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (S : QuantumStrategy d L H_A H_B) (l : Fin L) (i : Fin d) : ℝ :=
  (1 / 4 : ℝ) * ∑ r : Fin 2, ∑ s : Fin 2,
    stratProb S (layerAliceQ l r) (layerBobQ l s) i i

/-- Total zero-penalty generalized CHSH score `G = ∑_l (∑_e H_e / √8 + ∑_i D_i)`. -/
def scoreG {d L : ℕ} {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (layers : Fin L → LayerPartition d) (S : QuantumStrategy d L H_A H_B) : ℝ :=
  ∑ l : Fin L,
    (((layers l).pairs.map (fun e => pairCHSH S l e / Real.sqrt 8)).sum +
     ((layers l).singletons.map (fun i => singletonDiag S l i)).sum)

/-- Same-block check in a layer partition `P`: either both labels lie in the same pair
or both equal the same singleton. -/
def sameBlock {d : ℕ} (P : LayerPartition d) (a b : Fin d) : Bool :=
  (P.pairs.any fun e => (a == e.1 || a == e.2) && (b == e.1 || b == e.2)) ||
  (a == b && P.singletons.any (fun i => i == a))

/-- Probability that Alice's and Bob's answers fall in different blocks of layer `l`
at local question pair `(r, s)`. -/
def diffBlockProb {d L : ℕ} {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (layers : Fin L → LayerPartition d) (S : QuantumStrategy d L H_A H_B)
    (l : Fin L) (r s : Fin 2) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d,
    if sameBlock (layers l) a b then 0 else stratProb S (layerAliceQ l r) (layerBobQ l s) a b

/-! ### 3. Paper's Layers, Even-Cycle Tilted Score `F`, and Simplex Objective `W` -/

/-- Number of layers in Coladangelo's paper: `L = 1 + 1_{d > 2}`. -/
def paperLayerCount (d : ℕ) : ℕ :=
  (if 2 < d then 1 else 0) + 1

/-- Coladangelo's layer partitions on `Fin d` (`d ≥ 2`): pairs `(2m + l, (2m + l + 1) mod d)`
for `0 ≤ m < ⌊d/2⌋`, with the unpaired label as a singleton when `d` is odd. -/
def paperLayers (d : ℕ) (hd : 2 ≤ d) : Fin (paperLayerCount d) → LayerPartition d :=
  fun l =>
    let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
    { pairs := (List.range (d / 2)).map fun m =>
        (⟨(2 * m + l.val) % d, Nat.mod_lt _ hd0⟩,
         ⟨(2 * m + l.val + 1) % d, Nat.mod_lt _ hd0⟩)
      singletons := if d % 2 = 0 then [] else [⟨(d - 1 + l.val) % d, Nat.mod_lt _ hd0⟩] }

/-- Cycle edge `(k, (k + 1) mod d)` on `Fin d`; layer `k % 2` owns edge `k` when `d` is even. -/
def cycleEdge {d : ℕ} (k : Fin d) : Fin d × Fin d :=
  (k, ⟨(k.val + 1) % d, Nat.mod_lt _ (Fin.pos k)⟩)

/-- Even-cycle two-layer partition for even `d ≥ 4` (identical to `paperLayers d` with `L = 2`). -/
def evenTwoLayers (d : ℕ) (hd : 4 ≤ d) : Fin 2 → LayerPartition d :=
  fun l =>
    let hd0 : 0 < d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hd
    { pairs := (List.range (d / 2)).map fun m =>
        (⟨(2 * m + l.val) % d, Nat.mod_lt _ hd0⟩,
         ⟨(2 * m + l.val + 1) % d, Nat.mod_lt _ hd0⟩)
      singletons := [] }

/-- Cross-block mismatch penalty `C` summed over all eight question pairs of the two layers. -/
def crossPenalty {d : ℕ} (hd : 4 ≤ d) {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (S : QuantumStrategy d 2 H_A H_B) : ℝ :=
  ∑ l : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2, diffBlockProb (evenTwoLayers d hd) S l r s

/-- Normalization factor `J(u) = √(8 + 2 u²)`. -/
def tiltJ (u : ℝ) : ℝ :=
  Real.sqrt (8 + 2 * u ^ 2)

/-- Tilted Bell score `F = ∑_{e=(i,j)} (H_e + u_e (p_i - p_j)) / J(u_e) - δ C` for even `d ≥ 4`. -/
def scoreF {d : ℕ} (hd : 4 ≤ d) {H_A : Type uA} {H_B : Type uB}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]
    (u : Fin d → ℝ) (δ : ℝ) (S : QuantumStrategy d 2 H_A H_B) : ℝ :=
  (∑ k : Fin d,
    let e := cycleEdge k
    let l : Fin 2 := ⟨k.val % 2, Nat.mod_lt k.val Nat.zero_lt_two⟩
    (pairCHSH S l e + u k * (stratMargA S e.1 - stratMargA S e.2)) / tiltJ (u k)) -
  δ * crossPenalty hd S

/-- Simplex objective `W(z) = ∑_{e=(i,j)} (2 √((z_i + z_j)² + 4 z_i z_j) + u_e (z_i - z_j)) / J(u_e)`. -/
def objW {d : ℕ} (u : Fin d → ℝ) (z : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d,
    let e := cycleEdge k
    (2 * Real.sqrt ((z e.1 + z e.2) ^ 2 + 4 * z e.1 * z e.2) +
      u k * (z e.1 - z e.2)) / tiltJ (u k)

/-- Probability simplex predicate on `Fin d → ℝ`. -/
def IsProbSimplex {d : ℕ} (z : Fin d → ℝ) : Prop :=
  (∀ i : Fin d, 0 ≤ z i) ∧ ∑ i : Fin d, z i = 1

/-- Printed tilt parameter `t_e = (c_i² - c_j²) / (c_i² + c_j²)` on edge `k` from positive amplitudes `c`. -/
def printedT {d : ℕ} (c : Fin d → ℝ) (k : Fin d) : ℝ :=
  let e := cycleEdge k
  ((c e.1) ^ 2 - (c e.2) ^ 2) / ((c e.1) ^ 2 + (c e.2) ^ 2)

/-- Printed nonnegative tilt `u_e = 2 |t_e| / √(2 - t_e²)` on edge `k` in equation (22). -/
def printedU {d : ℕ} (c : Fin d → ℝ) (k : Fin d) : ℝ :=
  let t := printedT c k
  2 * |t| / Real.sqrt (2 - t ^ 2)

/-- For positive even `d` and `r > 0`, the positive unit vector proportional to `(1, r, …, 1, r)`. -/
def alternatingCoeff (d : ℕ) (r : ℝ) (i : Fin d) : ℝ :=
  (if i.val % 2 = 0 then (1 : ℝ) else r) / Real.sqrt (((d : ℝ) / 2) * (1 + r ^ 2))

end ColadangeloCHSHNoCross
