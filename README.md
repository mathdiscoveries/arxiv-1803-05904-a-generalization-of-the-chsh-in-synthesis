# Coladangelo’s CHSH Test Certifies Maximal Entanglement Without Cross Penalties

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of a resolution of the cross-penalty question left open by Coladangelo (`arXiv:1803.05904v2`; *Phys. Rev. A* 98, 052115, 2018): the generalized CHSH inequality self-tests the maximally entangled state of every local dimension `d ≥ 2` with zero cross penalty, robustly with error at most `24 d √ε`, and this scaling is optimal up to constant factors.

> Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Scope and Compared Theorems (5/5)

Strategies use arbitrary complex Hilbert spaces `H_A` and `H_B`. The shared state is a Hilbert-Schmidt map from the dual of `H_B` to `H_A`, measurements are projection-valued, and extraction errors are measured in Hilbert-Schmidt norm after local isometries. Questions, outcomes and layers are numbered from `0`.

| Compared Theorem (`Challenge.lean` / `Solution.lean`) | Content |
|---|---|
| `ColadangeloCHSHNoCross.theorem1_max_and_robust_selftesting` | For `d ≥ 2`, `L ≥ 1` and valid layer partitions, every strategy has `scoreG ≤ L`, some strategy attains `L`, a connected layer graph gives an extraction with error `≤ 24 d √ε` whenever `scoreG ≥ L − ε`, and a disconnected layer graph has an `L`-attaining strategy with no exact extraction. |
| `ColadangeloCHSHNoCross.theorem2_optimal_scaling_rate` | For `d ≥ 3` and every `ε₀ > 0` there is a two-layer strategy with `scoreG = 2 − ε` (`0 < ε < ε₀`) whose every extraction has error `≥ d √ε / (2√2 π)`. |
| `ColadangeloCHSHNoCross.theorem3_maximizing_correlation_nonuniqueness` | For `d ≥ 4` two maximizing strategies have different probabilities `0` and `1/d` of outcomes in different layer-0 blocks at `(x, y) = (0, 0)`, so the maximizing correlation table is not unique. |
| `ColadangeloCHSHNoCross.theorem4_common_tilt_and_alternating_refutation` | For even `d ≥ 4`: the printed tilt coefficients satisfy `|U_k(c)| < 2` and the sine identity; a common tilt `|t| < 2` with `δ ≥ 0` gives the bound `2√8 / J(t)`, attained, with robust extraction; alternating unequal coefficients give a maximizer that does not self-test the specified state. |
| `ColadangeloCHSHNoCross.theorem5_arbitrary_tilt_robust_selftesting_and_uniqueness` | For even `d ≥ 4` and arbitrary tilts `|u_k| < 2`: a unique strictly positive simplex maximizer `z*` of `W_u`, `M = W_u(z*) ≤ 2` with the exact product criterion for `M = 2`, `M < 2` for nonuniform printed coefficients, and for `δ ≥ 1/2` the bound `F ≤ M` (attained), zero cross penalty, marginals `z*`, a unique correlation table and robust extraction `≤ K √(M − F)`. |

## Module Structure

- `Challenge.lean` — standalone Palomar specification declaring all definitions and the 5 compared theorem statements (holds 5 intentional Comparator `sorry` placeholders).
- `Solution.lean` — imports `ColadangeloCHSHNoCross` and matches `Challenge.lean` for Palomar Comparator checking (Palomar Comparator verification runs after submission).
- `ColadangeloCHSHNoCross/Defs.lean` — definitions identical to `Challenge.lean`.
- `ColadangeloCHSHNoCross/HilbertTensor.lean` — Hilbert-Schmidt inner products and norms over a chosen Hilbert basis, local operator actions, and Born probabilities.
- `ColadangeloCHSHNoCross/OperatorSqrt.lean`, `ColadangeloCHSHNoCross/Spectral.lean` — operator square roots, rank-one operators and spectral cuts.
- `ColadangeloCHSHNoCross/FiniteModels.lean` — finite-dimensional ideal strategies and extraction-error lower bounds.
- `ColadangeloCHSHNoCross/Part1Augment.lean`, `ColadangeloCHSHNoCross/Part1.lean` — upper bound, attainment, and robust self-testing (Theorem 1).
- `ColadangeloCHSHNoCross/Parts2To4.lean` imports `ColadangeloCHSHNoCross/Part2.lean` on optimal scaling, `ColadangeloCHSHNoCross/Part3.lean` on correlation non-uniqueness and `ColadangeloCHSHNoCross/Part4.lean` on common tilt and alternating coefficients.
- Theorem 5 uses `ColadangeloCHSHNoCross/Part5Simplex.lean` for the simplex maximizer, `ColadangeloCHSHNoCross/Part5Attainment.lean` for diagonal attainment, `ColadangeloCHSHNoCross/Part5Residual.lean` for the weighted bound, `ColadangeloCHSHNoCross/Part5SOS.lean` for the sum of squares, `ColadangeloCHSHNoCross/Part5Completion.lean` for measurement completion, `ColadangeloCHSHNoCross/Part5Identity.lean` for the residual identity, `ColadangeloCHSHNoCross/Part5Equations.lean` for the edge equations and `ColadangeloCHSHNoCross/Part5Quantum.lean` for extraction and uniqueness.
- `ColadangeloCHSHNoCross/Verify.lean` — `#print axioms` checks the explicitly queried theorems and lemmas, including all five compared theorems.
- `ColadangeloCHSHNoCross/Sanity.lean` — affirmative and negative calibration tests for every surface definition, plus witnesses for the outer binders of the five compared statements. These checks do not witness hypotheses inside nested conclusions.

## Prior Work and Antecedents

- Andrea Coladangelo, **Phys. Rev. A** 98, 052115 (2018), arXiv:1803.05904v2, doi:10.1103/PhysRevA.98.052115. Defines the score and poses the penalty question.
- Cédric Bamps and Stefano Pironio, **Phys. Rev. A** 91, 052111 (2015), doi:10.1103/PhysRevA.91.052111. Equation (26) supplies the binary square identity rederived in the proof.
- Gowda, *Resolution of Coladangelo's Tilted Self-Testing Conjecture: A One-Qubit Refutation at Small Penalty and a Universal Proof for All Dimensions*, `doi:10.5281/zenodo.25168474` (December 2026), source at https://github.com/nathanorlandogowda/tilted-chsh-selftesting — refutes the tilted family for small penalties in even `d ≥ 4` and proves signed self-testing for `δ > (2 + √2)/4`; notes that the untilted zero-penalty case was left open there.
- Andrea Coladangelo, Koon Tong Goh, and Valerio Scarani, *All pure bipartite entangled states can be self-tested*, *Nat. Commun.* 8, 15485 (2017), `doi:10.1038/ncomms15485`.
- Shubhayan Sarkar, Debashis Saha, Jędrzej Kaniewski, and Remigiusz Augusiak, *Self-testing quantum systems of arbitrary local dimension with minimal number of measurements*, *npj Quantum Inf.* 7, 151 (2021), `doi:10.1038/s41534-021-00490-3`.
- David Cui, Arthur Mehta, Hamoon Mousavi, and Seyed Sajjad Nezhadi, *A generalization of CHSH and the algebraic structure of optimal strategies*, *Quantum* 4, 346 (2020), `arXiv:1911.01593`, `doi:10.48550/arxiv.1911.01593`.

## Building Locally

```bash
lake build ColadangeloCHSHNoCross
lake build Solution
lake env lean ColadangeloCHSHNoCross/Verify.lean
lake env lean ColadangeloCHSHNoCross/Sanity.lean
```

Archive page: https://mathdiscoveries.org/results/arxiv-1803-05904-a-generalization-of-the-chsh-in-synthesis

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
