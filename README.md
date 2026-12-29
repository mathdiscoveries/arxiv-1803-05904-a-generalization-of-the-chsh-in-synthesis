# Coladangelo’s CHSH Test Certifies Maximal Entanglement Without Cross Penalties

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of a resolution of the cross-penalty question left open by Coladangelo (`arXiv:1803.05904v2`; *Phys. Rev. A* 98, 052115, 2018): the generalized CHSH inequality self-tests the maximally entangled state of every local dimension `d ≥ 2` with zero cross penalty, robustly with error at most `24 d √ε`, and this scaling is optimal up to constant factors for the paper’s layers in `d ≥ 3`.

> Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Scope and Compared Theorems (5/5)

Strategies use arbitrary complex Hilbert spaces `H_A` and `H_B`. The shared state is a Hilbert-Schmidt map from the dual of `H_B` to `H_A`, measurements are projection-valued, and extraction errors are measured in Hilbert-Schmidt norm after local isometries. Questions, outcomes and layers are numbered from `0`.

| Compared Theorem (`Challenge.lean` / `Solution.lean`) | Content |
|---|---|
| `ColadangeloCHSHNoCross.theorem1_max_and_robust_selftesting` | For `d ≥ 2`, `L ≥ 1` and valid layer partitions, every strategy has `scoreG ≤ L`, some strategy attains `L`, a connected layer graph gives an extraction with error `≤ 24 d √ε` whenever `scoreG ≥ L − ε`, and a disconnected layer graph has an `L`-attaining strategy with no exact extraction. |
| `ColadangeloCHSHNoCross.theorem2_optimal_scaling_rate` | For `d ≥ 3` and every `ε₀ > 0` there is a two-layer strategy with `scoreG = 2 − ε` (`0 < ε < ε₀`) whose every extraction has error `≥ d √ε / (2√2 π)`. |
| `ColadangeloCHSHNoCross.theorem3_maximizing_correlation_nonuniqueness` | For `d ≥ 4` two maximizing strategies have different probabilities `0` and `1/d` of outcomes in different layer-0 blocks at `(x, y) = (0, 0)`, so the maximizing correlation table is not unique. |
| `ColadangeloCHSHNoCross.theorem4_common_tilt_and_alternating_refutation` | For even `d ≥ 4`, positive unit amplitudes give printed tilts satisfying `\|U_k(c)\| < 2` and the sine identity. A common tilt `\|t\| < 2` with `δ ≥ 0` gives the attained bound `F ≤ 2√8 / J(t)`. When `ε ≥ 0` and `F ≥ 2√8 / J(t) − ε`, the extraction error for `Φ_d` can be bounded by `24 d √(J(t) ε / √8)`. For every `δ ≥ 0`, normalized printed amplitudes proportional to `(1,r,…,1,r)` with `0 < r < 1` give a common tilt and a maximizing strategy that cannot extract the specified state exactly. |
| `ColadangeloCHSHNoCross.theorem5_arbitrary_tilt_robust_selftesting_and_uniqueness` | For even `d ≥ 4` and arbitrary tilts `\|u_k\| < 2`, `W_u` has a unique strictly positive simplex maximizer `z*` and `M = W_u(z*) ≤ 2` with the exact product criterion for `M = 2`. Nonuniform printed coefficients give `M < 2`. For `δ ≥ 1/2`, the bound `F ≤ M` is attained. At equality all strategies have zero cross penalty, the same full correlation table and Alice’s marginal at `x = 0` equal to `z*`. For every `δ ≥ 1/2`, every strategy admits extraction of `∑ᵢ √(z*ᵢ) ∣ii⟩` with error `≤ K(d,u) √(M − F)`. |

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
- Cédric Bamps and Stefano Pironio, **Phys. Rev. A** 91, 052111 (2015), doi:10.1103/PhysRevA.91.052111. The proof of Theorem 5 uses equation (26). For four self-adjoint involutions, `bamps_pironio_sos` rederives this sum-of-squares identity in Hilbert–Schmidt expectation form.
- Gowda, *Resolution of Coladangelo's Tilted Self-Testing Conjecture: A One-Qubit Refutation at Small Penalty and a Universal Proof for All Dimensions*, `doi:10.5281/zenodo.25168474` (December 2026), source at https://github.com/nathanorlandogowda/tilted-chsh-selftesting — refutes the tilted family for small penalties in every `d ≥ 4`, even and odd (Gowda's one-qubit theorem is stated for both) and proves signed self-testing for `δ > (2 + √2)/4`; notes that the untilted zero-penalty case was left open there.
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

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
