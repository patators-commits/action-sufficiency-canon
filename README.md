# Action Sufficiency, Resource Economy, and Distributed Intelligence — Canonical Lean 4 Formalization

[![Zenodo DOI 10.5281/zenodo.25601139](https://zenodo.org/badge/DOI/10.5281/zenodo.25601139.svg)](https://doi.org/10.5281/zenodo.25601139)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization (`0` `sorry`s in proof modules, `0` `native_decide`, `190+` proved theorems and lemmas across `ActionSufficiency.Part1`, `ActionSufficiency.Part2`, and open-problem module `ActionSufficiency.Conjectures`) accompanying the base monograph:

> **Aleksei Voskresenskii**, *Action Sufficiency, Resource Economy, and Distributed Intelligence: Zero-Rate Thresholds, Epistemic Liquidity, Blind-Kernel Duality, Verifiable Silence, and Reflexive Closure of Resource-Bounded Discovery*, Zenodo Monograph Preprint [`10.5281/zenodo.25601139`](https://doi.org/10.5281/zenodo.25601139) (Concept DOI: [`10.5281/zenodo.25601138`](https://doi.org/10.5281/zenodo.25601138), December 24, 2026).

- **Author:** Aleksei Voskresenskii (*Independent Researcher, Bryansk, Russia* · [ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **License:** Apache-2.0

---

## Advertised Comparator Surface (`Challenge.lean` / `Solution.lean`)

1. **`ActionSufficiency.monotone_tree_run_compression_and_minimax_floor`** *(Chapter 2, Theorem 26)* — Alternating action-run height floor `n ≤ 2 ^ T.height` and constructive run-level compression `U : MonotoneTree R` dominating pointwise and expected query depth under every nonnegative prior.
2. **`ActionSufficiency.epistemic_liquidity_hyperbola_and_second_touch_caching`** *(Chapter 2, Theorems 12 & 27)* — Exact binomial spot completion hyperbola `tailPrice n d = (n + 1) / (d + 1)` (and exclusive `(n - d) / (d + 1)`) for all `1 ≤ d ≤ n`, tight `5 / 4` minimax competitive ratio of second-touch caching (`k* = 2`), strict suboptimality of `k = 1` (`3 / 2`) and `k ≥ 3`, and `7 / 6 < 5 / 4` randomized two-threshold caching across all `m ≥ 1`.
3. **`ActionSufficiency.verifiable_disclosure_trap_optimality_and_progressive_surcharge`** *(Chapter 4, Theorem 29)* — Universal global buyer-cost lower bound `trapCost G L c = G L c / (L - c) ≤ ∑ i, s.bill i` across arbitrary finite paid-inspection equilibrium pools `BuyerSupport ι G L c` (`0 < c < L`), strictness under positive pool slack, explicit non-vacuous attainment, and progressive missing-certificate fee elevation `c₀ < partialFee K c₀ κ m` (`κ > 0`).
4. **`ActionSufficiency.sufficiency_tree_synthesis_set_cover_and_black_box_quarantine`** *(Chapter 5 Theorem 30B & Chapter 7 §7.3–§7.4)* — Exact worst-case and `(1 - 1/(2(m+1)))`-tight expected-cost reductions from sufficiency-tree synthesis to `Set Cover`, quadratic multi-turn reviewer context-tax decomposition with single-turn quarantine tail annihilation (`interactionTailTax 1 D = 0`), and deterministic zero-blind-kernel **Black-Box Sufficiency** (*Proposition 7.1*).

Full proofs of the companion Chapters 1–7 theorems (zero-rate shut-off threshold $\lambda_{\max}^*$, LP fractional-partition superdifferential jump, single-letter $R(D)$ separations, 256-mask Fréchet blind-kernel diagnosis/bypass duality, five-phase $(\gamma, P_R)$ empathy/SLA diagram, and paired-probe ontology awakening horizon) are compiled in `ActionSufficiency/Part1.lean` and `ActionSufficiency/Part2.lean`, alongside the formal open-problem structures `OP-1..OP-6` in `ActionSufficiency/Conjectures.lean`.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
