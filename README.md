# Action Sufficiency and Epistemic Resource Economy: Operational Tree Synthesis, Balanced Checkpoint Materialization & Shifted Rent-or-Buy Minimax, Paid-Inspection Disclosure PBE, and Minimax Trace-Audit Games

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization accompanying the monograph *Action Sufficiency, Resource Economy, and Distributed Intelligence* ([`doi:10.5281/zenodo.25601139`](https://doi.org/10.5281/zenodo.25601139)).

## Main Formalized Operational Theorems (`Challenge.lean` / `Solution.lean`)

1. **`ActionSufficiency.sgsd_conflict_greedy_decision_tree_synthesis`** — Operational `OPT`-oblivious conflict-greedy decision-tree synthesis (`SGSD.Game`): proves the exact solvability dichotomy `(∃ d, g.Can d R) ↔ g.Consistent R`, the tight unit-factor greedy conflict-edge obstacle bound `g.P R ≤ d · g.gain R q b` (attained with equality on `pairGame`), greedy run existence, and universal tie-agnostic height bounds `d ≤ h ≤ min(|R| - 1, |Q|, rounds d (g.P R) + lg |U|)` across **every** greedy execution.
2. **`ActionSufficiency.checkpoint_materialization_and_shifted_rent_minimax`** — Proves global unmaterialized traversal-work optimality (`Storage.bound n K ≤ Storage.work P`) and exact balanced-spacing characterization (`Storage.work P = Storage.bound n K ↔ Storage.balanced P`) across **all** admissible `K`-checkpoint materialization layouts `Storage.Layout n K` partitioning `n + 1` chain vertices (attained constructively by `Storage.spacedGap n K` and strictly suboptimal on unbalanced boundary layouts `Storage.edgeGap n` for `n ≥ 3`), paired with the exact shifted-read randomized online rent-or-buy minimax theorem (`Rent.rate B a = (a + 1)/(a + 1 - ((B - 1)/B)^B)` across all online survival schedules `Rent.Online s`, achieving `Rent.rate 2 1 = 8/7 < 7/6 < 5/4` via `1/7` never-buy probability mass).
3. **`ActionSufficiency.verifiable_disclosure_imitation_pbe_characterization`** — Formalizes the full paid-inspection verifiable-certificate signaling game `DisclosureGame` with heterogeneous bad-type imitation sets, proving directly from `DisclosurePBE` that **every** equilibrium incurs expected buyer loss `≥ min(L · B_imitate(m*), G L c / (L - c))`, proving strict singleton-message obstruction `claimedMinimum () < c = buyerLoss s` when no non-silent certificate exists, and constructing explicit `DisclosurePBE` profiles attaining **both** branches whenever a non-silent certificate `t ≠ m0` exists.
4. **`ActionSufficiency.minimax_trace_audit_game_characterization`** — Formalizes randomized schedule-lottery audit policies `Audit.Policy n` against adversarial invalid transition traces `Audit.Bad F x`: proves deterministic local-to-global `n`-step trace soundness, constructive single-fault isolation on visible steps (`Audit.Rich (Audit.stay n)`), the exact minimax expected-cost saddle point `Audit.Best F e a c` and strict under-budget single-fault evasion across arbitrary positive step-cost profiles `c`, and derives the exact minimax stateful prefix-reingestion vs. isolated step-audit budget ratio both in expectation (`1 + (n - 1) L / (2 D)`) and under deterministic query/token caps (`2 + (2m - 1) L / D` on `n = 2m`).

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
