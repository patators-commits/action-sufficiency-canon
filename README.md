# Action Sufficiency and Epistemic Resource Economy: Operational Tree Synthesis, Prefix Storage & Shifted Rent-or-Buy Minimax, Paid-Inspection Disclosure PBE, and Trace-Audit Reliability

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization accompanying the monograph *Action Sufficiency, Resource Economy, and Distributed Intelligence* ([`doi:10.5281/zenodo.25601139`](https://doi.org/10.5281/zenodo.25601139)).

## Main Formalized Operational Theorems (`Challenge.lean` / `Solution.lean`)

1. **`ActionSufficiency.sgsd_conflict_greedy_decision_tree_synthesis`** — Operational `OPT`-oblivious conflict-greedy decision-tree synthesis (`SGSD.Game`): proves the exact solvability dichotomy `(∃ d, g.Can d R) ↔ g.Consistent R`, the tight unit-factor greedy conflict-edge obstacle bound `g.P R ≤ d · g.gain R q b` (attained with equality on `pairGame`), greedy run existence, and universal tie-agnostic height bounds `d ≤ h ≤ min(|R| - 1, |Q|, rounds d (g.P R) + lg |U|)` across **every** greedy execution.
2. **`ActionSufficiency.prefix_storage_and_shifted_rent_minimax`** — Derives the exact `r`-step unmaterialized completion count `C(n - r, d)`, total completion sum `C(n, d + 1)`, and uniform expected completion costs `(n - d)/(d + 1)` and `(n + 1)/(d + 1)` directly from prefix-tree materialized storage over weight-`d` queries, paired with the exact shifted-read randomized online rent-or-buy minimax theorem (`Rent.rate B a = (a + 1)/(a + 1 - ((B - 1)/B)^B)` across all online survival schedules `Rent.Online s`, achieving `Rent.rate 2 1 = 8/7 < 7/6 < 5/4` via `1/7` never-buy probability mass).
3. **`ActionSufficiency.verifiable_disclosure_imitation_pbe_characterization`** — Formalizes the full paid-inspection verifiable-certificate signaling game `DisclosureGame` with heterogeneous bad-type imitation sets, proving directly from `DisclosurePBE` that **every** equilibrium incurs expected buyer loss `≥ min(L · B_imitate(m*), G L c / (L - c))`, proving strict singleton-message obstruction `claimedMinimum () < c = buyerLoss s` when no non-silent certificate exists, and constructing explicit `DisclosurePBE` profiles attaining **both** branches whenever a non-silent certificate `t ≠ m0` exists.
4. **`ActionSufficiency.trace_step_soundness_and_audit_allocation_minimax`** — Proves deterministic local-to-global `N`-step transition-trace verifier soundness (`x (Fin.last N) = foldTrace N F (x 0)`), discrete-convexity query-allocation miss bounds, exact minimum query budgets `T* = N` (`ε = 1/2`) vs. `T* = N/2` (`ε = 0`) for `1/2` minimax fault-miss reliability on even-length traces `N = 2m`, and the resulting matched-reliability stateful-reingestion vs. isolated token-budget ratio `2 + (N - 1) L / D`.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
