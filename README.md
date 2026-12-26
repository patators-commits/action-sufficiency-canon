# Action Sufficiency and Epistemic Resource Economy: Operational Tree Synthesis, Balanced Checkpoint Materialization & Shifted Rent-or-Buy Minimax, Paid-Inspection Disclosure PBE, and Minimax Trace-Audit Games

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization accompanying the monograph *Action Sufficiency, Resource Economy, and Distributed Intelligence* ([`doi:10.5281/zenodo.25601139`](https://doi.org/10.5281/zenodo.25601139)).

## Main Formalized Operational Theorems (`Challenge.lean` / `Solution.lean`)

1. **`ActionSufficiency.sgsd_conflict_greedy_decision_tree_synthesis`** — Operational `OPT`-oblivious conflict-greedy decision-tree synthesis (`SGSD.Game`): proves the exact solvability dichotomy `(∃ d, g.Can d R) ↔ g.Consistent R`, the tight unit-factor greedy conflict-edge obstacle bound `g.P R ≤ d · g.gain R q b` (attained with equality on `pairGame`), greedy run existence, and universal tie-agnostic height bounds `d ≤ h ≤ min(|R| - 1, |Q|, rounds d (g.P R) + lg |U|)` across **every** greedy execution.
2. **`ActionSufficiency.checkpoint_materialization_and_shifted_rent_minimax`** — Proves global unmaterialized traversal-work optimality (`Storage.bound n K ≤ Storage.work P`) and exact balanced-spacing characterization (`Storage.work P = Storage.bound n K ↔ Storage.balanced P`) across **all** admissible `K`-checkpoint materialization layouts `Storage.Layout n K` partitioning `n + 1` chain vertices (attained constructively by `Storage.spacedGap n K` and strictly suboptimal on unbalanced boundary layouts `Storage.edgeGap n` for `n ≥ 3`), paired with the exact shifted-read randomized online rent-or-buy minimax theorem (`Rent.rate B a = (a + 1)/(a + 1 - ((B - 1)/B)^B)` across all online survival schedules `Rent.Online s`, achieving `Rent.rate 2 1 = 8/7 < 7/6 < 5/4` via `1/7` never-buy probability mass).
3. **`ActionSufficiency.verifiable_disclosure_imitation_pbe_characterization`** — Formalizes off-path sequentially rational Perfect Bayesian Equilibria (`DisclosurePBE`) of the paid-inspection verifiable-certificate signaling game `DisclosureGame` with explicit verifiable posterior beliefs `DisclosureBeliefs` at **every** message `m : M` (both on- and off-path): proves universal buyer-loss minimality `≥ min(L · B_imitate(t), G L c / (L - c))`, strict singleton-message obstruction `claimedMinimum () < c = buyerLoss s` on `M = Unit`, the **exact necessary and sufficient pure-target attainment dichotomy** `(∃ s, g.DisclosurePBE s ∧ s.good t = 1 ∧ g.buyerLoss s = g.claimedMinimum t) ↔ g.Safe t ∧ g.trapped t ≤ g.threshold`, off-path clean-certificate unraveling (`B_imitate u = 0 ∧ v t < v u → accept u = 1 ∧ good t = 0`), and unconditional global attainment at every `B_imitate`-minimizer whenever `[Nontrivial M]`.
4. **`ActionSufficiency.minimax_trace_audit_game_characterization`** — All-reliability repeated-inspection minimax `n`-step trace-audit characterization across all `a ∈ (0, 1)` (`1 - e^k ≤ a ≤ 1 - e^(k+1)`): proves `StepCap P k` impossibility above `1 - e^k`, discrete concave supporting-line duality with `{k, k + 1}` equality rigidity, the piecewise-linear convex-envelope rate `repRate(e, k, a) = k + (a - (1 - e^k))/((1 - e)e^k)` (strictly superlinear iff `a > 1 - e`), the all-echelon minimax saddle `BestRep` with `{k, k + 1}` branch support concentration and expected `1 + (n - 1)L/(2D)` stateful-vs-isolated invariance, and the sharp `3/2` randomized joint `Cap ∧ Paid` vs. free `Paid` theorem (`B_joint < (1 + 1/(k + 1)) B_free ≤ (3/2) B_free` for `k ≥ 1`, attained asymptotically by `(3N + 6)/(2N + 6) → 3/2` on `stay (N + 1)`).

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
