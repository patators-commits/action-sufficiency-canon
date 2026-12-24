module

public import Mathlib.Data.Rat.Init

@[expose] public section

/-!
# Canonical Open-Problem Interface (`OP-1` .. `OP-6`) of Action Sufficiency Theory

Formal domain types and equilibrium/percolation operators accompanying Section 7.7 of
`Action Sufficiency, Resource Economy, and Distributed Intelligence`
(`doi:10.5281/zenodo.25601139`).
-/

namespace ActionSufficiency.Conjectures

/-- Finite sufficiency specification `H = (Θ, A, U_a, c_act)`. -/
structure SufficiencySpec (Θ A : Type) where
  isSafe : A → Θ → Prop
  actionCost : A → Rat

/-- `OP-1`: Directed provenance percolation network `G = (V, E)` with edge tag-erasure
rates `erasure u v ∈ [0, 1]` and zero-blind-kernel contact anchors. -/
structure ProvenanceNetwork (V : Type) where
  weight : V → V → Rat
  erasure : V → V → Rat
  grounding : V → Rat
  isContactVerifier : V → Bool

/-- One discrete step of the Epistemic Coherence Balance Equation (Monograph Chapter 7, Eq. (19)). -/
def stepCoherence {V : Type} (net : ProvenanceNetwork V) (nodes : List V)
    (ρ : V → Rat) (v : V) : Rat :=
  (1 - net.grounding v) *
    (nodes.foldl (fun acc u => acc + net.weight u v * (1 - net.erasure u v) * ρ u) 0) +
  (if net.isContactVerifier v then net.grounding v else 0)

/-- `OP-2`: Epistemic conductivity `μ(n, d) = (d + 1)/(n + 1)` reciprocal to spot price. -/
def epistemicConductivity (n d : Nat) : Rat :=
  ((d + 1 : Nat) : Rat) / ((n + 1 : Nat) : Rat)

/-- `OP-3`: Parameter triple for `k`-round adaptivity gaps on sufficiency hypergraphs. -/
structure AdaptivityGapInstance (m : Nat) where
  rounds : Nat
  hellyNumber : Nat
  maxOverlap : Nat

/-- `OP-4`: Paired diagnostic single-object agreement rate `p_ag = (1 - ε)^2 + ε^2`. -/
def singleObjectAgreement (ε : Rat) : Rat :=
  (1 - ε) * (1 - ε) + ε * ε

/-- `OP-5`: Dissipationless ("superconducting") two-node quarantine junction conditions. -/
def isSuperconductingJunction (c_pin : Rat) (turns : Nat) (γ κ : Rat) : Prop :=
  c_pin > 0 ∧ turns = 1 ∧ γ ≤ 0 ∧ κ > 0

/-- `OP-6`: Clockless deterministic finite-memory self-calibrating automaton over `K` arms. -/
structure FiniteMemorySelfAuditAutomaton (State Obs Act : Type) where
  init : State
  act : State → Act
  step : State → Obs → State

end ActionSufficiency.Conjectures
