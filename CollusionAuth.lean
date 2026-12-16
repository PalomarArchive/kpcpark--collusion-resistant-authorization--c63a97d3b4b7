module

public import CollusionAuth.Statement
public import CollusionAuth.AlgebraicFarkas
public import CollusionAuth.FoundationSpec
public import CollusionAuth.EtaCollusionCone
public import CollusionAuth.NonConvexStaking
public import CollusionAuth.MediatedEquilibria
public import CollusionAuth.DynamicMDP
public import CollusionAuth.Witnesses
public import CollusionAuth.Master

/-!
# CollusionAuth

Thin zero-declaration root barrel importing all 9 acyclic Lean 4.36.0 modules for
*Auditable Collusion-Resistant Delegated Authorization: Imperfect-Transfer Cones,
Non-Convex Staking Phase Transitions, and Mediated-Equilibrium Separation*.
All proof-free definitions and top-level `: Prop` specifications live in
`CollusionAuth/Statement.lean`, and all top-level proofs are assembled in
`CollusionAuth/Master.lean` (`collusionAuthMaster`).
-/
