module

public import CollusionAuth.Statement
public import CollusionAuth.AlgebraicFarkas
public import CollusionAuth.FoundationSpec
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Auditable Collusion-Resistant Delegated Authorization
## Module 5: Mediated Delegation Hierarchy & Cartel Separation (`CollusionAuth/MediatedEquilibria.lean`)

Proves **Main Theorem 3** (`MainTheorem3_Prop`) verbatim from
`CollusionAuth/Statement.lean` using Modules 1–2 (`CollusionAuth.AlgebraicFarkas`,
`CollusionAuth.FoundationSpec`):
1. **(3a)** Unaudited hierarchy equivalence `IRCP = MixedNE = VetoCover` extending `A1 Prop. 6`.
2. **(3b)** Infinitesimal accountable-audit `CCE` safety jump (`Variant I`) and `A3 Thm. 4.1`
   strategic enforcement (`Variant II`) for every `τ_i > 0`.
3. **(3c)** Exact pure = mixed = correlated maximin collapse, division-free `IRCP` cartel ceiling
   with constructive Fourier–Motzkin attainment, Extortion Cartel algebraic floor, and the sharp
   `τ = x` pure-NE vs. `(n / (n - k))`-multiplier Rotating-Scapegoat separation (`A3 Thm. 3.1/4.1`).
-/

namespace CollusionAuth

@[expose] public section

open Finset

/-! ### 1. Approval-Voting Profile & Minimal-Winning Helpers -/

/-- The all-reject profile approves the empty coalition. -/
theorem approveSet_zeroProfile (n : ℕ) : approveSet (zeroProfile n) = ∅ := by
  ext i; simp [approveSet, zeroProfile]

/-- Indicator profile `coalitionProfile W` has approval set `W`. -/
theorem approveSet_coalitionProfile {n : ℕ} (W : Finset (Fin n)) :
    approveSet (coalitionProfile W) = W := by
  ext i; simp [approveSet, coalitionProfile]

/-- Every voting profile is the indicator profile of its approval set. -/
theorem coalitionProfile_approveSet {n : ℕ} (a : VoteProfile n) :
    coalitionProfile (approveSet a) = a := by
  funext i
  dsimp only [coalitionProfile, approveSet]
  cases ha : a i <;> simp [ha]

/-- Updating vote `i` to `false` erases `i` from the approval set. -/
theorem approveSet_update_false {n : ℕ} (a : VoteProfile n) (i : Fin n) :
    approveSet (Function.update a i false) = (approveSet a).erase i := by
  ext j
  simp only [approveSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, Function.update_of_ne]

/-- Updating vote `i` to `true` inserts `i` into the approval set. -/
theorem approveSet_update_true {n : ℕ} (a : VoteProfile n) (i : Fin n) :
    approveSet (Function.update a i true) = insert i (approveSet a) := by
  ext j
  simp only [approveSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, Function.update_of_ne]

/-- Every winning coalition in a finite game contains a minimal winning coalition. -/
theorem exists_minimalWinning_subset {n : ℕ} (Wrule : Finset (Fin n) → Prop) :
    ∀ k : ℕ, ∀ W : Finset (Fin n), W.card ≤ k → Wrule W →
      ∃ W0 : Finset (Fin n), W0 ⊆ W ∧ IsMinimalWinning Wrule W0 := by
  intro k
  induction k with
  | zero =>
    intro W hcard hW
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hW0
    refine ⟨∅, Subset.refl _, hW, fun W' hss _ => ?_⟩
    exact absurd hss (Finset.not_ssubset_empty W')
  | succ k ih =>
    intro W hcard hW
    by_cases hmin : ∀ W' : Finset (Fin n), W' ⊂ W → ¬ Wrule W'
    · exact ⟨W, Subset.refl _, hW, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨W', hss, hW'⟩
      have hcard' : W'.card ≤ k := by
        have hlt := Finset.card_lt_card hss
        omega
      rcases ih W' hcard' hW' with ⟨W0, hW0_sub, hW0_min⟩
      exact ⟨W0, Subset.trans hW0_sub (Finset.ssubset_iff_subset_ne.mp hss).1, hW0_min⟩

/-! ### 2. Main Theorem 3(a): Unaudited Hierarchy Equivalence (`IRCP = MixedNE = VetoCover`) -/

/-- In an unaudited monotone rule (`τ = 0`), every veto reviewer guarantees payoff `0` by rejecting. -/
theorem veto_pureGuaranteed_zero {n : ℕ} (Wrule : Finset (Fin n) → Prop) (x : Fin n → ℝ)
    (hMono : IsMonotoneRule Wrule) {i : Fin n} (hVeto : IsVetoPlayer Wrule i) :
    IsPureGuaranteed (payoffVarI Wrule x (fun _ => 0)) i 0 := by
  refine ⟨false, fun a => ?_⟩
  dsimp only [payoffVarI]
  have hsub : approveSet (Function.update a i false) ⊆ Finset.univ.erase i := by
    rw [approveSet_update_false]
    exact Finset.erase_subset_erase i (Finset.subset_univ _)
  have hnot : ¬ Wrule (approveSet (Function.update a i false)) := fun hw =>
    hVeto (hMono _ _ hsub hw)
  simp [hnot]

/-- In an unaudited proper monotone rule, all-approve is a pure NE whenever all veto players have
nonnegative utility `x i ≥ 0`. -/
theorem allApprove_pureNE_unaudited {n : ℕ} (Wrule : Finset (Fin n) → Prop) (x : Fin n → ℝ)
    (hProp : IsProperMonotoneRule Wrule) (hVeto_nn : ∀ i : Fin n, IsVetoPlayer Wrule i → 0 ≤ x i) :
    IsPureNE (payoffVarI Wrule x (fun _ => 0)) (fun _ => true) := by
  intro i b
  have hall_set : approveSet (fun _ : Fin n => true) = Finset.univ := by
    ext j; simp [approveSet]
  have hval_all : payoffVarI Wrule x (fun _ => 0) (fun _ => true) i = x i := by
    dsimp only [payoffVarI]
    rw [hall_set]
    simp [hProp.2.2]
  rw [hval_all]
  cases b with
  | true =>
    have heq : Function.update (fun _ : Fin n => true) i true = fun _ => true := by
      funext j; by_cases h : j = i <;> simp [h]
    rw [heq, hval_all]
  | false =>
    dsimp only [payoffVarI]
    rw [approveSet_update_false, hall_set]
    by_cases hv : Wrule (Finset.univ.erase i)
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      exact hVeto_nn i hv

/-- **Main Theorem 3(a):** At `τ ≡ 0`, unaudited `IRCP` soundness, `MixedNE` soundness, and
veto-set conical coverage of `u_P` relative to `C = cone({devs a})` are equivalent. -/
theorem unaudited_hierarchy_iff
    (Ω A : Type) [Fintype Ω] [Fintype A] (n : ℕ)
    (devs : A → Ω → ℝ) (uP : Ω → ℝ) (u : Fin n → Ω → ℝ)
    (Wrule : Finset (Fin n) → Prop)
    (hProp : IsProperMonotoneRule Wrule) :
    ((∀ d, InDevCone devs d →
        ∀ μ, IsIRCP (payoffVarI Wrule (fun i => dot (u i) d) (fun _ => 0)) μ →
          0 < execProb Wrule μ → 0 ≤ dot uP d) ↔
      (∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i, ¬ IsVetoPlayer Wrule i → lam i = 0) ∧
        InApproxPolar devs 0 (fun ω => uP ω - ∑ i : Fin n, lam i * u i ω))) ∧
    ((∀ d, InDevCone devs d →
        ∀ μ, IsMixedNE (payoffVarI Wrule (fun i => dot (u i) d) (fun _ => 0)) μ →
          0 < execProb Wrule μ → 0 ≤ dot uP d) ↔
      (∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i, ¬ IsVetoPlayer Wrule i → lam i = 0) ∧
        InApproxPolar devs 0 (fun ω => uP ω - ∑ i : Fin n, lam i * u i ω))) := by
  classical
  have hCov_to_IRCP :
      (∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i, ¬ IsVetoPlayer Wrule i → lam i = 0) ∧
        InApproxPolar devs 0 (fun ω => uP ω - ∑ i : Fin n, lam i * u i ω)) →
      (∀ d, InDevCone devs d →
        ∀ μ, IsIRCP (payoffVarI Wrule (fun i => dot (u i) d) (fun _ => 0)) μ →
          0 < execProb Wrule μ → 0 ≤ dot uP d) := by
    rintro ⟨lam, hlam0, hlamV, hpol⟩ d ⟨α, hα0, hd⟩ μ hIRCP hq
    have hVeto_dot : ∀ i : Fin n, IsVetoPlayer Wrule i → 0 ≤ dot (u i) d := by
      intro i hi
      have hguar : IsMixedGuaranteed (payoffVarI Wrule (fun j => dot (u j) d) (fun _ => 0)) i 0 :=
        pureGuaranteed_to_mixedGuaranteed _ i 0 (veto_pureGuaranteed_zero Wrule _ hProp.1 hi)
      have hir := hIRCP.2 i 0 hguar
      have hexp : expPayoff (payoffVarI Wrule (fun j => dot (u j) d) (fun _ => 0)) μ i =
          execProb Wrule μ * dot (u i) d := by
        dsimp only [expPayoff, execProb, payoffVarI]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
      rw [hexp] at hir
      nlinarith
    have hlam_sum_nn : 0 ≤ ∑ i : Fin n, lam i * dot (u i) d := by
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases hv : IsVetoPlayer Wrule i
      · exact mul_nonneg (hlam0 i) (hVeto_dot i hv)
      · rw [hlamV i hv, zero_mul]
    have hpol_d : 0 ≤ dot (fun ω => uP ω - ∑ i : Fin n, lam i * u i ω) d := by
      have hexp : dot (fun ω => uP ω - ∑ i : Fin n, lam i * u i ω) d =
          ∑ a : A, α a * dot (fun ω => uP ω - ∑ i : Fin n, lam i * u i ω) (devs a) := by
        dsimp only [dot]
        calc
          ∑ ω : Ω, (uP ω - ∑ i : Fin n, lam i * u i ω) * d ω
            = ∑ ω : Ω, ∑ a : A, α a * ((uP ω - ∑ i : Fin n, lam i * u i ω) * devs a ω) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [hd ω, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ a : A, α a * ∑ ω : Ω, (uP ω - ∑ i : Fin n, lam i * u i ω) * devs a ω := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
      rw [hexp]
      refine Finset.sum_nonneg fun a _ => mul_nonneg (hα0 a) ?_
      have := hpol a; linarith
    have hsplit : dot (fun ω => uP ω - ∑ i : Fin n, lam i * u i ω) d =
        dot uP d - ∑ i : Fin n, lam i * dot (u i) d := by
      dsimp only [dot]
      calc
        ∑ ω : Ω, (uP ω - ∑ i : Fin n, lam i * u i ω) * d ω
          = (∑ ω : Ω, uP ω * d ω) - ∑ ω : Ω, (∑ i : Fin n, lam i * u i ω) * d ω := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ω _ => by ring
        _ = (∑ ω : Ω, uP ω * d ω) - ∑ i : Fin n, lam i * (∑ ω : Ω, u i ω * d ω) := by
            congr 1
            calc
              ∑ ω : Ω, (∑ i : Fin n, lam i * u i ω) * d ω
                = ∑ ω : Ω, ∑ i : Fin n, lam i * (u i ω * d ω) := by
                  refine Finset.sum_congr rfl fun ω _ => ?_
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ i : Fin n, ∑ ω : Ω, lam i * (u i ω * d ω) := Finset.sum_comm
              _ = ∑ i : Fin n, lam i * (∑ ω : Ω, u i ω * d ω) := by
                  refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    linarith
  have hIRCP_to_MNE :
      (∀ d, InDevCone devs d →
        ∀ μ, IsIRCP (payoffVarI Wrule (fun i => dot (u i) d) (fun _ => 0)) μ →
          0 < execProb Wrule μ → 0 ≤ dot uP d) →
      (∀ d, InDevCone devs d →
        ∀ μ, IsMixedNE (payoffVarI Wrule (fun i => dot (u i) d) (fun _ => 0)) μ →
          0 < execProb Wrule μ → 0 ≤ dot uP d) :=
    fun h d hd μ hMNE hq => h d hd μ (cce_to_ircp _ μ (ce_to_cce _ μ (mixedNE_to_ce _ μ hMNE))) hq
  have hMNE_to_Cov :
      (∀ d, InDevCone devs d →
        ∀ μ, IsMixedNE (payoffVarI Wrule (fun i => dot (u i) d) (fun _ => 0)) μ →
          0 < execProb Wrule μ → 0 ≤ dot uP d) →
      (∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i, ¬ IsVetoPlayer Wrule i → lam i = 0) ∧
        InApproxPolar devs 0 (fun ω => uP ω - ∑ i : Fin n, lam i * u i ω)) := by
    intro hMNE
    let eA : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
    let V := vetoSet Wrule
    let mV : ℕ := Fintype.card {i : Fin n // i ∈ V}
    let eV : Fin mV ≃ {i : Fin n // i ∈ V} := (Fintype.equivFin {i : Fin n // i ∈ V}).symm
    let M : Fin mV → Fin (Fintype.card A) → ℝ := fun r j => -dot (u (eV r).1) (devs (eA j))
    let cost : Fin (Fintype.card A) → ℝ := fun j => dot uP (devs (eA j))
    have hCone : ∀ x : Fin (Fintype.card A) → ℝ, (∀ j, 0 ≤ x j) →
        (∀ r, ∑ j, M r j * x j ≤ 0) → 0 ≤ ∑ j, cost j * x j := by
      intro x hx0 hMx
      let α : A → ℝ := fun a => x (eA.symm a)
      let d : Ω → ℝ := fun ω => ∑ a : A, α a * devs a ω
      have hd_dot : ∀ v : Ω → ℝ, dot v d = ∑ j : Fin (Fintype.card A), x j * dot v (devs (eA j)) := by
        intro v
        dsimp only [dot, d]
        calc
          ∑ ω : Ω, v ω * ∑ a : A, α a * devs a ω
            = ∑ ω : Ω, ∑ a : A, α a * (v ω * devs a ω) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ a : A, α a * dot v (devs a) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]; rfl
          _ = ∑ j : Fin (Fintype.card A), x j * dot v (devs (eA j)) := by
              rw [← Equiv.sum_comp eA (fun a => α a * dot v (devs a))]
              refine Finset.sum_congr rfl fun j _ => by dsimp only [α]; rw [Equiv.symm_apply_apply]
      have hVeto_nn : ∀ i : Fin n, IsVetoPlayer Wrule i → 0 ≤ dot (u i) d := by
        intro i hi
        have hiV : i ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hr := hMx (eV.symm ⟨i, hiV⟩)
        dsimp only [M] at hr
        rw [Equiv.apply_symm_apply] at hr
        rw [hd_dot]
        have hneg : ∑ j : Fin (Fintype.card A), -dot (u i) (devs (eA j)) * x j =
            -(∑ j : Fin (Fintype.card A), x j * dot (u i) (devs (eA j))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hNE : IsPureNE (payoffVarI Wrule (fun i => dot (u i) d) (fun _ => 0)) (fun _ => true) :=
        allApprove_pureNE_unaudited Wrule _ hProp hVeto_nn
      have hMixed : IsMixedNE (payoffVarI Wrule (fun i => dot (u i) d) (fun _ => 0))
          (pointMass (fun _ : Fin n => true)) :=
        pureNE_to_mixedNE _ _ ⟨fun _ => true, rfl, hNE⟩
      have hq_pos : 0 < execProb Wrule (pointMass (fun _ : Fin n => true)) := by
        dsimp only [execProb, pointMass]
        have hall_set : approveSet (fun _ : Fin n => true) = Finset.univ := by
          ext j; simp [approveSet]
        rw [Finset.sum_eq_single (fun _ : Fin n => true)]
        · rw [hall_set]; simp [hProp.2.2]
        · intro a _ ha; split_ifs <;> simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hres := hMNE d ⟨α, fun a => hx0 _, fun _ => rfl⟩ _ hMixed hq_pos
      rw [hd_dot] at hres
      have hrew : ∑ j : Fin (Fintype.card A), cost j * x j =
          ∑ j : Fin (Fintype.card A), x j * dot uP (devs (eA j)) :=
        Finset.sum_congr rfl fun j _ => by dsimp only [cost]; ring
      linarith
    rcases (cone_implication_iff M cost).mp hCone with ⟨y, hy0, hyM⟩
    let lam : Fin n → ℝ := fun i => if h : i ∈ V then y (eV.symm ⟨i, h⟩) else 0
    refine ⟨lam, ?_, ?_, ?_⟩
    · intro i; dsimp only [lam]; split_ifs with h
      · exact hy0 _
      · exact le_rfl
    · intro i hni
      have hnotV : i ∉ V := fun h => hni (Finset.mem_filter.mp h).2
      dsimp only [lam]; simp [hnotV]
    · intro a
      have hj := hyM (eA.symm a)
      dsimp only [M, cost] at hj
      rw [Equiv.apply_symm_apply] at hj
      have hlam_sum : ∑ r : Fin mV, y r * (-dot (u (eV r).1) (devs a)) =
          -(∑ i : Fin n, lam i * dot (u i) (devs a)) := by
        have h1 : ∑ r : Fin mV, y r * (-dot (u (eV r).1) (devs a)) =
            -(∑ u' : {i : Fin n // i ∈ V}, y (eV.symm u') * dot (u u'.1) (devs a)) := by
          rw [← Equiv.sum_comp eV (fun u' => y (eV.symm u') * dot (u u'.1) (devs a)),
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [Equiv.symm_apply_apply]; ring
        rw [h1]; congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ∈ V)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ V), lam i * dot (u i) (devs a) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            dsimp only [lam]; simp [(Finset.mem_filter.mp hi).2]
        have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ V) = V := by ext i; simp
        rw [hzero, add_zero, hfilt, ← Finset.sum_coe_sort V (fun i => lam i * dot (u i) (devs a))]
        refine Finset.sum_congr rfl fun u' _ => by dsimp only [lam]; simp only [u'.2, ↓reduceDIte]
      have hdot_lin : dot (fun ω => uP ω - ∑ i : Fin n, lam i * u i ω) (devs a) =
          dot uP (devs a) - ∑ i : Fin n, lam i * dot (u i) (devs a) := by
        dsimp only [dot]
        calc
          ∑ ω : Ω, (uP ω - ∑ i : Fin n, lam i * u i ω) * devs a ω
            = (∑ ω : Ω, uP ω * devs a ω) - ∑ ω : Ω, (∑ i : Fin n, lam i * u i ω) * devs a ω := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ω _ => by ring
          _ = (∑ ω : Ω, uP ω * devs a ω) - ∑ i : Fin n, lam i * (∑ ω : Ω, u i ω * devs a ω) := by
              congr 1
              calc
                ∑ ω : Ω, (∑ i : Fin n, lam i * u i ω) * devs a ω
                  = ∑ ω : Ω, ∑ i : Fin n, lam i * (u i ω * devs a ω) := by
                    refine Finset.sum_congr rfl fun ω _ => ?_
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
                _ = ∑ i : Fin n, ∑ ω : Ω, lam i * (u i ω * devs a ω) := Finset.sum_comm
                _ = ∑ i : Fin n, lam i * (∑ ω : Ω, u i ω * devs a ω) := by
                    refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
      linarith
  exact ⟨⟨fun h => hMNE_to_Cov (hIRCP_to_MNE h), hCov_to_IRCP⟩,
    ⟨hMNE_to_Cov, fun h => hIRCP_to_MNE (hCov_to_IRCP h)⟩⟩

/-! ### 3. Main Theorem 3(b): Infinitesimal Accountable-Audit Jump for `CCE` & `A3 Thm. 4.1` -/

/-- **Main Theorem 3(b):** For any proper monotone rule and any strictly positive audit slashes
`τ_i > 0`, if every winning coalition contains at least one reviewer with `x_i ≤ 0`, then:
(i) every `Variant I` `CCE` executes with probability `0`;
(ii) `Variant II` satisfies `A3 Thm. 4.1` strategic enforcement at `zeroProfile n`; and
(iii) every `Variant II` `CCE` collapses uniquely to `pointMass (zeroProfile n)`. -/
theorem infinitesimal_cce_jump
    (n : ℕ) (Wrule : Finset (Fin n) → Prop) (x τ : Fin n → ℝ)
    (hProp : IsProperMonotoneRule Wrule)
    (hτ : ∀ i, 0 < τ i)
    (hSound : ∀ W : Finset (Fin n), Wrule W → ∃ i ∈ W, x i ≤ 0) :
    (∀ μ, IsCCE (payoffVarI Wrule x τ) μ → execProb Wrule μ = 0) ∧
    HasStrategicEnforcement (payoffVarII Wrule x τ) (zeroProfile n) ∧
    (∀ μ, IsCCE (payoffVarII Wrule x τ) μ → μ = pointMass (zeroProfile n)) := by
  classical
  have hVarI : ∀ μ, IsCCE (payoffVarI Wrule x τ) μ → execProb Wrule μ = 0 := by
    intro μ ⟨hPMF, hCCE⟩
    have hzero_on_nonpos : ∀ (i : Fin n), x i ≤ 0 →
        ∀ a : VoteProfile n, Wrule (approveSet a) → a i = true → μ a = 0 := by
      intro i hxi a0 hWa0 ha0i
      have hdev := hCCE i false
      dsimp only [expPayoff] at hdev
      have hdiff_nn : 0 ≤ ∑ a : VoteProfile n,
          μ a * (payoffVarI Wrule x τ a i - payoffVarI Wrule x τ (Function.update a i false) i) := by
        have hrew : ∑ a : VoteProfile n,
            μ a * (payoffVarI Wrule x τ a i - payoffVarI Wrule x τ (Function.update a i false) i) =
            (∑ a : VoteProfile n, μ a * payoffVarI Wrule x τ a i) -
            (∑ a : VoteProfile n, μ a * payoffVarI Wrule x τ (Function.update a i false) i) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
        linarith
      have hterm_le : ∀ a : VoteProfile n,
          payoffVarI Wrule x τ a i - payoffVarI Wrule x τ (Function.update a i false) i ≤ 0 := by
        intro a
        cases hai : a i with
        | false =>
          have heq : Function.update a i false = a := by
            funext j; by_cases h : j = i
            · subst h; simp [hai]
            · simp [h]
          rw [heq, sub_self]
        | true =>
          dsimp only [payoffVarI]
          rw [hai, approveSet_update_false]
          by_cases hWa : Wrule (approveSet a)
          · by_cases hWer : Wrule ((approveSet a).erase i)
            · simp only [hWa, hWer, ↓reduceIte, Function.update_self, Bool.false_eq_true, sub_zero]
              linarith [hτ i]
            · simp only [hWa, hWer, ↓reduceIte, sub_zero]
              linarith [hτ i, hxi]
          · have hWer : ¬ Wrule ((approveSet a).erase i) := fun hw =>
              hWa (hProp.1 _ _ (Finset.erase_subset i _) hw)
            simp [hWa, hWer]
      have ha0_neg : payoffVarI Wrule x τ a0 i -
          payoffVarI Wrule x τ (Function.update a0 i false) i < 0 := by
        dsimp only [payoffVarI]
        rw [ha0i, approveSet_update_false]
        by_cases hWer : Wrule ((approveSet a0).erase i)
        · simp only [hWa0, hWer, ↓reduceIte, Function.update_self, Bool.false_eq_true, sub_zero]
          linarith [hτ i]
        · simp only [hWa0, hWer, ↓reduceIte, sub_zero]
          linarith [hτ i, hxi]
      by_contra hne
      have hpos : 0 < μ a0 := lt_of_le_of_ne (hPMF.1 a0) (Ne.symm hne)
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun a : VoteProfile n => μ a *
          (payoffVarI Wrule x τ a i - payoffVarI Wrule x τ (Function.update a i false) i))
        (Finset.mem_univ a0)
      have hrest : ∑ a ∈ Finset.univ.erase a0, μ a *
          (payoffVarI Wrule x τ a i - payoffVarI Wrule x τ (Function.update a i false) i) ≤ 0 :=
        Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (hPMF.1 a) (hterm_le a)
      have hterm0 : μ a0 * (payoffVarI Wrule x τ a0 i -
          payoffVarI Wrule x τ (Function.update a0 i false) i) < 0 :=
        mul_neg_of_pos_of_neg hpos ha0_neg
      linarith
    dsimp only [execProb]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with hWa
    · rcases hSound (approveSet a) hWa with ⟨i, hi, hxi⟩
      have hai : a i = true := (Finset.mem_filter.mp hi).2
      exact hzero_on_nonpos i hxi a hWa hai
    · rfl
  have hStrat : HasStrategicEnforcement (payoffVarII Wrule x τ) (zeroProfile n) := by
    let P := Finset.univ.filter (fun j : Fin n => 0 < x j)
    let Nle := Finset.univ.filter (fun i : Fin n => x i ≤ 0)
    have hNle_ne : Nle.Nonempty := by
      rcases hSound Finset.univ hProp.2.2 with ⟨i0, _, hxi0⟩
      exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hxi0⟩⟩
    let τmin : ℝ := Nle.inf' hNle_ne τ
    have hτmin_pos : 0 < τmin := by
      rw [Finset.lt_inf'_iff]
      intro i _; exact hτ i
    let Spos : ℝ := ∑ j ∈ P, x j
    have hSpos_nn : 0 ≤ Spos := Finset.sum_nonneg fun j hj => le_of_lt (Finset.mem_filter.mp hj).2
    let Wbig : ℝ := (1 + Spos) / τmin
    have hWbig_pos : 0 < Wbig := div_pos (by linarith) hτmin_pos
    let w : Fin n → ℝ := fun i => if x i ≤ 0 then Wbig else 1
    refine ⟨w, fun i => by dsimp only [w]; split_ifs <;> linarith, fun a ha_ne => ?_⟩
    have hΔ : ∀ i : Fin n,
        payoffVarII Wrule x τ a i - payoffVarII Wrule x τ (Function.update a i (zeroProfile n i)) i =
        if a i = true then
          (if Wrule (approveSet a) ∧ ¬ Wrule ((approveSet a).erase i) then x i else 0) - τ i
        else 0 := by
      intro i
      dsimp only [zeroProfile]
      cases hai : a i with
      | false =>
        have heq : Function.update a i false = a := by
          funext j; by_cases h : j = i
          · subst h; simp [hai]
          · simp [h]
        rw [heq, sub_self]; simp
      | true =>
        dsimp only [payoffVarII]
        rw [hai, approveSet_update_false]
        simp only [↓reduceIte, Function.update_self, Bool.false_eq_true, sub_zero]
        by_cases hWa : Wrule (approveSet a)
        · by_cases hWer : Wrule ((approveSet a).erase i)
          · simp [hWa, hWer]
          · simp [hWa, hWer]
        · have hWer : ¬ Wrule ((approveSet a).erase i) := fun hw =>
            hWa (hProp.1 _ _ (Finset.erase_subset i _) hw)
          simp [hWa, hWer]
    by_cases hEx : ∃ i : Fin n, a i = true ∧ x i ≤ 0
    · rcases hEx with ⟨i0, hai0, hxi0⟩
      have hterm_le : ∀ j : Fin n,
          w j * (payoffVarII Wrule x τ a j -
            payoffVarII Wrule x τ (Function.update a j (zeroProfile n j)) j) ≤
          if j = i0 then -(Wbig * τ i0) else (if 0 < x j then x j else 0) := by
        intro j
        rw [hΔ j]
        by_cases hji0 : j = i0
        · subst hji0
          dsimp only [w]
          simp only [hxi0, hai0, ↓reduceIte]
          split_ifs
          · nlinarith
          · linarith
        · simp only [hji0, ↓reduceIte]
          by_cases hxj : x j ≤ 0
          · have hnotpos : ¬ (0 < x j) := not_lt.mpr hxj
            dsimp only [w]; simp only [hxj, hnotpos, ↓reduceIte]
            split_ifs
            · nlinarith [hτ j]
            · nlinarith [hτ j]
            · linarith
          · push Not at hxj
            have hnotle : ¬ (x j ≤ 0) := not_le.mpr hxj
            dsimp only [w]; simp only [hnotle, hxj, ↓reduceIte, one_mul]
            split_ifs <;> linarith [hτ j]
      have hsum_le : ∑ j : Fin n, w j * (payoffVarII Wrule x τ a j -
            payoffVarII Wrule x τ (Function.update a j (zeroProfile n j)) j) ≤
          ∑ j : Fin n, (if j = i0 then -(Wbig * τ i0) else (if 0 < x j then x j else 0)) :=
        Finset.sum_le_sum fun j _ => hterm_le j
      have hrhs : ∑ j : Fin n, (if j = i0 then -(Wbig * τ i0) else (if 0 < x j then x j else 0)) =
          -(Wbig * τ i0) + Spos := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        simp only [↓reduceIte]
        congr 1
        have her : ∑ j ∈ Finset.univ.erase i0,
            (if j = i0 then -(Wbig * τ i0) else (if 0 < x j then x j else 0)) =
            ∑ j : Fin n, (if 0 < x j then x j else 0) := by
          rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n => if 0 < x j then x j else 0)
            (Finset.mem_univ i0)]
          have hi0_notpos : ¬ (0 < x i0) := not_lt.mpr hxi0
          simp only [hi0_notpos, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
        rw [her]; dsimp only [Spos, P]; rw [Finset.sum_filter]
      have hτ_ge : τmin ≤ τ i0 :=
        Finset.inf'_le τ (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hxi0⟩)
      have hWτ : 1 + Spos ≤ Wbig * τ i0 := by
        have h1 : Wbig * τmin = 1 + Spos := div_mul_cancel₀ (1 + Spos) (ne_of_gt hτmin_pos)
        nlinarith
      linarith
    · push Not at hEx
      have hnotW : ¬ Wrule (approveSet a) := by
        intro hWa
        rcases hSound (approveSet a) hWa with ⟨i, hi, hxi⟩
        have hai : a i = true := (Finset.mem_filter.mp hi).2
        linarith [hEx i hai]
      have hex_true : ∃ i0 : Fin n, a i0 = true := by
        by_contra hall
        push Not at hall
        apply ha_ne
        funext i
        cases hi : a i with
        | false => rfl
        | true => exact absurd hi (hall i)
      rcases hex_true with ⟨i0, hai0⟩
      have hterm_le : ∀ j : Fin n,
          w j * (payoffVarII Wrule x τ a j -
            payoffVarII Wrule x τ (Function.update a j (zeroProfile n j)) j) ≤ 0 := by
        intro j
        rw [hΔ j]
        have hw0 : 0 < w j := by dsimp only [w]; split_ifs <;> linarith
        split_ifs with h1 h2
        · exfalso; exact hnotW h2.1
        · nlinarith [hτ j]
        · linarith
      have hterm0 : w i0 * (payoffVarII Wrule x τ a i0 -
          payoffVarII Wrule x τ (Function.update a i0 (zeroProfile n i0)) i0) < 0 := by
        rw [hΔ i0]
        have hw0 : 0 < w i0 := by dsimp only [w]; split_ifs <;> linarith
        simp only [hai0, hnotW, false_and, ↓reduceIte, zero_sub]
        nlinarith [hτ i0]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : Fin n => w j * (payoffVarII Wrule x τ a j -
          payoffVarII Wrule x τ (Function.update a j (zeroProfile n j)) j))
        (Finset.mem_univ i0)
      have hrest : ∑ j ∈ Finset.univ.erase i0, w j * (payoffVarII Wrule x τ a j -
          payoffVarII Wrule x τ (Function.update a j (zeroProfile n j)) j) ≤ 0 :=
        Finset.sum_nonpos fun j _ => hterm_le j
      linarith
  exact ⟨hVarI, hStrat, a3_lem41_strategic_enforcement (payoffVarII Wrule x τ) (zeroProfile n) hStrat⟩

/-! ### 4. Main Theorem 3(c-i): Exact Pure = Mixed = Correlated Maximin Collapse -/

/-- Universal minimax inequality: any mixed maximin guarantee is bounded above by any
correlated minmax upper bound. -/
theorem mixedGuaranteed_le_corrMinmaxBound {n : ℕ}
    (U : VoteProfile n → Fin n → ℝ) (i : Fin n) {v u : ℝ}
    (hMix : IsMixedGuaranteed U i v) (hMinmax : IsCorrMinmaxBound U i u) : v ≤ u := by
  rcases hMix with ⟨σi, ⟨hσ0, hσ1⟩, hv⟩
  rcases hMinmax with ⟨ν, ⟨hν0, hν1⟩, hu⟩
  have h1 : v = ∑ a : VoteProfile n, ν a * v := by rw [← Finset.sum_mul, hν1, one_mul]
  have h2 : ∑ a : VoteProfile n, ν a * v ≤
      ∑ a : VoteProfile n, ν a * ∑ b : Bool, σi b * U (Function.update a i b) i :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hv a) (hν0 a)
  have hswap : ∑ a : VoteProfile n, ν a * ∑ b : Bool, σi b * U (Function.update a i b) i =
      ∑ b : Bool, σi b * ∑ a : VoteProfile n, ν a * U (Function.update a i b) i := by
    calc
      ∑ a : VoteProfile n, ν a * ∑ b : Bool, σi b * U (Function.update a i b) i
        = ∑ a : VoteProfile n, ∑ b : Bool, σi b * (ν a * U (Function.update a i b) i) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b : Bool, ∑ a : VoteProfile n, σi b * (ν a * U (Function.update a i b) i) :=
          Finset.sum_comm
      _ = ∑ b : Bool, σi b * ∑ a : VoteProfile n, ν a * U (Function.update a i b) i := by
          refine Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum]
  have h3 : ∑ b : Bool, σi b * ∑ a : VoteProfile n, ν a * U (Function.update a i b) i ≤
      ∑ b : Bool, σi b * u :=
    Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hu b) (hσ0 b)
  have h4 : ∑ b : Bool, σi b * u = u := by rw [← Finset.sum_mul, hσ1, one_mul]
  linarith

/-- **Main Theorem 3(c-i):** In both `Variant I` and `Variant II` of any non-dictatorial proper
monotone voting game with `τ ≥ 0`, pure maximin = mixed maximin = correlated minmax = `reservationVal`. -/
theorem maximin_collapse
    (n : ℕ) (Wrule : Finset (Fin n) → Prop) (x τ : Fin n → ℝ)
    (hProp : IsProperMonotoneRule Wrule) (hNonDict : IsNonDictatorial Wrule)
    (hτ : ∀ i, 0 ≤ τ i) (i : Fin n) :
    IsPureGuaranteed (payoffVarI Wrule x τ) i (reservationVal Wrule x i) ∧
    IsCorrMinmaxBound (payoffVarI Wrule x τ) i (reservationVal Wrule x i) ∧
    IsPureGuaranteed (payoffVarII Wrule x τ) i (reservationVal Wrule x i) ∧
    IsCorrMinmaxBound (payoffVarII Wrule x τ) i (reservationVal Wrule x i) := by
  classical
  have hFalseEq : ∀ a : VoteProfile n,
      payoffVarI Wrule x τ (Function.update a i false) i =
        (if Wrule ((approveSet a).erase i) then x i else 0) ∧
      payoffVarII Wrule x τ (Function.update a i false) i =
        (if Wrule ((approveSet a).erase i) then x i else 0) := by
    intro a
    dsimp only [payoffVarI, payoffVarII]
    rw [approveSet_update_false]
    simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, sub_zero]
    exact ⟨trivial, trivial⟩
  have hGuar : ∀ a : VoteProfile n,
      reservationVal Wrule x i ≤ if Wrule ((approveSet a).erase i) then x i else 0 := by
    intro a
    dsimp only [reservationVal]
    by_cases hv : IsVetoPlayer Wrule i
    · have hnot : ¬ Wrule ((approveSet a).erase i) := fun hw =>
        hv (hProp.1 _ _ (Finset.erase_subset_erase i (Finset.subset_univ _)) hw)
      simp [hv, hnot]
    · by_cases hx : x i < 0
      · simp only [hv, not_false_eq_true, hx, and_self, ↓reduceIte]
        split_ifs <;> linarith
      · push Not at hx
        simp only [hv, not_false_eq_true, not_lt.mpr hx, and_false, ↓reduceIte]
        split_ifs <;> linarith
  have hPureI : IsPureGuaranteed (payoffVarI Wrule x τ) i (reservationVal Wrule x i) :=
    ⟨false, fun a => by rw [(hFalseEq a).1]; exact hGuar a⟩
  have hPureII : IsPureGuaranteed (payoffVarII Wrule x τ) i (reservationVal Wrule x i) :=
    ⟨false, fun a => by rw [(hFalseEq a).2]; exact hGuar a⟩
  have hMinmax : IsCorrMinmaxBound (payoffVarI Wrule x τ) i (reservationVal Wrule x i) ∧
      IsCorrMinmaxBound (payoffVarII Wrule x τ) i (reservationVal Wrule x i) := by
    by_cases hCase : ¬ IsVetoPlayer Wrule i ∧ x i < 0
    · have hres : reservationVal Wrule x i = x i := by dsimp only [reservationVal]; simp [hCase]
      let a0 : VoteProfile n := fun j => decide (j ≠ i)
      have ha0_f : approveSet (Function.update a0 i false) = Finset.univ.erase i := by
        ext j; simp only [approveSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji; simp
        · simp [a0, hji, Function.update_of_ne]
      have ha0_t : approveSet (Function.update a0 i true) = Finset.univ := by
        ext j; simp only [approveSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hji : j = i
        · subst hji; simp
        · simp [a0, hji, Function.update_of_ne]
      have hWinEr : Wrule (Finset.univ.erase i) := by
        have hv := hCase.1; dsimp only [IsVetoPlayer] at hv; push Not at hv; exact hv
      refine ⟨⟨pointMass a0, pointMass_isPMF a0, fun b => ?_⟩,
        ⟨pointMass a0, pointMass_isPMF a0, fun b => ?_⟩⟩
      · dsimp only [pointMass]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hres]
        cases b with
        | false => rw [(hFalseEq a0).1, ← approveSet_update_false, ha0_f]; simp [hWinEr]
        | true =>
          dsimp only [payoffVarI]; rw [ha0_t]
          simp only [hProp.2.2, Function.update_self, ↓reduceIte]; linarith [hτ i]
      · dsimp only [pointMass]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hres]
        cases b with
        | false => rw [(hFalseEq a0).2, ← approveSet_update_false, ha0_f]; simp [hWinEr]
        | true =>
          dsimp only [payoffVarII]; rw [ha0_t]
          simp only [hProp.2.2, Function.update_self, ↓reduceIte]; linarith [hτ i]
    · have hres : reservationVal Wrule x i = 0 := by dsimp only [reservationVal]; simp [hCase]
      have hz_f : approveSet (Function.update (zeroProfile n) i false) = ∅ := by
        rw [approveSet_update_false, approveSet_zeroProfile, Finset.erase_empty]
      have hz_t : approveSet (Function.update (zeroProfile n) i true) = {i} := by
        rw [approveSet_update_true, approveSet_zeroProfile]
        ext j; simp
      refine ⟨⟨pointMass (zeroProfile n), pointMass_isPMF (zeroProfile n), fun b => ?_⟩,
        ⟨pointMass (zeroProfile n), pointMass_isPMF (zeroProfile n), fun b => ?_⟩⟩
      · dsimp only [pointMass]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hres]
        cases b with
        | false => dsimp only [payoffVarI]; rw [hz_f]; simp [hProp.2.1]
        | true => dsimp only [payoffVarI]; rw [hz_t]; simp [hNonDict i]
      · dsimp only [pointMass]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hres]
        cases b with
        | false => dsimp only [payoffVarII]; rw [hz_f]; simp [hProp.2.1]
        | true =>
          dsimp only [payoffVarII]; rw [hz_t]
          simp only [hNonDict i, Function.update_self, ↓reduceIte, zero_sub]; linarith [hτ i]
  exact ⟨hPureI, hMinmax.1, hPureII, hMinmax.2⟩

/-- Exact characterization of `IsIRCP` via `reservationVal` for `payoffVarI` and `payoffVarII`. -/
theorem isIRCP_iff_reservation {n : ℕ} (Wrule : Finset (Fin n) → Prop) (x τ : Fin n → ℝ)
    (hProp : IsProperMonotoneRule Wrule) (hNonDict : IsNonDictatorial Wrule) (hτ : ∀ i, 0 ≤ τ i)
    (μ : VoteProfile n → ℝ) :
    (IsIRCP (payoffVarI Wrule x τ) μ ↔
      IsPMF μ ∧ ∀ i : Fin n, reservationVal Wrule x i ≤ expPayoff (payoffVarI Wrule x τ) μ i) ∧
    (IsIRCP (payoffVarII Wrule x τ) μ ↔
      IsPMF μ ∧ ∀ i : Fin n, reservationVal Wrule x i ≤ expPayoff (payoffVarII Wrule x τ) μ i) := by
  constructor
  · constructor
    · rintro ⟨hPMF, hIR⟩
      refine ⟨hPMF, fun i => hIR i _ (pureGuaranteed_to_mixedGuaranteed _ i _
        (maximin_collapse n Wrule x τ hProp hNonDict hτ i).1)⟩
    · rintro ⟨hPMF, hRes⟩
      refine ⟨hPMF, fun i v hMix => le_trans
        (mixedGuaranteed_le_corrMinmaxBound _ i hMix
          (maximin_collapse n Wrule x τ hProp hNonDict hτ i).2.1) (hRes i)⟩
  · constructor
    · rintro ⟨hPMF, hIR⟩
      refine ⟨hPMF, fun i => hIR i _ (pureGuaranteed_to_mixedGuaranteed _ i _
        (maximin_collapse n Wrule x τ hProp hNonDict hτ i).2.2.1)⟩
    · rintro ⟨hPMF, hRes⟩
      refine ⟨hPMF, fun i v hMix => le_trans
        (mixedGuaranteed_le_corrMinmaxBound _ i hMix
          (maximin_collapse n Wrule x τ hProp hNonDict hτ i).2.2.2) (hRes i)⟩

/-! ### 5. Main Theorem 3(c-ii): Division-Free `IRCP` Cartel Ceiling & Constructive Attainment -/

/-- Every `Variant II` `IRCP` is also a `Variant I` `IRCP` when `τ ≥ 0`. -/
theorem isIRCP_varII_to_varI {n : ℕ} (Wrule : Finset (Fin n) → Prop) (x τ : Fin n → ℝ)
    (hProp : IsProperMonotoneRule Wrule) (hNonDict : IsNonDictatorial Wrule) (hτ : ∀ i, 0 ≤ τ i)
    {μ : VoteProfile n → ℝ} (hII : IsIRCP (payoffVarII Wrule x τ) μ) :
    IsIRCP (payoffVarI Wrule x τ) μ := by
  rw [((isIRCP_iff_reservation Wrule x τ hProp hNonDict hτ μ).1)]
  rcases ((isIRCP_iff_reservation Wrule x τ hProp hNonDict hτ μ).2).mp hII with ⟨hPMF, hRes⟩
  refine ⟨hPMF, fun i => le_trans (hRes i) (Finset.sum_le_sum fun a _ => ?_)⟩
  refine mul_le_mul_of_nonneg_left ?_ (hPMF.1 a)
  dsimp only [payoffVarI, payoffVarII]
  split_ifs <;> linarith [hτ i]

/-- Any `Variant I` `IRCP` with positive execution probability `q > 0` induces a cartel-feasible
minimal-winning distribution at `t = (1 - q) / q`. -/
theorem ircp_pos_exec_to_cartelFeasible {n : ℕ} (Wrule : Finset (Fin n) → Prop) (x τ : Fin n → ℝ)
    (hProp : IsProperMonotoneRule Wrule) (hNonDict : IsNonDictatorial Wrule) (hτ : ∀ i, 0 ≤ τ i)
    {μ : VoteProfile n → ℝ} (hIR : IsIRCP (payoffVarI Wrule x τ) μ) (hq_pos : 0 < execProb Wrule μ) :
    CartelFeasible Wrule x τ ((1 - execProb Wrule μ) / execProb Wrule μ) := by
  classical
  rcases ((isIRCP_iff_reservation Wrule x τ hProp hNonDict hτ μ).1).mp hIR with ⟨hPMF, hRes⟩
  let q : ℝ := execProb Wrule μ
  have hq_le1 : q ≤ 1 := by
    calc
      q = ∑ a : VoteProfile n, if Wrule (approveSet a) then μ a else 0 := rfl
      _ ≤ ∑ a : VoteProfile n, μ a := Finset.sum_le_sum fun a _ => by
        split_ifs
        · exact le_rfl
        · exact hPMF.1 a
      _ = 1 := hPMF.2
  let pickMin : VoteProfile n → Finset (Fin n) := fun a =>
    if h : Wrule (approveSet a) then
      Classical.choose (exists_minimalWinning_subset Wrule (approveSet a).card (approveSet a) le_rfl h)
    else ∅
  have hpick_spec : ∀ a : VoteProfile n, Wrule (approveSet a) →
      pickMin a ⊆ approveSet a ∧ IsMinimalWinning Wrule (pickMin a) := by
    intro a hWa
    dsimp only [pickMin]; simp only [hWa, ↓reduceDIte]
    exact Classical.choose_spec
      (exists_minimalWinning_subset Wrule (approveSet a).card (approveSet a) le_rfl hWa)
  let π : Finset (Fin n) → ℝ := fun W =>
    (∑ a : VoteProfile n, if Wrule (approveSet a) ∧ pickMin a = W then μ a else 0) / q
  have hπ0 : ∀ W, 0 ≤ π W := fun W => div_nonneg (Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact hPMF.1 a
    · exact le_rfl) (le_of_lt hq_pos)
  have hπ_min : ∀ W, ¬ IsMinimalWinning Wrule W → π W = 0 := by
    intro W hnot
    dsimp only [π]
    have hzero : ∑ a : VoteProfile n, (if Wrule (approveSet a) ∧ pickMin a = W then μ a else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with h
      · exfalso; exact hnot (h.2 ▸ (hpick_spec a h.1).2)
      · rfl
    rw [hzero, zero_div]
  have hπ_sum : ∑ W : Finset (Fin n), π W = 1 := by
    dsimp only [π]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_comm]
    have hinner : ∀ a : VoteProfile n,
        (∑ W : Finset (Fin n), if Wrule (approveSet a) ∧ pickMin a = W then μ a else 0) =
        if Wrule (approveSet a) then μ a else 0 := by
      intro a
      by_cases hWa : Wrule (approveSet a)
      · simp only [hWa, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (pickMin a)]
        · simp
        · intro W _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hWa]
    rw [Finset.sum_congr rfl fun a _ => hinner a, ← div_eq_mul_inv]
    exact div_self (ne_of_gt hq_pos)
  have hmarg_le : ∀ i : Fin n,
      q * (∑ W : Finset (Fin n), if i ∈ W then π W else 0) ≤
      ∑ a : VoteProfile n, if Wrule (approveSet a) ∧ a i = true then μ a else 0 := by
    intro i
    have hmul : q * (∑ W : Finset (Fin n), if i ∈ W then π W else 0) =
        ∑ W : Finset (Fin n), if i ∈ W then
          (∑ a : VoteProfile n, if Wrule (approveSet a) ∧ pickMin a = W then μ a else 0)
        else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ => ?_
      split_ifs
      · dsimp only [π]; exact mul_div_cancel₀ _ (ne_of_gt hq_pos)
      · ring
    rw [hmul]
    have hswap : (∑ W : Finset (Fin n), if i ∈ W then
          (∑ a : VoteProfile n, if Wrule (approveSet a) ∧ pickMin a = W then μ a else 0) else 0) =
        ∑ a : VoteProfile n, if Wrule (approveSet a) ∧ i ∈ pickMin a then μ a else 0 := by
      have h1 : ∀ W : Finset (Fin n), (if i ∈ W then
          (∑ a : VoteProfile n, if Wrule (approveSet a) ∧ pickMin a = W then μ a else 0) else 0) =
          ∑ a : VoteProfile n, if i ∈ W ∧ Wrule (approveSet a) ∧ pickMin a = W then μ a else 0 := by
        intro W; split_ifs with hi
        · refine Finset.sum_congr rfl fun a _ => by simp [hi]
        · symm; refine Finset.sum_eq_zero fun a _ => by simp [hi]
      rw [Finset.sum_congr rfl fun W _ => h1 W, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hWa : Wrule (approveSet a)
      · by_cases hi : i ∈ pickMin a
        · rw [Finset.sum_eq_single (pickMin a)]
          · simp [hWa, hi]
          · intro W _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hWa, hi, and_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun W _ => ?_
          split_ifs with h
          · exfalso; exact hi (h.2.2 ▸ h.1)
          · rfl
      · simp [hWa]
    rw [hswap]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      have hsub := (hpick_spec a h1.1).1
      have himem : i ∈ approveSet a := hsub h1.2
      exact h2 ⟨h1.1, (Finset.mem_filter.mp himem).2⟩
    · exact hPMF.1 a
    · exact le_rfl
  have hexp_le : ∀ i : Fin n,
      expPayoff (payoffVarI Wrule x τ) μ i ≤
      q * x i - q * τ i * (∑ W : Finset (Fin n), if i ∈ W then π W else 0) := by
    intro i
    have hexp_eq : expPayoff (payoffVarI Wrule x τ) μ i =
        q * x i - τ i * (∑ a : VoteProfile n, if Wrule (approveSet a) ∧ a i = true then μ a else 0) := by
      dsimp only [expPayoff, payoffVarI, q, execProb]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hWa : Wrule (approveSet a)
      · cases hai : a i
        · simp [hWa]
        · simp [hWa]; ring
      · simp [hWa]
    rw [hexp_eq]
    have hstep := mul_le_mul_of_nonneg_left (hmarg_le i) (hτ i)
    linarith
  have hRes_ineq : ∀ i : Fin n,
      reservationVal Wrule x i ≤
      q * x i - q * τ i * (∑ W : Finset (Fin n), if i ∈ W then π W else 0) :=
    fun i => le_trans (hRes i) (hexp_le i)
  refine ⟨div_nonneg (by linarith) (le_of_lt hq_pos), ?_, π, hπ0, hπ_min, hπ_sum, ?_, ?_⟩
  · intro i hVeto
    have hri := hRes_ineq i
    have hrv : reservationVal Wrule x i = 0 := by dsimp only [reservationVal]; simp [hVeto]
    rw [hrv] at hri
    have hm_nn : 0 ≤ ∑ W : Finset (Fin n), if i ∈ W then π W else 0 :=
      Finset.sum_nonneg fun W _ => by split_ifs; exact hπ0 W; exact le_rfl
    have hprod_nn : 0 ≤ q * τ i * (∑ W : Finset (Fin n), if i ∈ W then π W else 0) :=
      mul_nonneg (mul_nonneg (le_of_lt hq_pos) (hτ i)) hm_nn
    nlinarith
  · intro i hxi
    have hri := hRes_ineq i
    have hrv : reservationVal Wrule x i = 0 := by
      dsimp only [reservationVal]; simp [not_lt.mpr hxi]
    rw [hrv] at hri
    nlinarith
  · intro i hnv hxi
    have hri := hRes_ineq i
    have hrv : reservationVal Wrule x i = x i := by
      dsimp only [reservationVal]; simp [hnv, hxi]
    rw [hrv] at hri
    have hmul : q * (τ i * ∑ W : Finset (Fin n), if i ∈ W then π W else 0) ≤ (1 - q) * (-x i) := by
      linarith
    have hdiv : ((1 - q) / q) * (-x i) = ((1 - q) * (-x i)) / q := by ring
    rw [hdiv, le_div_iff₀ hq_pos]
    linarith

/-- Constructive Fourier–Motzkin minimum attainment for `CartelFeasible Wrule x τ`. -/
theorem cartelFeasible_min_attained {n : ℕ} (Wrule : Finset (Fin n) → Prop) (x τ : Fin n → ℝ)
    (hFeas : ∃ t : ℝ, CartelFeasible Wrule x τ t) :
    ∃ ΛStar : ℝ,
      CartelFeasible Wrule x τ ΛStar ∧
      ∀ t : ℝ, CartelFeasible Wrule x τ t → ΛStar ≤ t := by
  classical
  rcases hFeas with ⟨t0, ht0_nn, hVeto_nn, π0, hπ0_nn, hπ0_min, hπ0_sum, hπ0_pos, hπ0_neg⟩
  let kW : ℕ := Fintype.card (Finset (Fin n))
  let eW : Fin kW ≃ Finset (Fin n) := (Fintype.equivFin (Finset (Fin n))).symm
  let R := Unit ⊕ Fin kW ⊕ Fin kW ⊕ Unit ⊕ Unit ⊕ Fin n ⊕ Fin n
  let mR : ℕ := Fintype.card R
  let eR : Fin mR ≃ R := (Fintype.equivFin R).symm
  let A : Fin mR → Fin (kW + 1) → ℝ := fun r =>
    match eR r with
    | Sum.inl () => Fin.cons (-1) (fun _ => 0)
    | Sum.inr (Sum.inl j) => Fin.cons 0 (fun j' => if j' = j then -1 else 0)
    | Sum.inr (Sum.inr (Sum.inl j)) =>
        Fin.cons 0 (fun j' => if j' = j ∧ ¬ IsMinimalWinning Wrule (eW j) then 1 else 0)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => Fin.cons 0 (fun _ => 1)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => Fin.cons 0 (fun _ => -1)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) =>
        Fin.cons 0 (fun j' => if 0 ≤ x i ∧ i ∈ eW j' then τ i else 0)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) =>
        Fin.cons (if ¬ IsVetoPlayer Wrule i ∧ x i < 0 then x i else 0)
          (fun j' => if ¬ IsVetoPlayer Wrule i ∧ x i < 0 ∧ i ∈ eW j' then τ i else 0)
  let b : Fin mR → ℝ := fun r =>
    match eR r with
    | Sum.inl () => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => -1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) => if 0 ≤ x i then x i else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))) => 0
  have hEqSys : ∀ (t : ℝ) (z : Fin kW → ℝ),
      (∀ r : Fin mR, A r 0 * t + ∑ j : Fin kW, A r j.succ * z j ≤ b r) ↔
      (0 ≤ t ∧
       (∀ W, 0 ≤ z (eW.symm W)) ∧
       (∀ W, ¬ IsMinimalWinning Wrule W → z (eW.symm W) = 0) ∧
       (∑ W : Finset (Fin n), z (eW.symm W) = 1) ∧
       (∀ i : Fin n, 0 ≤ x i →
         τ i * (∑ W : Finset (Fin n), if i ∈ W then z (eW.symm W) else 0) ≤ x i) ∧
       (∀ i : Fin n, ¬ IsVetoPlayer Wrule i → x i < 0 →
         τ i * (∑ W : Finset (Fin n), if i ∈ W then z (eW.symm W) else 0) ≤ t * (-x i))) := by
    intro t z
    have hsum_eq : ∑ j : Fin kW, z j = ∑ W : Finset (Fin n), z (eW.symm W) := by
      rw [← Equiv.sum_comp eW (fun W => z (eW.symm W))]
      refine Finset.sum_congr rfl fun j _ => by rw [Equiv.symm_apply_apply]
    have hmarg_eq : ∀ i : Fin n,
        (∑ j : Fin kW, (if i ∈ eW j then τ i else 0) * z j) =
        τ i * (∑ W : Finset (Fin n), if i ∈ W then z (eW.symm W) else 0) := by
      intro i
      rw [Finset.mul_sum, ← Equiv.sum_comp eW (fun W => τ i * (if i ∈ W then z (eW.symm W) else 0))]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Equiv.symm_apply_apply]; split_ifs <;> ring
    constructor
    · intro hSys
      have ht : 0 ≤ t := by
        have h := hSys (eR.symm (Sum.inl ()))
        dsimp only [A, b] at h; rw [Equiv.apply_symm_apply] at h; simp at h; linarith
      have hz0 : ∀ W, 0 ≤ z (eW.symm W) := by
        intro W
        have h := hSys (eR.symm (Sum.inr (Sum.inl (eW.symm W))))
        dsimp only [A, b] at h; rw [Equiv.apply_symm_apply] at h
        simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, ite_mul, neg_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
        linarith
      have hz_min : ∀ W, ¬ IsMinimalWinning Wrule W → z (eW.symm W) = 0 := by
        intro W hnot
        have h := hSys (eR.symm (Sum.inr (Sum.inr (Sum.inl (eW.symm W)))))
        dsimp only [A, b] at h; rw [Equiv.apply_symm_apply] at h
        simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Equiv.apply_symm_apply] at h
        have hle0 : z (eW.symm W) ≤ 0 := by
          have hrew : ∑ j : Fin kW, (if j = eW.symm W ∧ ¬ IsMinimalWinning Wrule W then (1 : ℝ) else 0) * z j =
              z (eW.symm W) := by
            rw [Finset.sum_eq_single (eW.symm W)]
            · simp [hnot]
            · intro j _ hne; simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          linarith
        exact le_antisymm hle0 (hz0 W)
      have hz_sum : ∑ W : Finset (Fin n), z (eW.symm W) = 1 := by
        have hle1 := hSys (eR.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
        have hge1 := hSys (eR.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))
        dsimp only [A, b] at hle1 hge1
        rw [Equiv.apply_symm_apply] at hle1 hge1
        simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, one_mul, neg_mul] at hle1 hge1
        rw [Finset.sum_neg_distrib] at hge1
        linarith
      refine ⟨ht, hz0, hz_min, hz_sum, ?_, ?_⟩
      · intro i hxi
        have h := hSys (eR.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))
        dsimp only [A, b] at h; rw [Equiv.apply_symm_apply] at h
        simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, hxi, true_and, ↓reduceIte] at h
        rwa [hmarg_eq i] at h
      · intro i hnv hxi
        have h := hSys (eR.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))
        dsimp only [A, b] at h; rw [Equiv.apply_symm_apply] at h
        simp only [Fin.cons_zero, Fin.cons_succ, hnv, not_false_eq_true, hxi, true_and, ↓reduceIte] at h
        rw [hmarg_eq i] at h
        linarith
    · rintro ⟨ht, hz0, hz_min, hz_sum, hz_pos, hz_neg⟩ r
      dsimp only [A, b]
      cases hcase : eR r with
      | inl u => cases u; simp; linarith
      | inr r1 =>
        cases r1 with
        | inl j =>
          simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, ite_mul, neg_mul, one_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have := hz0 (eW j); rw [Equiv.symm_apply_apply] at this; linarith
        | inr r2 =>
          cases r2 with
          | inl j =>
            simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ]
            by_cases hmw : IsMinimalWinning Wrule (eW j)
            · simp [hmw]
            · have hrew : ∑ j' : Fin kW, (if j' = j ∧ ¬ IsMinimalWinning Wrule (eW j) then (1 : ℝ) else 0) * z j' = z j := by
                rw [Finset.sum_eq_single j]
                · simp [hmw]
                · intro j' _ hne; simp [hne]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              have hz_eq := hz_min (eW j) hmw
              rw [Equiv.symm_apply_apply] at hz_eq
              linarith
          | inr r3 =>
            cases r3 with
            | inl u => cases u; simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, one_mul]; linarith
            | inr r4 =>
              cases r4 with
              | inl u =>
                cases u
                simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, neg_mul, one_mul,
                  Finset.sum_neg_distrib]
                linarith
              | inr r5 =>
                cases r5 with
                | inl i =>
                  simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ]
                  by_cases hxi : 0 ≤ x i
                  · simp only [hxi, true_and, ↓reduceIte]; rw [hmarg_eq i]; exact hz_pos i hxi
                  · simp [hxi]
                | inr i =>
                  simp only [Fin.cons_zero, Fin.cons_succ]
                  by_cases hcond : ¬ IsVetoPlayer Wrule i ∧ x i < 0
                  · simp only [hcond.1, hcond.2, not_false_eq_true, true_and, ↓reduceIte]
                    rw [hmarg_eq i]
                    linarith [hz_neg i hcond.1 hcond.2]
                  · have h0 : ∀ j' : Fin kW, ¬ (¬ IsVetoPlayer Wrule i ∧ x i < 0 ∧ i ∈ eW j') :=
                      fun _ h => hcond ⟨h.1, h.2.1⟩
                    simp [hcond, h0]
  have hSysFeas : ∃ (t : ℝ) (z : Fin kW → ℝ),
      ∀ r : Fin mR, A r 0 * t + ∑ j : Fin kW, A r j.succ * z j ≤ b r := by
    refine ⟨t0, fun j => π0 (eW j), (hEqSys t0 (fun j => π0 (eW j))).mpr ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact ⟨ht0_nn, hπ0_nn, hπ0_min, hπ0_sum, hπ0_pos, hπ0_neg⟩
  have hSysBdd : ∀ (t : ℝ) (z : Fin kW → ℝ),
      (∀ r : Fin mR, A r 0 * t + ∑ j : Fin kW, A r j.succ * z j ≤ b r) → 0 ≤ t :=
    fun t z h => ((hEqSys t z).mp h).1
  rcases linear_sys_min_attained A b 0 hSysFeas hSysBdd with ⟨ΛStar, zStar, hzStar, hmin⟩
  rcases (hEqSys ΛStar zStar).mp hzStar with ⟨hΛ0, hπ0, hπ_min, hπ_sum, hπ_pos, hπ_neg⟩
  refine ⟨ΛStar, ⟨hΛ0, hVeto_nn, fun W => zStar (eW.symm W), hπ0, hπ_min, hπ_sum, hπ_pos, hπ_neg⟩, ?_⟩
  rintro t ⟨ht0, _, π, h1, h2, h3, h4, h5⟩
  refine hmin t (fun j => π (eW j)) ((hEqSys t (fun j => π (eW j))).mpr ?_)
  simp only [Equiv.apply_symm_apply]
  exact ⟨ht0, h1, h2, h3, h4, h5⟩

/-- Any cartel-feasible `(Λ, π)` induces a concrete distribution `μ` that is an `IRCP` for BOTH
`Variant I` and `Variant II` with exact execution probability `1 / (1 + Λ)`. -/
theorem cartelFeasible_to_ircp_witness {n : ℕ} (Wrule : Finset (Fin n) → Prop) (x τ : Fin n → ℝ)
    (hProp : IsProperMonotoneRule Wrule) (hNonDict : IsNonDictatorial Wrule) (hτ : ∀ i, 0 ≤ τ i)
    {Λ : ℝ} (hCartel : CartelFeasible Wrule x τ Λ) :
    ∃ μ : VoteProfile n → ℝ,
      IsIRCP (payoffVarI Wrule x τ) μ ∧
      IsIRCP (payoffVarII Wrule x τ) μ ∧
      execProb Wrule μ * (1 + Λ) = 1 := by
  classical
  rcases hCartel with ⟨hΛ0, hVeto_nn, π, hπ0, hπ_min, hπ_sum, hπ_pos, hπ_neg⟩
  let q : ℝ := 1 / (1 + Λ)
  have hden_pos : 0 < 1 + Λ := by linarith
  have hq_pos : 0 < q := div_pos zero_lt_one hden_pos
  have hq_le1 : q ≤ 1 := by dsimp only [q]; rw [div_le_one hden_pos]; linarith
  let eSet : VoteProfile n ≃ Finset (Fin n) :=
    { toFun := approveSet
      invFun := coalitionProfile
      left_inv := coalitionProfile_approveSet
      right_inv := approveSet_coalitionProfile }
  let μ : VoteProfile n → ℝ := fun a =>
    (if a = zeroProfile n then 1 - q else 0) + q * π (approveSet a)
  have hPMF : IsPMF μ := by
    refine ⟨fun a => add_nonneg (by split_ifs <;> linarith) (mul_nonneg (le_of_lt hq_pos) (hπ0 _)), ?_⟩
    dsimp only [μ]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ a : VoteProfile n, (if a = zeroProfile n then 1 - q else 0) = 1 - q := by simp
    have h2 : ∑ a : VoteProfile n, π (approveSet a) = 1 := by
      have := Equiv.sum_comp eSet π
      simpa [eSet, hπ_sum] using this
    rw [h1, h2]; ring
  have hexec : execProb Wrule μ = q := by
    dsimp only [execProb, μ]
    have hterm : ∀ a : VoteProfile n,
        (if Wrule (approveSet a) then
          (if a = zeroProfile n then 1 - q else 0) + q * π (approveSet a)
        else 0) = q * π (approveSet a) := by
      intro a
      by_cases hWa : Wrule (approveSet a)
      · have hne : a ≠ zeroProfile n := by
          intro h; subst h; rw [approveSet_zeroProfile] at hWa; exact hProp.2.1 hWa
        simp [hWa, hne]
      · have hnm : ¬ IsMinimalWinning Wrule (approveSet a) := fun h => hWa h.1
        simp [hWa, hπ_min _ hnm]
    rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum]
    have h2 : ∑ a : VoteProfile n, π (approveSet a) = 1 := by
      have := Equiv.sum_comp eSet π
      simpa [eSet, hπ_sum] using this
    rw [h2]; ring
  have hexp_eq : ∀ i : Fin n,
      expPayoff (payoffVarI Wrule x τ) μ i =
        q * (x i - τ i * ∑ W : Finset (Fin n), if i ∈ W then π W else 0) ∧
      expPayoff (payoffVarII Wrule x τ) μ i =
        q * (x i - τ i * ∑ W : Finset (Fin n), if i ∈ W then π W else 0) := by
    intro i
    have hcommon : ∀ a : VoteProfile n,
        μ a * payoffVarI Wrule x τ a i =
          q * (π (approveSet a) * (x i - if i ∈ approveSet a then τ i else 0)) ∧
        μ a * payoffVarII Wrule x τ a i =
          q * (π (approveSet a) * (x i - if i ∈ approveSet a then τ i else 0)) := by
      intro a
      have hai_iff : a i = true ↔ i ∈ approveSet a := by simp [approveSet]
      by_cases hWa : Wrule (approveSet a)
      · have hne : a ≠ zeroProfile n := by
          intro h; subst h; rw [approveSet_zeroProfile] at hWa; exact hProp.2.1 hWa
        dsimp only [μ, payoffVarI, payoffVarII]
        simp only [hne, ↓reduceIte, zero_add, hWa]
        by_cases hi : i ∈ approveSet a
        · have hai : a i = true := hai_iff.mpr hi
          simp only [hi, hai, ↓reduceIte]; exact ⟨by ring, by ring⟩
        · have hai : a i = false := by cases h : a i <;> simp_all
          simp only [hi, hai, Bool.false_eq_true, ↓reduceIte]; exact ⟨by ring, by ring⟩
      · have hnm : ¬ IsMinimalWinning Wrule (approveSet a) := fun h => hWa h.1
        have hπz : π (approveSet a) = 0 := hπ_min _ hnm
        dsimp only [μ, payoffVarI, payoffVarII]
        simp only [hπz, mul_zero, add_zero, hWa, ↓reduceIte, zero_mul, zero_sub]
        by_cases hz : a = zeroProfile n
        · subst hz; simp [zeroProfile]
        · simp [hz]
    have hsum_target : ∑ a : VoteProfile n,
        q * (π (approveSet a) * (x i - if i ∈ approveSet a then τ i else 0)) =
        q * (x i - τ i * ∑ W : Finset (Fin n), if i ∈ W then π W else 0) := by
      rw [← Finset.mul_sum]
      congr 1
      have hbij := Equiv.sum_comp eSet (fun W => π W * (x i - if i ∈ W then τ i else 0))
      change ∑ a : VoteProfile n, π (eSet a) * (x i - if i ∈ eSet a then τ i else 0) = _
      rw [hbij]
      have hsplit : ∑ W : Finset (Fin n), π W * (x i - if i ∈ W then τ i else 0) =
          (∑ W : Finset (Fin n), π W) * x i -
          τ i * (∑ W : Finset (Fin n), if i ∈ W then π W else 0) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun W _ => by split_ifs <;> ring
      rw [hsplit, hπ_sum, one_mul]
    exact ⟨by dsimp only [expPayoff]; rw [Finset.sum_congr rfl fun a _ => (hcommon a).1, hsum_target],
      by dsimp only [expPayoff]; rw [Finset.sum_congr rfl fun a _ => (hcommon a).2, hsum_target]⟩
  have hRes_ok : ∀ i : Fin n,
      reservationVal Wrule x i ≤ q * (x i - τ i * ∑ W : Finset (Fin n), if i ∈ W then π W else 0) := by
    intro i
    dsimp only [reservationVal]
    by_cases hCase : ¬ IsVetoPlayer Wrule i ∧ x i < 0
    · simp only [hCase.1, hCase.2, not_false_eq_true, and_self, ↓reduceIte]
      have hneg := hπ_neg i hCase.1 hCase.2
      have hqΛ : q * Λ = 1 - q := by dsimp only [q]; field_simp [ne_of_gt hden_pos]; ring
      nlinarith
    · simp only [hCase, ↓reduceIte]
      have hxi : 0 ≤ x i := by
        by_contra hlt; push Not at hlt
        by_cases hv : IsVetoPlayer Wrule i
        · linarith [hVeto_nn i hv]
        · exact hCase ⟨hv, hlt⟩
      have hpos := hπ_pos i hxi
      nlinarith
  refine ⟨μ, ((isIRCP_iff_reservation Wrule x τ hProp hNonDict hτ μ).1).mpr
      ⟨hPMF, fun i => by rw [(hexp_eq i).1]; exact hRes_ok i⟩,
    ((isIRCP_iff_reservation Wrule x τ hProp hNonDict hτ μ).2).mpr
      ⟨hPMF, fun i => by rw [(hexp_eq i).2]; exact hRes_ok i⟩, ?_⟩
  rw [hexec]; dsimp only [q]; field_simp [ne_of_gt hden_pos]

/-- **Main Theorem 3(c-ii):** Division-free `IRCP` cartel ceiling and constructive attainment
for both `Variant I` and `Variant II`. -/
theorem ircp_cartel_ceiling
    (n : ℕ) (Wrule : Finset (Fin n) → Prop) (x τ : Fin n → ℝ)
    (hProp : IsProperMonotoneRule Wrule) (hNonDict : IsNonDictatorial Wrule)
    (hτ : ∀ i, 0 ≤ τ i) :
    ((¬ ∃ t : ℝ, CartelFeasible Wrule x τ t) →
      (∀ μ, IsIRCP (payoffVarI Wrule x τ) μ → execProb Wrule μ = 0) ∧
      (∀ μ, IsIRCP (payoffVarII Wrule x τ) μ → execProb Wrule μ = 0)) ∧
    ((∃ t : ℝ, CartelFeasible Wrule x τ t) →
      ∃ ΛStar : ℝ,
        CartelFeasible Wrule x τ ΛStar ∧
        (∀ t : ℝ, CartelFeasible Wrule x τ t → ΛStar ≤ t) ∧
        (∀ μ, IsIRCP (payoffVarI Wrule x τ) μ → execProb Wrule μ * (1 + ΛStar) ≤ 1) ∧
        (∀ μ, IsIRCP (payoffVarII Wrule x τ) μ → execProb Wrule μ * (1 + ΛStar) ≤ 1) ∧
        (∃ μ1, IsIRCP (payoffVarI Wrule x τ) μ1 ∧ execProb Wrule μ1 * (1 + ΛStar) = 1) ∧
        (∃ μ2, IsIRCP (payoffVarII Wrule x τ) μ2 ∧ execProb Wrule μ2 * (1 + ΛStar) = 1)) := by
  have hexec_nn : ∀ μ : VoteProfile n → ℝ, IsPMF μ → 0 ≤ execProb Wrule μ := fun μ hPMF =>
    Finset.sum_nonneg fun a _ => by split_ifs; exact hPMF.1 a; exact le_rfl
  refine ⟨?_, ?_⟩
  · intro hInfeas
    have hI : ∀ μ, IsIRCP (payoffVarI Wrule x τ) μ → execProb Wrule μ = 0 := by
      intro μ hIR
      by_contra hne
      have hpos : 0 < execProb Wrule μ := lt_of_le_of_ne (hexec_nn μ hIR.1) (Ne.symm hne)
      exact hInfeas ⟨_, ircp_pos_exec_to_cartelFeasible Wrule x τ hProp hNonDict hτ hIR hpos⟩
    exact ⟨hI, fun μ hII => hI μ (isIRCP_varII_to_varI Wrule x τ hProp hNonDict hτ hII)⟩
  · intro hFeas
    rcases cartelFeasible_min_attained Wrule x τ hFeas with ⟨ΛStar, hΛ_feas, hΛ_min⟩
    have hboundI : ∀ μ, IsIRCP (payoffVarI Wrule x τ) μ → execProb Wrule μ * (1 + ΛStar) ≤ 1 := by
      intro μ hIR
      rcases eq_or_lt_of_le (hexec_nn μ hIR.1) with hq0 | hq_pos
      · rw [← hq0, zero_mul]; exact zero_le_one
      · have hle : ΛStar ≤ (1 - execProb Wrule μ) / execProb Wrule μ :=
          hΛ_min _ (ircp_pos_exec_to_cartelFeasible Wrule x τ hProp hNonDict hτ hIR hq_pos)
        rw [le_div_iff₀ hq_pos] at hle
        linarith
    rcases cartelFeasible_to_ircp_witness Wrule x τ hProp hNonDict hτ hΛ_feas with
      ⟨μStar, hI_wit, hII_wit, hEq_wit⟩
    exact ⟨ΛStar, hΛ_feas, hΛ_min, hboundI,
      fun μ hII => hboundI μ (isIRCP_varII_to_varI Wrule x τ hProp hNonDict hτ hII),
      ⟨μStar, hI_wit, hEq_wit⟩, ⟨μStar, hII_wit, hEq_wit⟩⟩

/-! ### 6. Main Theorem 3(c-iii): Extortion Floor & Rotating-Scapegoat Multiplier -/

/-- Structural properties of symmetric `k`-tolerant `(n - k)`-of-`n` rules for `1 ≤ k, k + 2 ≤ n`. -/
private theorem thresholdRule_nondict_noveto {n k : ℕ} (hk : 1 ≤ k) (hn : k + 2 ≤ n) :
    IsProperMonotoneRule (thresholdRule n k) ∧
    IsNonDictatorial (thresholdRule n k) ∧
    (∀ i : Fin n, ¬ IsVetoPlayer (thresholdRule n k) i) ∧
    (∀ W : Finset (Fin n), IsMinimalWinning (thresholdRule n k) W ↔ W.card = n - k) := by
  refine ⟨⟨fun S T hST hS => le_trans hS (Finset.card_le_card hST), ?_, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [thresholdRule]; simp; omega
  · dsimp only [thresholdRule]; rw [Finset.card_univ, Fintype.card_fin]; omega
  · intro i; dsimp only [thresholdRule]; simp; omega
  · intro i hVeto; dsimp only [IsVetoPlayer, thresholdRule] at hVeto
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hVeto
    omega
  · intro W
    constructor
    · rintro ⟨hW, hmin⟩
      dsimp only [thresholdRule] at hW
      by_contra hne
      rcases Finset.card_pos.mp (by omega : 0 < W.card) with ⟨x, hx⟩
      have hss : W.erase x ⊂ W := Finset.erase_ssubset hx
      have hcard : n - k ≤ (W.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
      exact hmin (W.erase x) hss hcard
    · intro hcard
      refine ⟨by dsimp only [thresholdRule]; omega, fun W' hss hW' => ?_⟩
      dsimp only [thresholdRule] at hW'
      have hlt := Finset.card_lt_card hss; omega

/-- Uniform distribution over all `m`-subsets of `Fin n` has exact marginal `m / n` per element. -/
private theorem uniform_powersetCard_dist (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ π : Finset (Fin n) → ℝ,
      (∀ W, 0 ≤ π W) ∧
      (∀ W, W.card ≠ m → π W = 0) ∧
      (∑ W : Finset (Fin n), π W = 1) ∧
      (∀ i : Fin n, (n : ℝ) * (∑ W : Finset (Fin n), if i ∈ W then π W else 0) = (m : ℝ)) := by
  classical
  let Fam : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard m
  have hFam_ne : Fam.Nonempty := by
    have hle : m ≤ (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; exact hmn
    rcases Finset.exists_subset_card_eq hle with ⟨W0, hW0_sub, hW0_card⟩
    exact ⟨W0, Finset.mem_powersetCard.mpr ⟨hW0_sub, hW0_card⟩⟩
  have hFam_pos : (0 : ℝ) < (Fam.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFam_ne
  let π : Finset (Fin n) → ℝ := fun W => if W.card = m then 1 / (Fam.card : ℝ) else 0
  have hmem_iff : ∀ W : Finset (Fin n), W ∈ Fam ↔ W.card = m := fun W => by
    simp [Fam, Finset.mem_powersetCard]
  have hπ0 : ∀ W, 0 ≤ π W := fun W => by
    dsimp only [π]; split_ifs
    · positivity
    · exact le_rfl
  have hπ_off : ∀ W, W.card ≠ m → π W = 0 := fun W hne => by dsimp only [π]; simp [hne]
  have hπ_sum : ∑ W : Finset (Fin n), π W = 1 := by
    have hfilt : ∑ W : Finset (Fin n), π W = ∑ W ∈ Fam, (1 / (Fam.card : ℝ)) := by
      dsimp only [π]
      rw [← Finset.sum_filter]
      have heq : Finset.univ.filter (fun W : Finset (Fin n) => W.card = m) = Fam := by
        ext W; simp [hmem_iff]
      rw [heq]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hFam_pos]
  have hdeg_eq : ∀ i j : Fin n,
      (∑ W ∈ Fam, if i ∈ W then (1 : ℝ) else 0) = ∑ W ∈ Fam, if j ∈ W then (1 : ℝ) else 0 := by
    intro i j
    let e := (Equiv.swap i j).toEmbedding
    refine Finset.sum_bij (fun W _ => W.map e) ?_ ?_ ?_ ?_
    · intro W hW
      rw [hmem_iff] at hW ⊢
      rw [Finset.card_map]; exact hW
    · intro W1 _ W2 _ hEq
      exact Finset.map_injective e hEq
    · intro W hW
      refine ⟨W.map e, ?_, ?_⟩
      · rw [hmem_iff] at hW ⊢; rw [Finset.card_map]; exact hW
      · ext x
        simp only [Finset.mem_map, e, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hx; exact ⟨Equiv.swap i j x, ⟨x, hx, rfl⟩, by simp⟩
    · intro W _
      have him : i ∈ W ↔ j ∈ W.map e := by
        simp only [Finset.mem_map, e, Equiv.coe_toEmbedding]
        constructor
        · intro hi; exact ⟨i, hi, Equiv.swap_apply_left i j⟩
        · rintro ⟨x, hx, hxj⟩
          have : x = i := by
            have := congrArg (Equiv.swap i j) hxj
            simpa [Equiv.swap_apply_right] using this
          rwa [← this]
      by_cases hi : i ∈ W
      · simp [hi, him.mp hi]
      · simp [hi, mt him.mpr hi]
  refine ⟨π, hπ0, hπ_off, hπ_sum, fun i0 => ?_⟩
  have hdouble : (n : ℝ) * (∑ W ∈ Fam, if i0 ∈ W then (1 : ℝ) else 0) = (Fam.card : ℝ) * (m : ℝ) := by
    calc
      (n : ℝ) * (∑ W ∈ Fam, if i0 ∈ W then (1 : ℝ) else 0)
        = ∑ _i : Fin n, ∑ W ∈ Fam, if i0 ∈ W then (1 : ℝ) else 0 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ = ∑ i : Fin n, ∑ W ∈ Fam, if i ∈ W then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun i _ => hdeg_eq i0 i
      _ = ∑ W ∈ Fam, ∑ i : Fin n, if i ∈ W then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ W ∈ Fam, (m : ℝ) := by
          refine Finset.sum_congr rfl fun W hW => ?_
          rw [← Finset.sum_filter]
          have hfw : Finset.univ.filter (fun i : Fin n => i ∈ W) = W := by ext i; simp
          rw [hfw, Finset.sum_const, nsmul_eq_mul, mul_one, (hmem_iff W).mp hW]
      _ = (Fam.card : ℝ) * (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmarg_rew : ∑ W : Finset (Fin n), (if i0 ∈ W then π W else 0) =
      (∑ W ∈ Fam, if i0 ∈ W then (1 : ℝ) else 0) / (Fam.card : ℝ) := by
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul]
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun W => W.card = m) = Fam := by
      ext W; simp [hmem_iff]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun W : Finset (Fin n) => W.card = m)]
    have hzero : ∑ W ∈ Finset.univ.filter (fun W : Finset (Fin n) => W.card ≠ m),
        (if i0 ∈ W then π W else 0) = 0 :=
      Finset.sum_eq_zero fun W hW => by
        dsimp only [π]; simp [(Finset.mem_filter.mp hW).2]
    rw [hzero, add_zero, hfilt]
    refine Finset.sum_congr rfl fun W hW => ?_
    dsimp only [π]
    simp only [(hmem_iff W).mp hW, ↓reduceIte]
    split_ifs <;> ring
  rw [hmarg_rew]
  have hmul : (n : ℝ) * ((∑ W ∈ Fam, if i0 ∈ W then (1 : ℝ) else 0) / (Fam.card : ℝ)) =
      ((n : ℝ) * (∑ W ∈ Fam, if i0 ∈ W then (1 : ℝ) else 0)) / (Fam.card : ℝ) := by ring
  rw [hmul, hdouble]
  field_simp [ne_of_gt hFam_pos]

/-- **Main Theorem 3(c-iii) (Extortion Cartel Floor):** For `1 ≤ k, k + 2 ≤ n` and uniform
`x_i = -xv < 0, τ_i = tv > 0`, `CCE` is `100%` safe while `IRCP` hits exact positive execution
floor `q_IRCP⋆ = (n * xv) / (n * xv + (n - k) * tv)`. -/
theorem extortion_cartel_floor (n k : ℕ) (xv tv : ℝ)
    (hk : 1 ≤ k) (hn : k + 2 ≤ n) (hxv : 0 < xv) (htv : 0 < tv) :
    (∀ μ, IsCCE (payoffVarI (thresholdRule n k) (fun _ => -xv) (fun _ => tv)) μ →
      execProb (thresholdRule n k) μ = 0) ∧
    (∀ μ, IsCCE (payoffVarII (thresholdRule n k) (fun _ => -xv) (fun _ => tv)) μ →
      execProb (thresholdRule n k) μ = 0) ∧
    (∀ μ, IsIRCP (payoffVarII (thresholdRule n k) (fun _ => -xv) (fun _ => tv)) μ →
      execProb (thresholdRule n k) μ * ((n : ℝ) * xv + ((n - k : ℕ) : ℝ) * tv) ≤ (n : ℝ) * xv) ∧
    (∃ μ, IsIRCP (payoffVarII (thresholdRule n k) (fun _ => -xv) (fun _ => tv)) μ ∧
      0 < execProb (thresholdRule n k) μ ∧
      execProb (thresholdRule n k) μ * ((n : ℝ) * xv + ((n - k : ℕ) : ℝ) * tv) = (n : ℝ) * xv) := by
  classical
  rcases thresholdRule_nondict_noveto hk hn with ⟨hProp, hNonDict, hNoVeto, hMinIff⟩
  have hJump := infinitesimal_cce_jump n (thresholdRule n k) (fun _ => -xv) (fun _ => tv)
    hProp (fun _ => htv) (fun W hW => by
      dsimp only [thresholdRule] at hW
      rcases Finset.card_pos.mp (by omega : 0 < W.card) with ⟨i, hi⟩
      exact ⟨i, hi, by linarith⟩)
  refine ⟨hJump.1, ?_, ?_, ?_⟩
  · intro μ hCCE
    rw [hJump.2.2 μ hCCE]
    dsimp only [execProb, pointMass]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with hWa ha
    · subst ha; rw [approveSet_zeroProfile] at hWa; exact absurd hWa hProp.2.1
    · rfl
    · rfl
  · intro μ hIR
    rcases ((isIRCP_iff_reservation (thresholdRule n k) (fun _ => -xv) (fun _ => tv)
      hProp hNonDict (fun _ => le_of_lt htv) μ).2).mp hIR with ⟨hPMF, hRes⟩
    have hsum_lo : -((n : ℝ) * xv) ≤ ∑ i : Fin n,
        expPayoff (payoffVarII (thresholdRule n k) (fun _ => -xv) (fun _ => tv)) μ i := by
      have h1 : -((n : ℝ) * xv) = ∑ _i : Fin n, (-xv) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring
      rw [h1]
      refine Finset.sum_le_sum fun i _ => ?_
      have hrv : reservationVal (thresholdRule n k) (fun _ => -xv) i = -xv := by
        dsimp only [reservationVal]; simp [hNoVeto i, hxv]
      simpa [hrv] using hRes i
    have hsum_hi : ∑ i : Fin n,
        expPayoff (payoffVarII (thresholdRule n k) (fun _ => -xv) (fun _ => tv)) μ i ≤
        execProb (thresholdRule n k) μ * (-((n : ℝ) * xv) - ((n - k : ℕ) : ℝ) * tv) := by
      dsimp only [expPayoff, execProb]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.mul_sum]
      have hinner : ∑ i : Fin n, payoffVarII (thresholdRule n k) (fun _ => -xv) (fun _ => tv) a i =
          (if thresholdRule n k (approveSet a) then -((n : ℝ) * xv) else 0) -
          ((approveSet a).card : ℝ) * tv := by
        dsimp only [payoffVarII]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        have hcnt : ∑ i : Fin n, (if a i = true then tv else 0) = ((approveSet a).card : ℝ) * tv := by
          rw [← Finset.sum_filter]
          dsimp only [approveSet]
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hcnt]
        split_ifs <;> ring
      rw [hinner]
      by_cases hWa : thresholdRule n k (approveSet a)
      · simp only [hWa, ↓reduceIte]
        have hcard : ((n - k : ℕ) : ℝ) ≤ ((approveSet a).card : ℝ) := by
          dsimp only [thresholdRule] at hWa; exact_mod_cast hWa
        exact mul_le_mul_of_nonneg_left (by nlinarith) (hPMF.1 a)
      · simp only [hWa, ↓reduceIte, zero_sub, zero_mul]
        have hpos_prod : 0 ≤ ((approveSet a).card : ℝ) * tv := by positivity
        exact mul_nonpos_of_nonneg_of_nonpos (hPMF.1 a) (by linarith)
    linarith
  · rcases uniform_powersetCard_dist n (n - k) (by omega) (by omega) with
      ⟨π, hπ0, hπ_off, hπ_sum, hπ_marg⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    let Λ : ℝ := (((n - k : ℕ) : ℝ) * tv) / ((n : ℝ) * xv)
    have hΛ0 : 0 ≤ Λ := by dsimp only [Λ]; positivity
    have hCartel : CartelFeasible (thresholdRule n k) (fun _ => -xv) (fun _ => tv) Λ := by
      refine ⟨hΛ0, fun i hv => absurd hv (hNoVeto i), π, hπ0,
        fun W hnm => hπ_off W (mt (hMinIff W).mpr hnm), hπ_sum,
        fun i hge => by linarith, fun i _ _ => ?_⟩
      have hm_eq : ∑ W : Finset (Fin n), (if i ∈ W then π W else 0) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
        have := hπ_marg i
        rw [eq_div_iff (ne_of_gt hn_pos)]; linarith
      rw [hm_eq]; dsimp only [Λ]
      have : tv * (((n - k : ℕ) : ℝ) / (n : ℝ)) =
          (((n - k : ℕ) : ℝ) * tv / ((n : ℝ) * xv)) * - -xv := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hxv]
      linarith
    rcases cartelFeasible_to_ircp_witness (thresholdRule n k) (fun _ => -xv) (fun _ => tv)
      hProp hNonDict (fun _ => le_of_lt htv) hCartel with ⟨μ, _, hII, hEq⟩
    have h1Λ : 1 + Λ = ((n : ℝ) * xv + ((n - k : ℕ) : ℝ) * tv) / ((n : ℝ) * xv) := by
      dsimp only [Λ]; field_simp [ne_of_gt hn_pos, ne_of_gt hxv]
    have hEq_scaled : execProb (thresholdRule n k) μ * ((n : ℝ) * xv + ((n - k : ℕ) : ℝ) * tv) =
        (n : ℝ) * xv := by
      rw [h1Λ, ← mul_div_assoc] at hEq
      have hden : 0 < (n : ℝ) * xv := by positivity
      rw [div_eq_iff (ne_of_gt hden)] at hEq
      linarith
    have hq_pos : 0 < execProb (thresholdRule n k) μ := by
      have hden : 0 < (n : ℝ) * xv + ((n - k : ℕ) : ℝ) * tv := by positivity
      have hnum : 0 < (n : ℝ) * xv := by positivity
      nlinarith
    exact ⟨μ, hII, hq_pos, hEq_scaled⟩

/-- **Main Theorem 3(c-iii) (Rotating-Scapegoat Multiplier):** For `1 ≤ k, k + 2 ≤ n` and uniform
`x_i = +xv > 0, τ_i = tv ≥ 0`, sharp pure-NE / `CCE` uniqueness occurs iff `xv < tv`
(`A3 Thm. 4.1`), whereas `IRCP` executes w.p. `1` up to `(n / (n - k)) * xv` and collapses to
unique `IRCP = {0}` (`A3 Thm. 3.1`) iff `n * xv < (n - k) * tv`. -/
theorem rotating_scapegoat_multiplier (n k : ℕ) (xv tv : ℝ)
    (hk : 1 ≤ k) (hn : k + 2 ≤ n) (hxv : 0 < xv) (htv : 0 ≤ tv) :
    (tv ≤ xv → ∀ W : Finset (Fin n), W.card = n - k →
      IsPureNE (payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv)) (coalitionProfile W)) ∧
    (HasStrategicEnforcement (payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv))
        (zeroProfile n) ↔ xv < tv) ∧
    ((∀ μ, IsCCE (payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv)) μ →
        μ = pointMass (zeroProfile n)) ↔ xv < tv) ∧
    (((n - k : ℕ) : ℝ) * tv ≤ (n : ℝ) * xv →
      ∃ μ, IsIRCP (payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv)) μ ∧
        execProb (thresholdRule n k) μ = 1) ∧
    (HasAffineEnforcement (payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv))
        (zeroProfile n) ↔ (n : ℝ) * xv < ((n - k : ℕ) : ℝ) * tv) ∧
    ((∀ μ, IsIRCP (payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv)) μ →
        μ = pointMass (zeroProfile n)) ↔ (n : ℝ) * xv < ((n - k : ℕ) : ℝ) * tv) := by
  classical
  rcases thresholdRule_nondict_noveto hk hn with ⟨hProp, hNonDict, hNoVeto, hMinIff⟩
  let U := payoffVarII (thresholdRule n k) (fun _ => xv) (fun _ => tv)
  have hPureNE : tv ≤ xv → ∀ W : Finset (Fin n), W.card = n - k → IsPureNE U (coalitionProfile W) := by
    intro hle W hW i b
    have hwinW : thresholdRule n k (approveSet (coalitionProfile W)) := by
      rw [approveSet_coalitionProfile]; dsimp only [thresholdRule]; omega
    by_cases hi : i ∈ W
    · have hbase : U (coalitionProfile W) i = xv - tv := by
        dsimp only [U, payoffVarII]; simp [hwinW, coalitionProfile, hi]
      rw [hbase]
      cases b with
      | true =>
        have heq : Function.update (coalitionProfile W) i true = coalitionProfile W := by
          funext j; by_cases h : j = i
          · subst h; simp [coalitionProfile, hi]
          · simp [h]
        rw [heq, hbase]
      | false =>
        dsimp only [U, payoffVarII]
        rw [approveSet_update_false, approveSet_coalitionProfile]
        have hnotW : ¬ thresholdRule n k (W.erase i) := by
          dsimp only [thresholdRule]; rw [Finset.card_erase_of_mem hi]; omega
        simp only [hnotW, Function.update_self, Bool.false_eq_true, ↓reduceIte, sub_zero]
        linarith
    · have hbase : U (coalitionProfile W) i = xv := by
        dsimp only [U, payoffVarII]; simp [hwinW, coalitionProfile, hi]
      rw [hbase]
      cases b with
      | false =>
        have heq : Function.update (coalitionProfile W) i false = coalitionProfile W := by
          funext j; by_cases h : j = i
          · subst h; simp [coalitionProfile, hi]
          · simp [h]
        rw [heq, hbase]
      | true =>
        dsimp only [U, payoffVarII]
        rw [approveSet_update_true, approveSet_coalitionProfile]
        have hwinIns : thresholdRule n k (insert i W) := by
          dsimp only [thresholdRule]; rw [Finset.card_insert_of_notMem hi]; omega
        simp only [hwinIns, Function.update_self, ↓reduceIte]
        linarith
  have hStrat_of_lt : xv < tv → HasStrategicEnforcement U (zeroProfile n) := by
    intro hlt
    refine ⟨fun _ => 1, fun _ => zero_lt_one, fun a ha_ne => ?_⟩
    have hex_true : ∃ i0 : Fin n, a i0 = true := by
      by_contra hall; push Not at hall; apply ha_ne; funext i
      cases h : a i with
      | false => rfl
      | true => exact absurd h (hall i)
    rcases hex_true with ⟨i0, hai0⟩
    have hterm_le : ∀ j : Fin n, 1 * (U a j - U (Function.update a j (zeroProfile n j)) j) ≤ 0 := by
      intro j
      dsimp only [U, payoffVarII, zeroProfile]
      rw [approveSet_update_false]
      cases haj : a j with
      | false =>
        have heq : (approveSet a).erase j = approveSet a :=
          Finset.erase_eq_of_notMem (by simp [approveSet, haj])
        rw [heq]; simp
      | true =>
        simp only [↓reduceIte, Function.update_self, Bool.false_eq_true, sub_zero, one_mul]
        split_ifs <;> linarith
    have hterm0 : 1 * (U a i0 - U (Function.update a i0 (zeroProfile n i0)) i0) < 0 := by
      dsimp only [U, payoffVarII, zeroProfile]
      rw [approveSet_update_false, hai0]
      simp only [↓reduceIte, Function.update_self, Bool.false_eq_true, sub_zero, one_mul]
      split_ifs <;> linarith
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin n => (1 : ℝ) * (U a j - U (Function.update a j (zeroProfile n j)) j))
      (Finset.mem_univ i0)
    have hrest : ∑ j ∈ Finset.univ.erase i0,
        (1 : ℝ) * (U a j - U (Function.update a j (zeroProfile n j)) j) ≤ 0 :=
      Finset.sum_nonpos fun j _ => hterm_le j
    linarith
  have hlt_of_CCE : (∀ μ, IsCCE U μ → μ = pointMass (zeroProfile n)) → xv < tv := by
    intro huniq
    by_contra hle
    push Not at hle
    have hcard_le : n - k ≤ (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.exists_subset_card_eq hcard_le with ⟨W, _, hW_card⟩
    have hCCE : IsCCE U (pointMass (coalitionProfile W)) :=
      ce_to_cce U _ (mixedNE_to_ce U _ (pureNE_to_mixedNE U _ ⟨coalitionProfile W, rfl, hPureNE hle W hW_card⟩))
    have hEq := huniq _ hCCE
    have hval := congrFun hEq (coalitionProfile W)
    have hne : coalitionProfile W ≠ zeroProfile n := by
      intro h; have h1 := congrArg approveSet h
      rw [approveSet_coalitionProfile, approveSet_zeroProfile] at h1
      rw [h1] at hW_card; simp at hW_card; omega
    dsimp only [pointMass] at hval
    simp [hne] at hval
  have hRot : ((n - k : ℕ) : ℝ) * tv ≤ (n : ℝ) * xv →
      ∃ μ, IsIRCP U μ ∧ execProb (thresholdRule n k) μ = 1 := by
    intro hle
    rcases uniform_powersetCard_dist n (n - k) (by omega) (by omega) with
      ⟨π, hπ0, hπ_off, hπ_sum, hπ_marg⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hCartel : CartelFeasible (thresholdRule n k) (fun _ => xv) (fun _ => tv) 0 := by
      refine ⟨le_rfl, fun _ _ => le_of_lt hxv, π, hπ0,
        fun W hnm => hπ_off W (mt (hMinIff W).mpr hnm), hπ_sum, fun i _ => ?_, fun _ _ hlt => by linarith⟩
      have hm_eq : ∑ W : Finset (Fin n), (if i ∈ W then π W else 0) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
        have := hπ_marg i
        rw [eq_div_iff (ne_of_gt hn_pos)]; linarith
      rw [hm_eq]
      have hrew : tv * (((n - k : ℕ) : ℝ) / (n : ℝ)) = (((n - k : ℕ) : ℝ) * tv) / (n : ℝ) := by ring
      rw [hrew, div_le_iff₀ hn_pos]; linarith
    rcases cartelFeasible_to_ircp_witness (thresholdRule n k) (fun _ => xv) (fun _ => tv)
      hProp hNonDict (fun _ => htv) hCartel with ⟨μ, _, hII, hEq⟩
    exact ⟨μ, hII, by linarith⟩
  have hAff_of_lt : (n : ℝ) * xv < ((n - k : ℕ) : ℝ) * tv → HasAffineEnforcement U (zeroProfile n) := by
    intro hlt
    have htv_pos : 0 < tv := by
      have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      nlinarith
    have hU0 : ∀ i : Fin n, U (zeroProfile n) i = 0 := fun i => by
      dsimp only [U, payoffVarII]; rw [approveSet_zeroProfile]
      simp [hProp.2.1, zeroProfile]
    refine ⟨fun i => ?_, fun _ => 1, fun _ => zero_lt_one, fun a ha_ne => ?_⟩
    · rw [hU0 i]
      have hrv : reservationVal (thresholdRule n k) (fun _ => xv) i = 0 := by
        dsimp only [reservationVal]; simp [not_lt.mpr (le_of_lt hxv)]
      simpa [hrv] using (maximin_collapse n (thresholdRule n k) (fun _ => xv) (fun _ => tv)
        hProp hNonDict (fun _ => htv) i).2.2.1
    · have hrhs : ∑ i : Fin n, (1 : ℝ) * U (zeroProfile n) i = 0 := by simp [hU0]
      rw [hrhs]
      have hlhs : ∑ i : Fin n, (1 : ℝ) * U a i =
          (if thresholdRule n k (approveSet a) then (n : ℝ) * xv else 0) -
          ((approveSet a).card : ℝ) * tv := by
        simp only [one_mul]
        dsimp only [U, payoffVarII]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        have hcnt : ∑ i : Fin n, (if a i = true then tv else 0) = ((approveSet a).card : ℝ) * tv := by
          rw [← Finset.sum_filter]; dsimp only [approveSet]; rw [Finset.sum_const, nsmul_eq_mul]
        rw [hcnt]; split_ifs <;> ring
      rw [hlhs]
      by_cases hWa : thresholdRule n k (approveSet a)
      · simp only [hWa, ↓reduceIte]
        have hcard : ((n - k : ℕ) : ℝ) ≤ ((approveSet a).card : ℝ) := by
          dsimp only [thresholdRule] at hWa; exact_mod_cast hWa
        nlinarith
      · simp only [hWa, ↓reduceIte, zero_sub]
        have hpos_card : 1 ≤ (approveSet a).card := by
          have hex : ∃ i0 : Fin n, a i0 = true := by
            by_contra hall; push Not at hall; apply ha_ne; funext i
            cases h : a i with
            | false => rfl
            | true => exact absurd h (hall i)
          rcases hex with ⟨i0, hi0⟩
          exact Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
        have hcard_pos : (0 : ℝ) < ((approveSet a).card : ℝ) := by exact_mod_cast (by omega : 0 < (approveSet a).card)
        nlinarith
  have hlt_of_IRCP : (∀ μ, IsIRCP U μ → μ = pointMass (zeroProfile n)) →
      (n : ℝ) * xv < ((n - k : ℕ) : ℝ) * tv := by
    intro huniq
    by_contra hle
    push Not at hle
    rcases hRot hle with ⟨μ, hIR, hexec1⟩
    rw [huniq μ hIR] at hexec1
    have hexec0 : execProb (thresholdRule n k) (pointMass (zeroProfile n)) = 0 := by
      dsimp only [execProb, pointMass]
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with hWa ha
      · subst ha; rw [approveSet_zeroProfile] at hWa; exact absurd hWa hProp.2.1
      · rfl
      · rfl
    linarith
  refine ⟨hPureNE,
    ⟨fun hS => hlt_of_CCE (a3_lem41_strategic_enforcement U (zeroProfile n) hS), hStrat_of_lt⟩,
    ⟨hlt_of_CCE, fun hlt => a3_lem41_strategic_enforcement U (zeroProfile n) (hStrat_of_lt hlt)⟩,
    hRot,
    ⟨fun hA => hlt_of_IRCP (a3_lem31_affine_enforcement U (zeroProfile n) hA), hAff_of_lt⟩,
    ⟨hlt_of_IRCP, fun hlt => a3_lem31_affine_enforcement U (zeroProfile n) (hAff_of_lt hlt)⟩⟩

/-! ### 7. Assembly of `MainTheorem3_Prop` -/

/-- Full discharge of `MainTheorem3_Prop` from `CollusionAuth/Statement.lean`. -/
theorem mainTheorem3_proved : MainTheorem3_Prop :=
  ⟨unaudited_hierarchy_iff,
   infinitesimal_cce_jump,
   maximin_collapse,
   ircp_cartel_ceiling,
   extortion_cartel_floor,
   rotating_scapegoat_multiplier⟩

end

end CollusionAuth
