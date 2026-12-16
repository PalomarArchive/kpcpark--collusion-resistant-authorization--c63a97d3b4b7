module

public import CollusionAuth.Statement
public import CollusionAuth.AlgebraicFarkas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Auditable Collusion-Resistant Delegated Authorization
## Module 2: Canonical Anchor Recovery (`CollusionAuth/FoundationSpec.lean`)

Discharges `FoundationSpec_Prop` verbatim from `CollusionAuth/Statement.lean`,
verifying exact recovery of all three Canonical Anchors inside the unified
`(η, p, w)` framework with zero axioms beyond Lean's standard three:
1. **(F1)** Unconstrained & nonnegative pure algebraic Fourier–Motzkin Strong Farkas.
2. **(F2)** Exact `A1 Thm. 1` (`ε = 0`) & `A1 Thm. 5` (`ε ≥ 0`) recovery at `η = 0, p = 0`.
3. **(F3)** Exact `A2` recovery: `Thm. 4.1`/`Cor. 4.9` TU deterrence at `η = 1`,
   `Thm. 4.5` `w`-fold context-isolation vs. full-reuse separation, `Cor. 4.8`
   uniform-staking optimality `yStar n k 1 = n`, and `Cor. B.1` passive geometric tracing.
4. **(F4)** Exact `A3` recovery: `Sec. 2` equilibrium inclusion hierarchy
   `PureNE ⊆ MixedNE ⊆ CE ⊆ CCE ⊆ IRCP`, `Lem. 3.1` affine enforcement uniqueness,
   and `Lem. 4.1` strategic enforcement uniqueness.
-/

namespace CollusionAuth

@[expose] public section

open Finset

/-! ### 1. A1 Recovery (`η = 0, p = 0`: `Thm. 1` & `Thm. 5`) -/

/-- At `η = 0`, bilateral transfer feasibility collapses to coordinatewise nonnegativity. -/
theorem hasEtaTransfer_zero_iff {n : ℕ} (W : Finset (Fin n)) (x : Fin n → ℝ) :
    HasEtaTransfer W x 0 ↔ ∀ i ∈ W, 0 ≤ x i := by
  constructor
  · rintro ⟨T, hT0, _, hnet⟩ i hi
    have h := hnet i hi
    have hsum : 0 ≤ ∑ j ∈ W, T i j := Finset.sum_nonneg fun j _ => hT0 i j
    linarith
  · intro hx
    refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => rfl, fun i hi => ?_⟩
    simpa using hx i hi

/-- Exact recovery of `A1 Thm. 1` (`ε = 0`) and `A1 Thm. 5` (`ε ≥ 0`) at `η = 0, p = 0`. -/
theorem foundation_a1_recovery
    (Ω A : Type) [Fintype Ω] [Fintype A] (n : ℕ)
    (devs : A → Ω → ℝ) (uP : Ω → ℝ) (u : Fin n → Ω → ℝ)
    (W : Finset (Fin n)) (ε : ℝ) (s : Fin n → ℝ)
    (_hW : W.Nonempty) (hε : 0 ≤ ε) :
    EtaCollusionSound devs uP u W ε 0 0 s ↔
      ∃ lam : Fin n → ℝ, (∀ i ∈ W, 0 ≤ lam i) ∧
        InApproxPolar devs ε (fun ω => uP ω - ∑ i ∈ W, lam i * u i ω) := by
  classical
  constructor
  · intro hSound
    let eA : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
    let mW : ℕ := Fintype.card {i : Fin n // i ∈ W}
    let eW : Fin mW ≃ {i : Fin n // i ∈ W} := (Fintype.equivFin {i : Fin n // i ∈ W}).symm
    let M : Fin (mW + 1) → Fin (Fintype.card A) → ℝ :=
      Fin.cons (fun _ => 1) (fun r j => -dot (u (eW r).1) (devs (eA j)))
    let rhs : Fin (mW + 1) → ℝ := Fin.cons 1 (fun _ => 0)
    let cost : Fin (Fintype.card A) → ℝ := fun j => dot uP (devs (eA j))
    have hRec : ∀ x : Fin (Fintype.card A) → ℝ, (∀ j, 0 ≤ x j) →
        (∀ r, ∑ j, M r j * x j ≤ 0) → 0 ≤ ∑ j, cost j * x j := by
      intro x hx0 hMx
      have hsum0 : ∑ j : Fin (Fintype.card A), x j ≤ 0 := by
        simpa [M] using hMx 0
      have hxz : ∀ j, x j = 0 := fun j =>
        le_antisymm (le_trans (Finset.single_le_sum (fun k _ => hx0 k) (Finset.mem_univ j)) hsum0)
          (hx0 j)
      simp [hxz]
    have hPrimal : ∀ x : Fin (Fintype.card A) → ℝ, (∀ j, 0 ≤ x j) →
        (∀ r, ∑ j, M r j * x j ≤ rhs r) → -ε ≤ ∑ j, cost j * x j := by
      intro x hx0 hMx
      let α : A → ℝ := fun a => x (eA.symm a)
      let d : Ω → ℝ := fun ω => ∑ a : A, α a * devs a ω
      have hα0 : ∀ a, 0 ≤ α a := fun a => hx0 _
      have hα1 : ∑ a : A, α a ≤ 1 := by
        have h0 : ∑ j : Fin (Fintype.card A), x j ≤ 1 := by simpa [M, rhs] using hMx 0
        have heq := Equiv.sum_comp eA (fun a => α a)
        have hsimp : (∑ j : Fin (Fintype.card A), α (eA j)) = ∑ j, x j :=
          Finset.sum_congr rfl fun j _ => by dsimp only [α]; rw [Equiv.symm_apply_apply]
        linarith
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
      have hTransfer : HasEtaTransfer W (fun i => dot (u i) d - 0 * s i) 0 := by
        rw [hasEtaTransfer_zero_iff]
        intro i hi
        have hr := hMx (eW.symm ⟨i, hi⟩).succ
        simp only [M, rhs, Fin.cons_succ, Equiv.apply_symm_apply] at hr
        rw [zero_mul, sub_zero, hd_dot]
        have hneg : ∑ j : Fin (Fintype.card A), -dot (u i) (devs (eA j)) * x j =
            -(∑ j : Fin (Fintype.card A), x j * dot (u i) (devs (eA j))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hres := hSound d ⟨α, hα0, hα1, fun _ => rfl⟩ hTransfer
      rw [hd_dot] at hres
      have hrew : ∑ j : Fin (Fintype.card A), cost j * x j =
          ∑ j : Fin (Fintype.card A), x j * dot uP (devs (eA j)) :=
        Finset.sum_congr rfl fun j _ => by dsimp only [cost]; ring
      linarith
    rcases (bounded_nonneg_implication_iff M rhs cost ε hRec).mp hPrimal with ⟨y, hy0, hyM, hyb⟩
    let lam : Fin n → ℝ := fun i =>
      if h : i ∈ W then y (eW.symm ⟨i, h⟩).succ else 0
    refine ⟨lam, ?_, ?_⟩
    · intro i hi; dsimp only [lam]; simp only [hi, ↓reduceDIte]; exact hy0 _
    · intro a
      have hj := hyM (eA.symm a)
      rw [Fin.sum_univ_succ] at hj
      simp only [M, cost, Fin.cons_zero, Fin.cons_succ, Equiv.apply_symm_apply, mul_one] at hj
      have hγ : y 0 ≤ ε := by
        rw [Fin.sum_univ_succ] at hyb
        simpa [rhs] using hyb
      have hlam_sum : ∑ r : Fin mW, y r.succ * (-dot (u (eW r).1) (devs a)) =
          -(∑ i ∈ W, lam i * dot (u i) (devs a)) := by
        have h1 : ∑ r : Fin mW, y r.succ * (-dot (u (eW r).1) (devs a)) =
            -(∑ u' : {i : Fin n // i ∈ W}, y (eW.symm u').succ * dot (u u'.1) (devs a)) := by
          rw [← Equiv.sum_comp eW (fun u' => y (eW.symm u').succ * dot (u u'.1) (devs a)),
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [Equiv.symm_apply_apply]; ring
        rw [h1]
        congr 1
        rw [← Finset.sum_coe_sort W (fun i => lam i * dot (u i) (devs a))]
        refine Finset.sum_congr rfl fun u' _ => by
          dsimp only [lam]; simp only [u'.2, ↓reduceDIte]
      have hdot_lin : dot (fun ω => uP ω - ∑ i ∈ W, lam i * u i ω) (devs a) =
          dot uP (devs a) - ∑ i ∈ W, lam i * dot (u i) (devs a) := by
        dsimp only [dot]
        calc
          ∑ ω : Ω, (uP ω - ∑ i ∈ W, lam i * u i ω) * devs a ω
            = (∑ ω : Ω, uP ω * devs a ω) - ∑ ω : Ω, (∑ i ∈ W, lam i * u i ω) * devs a ω := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun ω _ => by ring
          _ = (∑ ω : Ω, uP ω * devs a ω) - ∑ i ∈ W, lam i * (∑ ω : Ω, u i ω * devs a ω) := by
              congr 1
              calc
                ∑ ω : Ω, (∑ i ∈ W, lam i * u i ω) * devs a ω
                  = ∑ ω : Ω, ∑ i ∈ W, lam i * (u i ω * devs a ω) := by
                    refine Finset.sum_congr rfl fun ω _ => ?_
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
                _ = ∑ i ∈ W, ∑ ω : Ω, lam i * (u i ω * devs a ω) := Finset.sum_comm
                _ = ∑ i ∈ W, lam i * (∑ ω : Ω, u i ω * devs a ω) := by
                    refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
      linarith
  · rintro ⟨lam, hlam0, hpol⟩ d ⟨α, hα0, hα1, hd⟩ hTr
    rw [hasEtaTransfer_zero_iff] at hTr
    have hcov_d : -ε ≤ dot (fun ω => uP ω - ∑ i ∈ W, lam i * u i ω) d := by
      have hexp : dot (fun ω => uP ω - ∑ i ∈ W, lam i * u i ω) d =
          ∑ a : A, α a * dot (fun ω => uP ω - ∑ i ∈ W, lam i * u i ω) (devs a) := by
        dsimp only [dot]
        calc
          ∑ ω : Ω, (uP ω - ∑ i ∈ W, lam i * u i ω) * d ω
            = ∑ ω : Ω, ∑ a : A, α a * ((uP ω - ∑ i ∈ W, lam i * u i ω) * devs a ω) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [hd ω, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ a : A, α a * ∑ ω : Ω, (uP ω - ∑ i ∈ W, lam i * u i ω) * devs a ω := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
      rw [hexp]
      have h1 : ∑ a : A, α a * (-ε) ≤
          ∑ a : A, α a * dot (fun ω => uP ω - ∑ i ∈ W, lam i * u i ω) (devs a) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpol a) (hα0 a)
      have h2 : ∑ a : A, α a * (-ε) = -(ε * ∑ a : A, α a) := by
        rw [← Finset.sum_mul]; ring
      have h3 : ε * ∑ a : A, α a ≤ ε := by nlinarith
      linarith
    have hsplit : dot (fun ω => uP ω - ∑ i ∈ W, lam i * u i ω) d =
        dot uP d - ∑ i ∈ W, lam i * dot (u i) d := by
      dsimp only [dot]
      calc
        ∑ ω : Ω, (uP ω - ∑ i ∈ W, lam i * u i ω) * d ω
          = (∑ ω : Ω, uP ω * d ω) - ∑ ω : Ω, (∑ i ∈ W, lam i * u i ω) * d ω := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ω _ => by ring
        _ = (∑ ω : Ω, uP ω * d ω) - ∑ i ∈ W, lam i * (∑ ω : Ω, u i ω * d ω) := by
            congr 1
            calc
              ∑ ω : Ω, (∑ i ∈ W, lam i * u i ω) * d ω
                = ∑ ω : Ω, ∑ i ∈ W, lam i * (u i ω * d ω) := by
                  refine Finset.sum_congr rfl fun ω _ => ?_
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ i ∈ W, ∑ ω : Ω, lam i * (u i ω * d ω) := Finset.sum_comm
              _ = ∑ i ∈ W, lam i * (∑ ω : Ω, u i ω * d ω) := by
                  refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    have hnn : 0 ≤ ∑ i ∈ W, lam i * dot (u i) d := by
      refine Finset.sum_nonneg fun i hi => mul_nonneg (hlam0 i hi) ?_
      have := hTr i hi; simpa using this
    linarith

/-! ### 2. A2 Recovery (`Thm. 4.1`, `Thm. 4.5`, `Cor. 4.8`, `Cor. 4.9`, `Cor. B.1`) -/

/-- Frictionless (`η = 1`) bilateral transfer feasibility iff nonnegative total coalition surplus. -/
theorem hasEtaTransfer_one_iff {n : ℕ} (W : Finset (Fin n)) (x : Fin n → ℝ) :
    HasEtaTransfer W x 1 ↔ 0 ≤ ∑ i ∈ W, x i := by
  classical
  constructor
  · rintro ⟨T, _, _, hnet⟩
    have hsum : 0 ≤ ∑ i ∈ W, (x i - (∑ j ∈ W, T i j) + 1 * (∑ j ∈ W, T j i)) :=
      Finset.sum_nonneg fun i hi => hnet i hi
    have hcancel : (∑ i ∈ W, (x i - (∑ j ∈ W, T i j) + 1 * (∑ j ∈ W, T j i))) = ∑ i ∈ W, x i := by
      have h1 : ∀ i ∈ W, x i - (∑ j ∈ W, T i j) + 1 * (∑ j ∈ W, T j i) =
          x i + (∑ j ∈ W, T j i) - (∑ j ∈ W, T i j) := fun i _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hswap : (∑ i ∈ W, ∑ j ∈ W, T j i) = ∑ i ∈ W, ∑ j ∈ W, T i j := Finset.sum_comm
      linarith
    linarith
  · intro hsum
    set Wpos := W.filter (fun i => 0 < x i)
    set Wneg := W.filter (fun i => x i < 0)
    by_cases hneg : Wneg.Nonempty
    · let Spos : ℝ := ∑ i ∈ Wpos, x i
      let Sneg : ℝ := ∑ j ∈ Wneg, (-x j)
      have hSneg_pos : 0 < Sneg := by
        rcases hneg with ⟨j0, hj0⟩
        have hj0_neg : x j0 < 0 := (Finset.mem_filter.mp hj0).2
        have h1 : -x j0 ≤ Sneg := Finset.single_le_sum (f := fun j => -x j)
          (fun j hj => by have := (Finset.mem_filter.mp hj).2; linarith) hj0
        linarith
      have hsplit : ∑ i ∈ W, x i = Spos - Sneg := by
        have hpart : ∀ i ∈ W, x i = (if 0 < x i then x i else 0) - (if x i < 0 then -x i else 0) := by
          intro i _
          rcases lt_trichotomy (x i) 0 with hlt | heq | hgt
          · simp [hlt, not_lt.mpr (le_of_lt hlt)]
          · simp [heq]
          · simp [hgt, not_lt.mpr (le_of_lt hgt)]
        rw [Finset.sum_congr rfl hpart, Finset.sum_sub_distrib]
        simp only [Spos, Sneg, Wpos, Wneg, Finset.sum_filter]
      have hSpos_ge : Sneg ≤ Spos := by linarith
      have hSpos_pos : 0 < Spos := lt_of_lt_of_le hSneg_pos hSpos_ge
      let T : Fin n → Fin n → ℝ := fun i j =>
        if i ∈ W ∧ j ∈ W ∧ 0 < x i ∧ x j < 0 then (x i / Spos) * (-x j) else 0
      refine ⟨T, ?_, ?_, ?_⟩
      · intro i j; dsimp only [T]; split_ifs with h
        · exact mul_nonneg (div_nonneg (le_of_lt h.2.2.1) (le_of_lt hSpos_pos)) (by linarith [h.2.2.2])
        · exact le_rfl
      · intro i; dsimp only [T]; split_ifs with h
        · linarith [h.2.2.1, h.2.2.2]
        · rfl
      · intro i hi
        rcases lt_trichotomy (x i) 0 with hlt | heq | hgt
        · have hout : ∑ j ∈ W, T i j = 0 := Finset.sum_eq_zero fun j _ => by
            dsimp only [T]; split_ifs with h
            · linarith [h.2.2.1]
            · rfl
          have hin : ∑ j ∈ W, T j i = -x i := by
            have hrew : ∀ j ∈ W, T j i = if 0 < x j then (x j / Spos) * (-x i) else 0 := by
              intro j hj; dsimp only [T]; by_cases h2 : 0 < x j <;> simp [hi, hj, hlt, h2]
            rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
            change ∑ j ∈ Wpos, (x j / Spos) * (-x i) = -x i
            rw [← Finset.sum_mul]
            have hsum_div : ∑ j ∈ Wpos, x j / Spos = Spos * Spos⁻¹ := by
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul]
            rw [hsum_div]
            field_simp [ne_of_gt hSpos_pos]
          linarith
        · have hout : ∑ j ∈ W, T i j = 0 := Finset.sum_eq_zero fun j _ => by
            dsimp only [T]; split_ifs with h
            · linarith [h.2.2.1]
            · rfl
          have hin : ∑ j ∈ W, T j i = 0 := Finset.sum_eq_zero fun j _ => by
            dsimp only [T]; split_ifs with h
            · linarith [h.2.2.2]
            · rfl
          linarith
        · have hin : ∑ j ∈ W, T j i = 0 := Finset.sum_eq_zero fun j _ => by
            dsimp only [T]; split_ifs with h
            · linarith [h.2.2.2]
            · rfl
          have hout : ∑ j ∈ W, T i j = (x i / Spos) * Sneg := by
            have hrew : ∀ j ∈ W, T i j = if x j < 0 then (x i / Spos) * (-x j) else 0 := by
              intro j hj; dsimp only [T]; by_cases h2 : x j < 0 <;> simp [hi, hj, hgt, h2]
            rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
            change ∑ j ∈ Wneg, (x i / Spos) * (-x j) = (x i / Spos) * Sneg
            rw [← Finset.mul_sum]
          have hle : (x i / Spos) * Sneg ≤ x i := by
            have h1 : (x i / Spos) * Sneg ≤ (x i / Spos) * Spos :=
              mul_le_mul_of_nonneg_left hSpos_ge (div_nonneg (le_of_lt hgt) (le_of_lt hSpos_pos))
            have h2 : (x i / Spos) * Spos = x i := div_mul_cancel₀ (x i) (ne_of_gt hSpos_pos)
            linarith
          linarith
    · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => rfl, fun i hi => ?_⟩
      have hnn : 0 ≤ x i := by
        by_contra hlt
        push Not at hlt
        exact hneg ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
      simpa using hnn

/-- Exact `A2 Thm. 4.1` / `Cor. 4.9` TU deterrence equivalence at `η = 1`. -/
theorem foundation_a2_tu_deterrence (n : ℕ) (W : Finset (Fin n)) (x s : Fin n → ℝ) (p : ℝ) :
    ¬ HasEtaTransfer W (fun i => x i - p * s i) 1 ↔ ∑ i ∈ W, x i < p * ∑ i ∈ W, s i := by
  rw [hasEtaTransfer_one_iff, not_le, Finset.sum_sub_distrib, ← Finset.mul_sum]
  constructor <;> intro h <;> linarith

/-- Exact `A2 Thm. 4.5` `w`-fold context-isolation vs. full-reuse separation at `δ = 1`. -/
theorem foundation_a2_thm45 (w : ℕ) (v p : ℝ) :
    fPV w v p 1 = (w : ℝ) * fAct v p := by
  dsimp only [fPV, fAct, geomSumA]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  ring

/-- Helper: `minCoreAux n k 1 m = n` when `m = n - k ≥ 1` and `fCore n k r 1 ≥ n` for `1 ≤ r ≤ m`. -/
private theorem minCoreAux_one_eq (n k : ℕ) (_hk : k ≤ n - 1) (_hn : 2 ≤ n) :
    ∀ m : ℕ, 1 ≤ m → m ≤ n - k →
      minCoreAux n k 1 m = fCore n k m 1 := by
  intro m hm hmk
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero => rfl
    | succ r =>
      dsimp only [minCoreAux]
      rw [ih (by omega) (by omega)]
      have hle : fCore n k (r + 2) 1 ≤ fCore n k (r + 1) 1 := by
        dsimp only [fCore]
        have hr1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
        have hr2 : (0 : ℝ) < (r + 2 : ℕ) := by positivity
        have hkm : (0 : ℝ) ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) := by positivity
        have hdiv : ((k : ℝ) * ((n - k : ℕ) : ℝ)) / ((r + 2 : ℕ) : ℝ) ≤
            ((k : ℝ) * ((n - k : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hr2 hr1]
          have hstep : ((r + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ r + 2)
          nlinarith
        simp only [sub_self, zero_mul, zero_add, one_mul]
        linarith
      exact min_eq_right hle

/-- Exact `A2 Cor. 4.8` recovery: uniform staking is optimal at `η = 1` (`yStar n k 1 = n`). -/
theorem foundation_a2_cor48 (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ n - 1) :
    yStar n k 1 = (n : ℝ) := by
  dsimp only [yStar]
  rw [minCoreAux_one_eq n k hk hn (n - k) (by omega) le_rfl]
  dsimp only [fCore]
  have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have : 0 < n - k := by omega
    exact_mod_cast this
  have hcast : ((n - k : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by
    have : n - k + k = n := by omega
    exact_mod_cast this
  have hcancel : (1 * (k : ℝ) * ((n - k : ℕ) : ℝ)) / ((n - k : ℕ) : ℝ) = (k : ℝ) := by
    field_simp [ne_of_gt hm_pos]
  linarith

/-- Positivity of `geomSumB w p δ` for `1 ≤ w, 0 ≤ p ≤ 1, 0 ≤ δ`. -/
theorem geomSumB_pos {w : ℕ} {p δ : ℝ} (hw : 1 ≤ w) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) :
    0 < geomSumB w p δ := by
  dsimp only [geomSumB]
  have h0 : 0 ∈ Finset.range w := Finset.mem_range.mpr (by omega)
  have hterm0 : (δ * (1 - p)) ^ 0 = 1 := pow_zero _
  have hle : (δ * (1 - p)) ^ 0 ≤ ∑ j ∈ Finset.range w, (δ * (1 - p)) ^ j :=
    Finset.single_le_sum (fun j _ => pow_nonneg (mul_nonneg hδ0 (by linarith)) j) h0
  linarith

/-- Exact `A2 Cor. B.1` passive geometric tracing threshold equivalence. -/
theorem foundation_a2_corB1 (w : ℕ) (v p δ F : ℝ)
    (hw : 1 ≤ w) (_hv : 0 < v) (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    v * geomSumA w δ ≤ p * F * geomSumB w p δ ↔ fPass w v p δ ≤ F := by
  have hB : 0 < geomSumB w p δ := geomSumB_pos hw hp1 (le_of_lt hδ0)
  have hpB : 0 < p * geomSumB w p δ := mul_pos hp0 hB
  dsimp only [fPass]
  have hrew : (v / p) * (geomSumA w δ / geomSumB w p δ) = (v * geomSumA w δ) / (p * geomSumB w p δ) := by
    ring
  rw [hrew, div_le_iff₀ hpB]
  constructor <;> intro h <;> linarith

/-! ### 3. A3 Recovery (`Sec. 2` Hierarchy, `Lem. 3.1` & `Lem. 4.1`) -/

/-- A point-mass distribution `δ_{a0}` is a valid PMF. -/
theorem pointMass_isPMF {α : Type} [Fintype α] [DecidableEq α] (a0 : α) :
    IsPMF (pointMass a0) := by
  refine ⟨fun a => by dsimp only [pointMass]; split_ifs <;> linarith, ?_⟩
  dsimp only [pointMass]
  simp

/-- Pure maximin guarantee implies mixed maximin guarantee. -/
theorem pureGuaranteed_to_mixedGuaranteed {n : ℕ}
    (U : VoteProfile n → Fin n → ℝ) (i : Fin n) (v : ℝ) :
    IsPureGuaranteed U i v → IsMixedGuaranteed U i v := by
  rintro ⟨b0, hb0⟩
  refine ⟨pointMass b0, pointMass_isPMF b0, fun a => ?_⟩
  have hsum : ∑ b : Bool, pointMass b0 b * U (Function.update a i b) i =
      U (Function.update a i b0) i := by
    dsimp only [pointMass]; simp
  rw [hsum]
  exact hb0 a

/-- Pure Nash equilibrium embeds into Mixed Nash equilibrium via point mass `δ_a`. -/
theorem pureNE_to_mixedNE {n : ℕ} (U : VoteProfile n → Fin n → ℝ) (μ : VoteProfile n → ℝ) :
    (∃ a : VoteProfile n, μ = pointMass a ∧ IsPureNE U a) → IsMixedNE U μ := by
  rintro ⟨a0, rfl, hNE⟩
  refine ⟨pointMass_isPMF a0, ?_, ?_⟩
  · refine ⟨fun i => pointMass (a0 i), fun i => pointMass_isPMF (a0 i), fun a => ?_⟩
    by_cases h : a = a0
    · subst h; simp [pointMass]
    · have hex : ∃ i : Fin n, a i ≠ a0 i := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨i0, hi0⟩
      simp only [pointMass, h, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
  · intro i b
    dsimp only [expPayoff, pointMass]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hNE i b

/-- Every Mixed NE is a Correlated Equilibrium (and in binary voting, every CCE is a CE). -/
theorem cce_to_ce {n : ℕ} (U : VoteProfile n → Fin n → ℝ) (μ : VoteProfile n → ℝ) :
    IsCCE U μ → IsCE U μ := by
  rintro ⟨hPMF, hCCE⟩
  refine ⟨hPMF, fun i bRec bDev => ?_⟩
  by_cases hEq : bDev = bRec
  · subst hEq
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with ha
    · rw [← ha, Function.update_eq_self]
    · exact le_rfl
  · have hstep := hCCE i bDev
    dsimp only [expPayoff] at hstep
    have hdiff :
        (∑ a : VoteProfile n, if a i = bRec then μ a * U (Function.update a i bDev) i else 0) -
        (∑ a : VoteProfile n, if a i = bRec then μ a * U a i else 0) =
        (∑ a : VoteProfile n, μ a * U (Function.update a i bDev) i) -
        (∑ a : VoteProfile n, μ a * U a i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a i = bRec
      · simp [ha]
      · have hab : a i = bDev := by cases ha' : a i <;> cases bRec <;> cases bDev <;> simp_all
        simp only [ha, ↓reduceIte, sub_self]
        rw [← hab, Function.update_eq_self, sub_self]
    linarith

/-- Every Mixed NE is a Correlated Equilibrium (`MixedNE ⊆ CE`). -/
theorem mixedNE_to_ce {n : ℕ} (U : VoteProfile n → Fin n → ℝ) (μ : VoteProfile n → ℝ) :
    IsMixedNE U μ → IsCE U μ := fun ⟨hPMF, _, hdev⟩ => cce_to_ce U μ ⟨hPMF, hdev⟩

/-- Every Correlated Equilibrium is a Coarse Correlated Equilibrium (`CE ⊆ CCE`). -/
theorem ce_to_cce {n : ℕ} (U : VoteProfile n → Fin n → ℝ) (μ : VoteProfile n → ℝ) :
    IsCE U μ → IsCCE U μ := by
  rintro ⟨hPMF, hCE⟩
  refine ⟨hPMF, fun i b => ?_⟩
  have hT := hCE i true b
  have hF := hCE i false b
  have hsplitL : ∑ a : VoteProfile n, μ a * U (Function.update a i b) i =
      (∑ a : VoteProfile n, if a i = true then μ a * U (Function.update a i b) i else 0) +
      (∑ a : VoteProfile n, if a i = false then μ a * U (Function.update a i b) i else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by cases a i <;> simp
  have hsplitR : expPayoff U μ i =
      (∑ a : VoteProfile n, if a i = true then μ a * U a i else 0) +
      (∑ a : VoteProfile n, if a i = false then μ a * U a i else 0) := by
    dsimp only [expPayoff]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by cases a i <;> simp
  linarith

/-- Every Coarse Correlated Equilibrium is an Individually Rational Correlated Profile (`CCE ⊆ IRCP`). -/
theorem cce_to_ircp {n : ℕ} (U : VoteProfile n → Fin n → ℝ) (μ : VoteProfile n → ℝ) :
    IsCCE U μ → IsIRCP U μ := by
  rintro ⟨⟨hμ0, hμ1⟩, hCCE⟩
  refine ⟨⟨hμ0, hμ1⟩, fun i v ⟨σi, ⟨hσ0, hσ1⟩, hv⟩ => ?_⟩
  have h1 : v = ∑ a : VoteProfile n, μ a * v := by rw [← Finset.sum_mul, hμ1, one_mul]
  have h2 : ∑ a : VoteProfile n, μ a * v ≤
      ∑ a : VoteProfile n, μ a * ∑ b : Bool, σi b * U (Function.update a i b) i :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hv a) (hμ0 a)
  have hswap : ∑ a : VoteProfile n, μ a * ∑ b : Bool, σi b * U (Function.update a i b) i =
      ∑ b : Bool, σi b * ∑ a : VoteProfile n, μ a * U (Function.update a i b) i := by
    calc
      ∑ a : VoteProfile n, μ a * ∑ b : Bool, σi b * U (Function.update a i b) i
        = ∑ a : VoteProfile n, ∑ b : Bool, σi b * (μ a * U (Function.update a i b) i) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b : Bool, ∑ a : VoteProfile n, σi b * (μ a * U (Function.update a i b) i) :=
          Finset.sum_comm
      _ = ∑ b : Bool, σi b * ∑ a : VoteProfile n, μ a * U (Function.update a i b) i := by
          refine Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum]
  have h3 : ∑ b : Bool, σi b * ∑ a : VoteProfile n, μ a * U (Function.update a i b) i ≤
      ∑ b : Bool, σi b * expPayoff U μ i :=
    Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hCCE i b) (hσ0 b)
  have h4 : ∑ b : Bool, σi b * expPayoff U μ i = expPayoff U μ i := by
    rw [← Finset.sum_mul, hσ1, one_mul]
  linarith

/-- Helper: if a PMF `μ` puts zero mass on every `a ≠ aStar`, then `μ = pointMass aStar`. -/
theorem pmf_eq_pointMass_of_zero_ne {α : Type} [Fintype α] [DecidableEq α]
    {μ : α → ℝ} {aStar : α} (hPMF : IsPMF μ) (hzero : ∀ a, a ≠ aStar → μ a = 0) :
    μ = pointMass aStar := by
  funext a
  dsimp only [pointMass]
  by_cases ha : a = aStar
  · subst ha
    have h1 := hPMF.2
    have hsum : ∑ x : α, μ x = μ a := by
      rw [Finset.sum_eq_single a]
      · intro b _ hb; exact hzero b hb
      · intro h; exact absurd (Finset.mem_univ a) h
    simp [← hsum, h1]
  · simp [ha, hzero a ha]

/-- Exact `A3 Lem. 3.1`: affine enforcement forces unique `IRCP = {δ_{aStar}}`. -/
theorem a3_lem31_affine_enforcement {n : ℕ}
    (U : VoteProfile n → Fin n → ℝ) (aStar : VoteProfile n)
    (hAff : HasAffineEnforcement U aStar) :
    ∀ μ : VoteProfile n → ℝ, IsIRCP U μ → μ = pointMass aStar := by
  rcases hAff with ⟨hPure, w, hw, hstrict⟩
  intro μ ⟨hPMF, hIR⟩
  have hge : ∑ i : Fin n, w i * U aStar i ≤ ∑ i : Fin n, w i * expPayoff U μ i :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hIR i (U aStar i) (pureGuaranteed_to_mixedGuaranteed U i _ (hPure i)))
        (le_of_lt (hw i))
  have hswap : ∑ i : Fin n, w i * expPayoff U μ i =
      ∑ a : VoteProfile n, μ a * ∑ i : Fin n, w i * U a i := by
    dsimp only [expPayoff]
    calc
      ∑ i : Fin n, w i * ∑ a : VoteProfile n, μ a * U a i
        = ∑ i : Fin n, ∑ a : VoteProfile n, μ a * (w i * U a i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : VoteProfile n, ∑ i : Fin n, μ a * (w i * U a i) := Finset.sum_comm
      _ = ∑ a : VoteProfile n, μ a * ∑ i : Fin n, w i * U a i := by
          refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
  have hbase : ∑ i : Fin n, w i * U aStar i =
      ∑ a : VoteProfile n, μ a * ∑ i : Fin n, w i * U aStar i := by
    rw [← Finset.sum_mul, hPMF.2, one_mul]
  have hnonneg : 0 ≤ ∑ a : VoteProfile n,
      μ a * ((∑ i : Fin n, w i * U a i) - (∑ i : Fin n, w i * U aStar i)) := by
    have hrew : ∑ a : VoteProfile n,
        μ a * ((∑ i : Fin n, w i * U a i) - (∑ i : Fin n, w i * U aStar i)) =
        (∑ a : VoteProfile n, μ a * ∑ i : Fin n, w i * U a i) -
        (∑ a : VoteProfile n, μ a * ∑ i : Fin n, w i * U aStar i) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  refine pmf_eq_pointMass_of_zero_ne hPMF fun a0 ha0 => ?_
  by_contra hne
  have hpos : 0 < μ a0 := lt_of_le_of_ne (hPMF.1 a0) (Ne.symm hne)
  have hterm_neg : μ a0 * ((∑ i : Fin n, w i * U a0 i) - (∑ i : Fin n, w i * U aStar i)) < 0 :=
    mul_neg_of_pos_of_neg hpos (by linarith [hstrict a0 ha0])
  have hall_le : ∀ a : VoteProfile n,
      μ a * ((∑ i : Fin n, w i * U a i) - (∑ i : Fin n, w i * U aStar i)) ≤ 0 := by
    intro a
    by_cases ha : a = aStar
    · subst ha; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (hPMF.1 a) (by linarith [hstrict a ha])
  have hsum_neg : ∑ a : VoteProfile n,
      μ a * ((∑ i : Fin n, w i * U a i) - (∑ i : Fin n, w i * U aStar i)) < 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun a => μ a * ((∑ i : Fin n, w i * U a i) - (∑ i : Fin n, w i * U aStar i)))
      (Finset.mem_univ a0)
    have hrest : ∑ a ∈ Finset.univ.erase a0,
        μ a * ((∑ i : Fin n, w i * U a i) - (∑ i : Fin n, w i * U aStar i)) ≤ 0 :=
      Finset.sum_nonpos fun a _ => hall_le a
    linarith
  linarith

/-- Exact `A3 Lem. 4.1`: strategic enforcement forces unique `CCE = {δ_{aStar}}`. -/
theorem a3_lem41_strategic_enforcement {n : ℕ}
    (U : VoteProfile n → Fin n → ℝ) (aStar : VoteProfile n)
    (hStrat : HasStrategicEnforcement U aStar) :
    ∀ μ : VoteProfile n → ℝ, IsCCE U μ → μ = pointMass aStar := by
  rcases hStrat with ⟨w, hw, hstrict⟩
  intro μ ⟨hPMF, hCCE⟩
  have hnonneg : 0 ≤ ∑ a : VoteProfile n,
      μ a * ∑ i : Fin n, w i * (U a i - U (Function.update a i (aStar i)) i) := by
    have hswap : ∑ a : VoteProfile n,
        μ a * ∑ i : Fin n, w i * (U a i - U (Function.update a i (aStar i)) i) =
        ∑ i : Fin n, w i * (expPayoff U μ i -
          ∑ a : VoteProfile n, μ a * U (Function.update a i (aStar i)) i) := by
      dsimp only [expPayoff]
      calc
        ∑ a : VoteProfile n, μ a * ∑ i : Fin n, w i * (U a i - U (Function.update a i (aStar i)) i)
          = ∑ a : VoteProfile n, ∑ i : Fin n,
              w i * (μ a * U a i - μ a * U (Function.update a i (aStar i)) i) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin n, ∑ a : VoteProfile n,
              w i * (μ a * U a i - μ a * U (Function.update a i (aStar i)) i) := Finset.sum_comm
        _ = ∑ i : Fin n, w i * (∑ a : VoteProfile n, μ a * U a i -
              ∑ a : VoteProfile n, μ a * U (Function.update a i (aStar i)) i) := by
            refine Finset.sum_congr rfl fun i _ => by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hswap]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (le_of_lt (hw i)) (by linarith [hCCE i (aStar i)])
  refine pmf_eq_pointMass_of_zero_ne hPMF fun a0 ha0 => ?_
  by_contra hne
  have hpos : 0 < μ a0 := lt_of_le_of_ne (hPMF.1 a0) (Ne.symm hne)
  have hterm_neg : μ a0 * ∑ i : Fin n, w i * (U a0 i - U (Function.update a0 i (aStar i)) i) < 0 :=
    mul_neg_of_pos_of_neg hpos (hstrict a0 ha0)
  have hall_le : ∀ a : VoteProfile n,
      μ a * ∑ i : Fin n, w i * (U a i - U (Function.update a i (aStar i)) i) ≤ 0 := by
    intro a
    by_cases ha : a = aStar
    · subst ha; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (hPMF.1 a) (le_of_lt (hstrict a ha))
  have hsum_neg : ∑ a : VoteProfile n,
      μ a * ∑ i : Fin n, w i * (U a i - U (Function.update a i (aStar i)) i) < 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun a => μ a * ∑ i : Fin n, w i * (U a i - U (Function.update a i (aStar i)) i))
      (Finset.mem_univ a0)
    have hrest : ∑ a ∈ Finset.univ.erase a0,
        μ a * ∑ i : Fin n, w i * (U a i - U (Function.update a i (aStar i)) i) ≤ 0 :=
      Finset.sum_nonpos fun a _ => hall_le a
    linarith
  linarith

/-! ### 4. Assembly of `FoundationSpec_Prop` -/

/-- Full discharge of `FoundationSpec_Prop` from `CollusionAuth/Statement.lean`. -/
theorem foundationSpec_proved : FoundationSpec_Prop :=
  ⟨fun _ _ A b => farkas_iff A b,
   fun _ _ A b => nonneg_farkas_iff A b,
   fun Ω A _ _ n devs uP u W ε s hW hε =>
     foundation_a1_recovery Ω A n devs uP u W ε s hW hε,
   foundation_a2_tu_deterrence,
   foundation_a2_thm45,
   foundation_a2_cor48,
   foundation_a2_corB1,
   fun _ U μ =>
     ⟨pureNE_to_mixedNE U μ, mixedNE_to_ce U μ, ce_to_cce U μ, cce_to_ircp U μ⟩,
   fun _ U aStar hAff => a3_lem31_affine_enforcement U aStar hAff,
   fun _ U aStar hStrat => a3_lem41_strategic_enforcement U aStar hStrat⟩

end

end CollusionAuth
