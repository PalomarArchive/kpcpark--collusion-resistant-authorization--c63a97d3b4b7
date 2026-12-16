module

public import CollusionAuth.Statement
public import CollusionAuth.AlgebraicFarkas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Auditable Collusion-Resistant Delegated Authorization
## Module 3: Exact `η`-Collusion Cones, Stake Duality & Non-Monotonicity Paradox (`CollusionAuth/EtaCollusionCone.lean`)

Proves **Main Theorem 1** (`MainTheorem1_Prop`) verbatim from
`CollusionAuth/Statement.lean` using only Module 1 (`CollusionAuth.AlgebraicFarkas`):
1. **(1a)** Exact bilateral transfer-matrix equivalence
   `HasEtaTransfer W x η ↔ 0 ≤ phiEta W x η ↔ ∀ θ ∈ {η, 1}^W, 0 ≤ ∑ θ_i x_i`,
   plus the reusable condition-number weighted-sum lemma (`hasEtaTransfer_weighted_sum_nonneg`).
2. **(1b)** Exact `(ε, η, p, s)`-collusion-soundness & endogenous stake duality `IFF`
   (`EtaCollusionSound ↔ HasEtaCover`), strict-separation `A2 Cor. 4.9` recovery at
   `ε = 0, η = 1`, and the reluctant-reviewer `1 / η` slashing amplification law.
3. **(1c)** Universal 3-outcome lottery Non-Monotonicity Paradox (`η⋆(N) = 2 / M → 0`).
-/

namespace CollusionAuth

@[expose] public section

open Finset

/-! ### 1. Main Theorem 1(a): Bilateral Transfer-Matrix Equivalence -/

/-- For `η ∈ [0, 1]`, any condition-number-bounded weight vector `η Λ ≤ lam_i ≤ Λ` yields a
nonnegative weighted sum whenever `HasEtaTransfer W x η` holds. -/
theorem hasEtaTransfer_weighted_sum_nonneg {n : ℕ}
    (W : Finset (Fin n)) (x : Fin n → ℝ) (η Λ : ℝ) (lam : Fin n → ℝ)
    (hη0 : 0 ≤ η) (hΛ : 0 ≤ Λ)
    (hlam : ∀ i ∈ W, η * Λ ≤ lam i ∧ lam i ≤ Λ)
    (hTr : HasEtaTransfer W x η) :
    0 ≤ ∑ i ∈ W, lam i * x i := by
  rcases hTr with ⟨T, hT0, _, hnet⟩
  have hlam0 : ∀ i ∈ W, 0 ≤ lam i := fun i hi => le_trans (mul_nonneg hη0 hΛ) (hlam i hi).1
  have hsum : 0 ≤ ∑ i ∈ W, lam i * (x i - (∑ j ∈ W, T i j) + η * (∑ j ∈ W, T j i)) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hlam0 i hi) (hnet i hi)
  have hexp :
      ∑ i ∈ W, lam i * (x i - (∑ j ∈ W, T i j) + η * (∑ j ∈ W, T j i)) =
      (∑ i ∈ W, lam i * x i) -
      ∑ i ∈ W, ∑ j ∈ W, (lam i - η * lam j) * T i j := by
    have h1 : ∀ i ∈ W,
        lam i * (x i - (∑ j ∈ W, T i j) + η * (∑ j ∈ W, T j i)) =
        lam i * x i - (∑ j ∈ W, lam i * T i j) + ∑ j ∈ W, (η * lam i) * T j i := by
      intro i _
      rw [mul_add, mul_sub, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hswap : (∑ i ∈ W, ∑ j ∈ W, (η * lam i) * T j i) =
        ∑ i ∈ W, ∑ j ∈ W, (η * lam j) * T i j := Finset.sum_comm
    rw [hswap]
    have hcomb : (∑ i ∈ W, ∑ j ∈ W, lam i * T i j) - (∑ i ∈ W, ∑ j ∈ W, (η * lam j) * T i j) =
        ∑ i ∈ W, ∑ j ∈ W, (lam i - η * lam j) * T i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hpen : 0 ≤ ∑ i ∈ W, ∑ j ∈ W, (lam i - η * lam j) * T i j := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    have hdiff : 0 ≤ lam i - η * lam j := by
      have h1 : η * lam j ≤ η * Λ := mul_le_mul_of_nonneg_left (hlam j hj).2 hη0
      linarith [(hlam i hi).1]
    exact mul_nonneg hdiff (hT0 i j)
  linarith

/-- Corner characterization of `phiEta`: `0 ≤ phiEta W x η ↔ ∀ θ ∈ {η, 1}^W, 0 ≤ ∑ θ_i x_i`. -/
theorem phiEta_nonneg_iff_corners {n : ℕ} (W : Finset (Fin n)) (x : Fin n → ℝ) (η : ℝ)
    (hη1 : η ≤ 1) :
    0 ≤ phiEta W x η ↔
      ∀ θ : Fin n → ℝ, (∀ i ∈ W, θ i = η ∨ θ i = 1) → 0 ≤ ∑ i ∈ W, θ i * x i := by
  classical
  constructor
  · intro hphi θ hθ
    have hle : phiEta W x η ≤ ∑ i ∈ W, θ i * x i := by
      dsimp only [phiEta]
      refine Finset.sum_le_sum fun i hi => ?_
      rcases hθ i hi with h1 | h2
      · rw [h1]; exact min_le_left _ _
      · rw [h2, one_mul]; exact min_le_right _ _
    linarith
  · intro hall
    let θStar : Fin n → ℝ := fun i => if 0 ≤ x i then η else 1
    have hθStar : ∀ i ∈ W, θStar i = η ∨ θStar i = 1 := fun i _ => by
      dsimp only [θStar]; split_ifs <;> simp
    have hval := hall θStar hθStar
    have heq : phiEta W x η = ∑ i ∈ W, θStar i * x i := by
      dsimp only [phiEta, θStar]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hx
      · exact min_eq_left (by nlinarith)
      · push Not at hx
        rw [one_mul]
        exact min_eq_right (by nlinarith)
    linarith

/-- Decomposition of `phiEta W x η` into positive-gain and negative-loss sums for `η ≤ 1`. -/
theorem phiEta_eq_pos_sub_neg {n : ℕ} (W : Finset (Fin n)) (x : Fin n → ℝ) (η : ℝ)
    (hη1 : η ≤ 1) :
    phiEta W x η =
      η * (∑ i ∈ W.filter (fun i => 0 < x i), x i) -
      ∑ j ∈ W.filter (fun j => x j < 0), (-x j) := by
  classical
  dsimp only [phiEta]
  have hpart : ∀ i ∈ W, min (η * x i) (x i) =
      (if 0 < x i then η * x i else 0) - (if x i < 0 then -x i else 0) := by
    intro i _
    rcases lt_trichotomy (x i) 0 with hlt | heq | hgt
    · have hmin : min (η * x i) (x i) = x i := min_eq_right (by nlinarith)
      simp [hmin, hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [heq]
    · have hmin : min (η * x i) (x i) = η * x i := min_eq_left (by nlinarith)
      simp [hmin, hgt, not_lt.mpr (le_of_lt hgt)]
  rw [Finset.sum_congr rfl hpart, Finset.sum_sub_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, Finset.mul_sum]

/-- **Main Theorem 1(a):** Exact bilateral transfer-matrix equivalence
`HasEtaTransfer W x η ↔ 0 ≤ phiEta W x η`. -/
theorem hasEtaTransfer_iff_phiEta {n : ℕ} (W : Finset (Fin n)) (x : Fin n → ℝ) (η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    HasEtaTransfer W x η ↔ 0 ≤ phiEta W x η := by
  classical
  constructor
  · intro hTr
    rw [phiEta_nonneg_iff_corners W x η hη1]
    intro θ hθ
    refine hasEtaTransfer_weighted_sum_nonneg W x η 1 θ hη0 zero_le_one ?_ hTr
    intro i hi
    rcases hθ i hi with h1 | h2
    · rw [h1, mul_one]; exact ⟨le_rfl, hη1⟩
    · rw [h2, mul_one]; exact ⟨hη1, le_rfl⟩
  · intro hphi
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
      have hsplit := phiEta_eq_pos_sub_neg W x η hη1
      have hηSpos : Sneg ≤ η * Spos := by
        change 0 ≤ phiEta W x η at hphi
        dsimp only [Spos, Sneg, Wpos, Wneg] at hsplit ⊢
        linarith
      have hSpos_nn : 0 ≤ Spos := Finset.sum_nonneg fun i hi => le_of_lt (Finset.mem_filter.mp hi).2
      have hη_pos : 0 < η := by
        rcases eq_or_lt_of_le hη0 with h0 | hpos
        · rw [← h0, zero_mul] at hηSpos; linarith
        · exact hpos
      have hSpos_pos : 0 < Spos := by
        rcases eq_or_lt_of_le hSpos_nn with h0 | hpos
        · rw [← h0, mul_zero] at hηSpos; linarith
        · exact hpos
      let T : Fin n → Fin n → ℝ := fun i j =>
        if i ∈ W ∧ j ∈ W ∧ 0 < x i ∧ x j < 0 then (x i / Spos) * (-x j / η) else 0
      refine ⟨T, ?_, ?_, ?_⟩
      · intro i j; dsimp only [T]; split_ifs with h
        · exact mul_nonneg (div_nonneg (le_of_lt h.2.2.1) (le_of_lt hSpos_pos))
            (div_nonneg (by linarith [h.2.2.2]) (le_of_lt hη_pos))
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
          have hin : η * ∑ j ∈ W, T j i = -x i := by
            have hrew : ∀ j ∈ W, T j i = if 0 < x j then (x j / Spos) * (-x i / η) else 0 := by
              intro j hj; dsimp only [T]; by_cases h2 : 0 < x j <;> simp [hi, hj, hlt, h2]
            rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
            change η * ∑ j ∈ Wpos, (x j / Spos) * (-x i / η) = -x i
            rw [← Finset.sum_mul]
            have hsum_div : ∑ j ∈ Wpos, x j / Spos = Spos * Spos⁻¹ := by
              simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
            rw [hsum_div]
            field_simp [ne_of_gt hSpos_pos, ne_of_gt hη_pos]
          linarith
        · have hout : ∑ j ∈ W, T i j = 0 := Finset.sum_eq_zero fun j _ => by
            dsimp only [T]; split_ifs with h
            · linarith [h.2.2.1]
            · rfl
          have hin : ∑ j ∈ W, T j i = 0 := Finset.sum_eq_zero fun j _ => by
            dsimp only [T]; split_ifs with h
            · linarith [h.2.2.2]
            · rfl
          rw [hout, hin, heq]; ring_nf; exact le_rfl
        · have hin : ∑ j ∈ W, T j i = 0 := Finset.sum_eq_zero fun j _ => by
            dsimp only [T]; split_ifs with h
            · linarith [h.2.2.2]
            · rfl
          have hout : ∑ j ∈ W, T i j = (x i / Spos) * (Sneg / η) := by
            have hrew : ∀ j ∈ W, T i j = if x j < 0 then (x i / Spos) * (-x j / η) else 0 := by
              intro j hj; dsimp only [T]; by_cases h2 : x j < 0 <;> simp [hi, hj, hgt, h2]
            rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
            change ∑ j ∈ Wneg, (x i / Spos) * (-x j / η) = (x i / Spos) * (Sneg / η)
            rw [← Finset.mul_sum]
            congr 1
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul]
          have hSneg_div : Sneg / η ≤ Spos := by
            rw [div_le_iff₀ hη_pos]; linarith
          have hle : (x i / Spos) * (Sneg / η) ≤ x i := by
            have h1 : (x i / Spos) * (Sneg / η) ≤ (x i / Spos) * Spos :=
              mul_le_mul_of_nonneg_left hSneg_div (div_nonneg (le_of_lt hgt) (le_of_lt hSpos_pos))
            have h2 : (x i / Spos) * Spos = x i := div_mul_cancel₀ (x i) (ne_of_gt hSpos_pos)
            linarith
          rw [hin, mul_zero, add_zero]; linarith
    · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => rfl, fun i hi => ?_⟩
      have hnn : 0 ≤ x i := by
        by_contra hlt; push Not at hlt
        exact hneg ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
      simpa using hnn

/-! ### 2. Main Theorem 1(b): Exact `η`-Collusion Soundness & Endogenous Stake Duality `IFF` -/

/-- Linearity helper: expanding `dot (uP - ∑_{i ∈ W} lam_i u_i) d`. -/
theorem dot_sub_linear_comb {Ω : Type} [Fintype Ω] {n : ℕ}
    (W : Finset (Fin n)) (uP : Ω → ℝ) (u : Fin n → Ω → ℝ) (lam : Fin n → ℝ) (d : Ω → ℝ) :
    dot (fun ω => uP ω - ∑ i ∈ W, lam i * u i ω) d =
      dot uP d - ∑ i ∈ W, lam i * dot (u i) d := by
  dsimp only [dot]
  calc
    ∑ ω : Ω, (uP ω - ∑ i ∈ W, lam i * u i ω) * d ω
      = (∑ ω : Ω, uP ω * d ω) - ∑ ω : Ω, (∑ i ∈ W, lam i * u i ω) * d ω := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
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

/-- **Main Theorem 1(b-i):** Exact `(ε, η, p, s)`-collusion-soundness `IFF` condition-number
conical cover (`∀ finite Ω, A, W ≠ ∅, ε ≥ 0, η ∈ [0, 1], p ≥ 0, s ≥ 0`). -/
theorem etaCollusionSound_iff_hasEtaCover
    (Ω A : Type) [Fintype Ω] [Fintype A] (n : ℕ)
    (devs : A → Ω → ℝ) (uP : Ω → ℝ) (u : Fin n → Ω → ℝ)
    (W : Finset (Fin n)) (ε η p : ℝ) (s : Fin n → ℝ)
    (hW : W.Nonempty) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hp : 0 ≤ p) (hs : ∀ i ∈ W, 0 ≤ s i) :
    EtaCollusionSound devs uP u W ε η p s ↔ HasEtaCover devs uP u W ε η p s := by
  classical
  constructor
  · intro hSound
    let mA : ℕ := Fintype.card A
    let eA : Fin mA ≃ A := (Fintype.equivFin A).symm
    let mW : ℕ := Fintype.card {i : Fin n // i ∈ W}
    let eW : Fin mW ≃ {i : Fin n // i ∈ W} := (Fintype.equivFin {i : Fin n // i ∈ W}).symm
    let mP : ℕ := Fintype.card (Fin mW × Fin mW)
    let eP : Fin mP ≃ Fin mW × Fin mW := (Fintype.equivFin (Fin mW × Fin mW)).symm
    let M : Fin (mW + 1) → Fin (mA + mP) → ℝ :=
      Fin.cons
        (Fin.addCases (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)))
        (fun r => Fin.addCases
          (fun j => -dot (u (eW r).1) (devs (eA j)))
          (fun q => (if (eP q).1 = r then (1 : ℝ) else 0) - (if (eP q).2 = r then η else 0)))
    let rhs : Fin (mW + 1) → ℝ := Fin.cons 1 (fun r => -p * s (eW r).1)
    let cost : Fin (mA + mP) → ℝ := Fin.addCases (fun j => dot uP (devs (eA j))) (fun _ => 0)
    have hRec : ∀ z : Fin (mA + mP) → ℝ, (∀ k, 0 ≤ z k) →
        (∀ r, ∑ k, M r k * z k ≤ 0) → 0 ≤ ∑ k, cost k * z k := by
      intro z hz0 hMz
      have h0 := hMz 0
      rw [Fin.sum_univ_add] at h0
      simp only [M, Fin.cons_zero, Fin.addCases_left, Fin.addCases_right, one_mul, zero_mul,
        Finset.sum_const_zero, add_zero] at h0
      have hα0 : ∀ j : Fin mA, z (Fin.castAdd mP j) = 0 := fun j =>
        le_antisymm
          (le_trans (Finset.single_le_sum (fun j' _ => hz0 (Fin.castAdd mP j')) (Finset.mem_univ j)) h0)
          (hz0 (Fin.castAdd mP j))
      rw [Fin.sum_univ_add]
      simp [cost, hα0]
    have hPrimal : ∀ z : Fin (mA + mP) → ℝ, (∀ k, 0 ≤ z k) →
        (∀ r, ∑ k, M r k * z k ≤ rhs r) → -ε ≤ ∑ k, cost k * z k := by
      intro z hz0 hMz
      let α : A → ℝ := fun a => z (Fin.castAdd mP (eA.symm a))
      let d : Ω → ℝ := fun ω => ∑ a : A, α a * devs a ω
      have hα0 : ∀ a, 0 ≤ α a := fun a => hz0 _
      have hα1 : ∑ a : A, α a ≤ 1 := by
        have h0 := hMz 0
        rw [Fin.sum_univ_add] at h0
        simp only [M, rhs, Fin.cons_zero, Fin.addCases_left, Fin.addCases_right, one_mul,
          zero_mul, Finset.sum_const_zero, add_zero] at h0
        rw [← Equiv.sum_comp eA α]
        have hEq : ∑ j : Fin mA, α (eA j) = ∑ j : Fin mA, z (Fin.castAdd mP j) :=
          Finset.sum_congr rfl fun j _ => by dsimp only [α]; rw [Equiv.symm_apply_apply]
        linarith
      have hd_dot : ∀ v : Ω → ℝ,
          dot v d = ∑ j : Fin mA, z (Fin.castAdd mP j) * dot v (devs (eA j)) := by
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
          _ = ∑ j : Fin mA, z (Fin.castAdd mP j) * dot v (devs (eA j)) := by
              rw [← Equiv.sum_comp eA (fun a => α a * dot v (devs a))]
              refine Finset.sum_congr rfl fun j _ => by dsimp only [α]; rw [Equiv.symm_apply_apply]
      let Traw : Fin mW → Fin mW → ℝ := fun r1 r2 => z (Fin.natAdd mA (eP.symm (r1, r2)))
      let T : Fin n → Fin n → ℝ := fun i j =>
        if i = j then 0
        else if hi : i ∈ W then
          if hj : j ∈ W then Traw (eW.symm ⟨i, hi⟩) (eW.symm ⟨j, hj⟩) else 0
        else 0
      have hTr : HasEtaTransfer W (fun i => dot (u i) d - p * s i) η := by
        refine ⟨T, ?_, ?_, ?_⟩
        · intro i j; dsimp only [T, Traw]; split_ifs <;> first | exact le_rfl | exact hz0 _
        · intro i; simp [T]
        · intro i hi
          let r : Fin mW := eW.symm ⟨i, hi⟩
          have hr := hMz r.succ
          rw [Fin.sum_univ_add] at hr
          simp only [M, rhs, Fin.cons_succ, Fin.addCases_left, Fin.addCases_right] at hr
          have hW_eq : (eW r).1 = i := by dsimp only [r]; rw [Equiv.apply_symm_apply]
          rw [hW_eq] at hr
          have hTsum : ∑ q : Fin mP,
              ((if (eP q).1 = r then (1 : ℝ) else 0) - (if (eP q).2 = r then η else 0)) *
                z (Fin.natAdd mA q) =
              (∑ r2 : Fin mW, Traw r r2) - η * (∑ r1 : Fin mW, Traw r1 r) := by
            rw [← Equiv.sum_comp eP.symm (fun q =>
              ((if (eP q).1 = r then (1 : ℝ) else 0) - (if (eP q).2 = r then η else 0)) *
                z (Fin.natAdd mA q))]
            simp only [Equiv.apply_symm_apply, sub_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type]
            congr 1
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r2 _ => ?_
              simp [Traw]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r1 _ => ?_
              simp [Traw]
          have hout : ∑ j ∈ W, T i j = (∑ r2 : Fin mW, Traw r r2) - Traw r r := by
            rw [← Finset.sum_coe_sort W (fun j => T i j), ← Equiv.sum_comp eW]
            have hrew : ∀ r2 : Fin mW, T i (eW r2).1 = if r2 = r then 0 else Traw r r2 := by
              intro r2
              by_cases hrr : r2 = r
              · subst hrr; simp [T, hW_eq]
              · have hne : i ≠ (eW r2).1 := by
                  intro heq; apply hrr
                  apply eW.injective; exact Subtype.ext (heq.symm.trans hW_eq.symm)
                dsimp only [T]
                simp only [hne, ↓reduceIte, hi, ↓reduceDIte, (eW r2).2, hrr]
                simp [r]
            simp_rw [hrew]
            have hsplit := Finset.add_sum_erase Finset.univ (fun r2 : Fin mW => Traw r r2) (Finset.mem_univ r)
            have hite : ∑ r2 : Fin mW, (if r2 = r then (0 : ℝ) else Traw r r2) =
                ∑ r2 ∈ Finset.univ.erase r, Traw r r2 := by
              rw [← Finset.add_sum_erase Finset.univ
                (fun r2 : Fin mW => if r2 = r then (0 : ℝ) else Traw r r2) (Finset.mem_univ r)]
              simp only [↓reduceIte, zero_add]
              exact Finset.sum_congr rfl fun x hx => ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hx)
            linarith
          have hin : ∑ j ∈ W, T j i = (∑ r1 : Fin mW, Traw r1 r) - Traw r r := by
            rw [← Finset.sum_coe_sort W (fun j => T j i), ← Equiv.sum_comp eW]
            have hrew : ∀ r1 : Fin mW, T (eW r1).1 i = if r1 = r then 0 else Traw r1 r := by
              intro r1
              by_cases hrr : r1 = r
              · subst hrr; simp [T, hW_eq]
              · have hne : (eW r1).1 ≠ i := by
                  intro heq; apply hrr
                  apply eW.injective; exact Subtype.ext (heq.trans hW_eq.symm)
                dsimp only [T]
                simp only [hne, ↓reduceIte, (eW r1).2, ↓reduceDIte, hi, hrr]
                simp [r]
            simp_rw [hrew]
            have hsplit := Finset.add_sum_erase Finset.univ (fun r1 : Fin mW => Traw r1 r) (Finset.mem_univ r)
            have hite : ∑ r1 : Fin mW, (if r1 = r then (0 : ℝ) else Traw r1 r) =
                ∑ r1 ∈ Finset.univ.erase r, Traw r1 r := by
              rw [← Finset.add_sum_erase Finset.univ
                (fun r1 : Fin mW => if r1 = r then (0 : ℝ) else Traw r1 r) (Finset.mem_univ r)]
              simp only [↓reduceIte, zero_add]
              exact Finset.sum_congr rfl fun x hx => ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hx)
            linarith
          have hdiag : 0 ≤ (1 - η) * Traw r r := mul_nonneg (by linarith) (hz0 _)
          have hneg : ∑ j : Fin mA, -dot (u i) (devs (eA j)) * z (Fin.castAdd mP j) = -dot (u i) d := by
            rw [hd_dot, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          dsimp only
          rw [hout, hin]
          nlinarith
      have hres := hSound d ⟨α, hα0, hα1, fun _ => rfl⟩ hTr
      rw [Fin.sum_univ_add]
      simp only [cost, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero]
      rw [hd_dot] at hres
      have hcomm : ∑ j : Fin mA, dot uP (devs (eA j)) * z (Fin.castAdd mP j) =
          ∑ j : Fin mA, z (Fin.castAdd mP j) * dot uP (devs (eA j)) :=
        Finset.sum_congr rfl fun j _ => by ring
      linarith
    rcases (bounded_nonneg_implication_iff M rhs cost ε hRec).mp hPrimal with ⟨y, hy0, hyM, hyb⟩
    let lam : Fin n → ℝ := fun i => if h : i ∈ W then y (eW.symm ⟨i, h⟩).succ else 0
    let Λ : ℝ := W.sup' hW lam
    have hlam_pair : ∀ i ∈ W, ∀ j ∈ W, η * lam j ≤ lam i := by
      intro i hi j hj
      let r1 : Fin mW := eW.symm ⟨i, hi⟩
      let r2 : Fin mW := eW.symm ⟨j, hj⟩
      have hq := hyM (Fin.natAdd mA (eP.symm (r1, r2)))
      rw [Fin.sum_univ_succ] at hq
      simp only [M, cost, Fin.cons_zero, Fin.cons_succ, Fin.addCases_right,
        Equiv.apply_symm_apply, mul_zero, zero_add, add_zero] at hq
      have hsum_q : ∑ r : Fin mW, y r.succ *
          ((if r1 = r then (1 : ℝ) else 0) - (if r2 = r then η else 0)) =
          y r1.succ - η * y r2.succ := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
        congr 1
        · simp
        · simp [mul_comm]
      have hli : lam i = y r1.succ := by dsimp only [lam, r1]; simp [hi]
      have hlj : lam j = y r2.succ := by dsimp only [lam, r2]; simp [hj]
      rw [hsum_q] at hq
      rw [hli, hlj]
      linarith
    refine ⟨Λ, lam, ?_, ?_, ?_⟩
    · rcases hW with ⟨i0, hi0⟩
      have h0 : 0 ≤ lam i0 := by dsimp only [lam]; simp only [hi0, ↓reduceDIte]; exact hy0 _
      exact le_trans h0 (Finset.le_sup' lam hi0)
    · intro i hi
      refine ⟨?_, Finset.le_sup' lam hi⟩
      rcases Finset.exists_mem_eq_sup' hW lam with ⟨j0, hj0, hΛeq⟩
      dsimp only [Λ]; rw [hΛeq]
      exact hlam_pair i hi j0 hj0
    · intro a
      have hj := hyM (Fin.castAdd mP (eA.symm a))
      rw [Fin.sum_univ_succ] at hj
      simp only [M, cost, Fin.cons_zero, Fin.cons_succ, Fin.addCases_left,
        Equiv.apply_symm_apply, mul_one] at hj
      have hlam_sum : ∑ r : Fin mW, y r.succ * (-dot (u (eW r).1) (devs a)) =
          -(∑ i ∈ W, lam i * dot (u i) (devs a)) := by
        have h1 : ∑ r : Fin mW, y r.succ * (-dot (u (eW r).1) (devs a)) =
            -(∑ u' : {i : Fin n // i ∈ W}, y (eW.symm u').succ * dot (u u'.1) (devs a)) := by
          rw [← Equiv.sum_comp eW (fun u' => y (eW.symm u').succ * dot (u u'.1) (devs a)),
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [Equiv.symm_apply_apply]; ring
        rw [h1]; congr 1
        rw [← Finset.sum_coe_sort W (fun i => lam i * dot (u i) (devs a))]
        refine Finset.sum_congr rfl fun u' _ => by dsimp only [lam]; simp [u'.2]
      have hrhs_sum : ∑ r : Fin mW, y r.succ * (-p * s (eW r).1) =
          -(p * ∑ i ∈ W, lam i * s i) := by
        have h1 : ∑ r : Fin mW, y r.succ * (-p * s (eW r).1) =
            -(p * ∑ u' : {i : Fin n // i ∈ W}, y (eW.symm u').succ * s u'.1) := by
          rw [← Equiv.sum_comp eW (fun u' => y (eW.symm u').succ * s u'.1),
            Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [Equiv.symm_apply_apply]; ring
        rw [h1]; congr 2
        rw [← Finset.sum_coe_sort W (fun i => lam i * s i)]
        refine Finset.sum_congr rfl fun u' _ => by dsimp only [lam]; simp [u'.2]
      rw [Fin.sum_univ_succ] at hyb
      simp only [rhs, Fin.cons_zero, Fin.cons_succ, mul_one] at hyb
      rw [dot_sub_linear_comb]
      linarith
  · rintro ⟨Λ, lam, hΛ, hlam, hpol⟩ d ⟨α, hα0, hα1, hd⟩ hTr
    have hwt : 0 ≤ ∑ i ∈ W, lam i * (dot (u i) d - p * s i) :=
      hasEtaTransfer_weighted_sum_nonneg W (fun i => dot (u i) d - p * s i) η Λ lam hη0 hΛ hlam hTr
    have hwt_split : ∑ i ∈ W, lam i * (dot (u i) d - p * s i) =
        (∑ i ∈ W, lam i * dot (u i) d) - p * ∑ i ∈ W, lam i * s i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hslack_nn : 0 ≤ ε + p * ∑ i ∈ W, lam i * s i := by
      have hlam0 : ∀ i ∈ W, 0 ≤ lam i := fun i hi => le_trans (mul_nonneg hη0 hΛ) (hlam i hi).1
      have hsum_nn : 0 ≤ ∑ i ∈ W, lam i * s i :=
        Finset.sum_nonneg fun i hi => mul_nonneg (hlam0 i hi) (hs i hi)
      linarith [mul_nonneg hp hsum_nn]
    have hcov_d : -(ε + p * ∑ i ∈ W, lam i * s i) ≤
        dot (fun ω => uP ω - ∑ i ∈ W, lam i * u i ω) d := by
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
      have h1 : ∑ a : A, α a * (-(ε + p * ∑ i ∈ W, lam i * s i)) ≤
          ∑ a : A, α a * dot (fun ω => uP ω - ∑ i ∈ W, lam i * u i ω) (devs a) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpol a) (hα0 a)
      have h2 : ∑ a : A, α a * (-(ε + p * ∑ i ∈ W, lam i * s i)) =
          -((ε + p * ∑ i ∈ W, lam i * s i) * ∑ a : A, α a) := by
        rw [← Finset.sum_mul]; ring
      have h3 : (ε + p * ∑ i ∈ W, lam i * s i) * ∑ a : A, α a ≤ ε + p * ∑ i ∈ W, lam i * s i := by
        nlinarith
      linarith
    rw [dot_sub_linear_comb] at hcov_d
    linarith

/-! ### 3. Main Theorem 1(b-ii & 1b-iii): `A2 Cor. 4.9` Recovery & `1 / η` Amplification Law -/

/-- **Main Theorem 1(b-ii):** At `ε = 0, η = 1`, collusion-soundness is equivalent to strict
separation `∑_{i ∈ W} ⟨u_i, d⟩ < p ∑_{i ∈ W} s_i` on every harmful `d ∈ D` (yielding
`A2 Cor. 4.9`'s covering inequality as an immediate one-way corollary). -/
theorem etaCollusionSound_one_iff
    (Ω A : Type) [Fintype Ω] [Fintype A] (n : ℕ)
    (devs : A → Ω → ℝ) (uP : Ω → ℝ) (u : Fin n → Ω → ℝ)
    (W : Finset (Fin n)) (p : ℝ) (s : Fin n → ℝ) (_hp : 0 ≤ p) :
    EtaCollusionSound devs uP u W 0 1 p s ↔
      ∀ d : Ω → ℝ, InDevPolytope devs d → dot uP d < 0 →
        (∑ i ∈ W, dot (u i) d) < p * ∑ i ∈ W, s i := by
  constructor
  · intro hSound d hd hharm
    by_contra hge
    push Not at hge
    have hphi : 0 ≤ phiEta W (fun i => dot (u i) d - p * s i) 1 := by
      dsimp only [phiEta]
      have hrew : ∑ i ∈ W, min (1 * (dot (u i) d - p * s i)) (dot (u i) d - p * s i) =
          (∑ i ∈ W, dot (u i) d) - p * ∑ i ∈ W, s i := by
        simp only [one_mul, min_self, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have hTr := (hasEtaTransfer_iff_phiEta W _ 1 zero_le_one le_rfl).mpr hphi
    have hok := hSound d hd hTr
    linarith
  · intro hSep d hd hTr
    by_contra hlt
    push Not at hlt
    have hharm : dot uP d < 0 := by linarith
    have hphi := (hasEtaTransfer_iff_phiEta W _ 1 zero_le_one le_rfl).mp hTr
    have hrew : phiEta W (fun i => dot (u i) d - p * s i) 1 =
        (∑ i ∈ W, dot (u i) d) - p * ∑ i ∈ W, s i := by
      dsimp only [phiEta]
      simp only [one_mul, min_self, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hlt2 := hSep d hd hharm
    linarith

/-- **Main Theorem 1(b-iii):** Reluctant-reviewer `1 / η` slashing amplification law. -/
theorem reluctant_slashing_amplification (η g1 g2 : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (hg1 : 0 < g1) (hg2 : 0 < g2) (hgain : g2 < η * g1) :
    ∃ τ1 τ2 : ℝ,
      0 < τ2 ∧ τ2 < τ1 ∧ τ2 = η * g1 - g2 ∧ η * τ1 = τ2 ∧
      (∀ t : ℝ, 0 ≤ t →
        (phiEta (Finset.univ : Finset (Fin 2))
          (fun i => if i.val = 0 then g1 else -g2 - t) η < 0 ↔ τ2 < t)) ∧
      (∀ t : ℝ, 0 ≤ t →
        (phiEta (Finset.univ : Finset (Fin 2))
          (fun i => if i.val = 0 then g1 - t else -g2) η < 0 ↔ τ1 < t)) := by
  let τ2 : ℝ := η * g1 - g2
  let τ1 : ℝ := g1 - g2 / η
  have hτ2_pos : 0 < τ2 := by dsimp only [τ2]; linarith
  have hratio : η * τ1 = τ2 := by
    dsimp only [τ1, τ2]
    field_simp [ne_of_gt hη0]
  have hτ1_pos : 0 < τ1 := by nlinarith
  have hlt : τ2 < τ1 := by nlinarith
  refine ⟨τ1, τ2, hτ2_pos, hlt, rfl, hratio, ?_, ?_⟩
  · intro t ht
    have hphi : phiEta (Finset.univ : Finset (Fin 2))
        (fun i => if i.val = 0 then g1 else -g2 - t) η = τ2 - t := by
      dsimp only [phiEta]
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      have h1 : min (η * g1) g1 = η * g1 := min_eq_left (by nlinarith)
      have h2 : min (η * (-g2 - t)) (-g2 - t) = -g2 - t := min_eq_right (by nlinarith)
      rw [h1, h2]
      dsimp only [τ2]; ring
    rw [hphi]
    constructor <;> intro h <;> linarith
  · intro t ht
    have hphi : phiEta (Finset.univ : Finset (Fin 2))
        (fun i => if i.val = 0 then g1 - t else -g2) η =
        min (η * (g1 - t)) (g1 - t) - g2 := by
      dsimp only [phiEta]
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      have h2 : min (η * (-g2)) (-g2) = -g2 := min_eq_right (by nlinarith)
      rw [h2]; ring
    rw [hphi]
    by_cases htg : t ≤ g1
    · have h1 : min (η * (g1 - t)) (g1 - t) = η * (g1 - t) := min_eq_left (by nlinarith)
      rw [h1]
      have hrew : η * (g1 - t) - g2 = η * (τ1 - t) := by
        dsimp only [τ1]; field_simp [ne_of_gt hη0]; ring
      rw [hrew]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    · push Not at htg
      have h1 : min (η * (g1 - t)) (g1 - t) = g1 - t := min_eq_right (by nlinarith)
      rw [h1]
      have hτ1_lt : τ1 < g1 := by
        have : 0 < g2 / η := div_pos hg2 hη0
        dsimp only [τ1]; linarith
      constructor
      · intro _; linarith
      · intro _; linarith

/-! ### 4. Main Theorem 1(c): Universal 3-Outcome Non-Monotonicity Paradox -/

/-- Exact dot-product evaluations of the 3-outcome paradox utilities on `dDevParadox`. -/
theorem paradox_eval_dDev (M : ℝ) :
    InDevPolytope pureDev3 dDevParadox ∧
    dot uPParadox dDevParadox = -(1 / 3) ∧
    dot (uPanel3 M ⟨0, Nat.zero_lt_succ 2⟩) dDevParadox = -(1 / 3) ∧
    dot (uPanel3 M ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) dDevParadox = -(1 / 3) ∧
    dot (uPanel3 M ⟨2, Nat.lt_succ_self 2⟩) dDevParadox = M / 3 := by
  have hd_mem : InDevPolytope pureDev3 dDevParadox := by
    refine ⟨fun a => if a.val = 0 then 0 else 1 / 2, ?_, ?_, ?_⟩
    · intro a; dsimp only; split_ifs <;> norm_num
    · rw [Fin.sum_univ_three]; norm_num
    · intro ω
      rw [Fin.sum_univ_three]
      dsimp only [dDevParadox]
      simp only [Fin.val_zero, ↓reduceIte, zero_mul, zero_add, Fin.val_one, one_ne_zero]
      rfl
  have hd0 : dDevParadox ⟨0, Nat.zero_lt_succ 2⟩ = -(1 / 3) := by
    dsimp only [dDevParadox, pureDev3, baselineLottery3]; norm_num
  have hd1 : dDevParadox ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ = 1 / 6 := by
    dsimp only [dDevParadox, pureDev3, baselineLottery3]; norm_num
  have hd2 : dDevParadox ⟨2, Nat.lt_succ_self 2⟩ = 1 / 6 := by
    dsimp only [dDevParadox, pureDev3, baselineLottery3]; norm_num
  refine ⟨hd_mem, ?_, ?_, ?_, ?_⟩
  · dsimp only [dot, uPParadox]; rw [Fin.sum_univ_three]
    change (if (0 : ℕ) = 0 then (1 : ℝ) else 0) * dDevParadox ⟨0, _⟩ +
      (if (1 : ℕ) = 0 then (1 : ℝ) else 0) * dDevParadox ⟨1, _⟩ +
      (if (2 : ℕ) = 0 then (1 : ℝ) else 0) * dDevParadox ⟨2, _⟩ = -(1 / 3)
    rw [hd0, hd1, hd2]; norm_num
  · dsimp only [dot, uPanel3, u1Paradox]; rw [Fin.sum_univ_three]
    change (if (0 : ℕ) = 2 then (-1 : ℝ) else 1) * dDevParadox ⟨0, _⟩ +
      (if (1 : ℕ) = 2 then (-1 : ℝ) else 1) * dDevParadox ⟨1, _⟩ +
      (if (2 : ℕ) = 2 then (-1 : ℝ) else 1) * dDevParadox ⟨2, _⟩ = -(1 / 3)
    rw [hd0, hd1, hd2]; norm_num
  · dsimp only [dot, uPanel3, u2Paradox]; rw [Fin.sum_univ_three]
    change (if (0 : ℕ) = 1 then (-1 : ℝ) else 1) * dDevParadox ⟨0, _⟩ +
      (if (1 : ℕ) = 1 then (-1 : ℝ) else 1) * dDevParadox ⟨1, _⟩ +
      (if (2 : ℕ) = 1 then (-1 : ℝ) else 1) * dDevParadox ⟨2, _⟩ = -(1 / 3)
    rw [hd0, hd1, hd2]; norm_num
  · dsimp only [dot, uPanel3, u3Paradox]; rw [Fin.sum_univ_three]
    change (if (0 : ℕ) = 0 then (-M : ℝ) else 0) * dDevParadox ⟨0, _⟩ +
      (if (1 : ℕ) = 0 then (-M : ℝ) else 0) * dDevParadox ⟨1, _⟩ +
      (if (2 : ℕ) = 0 then (-M : ℝ) else 0) * dDevParadox ⟨2, _⟩ = M / 3
    rw [hd0, hd1, hd2]; norm_num; ring

/-- **Main Theorem 1(c):** Universal 3-outcome Non-Monotonicity Paradox (`η⋆(N) = 2 / M`). -/
theorem non_monotonicity_paradox (M η : ℝ) (hM : 0 < M) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    InDevPolytope pureDev3 dDevParadox ∧
    dot uPParadox dDevParadox = -(1 / 3) ∧
    phiEta (Finset.univ : Finset (Fin 3)) (fun i => dot (uPanel3 M i) dDevParadox) η =
      (η * M - 2) / 3 ∧
    EtaCollusionSound pureDev3 uPParadox (uPanel3 M)
      ({⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩} : Finset (Fin 3))
      0 η 0 (fun _ => 0) ∧
    (EtaCollusionSound pureDev3 uPParadox (uPanel3 M) Finset.univ 0 η 0 (fun _ => 0) ↔
      η * M < 2) := by
  rcases paradox_eval_dDev M with ⟨hd_mem, hP, h0, h1, h2⟩
  have hphi_dev :
      phiEta (Finset.univ : Finset (Fin 3)) (fun i => dot (uPanel3 M i) dDevParadox) η =
        (η * M - 2) / 3 := by
    dsimp only [phiEta]
    rw [Fin.sum_univ_three]
    change min (η * dot (uPanel3 M ⟨0, _⟩) dDevParadox) (dot (uPanel3 M ⟨0, _⟩) dDevParadox) +
      min (η * dot (uPanel3 M ⟨1, _⟩) dDevParadox) (dot (uPanel3 M ⟨1, _⟩) dDevParadox) +
      min (η * dot (uPanel3 M ⟨2, _⟩) dDevParadox) (dot (uPanel3 M ⟨2, _⟩) dDevParadox) =
      (η * M - 2) / 3
    rw [h0, h1, h2]
    have hm0 : min (η * -(1 / 3)) (-(1 / 3)) = -(1 / 3) := min_eq_right (by nlinarith)
    have hm2 : min (η * (M / 3)) (M / 3) = η * (M / 3) := min_eq_left (by nlinarith)
    rw [hm0, hm2]; ring
  have hW0_sound :
      EtaCollusionSound pureDev3 uPParadox (uPanel3 M)
        ({⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩} : Finset (Fin 3))
        0 η 0 (fun _ => 0) := by
    rw [etaCollusionSound_iff_hasEtaCover (Fin 3) (Fin 3) 3 pureDev3 uPParadox (uPanel3 M) _
      0 η 0 (fun _ => 0) ⟨⟨0, Nat.zero_lt_succ 2⟩, by simp⟩ le_rfl hη0 hη1 le_rfl (fun _ _ => le_rfl)]
    refine ⟨1 / 2, fun i => if i.val = 2 then 0 else 1 / 2, by norm_num, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> (dsimp only; simp; exact hη1)
    · intro a
      have hzero_vec : ∀ ω : Fin 3,
          uPParadox ω - ∑ i ∈ ({⟨0, Nat.zero_lt_succ 2⟩,
            ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩} : Finset (Fin 3)),
            (if i.val = 2 then (0 : ℝ) else 1 / 2) * uPanel3 M i ω = 0 := by
        intro ω
        have hne : (⟨0, Nat.zero_lt_succ 2⟩ : Fin 3) ≠ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ :=
          by decide
        rw [Finset.sum_pair hne]
        fin_cases ω <;> simp [uPParadox, uPanel3, u1Paradox, u2Paradox]; norm_num
      have hdot0 : dot (fun ω => uPParadox ω - ∑ i ∈ ({⟨0, Nat.zero_lt_succ 2⟩,
          ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩} : Finset (Fin 3)),
          (if i.val = 2 then (0 : ℝ) else 1 / 2) * uPanel3 M i ω) (pureDev3 a) = 0 := by
        dsimp only [dot]
        refine Finset.sum_eq_zero fun ω _ => by rw [hzero_vec ω, zero_mul]
      rw [hdot0]; norm_num
  refine ⟨hd_mem, hP, hphi_dev, hW0_sound, ?_⟩
  constructor
  · intro hSound
    by_contra hge
    push Not at hge
    have hphi_nn : 0 ≤ phiEta (Finset.univ : Finset (Fin 3))
        (fun i => dot (uPanel3 M i) dDevParadox) η := by
      rw [hphi_dev]; linarith
    have hTr : HasEtaTransfer (Finset.univ : Finset (Fin 3))
        (fun i => dot (uPanel3 M i) dDevParadox - 0 * 0) η := by
      simpa using (hasEtaTransfer_iff_phiEta Finset.univ
        (fun i => dot (uPanel3 M i) dDevParadox) η hη0 hη1).mpr hphi_nn
    have hok := hSound dDevParadox hd_mem hTr
    linarith
  · intro hlt
    rw [etaCollusionSound_iff_hasEtaCover (Fin 3) (Fin 3) 3 pureDev3 uPParadox (uPanel3 M)
      Finset.univ 0 η 0 (fun _ => 0) ⟨⟨0, Nat.zero_lt_succ 2⟩, Finset.mem_univ _⟩
      le_rfl hη0 hη1 le_rfl (fun _ _ => le_rfl)]
    let a0 : ℝ := 1 / (2 - η * M)
    have ha0_pos : 0 < a0 := div_pos zero_lt_one (by linarith)
    refine ⟨a0, fun i => if i.val = 2 then η * a0 else a0, le_of_lt ha0_pos, ?_, ?_⟩
    · intro i _
      fin_cases i <;> (dsimp only; simp; nlinarith)
    · intro act
      have hzero_vec : ∀ ω : Fin 3,
          uPParadox ω - ∑ i : Fin 3, (if i.val = 2 then η * a0 else a0) * uPanel3 M i ω = 0 := by
        intro ω
        rw [Fin.sum_univ_three]
        fin_cases ω
        · simp [uPParadox, uPanel3, u1Paradox, u2Paradox, u3Paradox]
          dsimp only [a0]
          have hden : 2 - η * M ≠ 0 := by linarith
          field_simp [hden]; ring
        · simp [uPParadox, uPanel3, u1Paradox, u2Paradox, u3Paradox]
        · simp [uPParadox, uPanel3, u1Paradox, u2Paradox, u3Paradox]
      have hdot0 : dot (fun ω => uPParadox ω -
          ∑ i : Fin 3, (if i.val = 2 then η * a0 else a0) * uPanel3 M i ω) (pureDev3 act) = 0 := by
        dsimp only [dot]
        refine Finset.sum_eq_zero fun ω _ => by rw [hzero_vec ω, zero_mul]
      rw [hdot0]; norm_num

/-! ### 5. Assembly of `MainTheorem1_Prop` -/

/-- Full discharge of `MainTheorem1_Prop` from `CollusionAuth/Statement.lean`. -/
theorem mainTheorem1_proved : MainTheorem1_Prop :=
  ⟨fun _ W x η hη0 hη1 =>
     ⟨hasEtaTransfer_iff_phiEta W x η hη0 hη1, phiEta_nonneg_iff_corners W x η hη1⟩,
   fun Ω A _ _ n devs uP u W ε η p s hW hε hη0 hη1 hp hs =>
     etaCollusionSound_iff_hasEtaCover Ω A n devs uP u W ε η p s hW hε hη0 hη1 hp hs,
   fun Ω A _ _ n devs uP u W p s hp =>
     etaCollusionSound_one_iff Ω A n devs uP u W p s hp,
   reluctant_slashing_amplification,
   non_monotonicity_paradox⟩

end

end CollusionAuth
