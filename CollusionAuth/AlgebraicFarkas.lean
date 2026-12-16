module

public import CollusionAuth.Statement
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Auditable Collusion-Resistant Delegated Authorization
## Module 1: Pure Algebraic Fourier–Motzkin Farkas & Polyhedral LP Attainment (`CollusionAuth/AlgebraicFarkas.lean`)

Provides the self-contained finite-dimensional algebraic linear-programming foundation
used across Modules 2, 3, and 5 with **zero** topology or compactness assumptions:
1. Unconstrained Strong Farkas Lemma (`¬ LinearSysFeasible A b ↔ FarkasRefuted A b`)
   via finite Fourier–Motzkin elimination on `ℝ^n`.
2. Nonnegative-variable Strong Farkas Lemma (`¬ NonnegSysFeasible A b ↔ NonnegFarkasRefuted A b`).
3. Homogenized bounded-implication Farkas Lemma (handling feasible and infeasible primal
   systems uniformly for Main Theorem 1b) and homogeneous conical Farkas Lemma (for
   Main Theorem 3a).
4. Exact Fourier–Motzkin projection and constructive primal minimum attainment
   (`linear_sys_min_attained`, for Main Theorem 3c `Λ_IRCP⋆` attainment).
-/

namespace CollusionAuth

@[expose] public section

open Finset

/-! ### 1. Pure Algebraic Fourier–Motzkin Strong Farkas Lemma (Unconstrained) -/

private theorem sum_dite_subtype {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (g : {a : α // P a} → ℝ) :
    ∑ a : α, (if h : P a then g ⟨a, h⟩ else 0) = ∑ u : {a : α // P a}, g u := by
  have h1 : (∑ a : α, if h : P a then g ⟨a, h⟩ else 0) =
      ∑ a ∈ Finset.univ.filter P, if h : P a then g ⟨a, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : P a <;> simp [h]
  rw [h1]
  refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro u _; exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩
  · intro a ha; simp [(Finset.mem_filter.mp ha).2]

/-- Weak Farkas lemma for unconstrained systems `A x ≤ b`. -/
theorem farkas_weak {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    FarkasRefuted A b → ¬ LinearSysFeasible A b := by
  rintro ⟨y, hy0, hyA, hyb⟩ ⟨x, hx⟩
  have hle : ∑ i : Fin m, y i * (∑ j : Fin n, A i j * x j) ≤ ∑ i : Fin m, y i * b i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hy0 i)
  have hswap : ∑ i : Fin m, y i * (∑ j : Fin n, A i j * x j) =
      ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j := by
    calc
      ∑ i : Fin m, y i * (∑ j : Fin n, A i j * x j)
        = ∑ i : Fin m, ∑ j : Fin n, y i * A i j * x j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, ∑ i : Fin m, y i * A i j * x j := Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j := by
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  rw [hswap] at hle
  have hzero : ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j = 0 := by simp [hyA]
  linarith

/-- Base case (`n = 0`) of Strong Farkas. -/
theorem farkas_strong_zero {m : ℕ} (A : Fin m → Fin 0 → ℝ) (b : Fin m → ℝ)
    (hinf : ¬ LinearSysFeasible A b) : FarkasRefuted A b := by
  classical
  have hex : ∃ i : Fin m, b i < 0 := by
    by_contra hno
    push Not at hno
    exact hinf ⟨Fin.elim0, fun i => by simpa using hno i⟩
  rcases hex with ⟨i0, hi0⟩
  refine ⟨fun i => if i = i0 then 1 else 0, ?_, ?_, ?_⟩
  · intro i; by_cases h : i = i0 <;> simp [h]
  · intro j; exact Fin.elim0 j
  · simp [hi0]

/-- Inductive Fourier–Motzkin elimination step (`n + 1 → n`) for Strong Farkas. -/
theorem farkas_strong_succ {n : ℕ}
    (ih : ∀ (m : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
      ¬ LinearSysFeasible A b → FarkasRefuted A b) :
    ∀ (m : ℕ) (A : Fin m → Fin (n + 1) → ℝ) (b : Fin m → ℝ),
      ¬ LinearSysFeasible A b → FarkasRefuted A b := by
  classical
  intro m A b hinf
  let E := {i : Fin m // A i 0 = 0} ⊕ ({i : Fin m // 0 < A i 0} × {k : Fin m // A k 0 < 0})
  let m' : ℕ := Fintype.card E
  let e : Fin m' ≃ E := (Fintype.equivFin E).symm
  let Aelim : Fin m' → Fin n → ℝ := fun idx j =>
    match e idx with
    | Sum.inl ⟨i, _⟩ => A i j.succ
    | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k 0) * A i j.succ + A i 0 * A k j.succ
  let belim : Fin m' → ℝ := fun idx =>
    match e idx with
    | Sum.inl ⟨i, _⟩ => b i
    | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k 0) * b i + A i 0 * b k
  have helim_inf : ¬ LinearSysFeasible Aelim belim := by
    rintro ⟨x', hx'⟩
    let res : Fin m → ℝ := fun i => b i - ∑ j : Fin n, A i j.succ * x' j
    have hzero_ok : ∀ i : Fin m, A i 0 = 0 → 0 ≤ res i := by
      intro i hi
      have h := hx' (e.symm (Sum.inl ⟨i, hi⟩))
      dsimp only [Aelim, belim] at h
      rw [Equiv.apply_symm_apply] at h
      dsimp only [res]; linarith
    have hpair_ok : ∀ i k : Fin m, 0 < A i 0 → A k 0 < 0 → res k / A k 0 ≤ res i / A i 0 := by
      intro i k hi hk
      have h := hx' (e.symm (Sum.inr (⟨i, hi⟩, ⟨k, hk⟩)))
      dsimp only [Aelim, belim] at h
      rw [Equiv.apply_symm_apply] at h
      have hlin : (-A k 0) * (∑ j : Fin n, A i j.succ * x' j) +
          A i 0 * (∑ j : Fin n, A k j.succ * x' j) ≤ (-A k 0) * b i + A i 0 * b k := by
        have hsum : ∑ j : Fin n, ((-A k 0) * A i j.succ + A i 0 * A k j.succ) * x' j =
            (-A k 0) * (∑ j : Fin n, A i j.succ * x' j) +
            A i 0 * (∑ j : Fin n, A k j.succ * x' j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rwa [← hsum]
      have hcross : (-res k) * A i 0 ≤ res i * (-A k 0) := by dsimp only [res]; linarith
      have hneg : 0 < -A k 0 := by linarith
      have hrew : res k / A k 0 = (-res k) / (-A k 0) := by rw [neg_div_neg_eq]
      rw [hrew, div_le_div_iff₀ hneg hi]
      exact hcross
    set Ipos := Finset.univ.filter (fun i : Fin m => 0 < A i 0)
    set Ineg := Finset.univ.filter (fun k : Fin m => A k 0 < 0)
    have hx0_exists : ∃ x0 : ℝ,
        (∀ i : Fin m, 0 < A i 0 → x0 ≤ res i / A i 0) ∧
        (∀ k : Fin m, A k 0 < 0 → res k / A k 0 ≤ x0) := by
      by_cases hne : Ineg.Nonempty
      · refine ⟨Ineg.sup' hne (fun k => res k / A k 0), ?_, ?_⟩
        · intro i hi
          exact Finset.sup'_le hne _ fun k hk => hpair_ok i k hi (Finset.mem_filter.mp hk).2
        · intro k hk
          exact Finset.le_sup' (fun k => res k / A k 0)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      · by_cases hpe : Ipos.Nonempty
        · refine ⟨Ipos.inf' hpe (fun i => res i / A i 0), ?_, ?_⟩
          · intro i hi
            exact Finset.inf'_le (fun i => res i / A i 0)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          · intro k hk; exfalso; exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
        · refine ⟨0, ?_, ?_⟩
          · intro i hi; exfalso; exact hpe ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          · intro k hk; exfalso; exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    rcases hx0_exists with ⟨x0, hup, hlo⟩
    apply hinf
    refine ⟨Fin.cons x0 x', fun i => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rcases lt_trichotomy (A i 0) 0 with hlt | heq | hgt
    · have hk := hlo i hlt
      have hneg : 0 < -A i 0 := by linarith
      have hrew : res i / A i 0 = (-res i) / (-A i 0) := by rw [neg_div_neg_eq]
      rw [hrew, div_le_iff₀ hneg] at hk
      dsimp only [res] at hk; linarith
    · have hz := hzero_ok i heq
      dsimp only [res] at hz
      rw [heq, zero_mul, zero_add]; linarith
    · have hi := hup i hgt
      rw [le_div_iff₀ hgt] at hi
      dsimp only [res] at hi; linarith
  rcases ih m' Aelim belim helim_inf with ⟨yelim, hy0, hyA, hyb⟩
  let yZ : Fin m → ℝ := fun i =>
    if h : A i 0 = 0 then yelim (e.symm (Sum.inl ⟨i, h⟩)) else 0
  let yP : Fin m → Fin m → ℝ := fun i k =>
    if hi : 0 < A i 0 then
      if hk : A k 0 < 0 then yelim (e.symm (Sum.inr (⟨i, hi⟩, ⟨k, hk⟩))) else 0
    else 0
  let y : Fin m → ℝ := fun r =>
    yZ r + (∑ k : Fin m, (-A k 0) * yP r k) + (∑ i : Fin m, A i 0 * yP i r)
  have hlift : ∀ f : Fin m → ℝ,
      ∑ r : Fin m, y r * f r =
      ∑ idx : Fin m', yelim idx *
        (match e idx with
         | Sum.inl ⟨i, _⟩ => f i
         | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k 0) * f i + A i 0 * f k) := by
    intro f
    have hsplit : ∑ r : Fin m, y r * f r =
        (∑ r : Fin m, yZ r * f r) +
        (∑ r : Fin m, ∑ k : Fin m, (-A k 0) * yP r k * f r) +
        (∑ r : Fin m, ∑ i : Fin m, A i 0 * yP i r * f r) := by
      have h1 : ∀ r : Fin m, y r * f r =
          yZ r * f r + (∑ k : Fin m, (-A k 0) * yP r k * f r) +
          (∑ i : Fin m, A i 0 * yP i r * f r) := by
        intro r
        dsimp only [y]
        rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      simp_rw [h1, Finset.sum_add_distrib]
    have htermZ : ∑ r : Fin m, yZ r * f r =
        ∑ u : {i : Fin m // A i 0 = 0}, yelim (e.symm (Sum.inl u)) * f u.1 := by
      have hrew : ∀ r : Fin m, yZ r * f r =
          if h : A r 0 = 0 then yelim (e.symm (Sum.inl ⟨r, h⟩)) * f r else 0 := by
        intro r; dsimp only [yZ]; split_ifs <;> simp
      simp_rw [hrew]
      exact sum_dite_subtype (fun r : Fin m => A r 0 = 0)
        (fun u => yelim (e.symm (Sum.inl u)) * f u.1)
    have htermP :
        (∑ r : Fin m, ∑ k : Fin m, (-A k 0) * yP r k * f r) +
        (∑ r : Fin m, ∑ i : Fin m, A i 0 * yP i r * f r) =
        ∑ p : {i : Fin m // 0 < A i 0} × {k : Fin m // A k 0 < 0},
          yelim (e.symm (Sum.inr p)) * ((-A p.2.1 0) * f p.1.1 + A p.1.1 0 * f p.2.1) := by
      have hswap2 : (∑ r : Fin m, ∑ i : Fin m, A i 0 * yP i r * f r) =
          ∑ i : Fin m, ∑ k : Fin m, A i 0 * yP i k * f k := Finset.sum_comm
      rw [hswap2, ← Finset.sum_add_distrib]
      have hcomb : ∀ i : Fin m,
          (∑ k : Fin m, (-A k 0) * yP i k * f i) + (∑ k : Fin m, A i 0 * yP i k * f k) =
          if hi : 0 < A i 0 then
            ∑ k : {k : Fin m // A k 0 < 0},
              yelim (e.symm (Sum.inr (⟨i, hi⟩, k))) * ((-A k.1 0) * f i + A i 0 * f k.1)
          else 0 := by
        intro i
        rw [← Finset.sum_add_distrib]
        by_cases hi : 0 < A i 0
        · simp only [hi, ↓reduceDIte]
          have hinner : ∀ k : Fin m,
              (-A k 0) * yP i k * f i + A i 0 * yP i k * f k =
              if hk : A k 0 < 0 then
                yelim (e.symm (Sum.inr (⟨i, hi⟩, ⟨k, hk⟩))) * ((-A k 0) * f i + A i 0 * f k)
              else 0 := by
            intro k; dsimp only [yP]; simp only [hi, ↓reduceDIte]; split_ifs <;> ring
          simp_rw [hinner]
          exact sum_dite_subtype (fun k : Fin m => A k 0 < 0)
            (fun k => yelim (e.symm (Sum.inr (⟨i, hi⟩, k))) * ((-A k.1 0) * f i + A i 0 * f k.1))
        · simp only [hi, ↓reduceDIte]
          refine Finset.sum_eq_zero fun k _ => ?_
          dsimp only [yP]; simp only [hi, ↓reduceDIte]; ring
      simp_rw [hcomb]
      rw [sum_dite_subtype (fun i : Fin m => 0 < A i 0)
        (fun i => ∑ k : {k : Fin m // A k 0 < 0},
          yelim (e.symm (Sum.inr (i, k))) * ((-A k.1 0) * f i.1 + A i.1 0 * f k.1))]
      rw [Fintype.sum_prod_type]
    rw [hsplit, add_assoc, htermZ, htermP]
    have heq := Equiv.sum_comp e.symm (fun idx : Fin m' => yelim idx *
      (match e idx with
       | Sum.inl ⟨i, _⟩ => f i
       | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k 0) * f i + A i 0 * f k))
    rw [← heq, Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun u _ => by simp
  refine ⟨y, ?_, ?_, ?_⟩
  · intro r
    have hZ0 : 0 ≤ yZ r := by
      dsimp only [yZ]; split_ifs
      · exact hy0 _
      · exact le_rfl
    have hP1 : 0 ≤ ∑ k : Fin m, (-A k 0) * yP r k := by
      refine Finset.sum_nonneg fun k _ => ?_
      dsimp only [yP]; split_ifs with hi hk
      · exact mul_nonneg (by linarith) (hy0 _)
      · simp
      · simp
    have hP2 : 0 ≤ ∑ i : Fin m, A i 0 * yP i r := by
      refine Finset.sum_nonneg fun i _ => ?_
      dsimp only [yP]; split_ifs with hi hk
      · exact mul_nonneg (le_of_lt hi) (hy0 _)
      · simp
      · simp
    dsimp only [y]; linarith
  · intro j
    refine Fin.cases ?_ ?_ j
    · rw [hlift (fun r => A r 0)]
      refine Finset.sum_eq_zero fun idx _ => ?_
      cases he : e idx with
      | inl u => simp [u.2]
      | inr p => ring
    · intro j'
      rw [hlift (fun r => A r j'.succ)]
      have hA := hyA j'
      convert hA using 1
  · rw [hlift b]
    convert hyb using 1

/-- Pure algebraic Strong Farkas Lemma (`∀ m n A b`). -/
theorem farkas_iff {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    ¬ LinearSysFeasible A b ↔ FarkasRefuted A b := by
  constructor
  · induction n generalizing m with
    | zero => exact farkas_strong_zero A b
    | succ n ih => exact farkas_strong_succ (fun m' => @ih m') m A b
  · exact farkas_weak A b

/-! ### 2. Nonnegative-Variable Strong Farkas Lemma -/

/-- Weak Farkas lemma for nonnegative-variable systems `A x ≤ b, x ≥ 0`. -/
theorem nonneg_farkas_weak {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    NonnegFarkasRefuted A b → ¬ NonnegSysFeasible A b := by
  rintro ⟨y, hy0, hyA, hyb⟩ ⟨x, hx0, hx⟩
  have hle : ∑ i : Fin m, y i * (∑ j : Fin n, A i j * x j) ≤ ∑ i : Fin m, y i * b i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hy0 i)
  have hswap : ∑ i : Fin m, y i * (∑ j : Fin n, A i j * x j) =
      ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j := by
    calc
      ∑ i : Fin m, y i * (∑ j : Fin n, A i j * x j)
        = ∑ i : Fin m, ∑ j : Fin n, y i * A i j * x j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, ∑ i : Fin m, y i * A i j * x j := Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j := by
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  rw [hswap] at hle
  have hnn : 0 ≤ ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hyA j) (hx0 j)
  linarith

/-- Strong Farkas lemma for nonnegative-variable systems `A x ≤ b, x ≥ 0`. -/
theorem nonneg_farkas_iff {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    ¬ NonnegSysFeasible A b ↔ NonnegFarkasRefuted A b := by
  constructor
  · intro hinf
    let A' : Fin (m + n) → Fin n → ℝ := Fin.addCases A (fun k j => if k = j then -1 else 0)
    let b' : Fin (m + n) → ℝ := Fin.addCases b (fun _ => 0)
    have hinf' : ¬ LinearSysFeasible A' b' := by
      rintro ⟨x, hx⟩
      apply hinf
      refine ⟨x, ?_, ?_⟩
      · intro k
        have hk := hx (Fin.natAdd m k)
        dsimp only [A', b'] at hk
        simp only [Fin.addCases_right] at hk
        have hsum : ∑ j : Fin n, (if k = j then (-1 : ℝ) else 0) * x j = -x k := by
          simp
        linarith
      · intro i
        have hi := hx (Fin.castAdd n i)
        dsimp only [A', b'] at hi
        simpa [Fin.addCases_left] using hi
    rcases (farkas_iff A' b').mp hinf' with ⟨y', hy'0, hy'A, hy'b⟩
    refine ⟨fun i => y' (Fin.castAdd n i), ?_, ?_, ?_⟩
    · intro i; exact hy'0 _
    · intro j
      have hAj := hy'A j
      rw [Fin.sum_univ_add] at hAj
      dsimp only [A'] at hAj
      simp only [Fin.addCases_left, Fin.addCases_right] at hAj
      have hneg : ∑ k : Fin n, y' (Fin.natAdd m k) * (if k = j then (-1 : ℝ) else 0) =
          -y' (Fin.natAdd m j) := by
        simp
      have hzj : 0 ≤ y' (Fin.natAdd m j) := hy'0 _
      linarith
    · rw [Fin.sum_univ_add] at hy'b
      dsimp only [b'] at hy'b
      simp only [Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero,
        add_zero] at hy'b
      exact hy'b
  · exact nonneg_farkas_weak A b

/-! ### 3. Homogenized Polytope & Conical Farkas Duality -/

/-- Weak direction of bounded nonnegative linear implication duality. -/
theorem bounded_nonneg_implication_weak {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (ε : ℝ) :
    (∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧
      (∀ j, 0 ≤ (∑ i, y i * A i j) + c j) ∧ ∑ i, y i * b i ≤ ε) →
    (∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) →
      (∀ i, ∑ j, A i j * x j ≤ b i) → -ε ≤ ∑ j, c j * x j) := by
  rintro ⟨y, hy0, hyA, hyb⟩ x hx0 hx
  have h1 : ∑ i : Fin m, y i * (∑ j : Fin n, A i j * x j) ≤ ∑ i : Fin m, y i * b i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hy0 i)
  have hswap : ∑ i : Fin m, y i * (∑ j : Fin n, A i j * x j) =
      ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j := by
    calc
      ∑ i : Fin m, y i * (∑ j : Fin n, A i j * x j)
        = ∑ i : Fin m, ∑ j : Fin n, y i * A i j * x j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, ∑ i : Fin m, y i * A i j * x j := Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j := by
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  have hnn : 0 ≤ ∑ j : Fin n, ((∑ i : Fin m, y i * A i j) + c j) * x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hyA j) (hx0 j)
  have hsplit : ∑ j : Fin n, ((∑ i : Fin m, y i * A i j) + c j) * x j =
      (∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j) + ∑ j : Fin n, c j * x j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Homogenized bounded-implication Strong Farkas Lemma handling both feasible and infeasible
primal systems uniformly under the recession-cone condition `hRec`. -/
theorem bounded_nonneg_implication_iff {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (ε : ℝ)
    (hRec : ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) →
      (∀ i, ∑ j, A i j * x j ≤ 0) → 0 ≤ ∑ j, c j * x j) :
    (∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) →
      (∀ i, ∑ j, A i j * x j ≤ b i) → -ε ≤ ∑ j, c j * x j) ↔
    (∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧
      (∀ j, 0 ≤ (∑ i, y i * A i j) + c j) ∧ ∑ i, y i * b i ≤ ε) := by
  constructor
  · intro hSound
    let Ahom : Fin (m + 1) → Fin (n + 1) → ℝ :=
      Fin.cons (Fin.cons ε c) (fun i => Fin.cons (-b i) (A i))
    let bhom : Fin (m + 1) → ℝ := Fin.cons (-1) (fun _ => 0)
    have hinf : ¬ NonnegSysFeasible Ahom bhom := by
      rintro ⟨z, hz0, hz⟩
      let t : ℝ := z 0
      let x' : Fin n → ℝ := fun j => z j.succ
      have ht0 : 0 ≤ t := hz0 0
      have hx'0 : ∀ j, 0 ≤ x' j := fun j => hz0 j.succ
      have hc : ε * t + ∑ j : Fin n, c j * x' j ≤ -1 := by
        have h0 := hz 0
        rw [Fin.sum_univ_succ] at h0
        simpa [Ahom, bhom, t, x'] using h0
      have hA : ∀ i : Fin m, -b i * t + ∑ j : Fin n, A i j * x' j ≤ 0 := by
        intro i
        have hi := hz i.succ
        rw [Fin.sum_univ_succ] at hi
        simpa [Ahom, bhom, t, x'] using hi
      rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
      · have hA0 : ∀ i : Fin m, ∑ j : Fin n, A i j * x' j ≤ 0 := by
          intro i; have := hA i; rw [← ht_eq, mul_zero, zero_add] at this; exact this
        have hrec := hRec x' hx'0 hA0
        rw [← ht_eq, mul_zero, zero_add] at hc
        linarith
      · let x : Fin n → ℝ := fun j => x' j / t
        have hx0 : ∀ j, 0 ≤ x j := fun j => div_nonneg (hx'0 j) (le_of_lt ht_pos)
        have hAx : ∀ i : Fin m, ∑ j : Fin n, A i j * x j ≤ b i := by
          intro i
          have hmul : ∑ j : Fin n, A i j * x j = (∑ j : Fin n, A i j * x' j) / t := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by dsimp only [x]; ring
          rw [hmul, div_le_iff₀ ht_pos]
          have := hA i; linarith
        have hcx := hSound x hx0 hAx
        have hmulc : ∑ j : Fin n, c j * x j = (∑ j : Fin n, c j * x' j) / t := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by dsimp only [x]; ring
        rw [hmulc, le_div_iff₀ ht_pos] at hcx
        linarith
    rcases (nonneg_farkas_iff Ahom bhom).mp hinf with ⟨Y, hY0, hYA, hYb⟩
    let z0 : ℝ := Y 0
    have hz0_pos : 0 < z0 := by
      rw [Fin.sum_univ_succ] at hYb
      simp only [bhom, Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero,
        add_zero] at hYb
      dsimp only [z0]; linarith
    refine ⟨fun i => Y i.succ / z0, ?_, ?_, ?_⟩
    · intro i; exact div_nonneg (hY0 i.succ) (le_of_lt hz0_pos)
    · intro j
      have hj := hYA j.succ
      rw [Fin.sum_univ_succ] at hj
      simp only [Ahom, Fin.cons_zero, Fin.cons_succ] at hj
      have hdiv : (∑ i : Fin m, (Y i.succ / z0) * A i j) + c j =
          ((∑ i : Fin m, Y i.succ * A i j) + z0 * c j) / z0 := by
        have hsum : ∑ i : Fin m, (Y i.succ / z0) * A i j =
            (∑ i : Fin m, Y i.succ * A i j) / z0 := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum]
        field_simp [ne_of_gt hz0_pos]
      rw [hdiv]
      exact div_nonneg (by dsimp only [z0]; linarith) (le_of_lt hz0_pos)
    · have h0 := hYA 0
      rw [Fin.sum_univ_succ] at h0
      simp only [Ahom, Fin.cons_zero, Fin.cons_succ] at h0
      have hsum : ∑ i : Fin m, (Y i.succ / z0) * b i = (∑ i : Fin m, Y i.succ * b i) / z0 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, div_le_iff₀ hz0_pos]
      have hneg : ∑ i : Fin m, Y i.succ * (-b i) = -(∑ i : Fin m, Y i.succ * b i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      dsimp only [z0]; linarith
  · exact bounded_nonneg_implication_weak A b c ε

/-- Homogeneous conical Strong Farkas Lemma (`b = 0, ε = 0`, used in Main Theorem 3a). -/
theorem cone_implication_iff {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (c : Fin n → ℝ) :
    (∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) →
      (∀ i, ∑ j, A i j * x j ≤ 0) → 0 ≤ ∑ j, c j * x j) ↔
    (∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ j, 0 ≤ (∑ i, y i * A i j) + c j) := by
  constructor
  · intro hSound
    have hSound' : ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) →
        (∀ i, ∑ j, A i j * x j ≤ 0) → -(0 : ℝ) ≤ ∑ j, c j * x j := fun x hx hAx => by
      simpa using hSound x hx hAx
    have h := (bounded_nonneg_implication_iff A (fun _ => 0) c 0 hSound).mp hSound'
    rcases h with ⟨y, hy0, hyA, _⟩
    exact ⟨y, hy0, hyA⟩
  · rintro ⟨y, hy0, hyA⟩
    have h := bounded_nonneg_implication_weak A (fun _ => 0) c 0 ⟨y, hy0, hyA, by simp⟩
    intro x hx0 hx
    simpa using h x hx0 hx

/-! ### 4. Exact Fourier–Motzkin Projection & Constructive Minimum Attainment -/

/-- Exact one-variable Fourier–Motzkin projection eliminating the last coordinate. -/
theorem fm_project_last {m n : ℕ} (A : Fin m → Fin (n + 1) → ℝ) (b : Fin m → ℝ) :
    ∃ (m' : ℕ) (A' : Fin m' → Fin n → ℝ) (b' : Fin m' → ℝ),
      ∀ x : Fin n → ℝ,
        (∃ z : ℝ, ∀ i : Fin m,
          (∑ j : Fin n, A i j.castSucc * x j) + A i (Fin.last n) * z ≤ b i) ↔
        (∀ idx : Fin m', ∑ j : Fin n, A' idx j * x j ≤ b' idx) := by
  classical
  let E := {i : Fin m // A i (Fin.last n) = 0} ⊕
    ({i : Fin m // 0 < A i (Fin.last n)} × {k : Fin m // A k (Fin.last n) < 0})
  let m' : ℕ := Fintype.card E
  let e : Fin m' ≃ E := (Fintype.equivFin E).symm
  let A' : Fin m' → Fin n → ℝ := fun idx j =>
    match e idx with
    | Sum.inl ⟨i, _⟩ => A i j.castSucc
    | Sum.inr (⟨i, _⟩, ⟨k, _⟩) =>
        (-A k (Fin.last n)) * A i j.castSucc + A i (Fin.last n) * A k j.castSucc
  let b' : Fin m' → ℝ := fun idx =>
    match e idx with
    | Sum.inl ⟨i, _⟩ => b i
    | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k (Fin.last n)) * b i + A i (Fin.last n) * b k
  refine ⟨m', A', b', fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz⟩ idx
    dsimp only [A', b']
    cases he : e idx with
    | inl u =>
      rcases u with ⟨i, hi⟩
      have h := hz i; rw [hi, zero_mul, add_zero] at h; exact h
    | inr p =>
      rcases p with ⟨⟨i, hi⟩, ⟨k, hk⟩⟩
      have h1 := mul_le_mul_of_nonneg_left (hz i) (by linarith : 0 ≤ -A k (Fin.last n))
      have h2 := mul_le_mul_of_nonneg_left (hz k) (le_of_lt hi)
      have hsum : ∑ j : Fin n,
          ((-A k (Fin.last n)) * A i j.castSucc + A i (Fin.last n) * A k j.castSucc) * x j =
          (-A k (Fin.last n)) * (∑ j : Fin n, A i j.castSucc * x j) +
          A i (Fin.last n) * (∑ j : Fin n, A k j.castSucc * x j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
  · intro hx'
    let res : Fin m → ℝ := fun i => b i - ∑ j : Fin n, A i j.castSucc * x j
    have hzero_ok : ∀ i : Fin m, A i (Fin.last n) = 0 → 0 ≤ res i := by
      intro i hi
      have h := hx' (e.symm (Sum.inl ⟨i, hi⟩))
      dsimp only [A', b'] at h; rw [Equiv.apply_symm_apply] at h
      dsimp only [res]; linarith
    have hpair_ok : ∀ i k : Fin m, 0 < A i (Fin.last n) → A k (Fin.last n) < 0 →
        res k / A k (Fin.last n) ≤ res i / A i (Fin.last n) := by
      intro i k hi hk
      have h := hx' (e.symm (Sum.inr (⟨i, hi⟩, ⟨k, hk⟩)))
      dsimp only [A', b'] at h; rw [Equiv.apply_symm_apply] at h
      have hsum : ∑ j : Fin n,
          ((-A k (Fin.last n)) * A i j.castSucc + A i (Fin.last n) * A k j.castSucc) * x j =
          (-A k (Fin.last n)) * (∑ j : Fin n, A i j.castSucc * x j) +
          A i (Fin.last n) * (∑ j : Fin n, A k j.castSucc * x j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hcross : (-res k) * A i (Fin.last n) ≤ res i * (-A k (Fin.last n)) := by
        dsimp only [res]; linarith
      have hneg : 0 < -A k (Fin.last n) := by linarith
      rw [← neg_div_neg_eq, div_le_div_iff₀ hneg hi]
      exact hcross
    set Ipos := Finset.univ.filter (fun i : Fin m => 0 < A i (Fin.last n))
    set Ineg := Finset.univ.filter (fun k : Fin m => A k (Fin.last n) < 0)
    have hz_ex : ∃ z : ℝ,
        (∀ i : Fin m, 0 < A i (Fin.last n) → z ≤ res i / A i (Fin.last n)) ∧
        (∀ k : Fin m, A k (Fin.last n) < 0 → res k / A k (Fin.last n) ≤ z) := by
      by_cases hne : Ineg.Nonempty
      · refine ⟨Ineg.sup' hne (fun k => res k / A k (Fin.last n)), ?_, ?_⟩
        · intro i hi
          exact Finset.sup'_le hne _ fun k hk => hpair_ok i k hi (Finset.mem_filter.mp hk).2
        · intro k hk
          exact Finset.le_sup' (fun k => res k / A k (Fin.last n))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      · by_cases hpe : Ipos.Nonempty
        · refine ⟨Ipos.inf' hpe (fun i => res i / A i (Fin.last n)), ?_, ?_⟩
          · intro i hi
            exact Finset.inf'_le (fun i => res i / A i (Fin.last n))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          · intro k hk; exfalso; exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
        · refine ⟨0, ?_, ?_⟩
          · intro i hi; exfalso; exact hpe ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          · intro k hk; exfalso; exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    rcases hz_ex with ⟨z, hup, hlo⟩
    refine ⟨z, fun i => ?_⟩
    rcases lt_trichotomy (A i (Fin.last n)) 0 with hlt | heq | hgt
    · have hk := hlo i hlt
      have hneg : 0 < -A i (Fin.last n) := by linarith
      rw [← neg_div_neg_eq, div_le_iff₀ hneg] at hk
      dsimp only [res] at hk; linarith
    · have hz0 := hzero_ok i heq; dsimp only [res] at hz0; rw [heq, zero_mul, add_zero]; linarith
    · have hi := hup i hgt; rw [le_div_iff₀ hgt] at hi; dsimp only [res] at hi; linarith

/-- Iterated Fourier–Motzkin projection eliminating `k` trailing variables to a 1-variable system. -/
theorem fm_project_to_one : ∀ {k m : ℕ} (A : Fin m → Fin (k + 1) → ℝ) (b : Fin m → ℝ),
    ∃ (m1 : ℕ) (c d : Fin m1 → ℝ),
      ∀ t : ℝ,
        (∃ x : Fin k → ℝ, ∀ i : Fin m, A i 0 * t + ∑ j : Fin k, A i j.succ * x j ≤ b i) ↔
        (∀ r : Fin m1, c r * t ≤ d r)
  | 0, m, A, b => by
    refine ⟨m, fun i => A i 0, b, fun t => ⟨?_, ?_⟩⟩
    · rintro ⟨_, hx⟩ i; simpa using hx i
    · intro ht; exact ⟨Fin.elim0, fun i => by simpa using ht i⟩
  | k + 1, m, A, b => by
    rcases fm_project_last A b with ⟨m', A', b', hstep⟩
    rcases fm_project_to_one A' b' with ⟨m1, c, d, hih⟩
    refine ⟨m1, c, d, fun t => ?_⟩
    rw [← hih t]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Fin.init x, fun idx => ?_⟩
      have hall : ∀ idx : Fin m', ∑ j : Fin (k + 1), A' idx j * Fin.cons (α := fun _ => ℝ) t (Fin.init x) j ≤ b' idx := by
        rw [← hstep (Fin.cons (α := fun _ => ℝ) t (Fin.init x))]
        refine ⟨x (Fin.last k), fun i => ?_⟩
        have hxi := hx i
        rw [Fin.sum_univ_castSucc] at hxi
        have hlhs : (∑ j : Fin (k + 1), A i j.castSucc * Fin.cons (α := fun _ => ℝ) t (Fin.init x) j) +
            A i (Fin.last (k + 1)) * x (Fin.last k) =
            A i 0 * t + ((∑ j : Fin k, A i j.castSucc.succ * x j.castSucc) +
              A i (Fin.last k).succ * x (Fin.last k)) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.init_def, Fin.castSucc_zero, Fin.succ_last]
          rw [add_assoc]
          congr 2
        linarith
      have hidx := hall idx
      rw [Fin.sum_univ_succ] at hidx
      simpa [Fin.cons_zero, Fin.cons_succ] using hidx
    · rintro ⟨x0, hx0⟩
      have hx0' : ∀ idx : Fin m', ∑ j : Fin (k + 1), A' idx j * Fin.cons (α := fun _ => ℝ) t x0 j ≤ b' idx := by
        intro idx
        rw [Fin.sum_univ_succ]
        simpa [Fin.cons_zero, Fin.cons_succ] using hx0 idx
      rcases (hstep (Fin.cons (α := fun _ => ℝ) t x0)).mpr hx0' with ⟨z, hz⟩
      refine ⟨Fin.snoc (α := fun _ => ℝ) x0 z, fun i => ?_⟩
      have hzi := hz i
      rw [Fin.sum_univ_castSucc]
      have hlhs : (∑ j : Fin (k + 1), A i j.castSucc * Fin.cons (α := fun _ => ℝ) t x0 j) +
          A i (Fin.last (k + 1)) * z =
          A i 0 * t + ((∑ j : Fin k, A i j.castSucc.succ * Fin.snoc (α := fun _ => ℝ) x0 z j.castSucc) +
            A i (Fin.last k).succ * Fin.snoc (α := fun _ => ℝ) x0 z (Fin.last k)) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
          Fin.castSucc_zero, Fin.succ_last]
        rw [add_assoc]
        congr 2
      linarith

/-- Purely algebraic constructive minimum attainment for bounded-below finite linear systems
(used in Main Theorem 3c to attain `Λ_IRCP⋆` with zero compactness/topology axioms). -/
theorem linear_sys_min_attained {m k : ℕ}
    (A : Fin m → Fin (k + 1) → ℝ) (b : Fin m → ℝ) (L : ℝ)
    (hFeas : ∃ (t0 : ℝ) (x0 : Fin k → ℝ),
      ∀ i : Fin m, A i 0 * t0 + ∑ j : Fin k, A i j.succ * x0 j ≤ b i)
    (hBdd : ∀ (t : ℝ) (x : Fin k → ℝ),
      (∀ i : Fin m, A i 0 * t + ∑ j : Fin k, A i j.succ * x j ≤ b i) → L ≤ t) :
    ∃ (tStar : ℝ) (xStar : Fin k → ℝ),
      (∀ i : Fin m, A i 0 * tStar + ∑ j : Fin k, A i j.succ * xStar j ≤ b i) ∧
      (∀ (t : ℝ) (x : Fin k → ℝ),
        (∀ i : Fin m, A i 0 * t + ∑ j : Fin k, A i j.succ * x j ≤ b i) → tStar ≤ t) := by
  classical
  rcases fm_project_to_one A b with ⟨m1, c, d, hproj⟩
  rcases hFeas with ⟨t0, x0, hx0⟩
  have ht0 : ∀ r : Fin m1, c r * t0 ≤ d r := (hproj t0).mp ⟨x0, hx0⟩
  have hBdd1 : ∀ t : ℝ, (∀ r : Fin m1, c r * t ≤ d r) → L ≤ t := by
    intro t ht
    rcases (hproj t).mpr ht with ⟨x, hx⟩
    exact hBdd t x hx
  set Ineg := Finset.univ.filter (fun r : Fin m1 => c r < 0)
  have hIneg : Ineg.Nonempty := by
    by_contra hne
    have hnn : ∀ r : Fin m1, 0 ≤ c r := by
      intro r
      by_contra hlt
      push Not at hlt
      exact hne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩⟩
    let tBad : ℝ := min t0 (L - 1)
    have htBad : ∀ r : Fin m1, c r * tBad ≤ d r := fun r =>
      le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (hnn r)) (ht0 r)
    have hL := hBdd1 tBad htBad
    have hlt : tBad ≤ L - 1 := min_le_right _ _
    linarith
  let tStar : ℝ := Ineg.sup' hIneg (fun r => d r / c r)
  have hmin : ∀ t : ℝ, (∀ r : Fin m1, c r * t ≤ d r) → tStar ≤ t := by
    intro t ht
    refine Finset.sup'_le hIneg _ fun r hr => ?_
    have hcr : c r < 0 := (Finset.mem_filter.mp hr).2
    have hneg : 0 < -c r := by linarith
    rw [← neg_div_neg_eq, div_le_iff₀ hneg]
    have := ht r; linarith
  have htStar_le_t0 : tStar ≤ t0 := hmin t0 ht0
  have htStar_feas : ∀ r : Fin m1, c r * tStar ≤ d r := by
    intro r
    rcases lt_trichotomy (c r) 0 with hlt | heq | hgt
    · have hle : d r / c r ≤ tStar :=
        Finset.le_sup' (fun r => d r / c r) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩)
      have hneg : 0 < -c r := by linarith
      rw [← neg_div_neg_eq, div_le_iff₀ hneg] at hle
      linarith
    · have h0 := ht0 r; rw [heq, zero_mul] at h0 ⊢; exact h0
    · exact le_trans (mul_le_mul_of_nonneg_left htStar_le_t0 (le_of_lt hgt)) (ht0 r)
  rcases (hproj tStar).mpr htStar_feas with ⟨xStar, hxStar⟩
  refine ⟨tStar, xStar, hxStar, fun t x hx => hmin t ((hproj t).mp ⟨x, hx⟩)⟩

end

end CollusionAuth
