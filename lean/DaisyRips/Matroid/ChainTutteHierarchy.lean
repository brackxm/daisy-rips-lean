/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GInvariant
import DaisyRips.Matroid.TutteCounterexample

/-! Recovering lower positive levels of the chain Tutte hierarchy. -/

open Finset MvPolynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private def weakChainExponents {α : Type*} [Fintype α] {k : ℕ}
    (M : Matroid α) (A : Fin k → Finset α) : (Fin k × Bool) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun (i, b) =>
    if b then (A i).card - matroidFinsetRank M (A i)
    else M.eRank.toNat - matroidFinsetRank M (A i)

private theorem weakChainMonomial {α : Type*} [Fintype α] {k : ℕ}
    (M : Matroid α) (A : Fin k → Finset α) :
    (∏ i : Fin k, (X (i, false) : MvPolynomial (Fin k × Bool) ℤ) ^
        (M.eRank.toNat - matroidFinsetRank M (A i)) *
        X (i, true) ^ ((A i).card - matroidFinsetRank M (A i))) =
      monomial (weakChainExponents M A) 1 := by
  calc
    _ = ∏ p : Fin k × Bool, X p ^ weakChainExponents M A p := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro i _
      simp [weakChainExponents, mul_comm]
    _ = _ := by
      rw [MvPolynomial.prod_X_pow]
      have he : Finsupp.indicator Finset.univ (fun p _ => weakChainExponents M A p) =
          weakChainExponents M A := by
        ext p
        simp
      rw [he]

private def tailExponents {k : ℕ} (d : (Fin (k + 2) × Bool) →₀ ℕ) :
    (Fin (k + 1) × Bool) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun (i, b) => d (i.succ, b)

private def repeatedFirstMonomial {k : ℕ} (d : (Fin (k + 2) × Bool) →₀ ℕ) :
    MvPolynomial (Fin (k + 1) × Bool) ℤ :=
  if d (0, false) = d ((0 : Fin (k + 1)).succ, false) ∧
      d (0, true) = d ((0 : Fin (k + 1)).succ, true) then
    monomial (tailExponents d) 1 else 0

/-- Select the chain Whitney monomials with equal first and second rank/nullity
data, and discard the first pair of exponents. -/
def chainWhitneyLowerLevel (k : ℕ) :
    MvPolynomial (Fin (k + 2) × Bool) ℤ →+ MvPolynomial (Fin (k + 1) × Bool) ℤ :=
  let L : (((Fin (k + 2) × Bool) →₀ ℕ) →₀ ℤ) →ₗ[ℤ] MvPolynomial (Fin (k + 1) × Bool) ℤ :=
    Finsupp.lsum ℤ fun d => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (repeatedFirstMonomial d)
  L.toAddMonoidHom.comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private theorem chainWhitneyLowerLevel_monomial (k : ℕ)
    (d : (Fin (k + 2) × Bool) →₀ ℕ) :
    chainWhitneyLowerLevel k (monomial d 1) = repeatedFirstMonomial d := by
  change Finsupp.lsum ℤ (fun d => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight
    (repeatedFirstMonomial d)) (Finsupp.single d (1 : ℤ)) = _
  rw [Finsupp.lsum_single]
  simp

private theorem repeatedFirstMonomial_weakChainExponents {α : Type*} [Fintype α] {k : ℕ}
    (M : Matroid α) (A : Fin (k + 2) → Finset α) (hA : Monotone A) :
    repeatedFirstMonomial (weakChainExponents M A) =
      if A 0 = A (0 : Fin (k + 1)).succ then
        monomial (weakChainExponents M (A ∘ Fin.succ)) 1 else 0 := by
  have ht : tailExponents (weakChainExponents M A) = weakChainExponents M (A ∘ Fin.succ) := by
    ext ⟨i, b⟩
    simp [tailExponents, weakChainExponents]
  have hsub : A 0 ⊆ A (0 : Fin (k + 1)).succ :=
    hA (Fin.zero_le _)
  let B := A (0 : Fin (k + 1)).succ
  have he :
      (M.eRank.toNat - matroidFinsetRank M (A 0) = M.eRank.toNat - matroidFinsetRank M B ∧
        (A 0).card - matroidFinsetRank M (A 0) = B.card - matroidFinsetRank M B) ↔ A 0 = B := by
    constructor
    · rintro ⟨hp, hq⟩
      have ha := matroidFinsetRank_le_rank M (A 0)
      have hb := matroidFinsetRank_le_rank M B
      have hca := matroidFinsetRank_le_card M (A 0)
      have hcb := matroidFinsetRank_le_card M B
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · rintro h
      rw [h]
      exact ⟨rfl, rfl⟩
  unfold repeatedFirstMonomial
  rw [ht]
  have hd : (weakChainExponents M A (0, false) =
        weakChainExponents M A ((0 : Fin (k + 1)).succ, false) ∧
      weakChainExponents M A (0, true) =
        weakChainExponents M A ((0 : Fin (k + 1)).succ, true)) ↔ A 0 = B := by
    simpa only [weakChainExponents, Finsupp.equivFunOnFinite_symm_apply_apply,
      Bool.false_eq_true, ite_false, ite_true] using he
  by_cases h : A 0 = B
  · rw [ite_eq_left (hd.mpr h), ite_eq_left h]
  · rw [ite_eq_right (h ∘ hd.mp), ite_eq_right h]

/-- Every weak chain one level lower corresponds to exactly one weak chain
whose first two sets coincide. -/
theorem chainWhitneyLowerLevel_apply {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    chainWhitneyLowerLevel k (matroidChainWhitney M (k + 2)) =
      matroidChainWhitney M (k + 1) := by
  simp only [matroidChainWhitney, weakChainMonomial, map_sum, chainWhitneyLowerLevel_monomial]
  have hterm (A : Fin (k + 2) → Finset α) (hA : A ∈ matroidWeakChains M (k + 2)) :
      repeatedFirstMonomial (weakChainExponents M A) =
        if A 0 = A (0 : Fin (k + 1)).succ then
          monomial (weakChainExponents M (A ∘ Fin.succ)) 1 else 0 :=
    repeatedFirstMonomial_weakChainExponents M A (Finset.mem_filter.mp hA).2.1
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  apply Finset.sum_bij (fun A _ => A ∘ Fin.succ)
  · intro A hA
    obtain ⟨hm, hg⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ hij =>
      hm (Fin.succ_le_succ_iff.mpr hij), fun i => hg i.succ⟩
  · intro A hA B hB h
    funext i
    refine Fin.cases ?_ (fun j => congrFun h j) i
    rw [(Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hB).2]
    exact congrFun h 0
  · intro A hA
    obtain ⟨hm, hg⟩ := (Finset.mem_filter.mp hA).2
    let B : Fin (k + 2) → Finset α := Fin.cases (A 0) A
    have hmono : Monotone B := by
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Fin.cases (fun _ => le_rfl) (fun j _ => hm (Fin.zero_le j)) j
      · refine Fin.cases (fun h => ?_) (fun j h => hm (Fin.succ_le_succ_iff.mp h)) j
        have h' : (i.succ : ℕ) ≤ 0 := h
        simp at h'
    exact ⟨B, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono,
        fun i => Fin.cases (hg 0) (fun j => hg j) i⟩, rfl⟩, rfl⟩
  · intro A _
    rfl

/-- Unshift the higher Tutte polynomial, select the repeated first sets, and
shift the remaining variables back. -/
def chainTutteLowerLevel (k : ℕ) :
    MvPolynomial (Fin (k + 2) × Bool) ℤ →+ MvPolynomial (Fin (k + 1) × Bool) ℤ :=
  (eval₂Hom C (fun x => X x - 1)).toAddMonoidHom.comp
    ((chainWhitneyLowerLevel k).comp (eval₂Hom C (fun x => X x + 1)).toAddMonoidHom)

theorem chainTutteLowerLevel_apply {α : Type*} [Fintype α] (M : Matroid α) (k : ℕ) :
    chainTutteLowerLevel k (matroidChainTutte M (k + 2)) =
      matroidChainTutte M (k + 1) := by
  let plus : MvPolynomial (Fin (k + 2) × Bool) ℤ →+* MvPolynomial (Fin (k + 2) × Bool) ℤ :=
    eval₂Hom C (fun x => X x + 1)
  let minus : MvPolynomial (Fin (k + 2) × Bool) ℤ →+* MvPolynomial (Fin (k + 2) × Bool) ℤ :=
    eval₂Hom C (fun x => X x - 1)
  have hc : plus.comp minus = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [plus, minus]
    · intro x
      simp [plus, minus]
  change eval₂Hom C (fun x => X x - 1)
    (chainWhitneyLowerLevel k ((plus.comp minus) (matroidChainWhitney M (k + 2)))) = _
  rw [hc, RingHom.id_apply, chainWhitneyLowerLevel_apply]
  rfl

/-- Equality at a higher level implies equality at every lower positive level. -/
theorem matroidChainTutte_eq_of_higher_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k)
    (h : matroidChainTutte M k = matroidChainTutte N k) :
    matroidChainTutte M j = matroidChainTutte N j := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k hle ih =>
    apply ih
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    simpa only [chainTutteLowerLevel_apply] using congrArg (chainTutteLowerLevel l) h

/-- Any positive level determines the ordinary Tutte polynomial. -/
theorem matroidTuttePolynomial_eq_of_chainTutte_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matroid α) (N : Matroid β) {k : ℕ} (hk : 0 < k)
    (h : matroidChainTutte M k = matroidChainTutte N k) :
    matroidTuttePolynomial M = matroidTuttePolynomial N := by
  rw [← matroidChainTutte_one_rename M, ← matroidChainTutte_one_rename N,
    matroidChainTutte_eq_of_higher_eq M N Nat.one_pos hk h]

theorem finiteMatroidChainTutte_eq_of_higher_eq {α β : Type*}
    (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite] {j k : ℕ}
    (hj : 0 < j) (hjk : j ≤ k) (h : finiteMatroidChainTutte M k = finiteMatroidChainTutte N k) :
    finiteMatroidChainTutte M j = finiteMatroidChainTutte N j := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  exact matroidChainTutte_eq_of_higher_eq _ _ hj hjk h

/-- Every level from the second onward determines the scale-two sphere count. -/
theorem finiteMatroidSphereCount_eq_of_chainTutte_eq {α β : Type}
    (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite]
    {k : ℕ} (hk : 2 ≤ k) (h : finiteMatroidChainTutte M k = finiteMatroidChainTutte N k) :
    finiteMatroidSphereCount M = finiteMatroidSphereCount N := by
  let : Fintype M.E := M.ground_finite.fintype
  let : Fintype N.E := N.ground_finite.fintype
  have he := finiteMatroidChainTutte_eq_of_higher_eq M N (by decide : 0 < 2) hk h
  apply finiteMatroidSphereCount_eq_of_secondChainTutte_eq M N
  rw [finiteMatroidSecondChainTutte, finiteMatroidSecondChainTutte,
    ← matroidChainTutte_two_rename, ← matroidChainTutte_two_rename]
  exact congrArg (rename (R := ℤ) matroidSecondChainVariable) he

/-- Level one already fails for two matroids on an eight-element ground. -/
theorem matroidSphereCount_not_determined_by_chainTutte_one :
    ∃ M N : Matroid (Fin 8), matroidChainTutte M 1 = matroidChainTutte N 1 ∧
      explicitGlobalSphereCount (matroidIndependenceFamily M) ≠
        explicitGlobalSphereCount (matroidIndependenceFamily N) := by
  obtain ⟨M, N, he, hs⟩ := matroidSphereCount_not_determined_by_tutte
  have hinj : Function.Injective (Prod.snd : Fin 1 × Bool → Bool) := by
    intro x y h
    exact Prod.ext (Subsingleton.elim _ _) h
  refine ⟨M, N, (rename_injective (R := ℤ) _ hinj) ?_, hs⟩
  simpa only [matroidChainTutte_one_rename] using he

/-- The diagonal coefficient `a₁^(r-j) a₂^(r-j)` in the second chain
Whitney polynomial counts independent sets of size `j`. -/
theorem matroidSecondChainWhitney_diagonal_coeff_eq_independentLayerCount
    {α : Type*} [Fintype α] (M : Matroid α) (j : ℕ) (hj : j ≤ M.eRank.toNat) :
    (matroidSecondChainWhitney M).coeff
        (Finsupp.single (false, false) (M.eRank.toNat - j) +
          Finsupp.single (true, false) (M.eRank.toNat - j)) =
      (matroidIndependentLayerCount M j : ℤ) := by
  let d : (Bool × Bool) →₀ ℕ := Finsupp.single (false, false) (M.eRank.toNat - j) +
    Finsupp.single (true, false) (M.eRank.toNat - j)
  have he (A B : Finset α) (hAB : A ⊆ B) :
      matroidChainExponents M A B = d ↔ A = B ∧ M.Indep (B : Set α) ∧ B.card = j := by
    constructor
    · intro h
      have hp := congrArg (fun e : (Bool × Bool) →₀ ℕ => e (false, false)) h
      have hq := congrArg (fun e : (Bool × Bool) →₀ ℕ => e (true, false)) h
      have hi := congrArg (fun e : (Bool × Bool) →₀ ℕ => e (false, true)) h
      have hj' := congrArg (fun e : (Bool × Bool) →₀ ℕ => e (true, true)) h
      simp [d, matroidChainExponents] at hp hq hi hj'
      have hra := matroidFinsetRank_le_rank M A
      have hrb := matroidFinsetRank_le_rank M B
      rw [matroidFinsetNullity_eq_zero_iff] at hi hj'
      have hcA := (matroidFinsetRank_eq_card_iff M A).mpr hi
      have hcB := (matroidFinsetRank_eq_card_iff M B).mpr hj'
      exact ⟨Finset.eq_of_subset_of_card_le hAB (by omega), hj', by omega⟩
    · rintro ⟨rfl, hi, hk⟩
      have hr := (matroidFinsetRank_eq_card_iff M A).mpr hi
      ext ⟨a, b⟩
      cases a <;> cases b <;> simp [d, matroidChainExponents, hr, hk]
  change (matroidSecondChainWhitney M).coeff d = _
  simp only [matroidSecondChainWhitney, coeff_sum, coeff_monomial]
  have hsum (B : Finset α) :
      (∑ A ∈ B.powerset, if matroidChainExponents M A B = d then (1 : ℤ) else 0) =
        if M.Indep (B : Set α) ∧ B.card = j then 1 else 0 := by
    calc
      _ = ∑ A ∈ B.powerset,
          if A = B ∧ M.Indep (B : Set α) ∧ B.card = j then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro A hA
        simp only [he A B (Finset.mem_powerset.mp hA)]
      _ = (if B = B ∧ M.Indep (B : Set α) ∧ B.card = j then (1 : ℤ) else 0) := by
        apply Finset.sum_eq_single_of_mem B (Finset.mem_powerset.mpr (by rfl))
        intro A _ hne
        simp [hne]
      _ = _ := by simp
  simp_rw [hsum]
  rw [← Finset.sum_filter, ← Nat.cast_one, ← Nat.cast_sum, ← Finset.card_eq_sum_ones]
  congr 2
  ext B
  simp only [Finset.mem_filter, Finset.mem_powerset, mem_matroidIndependentLayerFinsets]
  exact ⟨And.right, fun h => ⟨by simpa using h.1.subset_ground, h⟩⟩

end
end DaisyRips
