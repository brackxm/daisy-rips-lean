/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.NullityOne
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.Polynomial.Coeff

open Finset Set MvPolynomial
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The exponents record corank and nullity at both positions of a weak chain. -/
def matroidChainExponents {α : Type*} [Fintype α] (M : Matroid α) (A B : Finset α) :
    (Bool × Bool) →₀ ℕ :=
  Finsupp.single (false, false) (M.eRank.toNat - matroidFinsetRank M A) +
  Finsupp.single (false, true) (A.card - matroidFinsetRank M A) +
  Finsupp.single (true, false) (M.eRank.toNat - matroidFinsetRank M B) +
  Finsupp.single (true, true) (B.card - matroidFinsetRank M B)

private theorem chainExponents_size {α : Type*} [Fintype α] (M : Matroid α) (A B : Finset α) :
    M.eRank.toNat - matroidChainExponents M A B (false, false) +
        matroidChainExponents M A B (false, true) = A.card ∧
      M.eRank.toNat - matroidChainExponents M A B (true, false) +
        matroidChainExponents M A B (true, true) = B.card := by
  have ha := matroidFinsetRank_le_rank M A
  have hb := matroidFinsetRank_le_rank M B
  have hac := matroidFinsetRank_le_card M A
  have hbc := matroidFinsetRank_le_card M B
  simp [matroidChainExponents]
  omega

/-- The second chain Whitney polynomial, summed over actual weak chains. -/
def matroidSecondChainWhitney {α : Type*} [Fintype α] (M : Matroid α) :
    MvPolynomial (Bool × Bool) ℤ :=
  ∑ B ∈ M.E.toFinset.powerset, ∑ A ∈ B.powerset,
    monomial (matroidChainExponents M A B) 1

/-- The second chain Tutte polynomial replaces each Whitney variable by
the corresponding Tutte variable minus one. -/
def matroidSecondChainTutte {α : Type*} [Fintype α] (M : Matroid α) :
    MvPolynomial (Bool × Bool) ℤ :=
  eval₂Hom C (fun x => X x - 1) (matroidSecondChainWhitney M)

theorem matroidSecondChainWhitney_of_Tutte {α : Type*} [Fintype α] (M : Matroid α) :
    eval₂Hom C (fun x => X x + 1) (matroidSecondChainTutte M) = matroidSecondChainWhitney M := by
  let plus : MvPolynomial (Bool × Bool) ℤ →+* MvPolynomial (Bool × Bool) ℤ :=
    eval₂Hom C (fun x => X x + 1)
  let minus : MvPolynomial (Bool × Bool) ℤ →+* MvPolynomial (Bool × Bool) ℤ :=
    eval₂Hom C (fun x => X x - 1)
  have h : plus.comp minus = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [plus, minus]
    · intro x
      simp [plus, minus]
  exact DFunLike.congr_fun h (matroidSecondChainWhitney M)

private theorem matroidSecondChainWhitney_rank_le
    {α β : Type*} [Fintype α] [Fintype β] (P : Matroid α) (Q : Matroid β)
    (he : matroidSecondChainWhitney P = matroidSecondChainWhitney Q) :
    P.eRank.toNat ≤ Q.eRank.toNat := by
  let d := matroidChainExponents P ∅ ∅
  have hp : d (true, false) = P.eRank.toNat := by
    simp [d, matroidChainExponents, matroidFinsetRank]
  have hP : (matroidSecondChainWhitney P).coeff d > 0 := by
    simp only [matroidSecondChainWhitney, MvPolynomial.coeff_sum, coeff_monomial]
    apply Finset.sum_pos'
    · intro B _
      exact Finset.sum_nonneg fun A _ => by split <;> norm_num
    · refine ⟨∅, by simp, ?_⟩
      simp only [Finset.powerset_empty, Finset.sum_singleton, d, ite_true, zero_lt_one]
  by_contra! hlt
  have hQ : (matroidSecondChainWhitney Q).coeff d = 0 := by
    simp only [matroidSecondChainWhitney, MvPolynomial.coeff_sum, coeff_monomial]
    refine Finset.sum_eq_zero fun B _ => Finset.sum_eq_zero fun A _ => ?_
    apply ite_eq_right
    intro hm
    have heq := congrArg (fun v : (Bool × Bool) →₀ ℕ => v (true, false)) hm
    simp [matroidChainExponents, hp] at heq
    omega
  rw [he, hQ] at hP
  exact (lt_irrefl _ hP)

private def weightedChainCoefficients (f : ((Bool × Bool) →₀ ℕ) → ℤ) :
    MvPolynomial (Bool × Bool) ℤ →+ ℤ :=
  let L : (((Bool × Bool) →₀ ℕ) →₀ ℤ) →ₗ[ℤ] ℤ :=
    Finsupp.lsum ℤ fun v => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (f v)
  L.toAddMonoidHom.comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private theorem weightedChainCoefficients_apply {α : Type*} [Fintype α] (M : Matroid α)
    (f : ((Bool × Bool) →₀ ℕ) → ℤ) :
    weightedChainCoefficients f (matroidSecondChainWhitney M) =
      ∑ B ∈ M.E.toFinset.powerset, ∑ A ∈ B.powerset, f (matroidChainExponents M A B) := by
  simp only [matroidSecondChainWhitney, map_sum]
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro A _
  change Finsupp.lsum ℤ (fun v => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (f v))
    (Finsupp.single (matroidChainExponents M A B) (1 : ℤ)) = _
  rw [Finsupp.lsum_single]
  simp

private def chainSetSize (r : ℕ) (d : (Bool × Bool) →₀ ℕ) (b : Bool) : ℕ :=
  r - d (b, false) + d (b, true)

private def faceChainWeight (r : ℕ) (d : (Bool × Bool) →₀ ℕ) : ℤ :=
  let k := chainSetSize r d true
  if d (true, true) = 0 ∧ chainSetSize r d false = k
    then (k.choose 3 : ℤ) + ((k-1).choose 3 : ℤ) else 0

private theorem faceChainWeight_sum {α : Type*} [Fintype α] [LinearOrder α] (M : Matroid α) :
    weightedChainCoefficients (faceChainWeight M.eRank.toNat) (matroidSecondChainWhitney M) =
      (faceSizeSphereCount (matroidIndependenceFamily M) : ℤ) := by
  rw [weightedChainCoefficients_apply]
  have h (B : Finset α) :
      (∑ A ∈ B.powerset, faceChainWeight M.eRank.toNat (matroidChainExponents M A B)) =
        if M.Indep (B : Set α)
          then (B.card.choose 3 : ℤ) + ((B.card-1).choose 3 : ℤ) else 0 := by
    have hW (A : Finset α) :
        faceChainWeight M.eRank.toNat (matroidChainExponents M A B) =
        if M.Indep (B : Set α) ∧ A.card = B.card
          then (B.card.choose 3 : ℤ) + ((B.card-1).choose 3 : ℤ) else 0 := by
      have hs := chainExponents_size M A B
      simp only [faceChainWeight, chainSetSize, hs.1, hs.2]
      simp [matroidChainExponents, matroidFinsetNullity_eq_zero_iff]
    simp_rw [hW]
    rw [Finset.sum_eq_single B]
    · simp
    · intro A ha hne
      have hsub := Finset.mem_powerset.mp ha
      have hne' : A.card ≠ B.card := fun he => hne
        (Finset.eq_of_subset_of_card_le hsub he.ge)
      simp [hne']
    · simp
  simp_rw [h]
  rw [← Finset.sum_filter]
  have he : (M.E.toFinset.powerset.filter (fun B : Finset α => M.Indep (B : Set α))) =
      (matroidIndependenceFamily M).toFinset := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Set.mem_toFinset,
      mem_matroidIndependenceFamily]
    exact ⟨And.right, fun hi => ⟨by simpa using hi.subset_ground, hi⟩⟩
  rw [he, faceSizeSphereCount]
  push_cast
  rfl

private theorem alternatingPowers {α : Type*} (L : Finset α) (m : ℕ) :
    (∑ D ∈ L.powerset,
      (-Polynomial.X : Polynomial ℤ)^D.card * (1+Polynomial.X)^(m+L.card-D.card)) =
      (1+Polynomial.X)^m := by
  induction L using Finset.induction generalizing m with
  | empty => simp
  | @insert e L he ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h₀ : (∑ D ∈ L.powerset, (-Polynomial.X : Polynomial ℤ)^D.card *
              (1+Polynomial.X)^(m+(insert e L).card-D.card)) = (1+Polynomial.X)^(m+1) := by
          rw [← ih (m+1)]
          apply Finset.sum_congr rfl
          intro D _
          rw [Finset.card_insert_of_notMem he, show m+(L.card+1)=(m+1)+L.card by omega]
        have h₁ : (∑ D ∈ L.powerset, (-Polynomial.X : Polynomial ℤ)^(insert e D).card *
              (1+Polynomial.X)^(m+(insert e L).card-(insert e D).card)) =
              (-(Polynomial.X : Polynomial ℤ)) * (1+Polynomial.X)^m := by
          rw [← ih m, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro D hD
          rw [Finset.card_insert_of_notMem he,
            Finset.card_insert_of_notMem (fun hm => he (Finset.mem_powerset.mp hD hm)),
            show m+(L.card+1)-(D.card+1)=m+L.card-D.card by omega, pow_succ]
          ring
        rw [h₀, h₁, pow_succ]
        ring
      · intro A ha B hb hEq
        have hA : e ∉ A := fun hm => he (Finset.mem_powerset.mp ha hm)
        have hB : e ∉ B := fun hm => he (Finset.mem_powerset.mp hb hm)
        simpa only [Finset.erase_insert hA, Finset.erase_insert hB] using
          congrArg (fun S : Finset α => S.erase e) hEq
    · apply Finset.disjoint_left.mpr
      intro A ha hm
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hm
      exact he (Finset.mem_powerset.mp ha (Finset.mem_insert_self _ _))

/-- The recoverable coefficient weight for the nullity-one slice. -/
def matroidNullityOnePairWeight (m j : ℕ) : ℤ :=
  (((-Polynomial.X : Polynomial ℤ)^j) * (1+Polynomial.X)^(m-1-j)).coeff 3

private theorem circuitChainWeight_sum_aux {α : Type*} [Fintype α]
    (M : Matroid α) {B : Finset α} (hB : B ∈ matroidNullityOneFinsets M) :
    (∑ A ∈ B.powerset.filter (fun A => A ∈ matroidNullityOneFinsets M),
      matroidNullityOnePairWeight B.card (B.card-A.card)) =
        (((matroidNullityOneCircuit M B).card-1).choose 3 : ℤ) := by
  let C := matroidNullityOneCircuit M B
  have hc : C ⊆ B := (matroidNullityOneCircuit_spec M hB).1
  have hC : M.IsCircuit (C : Set α) := (matroidNullityOneCircuit_spec M hB).2
  have hne : 1 ≤ C.card := Finset.card_pos.mpr (by simpa using hC.nonempty)
  have hcard : C.card-1 + (B \ C).card = B.card-1 := by
    rw [Finset.card_sdiff_of_subset hc]
    have := Finset.card_le_card hc
    omega
  have hsum :
      (∑ A ∈ B.powerset.filter (fun A => A ∈ matroidNullityOneFinsets M),
        matroidNullityOnePairWeight B.card (B.card-A.card)) =
      ∑ D ∈ (B \ C).powerset, matroidNullityOnePairWeight B.card D.card := by
    apply Finset.sum_bij (fun A _ => B \ A)
    · intro A hA
      obtain ⟨hAB, hn⟩ := Finset.mem_filter.mp hA
      have hCA := (matroidNullityOne_subset_iff M hB (Finset.mem_powerset.mp hAB) hc hC).mp hn
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (by rfl) hCA)
    · intro A hA D hD he
      have hAs := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hDs := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
      simpa [Finset.sdiff_sdiff_eq_self hAs, Finset.sdiff_sdiff_eq_self hDs] using
        congrArg (fun S => B \ S) he
    · intro D hD
      have hDs := Finset.mem_powerset.mp hD
      have hDB := hDs.trans Finset.sdiff_subset
      have hCB : C ⊆ B \ D := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hc hx, fun hm => (Finset.mem_sdiff.mp (hDs hm)).2 hx⟩
      refine ⟨B \ D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
        (matroidNullityOne_subset_iff M hB Finset.sdiff_subset hc hC).mpr hCB⟩, ?_⟩
      exact Finset.sdiff_sdiff_eq_self hDB
    · intro A hA
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)]
  rw [hsum]
  have ha := congrArg (fun p : Polynomial ℤ => p.coeff 3)
    (alternatingPowers (B \ C) (C.card-1))
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_one_add_X_pow, hcard,
    matroidNullityOnePairWeight] using ha

private def circuitChainWeight (r : ℕ) (d : (Bool × Bool) →₀ ℕ) : ℤ :=
  let m := chainSetSize r d true
  if d (false, true) = 1 ∧ d (true, true) = 1
    then matroidNullityOnePairWeight m (m-chainSetSize r d false) else 0

private theorem circuitChainWeight_sum {α : Type*} [Fintype α] (M : Matroid α) :
    weightedChainCoefficients (circuitChainWeight M.eRank.toNat) (matroidSecondChainWhitney M) =
      ∑ B ∈ matroidNullityOneFinsets M, ((((matroidNullityOneCircuit M B).card-1).choose 3 : ℕ) : ℤ) := by
  rw [weightedChainCoefficients_apply]
  have h (B : Finset α) (hBE : B ∈ M.E.toFinset.powerset) :
      (∑ A ∈ B.powerset, circuitChainWeight M.eRank.toNat (matroidChainExponents M A B)) =
        if B ∈ matroidNullityOneFinsets M then
          ((((matroidNullityOneCircuit M B).card-1).choose 3 : ℕ) : ℤ) else 0 := by
    have hw (A : Finset α) (hAB : A ∈ B.powerset) :
        circuitChainWeight M.eRank.toNat (matroidChainExponents M A B) =
        if A ∈ matroidNullityOneFinsets M ∧ B ∈ matroidNullityOneFinsets M
          then matroidNullityOnePairWeight B.card (B.card-A.card) else 0 := by
      have hs := chainExponents_size M A B
      have hbe := Finset.mem_powerset.mp hBE
      have hae := (Finset.mem_powerset.mp hAB).trans hbe
      simp only [circuitChainWeight, chainSetSize, hs.1, hs.2]
      simp [matroidChainExponents, mem_matroidNullityOneFinsets, hbe, hae]
    rw [Finset.sum_congr rfl hw]
    by_cases hB : B ∈ matroidNullityOneFinsets M
    · simp only [hB, and_true, ite_true]
      rw [← Finset.sum_filter]
      exact circuitChainWeight_sum_aux M hB
    · simp [hB]
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext B
    simp [mem_matroidNullityOneFinsets]
  · intros
    rfl

/-- Equality of the genuine second chain Tutte polynomials forces equality
of the Rips sphere counts. This holds across finite ambient ground types. -/
theorem matroidSphereCount_eq_of_secondChainTutte_eq
    {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
    (M : Matroid α) (N : Matroid β)
    (h : matroidSecondChainTutte M = matroidSecondChainTutte N) :
    explicitGlobalSphereCount (matroidIndependenceFamily M) =
      explicitGlobalSphereCount (matroidIndependenceFamily N) := by
  have hw : matroidSecondChainWhitney M = matroidSecondChainWhitney N := by
    rw [← matroidSecondChainWhitney_of_Tutte M, ← matroidSecondChainWhitney_of_Tutte N, h]
  have hr := (matroidSecondChainWhitney_rank_le M N hw).antisymm
    (matroidSecondChainWhitney_rank_le N M hw.symm)
  have hf := congrArg (weightedChainCoefficients (faceChainWeight M.eRank.toNat)) hw
  have hc := congrArg (weightedChainCoefficients (circuitChainWeight M.eRank.toNat)) hw
  rw [faceChainWeight_sum M, hr, faceChainWeight_sum N] at hf
  rw [circuitChainWeight_sum M, hr, circuitChainWeight_sum N] at hc
  rw [matroidSphereCount_eq_nullityOneSum, matroidSphereCount_eq_nullityOneSum]
  exact_mod_cast congrArg₂ (· + ·) hf hc

/-- The integral third homology rank is likewise determined by the second
chain Tutte polynomial. -/
theorem matroidScaleTwoRipsIntegralH3_finrank_eq_of_secondChainTutte_eq
    {α β : Type} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
    (M : Matroid α) (N : Matroid β)
    (h : matroidSecondChainTutte M = matroidSecondChainTutte N) :
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) =
    Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily N)))) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
      (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed N)
      (matroidIndependenceFamily_nonempty N)]
  exact matroidSphereCount_eq_of_secondChainTutte_eq M N h

end

end DaisyRips
