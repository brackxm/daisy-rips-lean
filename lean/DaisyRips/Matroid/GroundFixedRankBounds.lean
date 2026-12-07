/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.FixedRankBounds
import DaisyRips.Matroid.GroundDeletionContraction

open Finset Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β

private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

/-- All pairs of ground elements are independent. Allowing repeated elements
also requires every singleton to be independent. -/
def matroidSimple {α : Type*} (M : Matroid α) : Prop :=
  ∀ a ∈ M.E, ∀ b ∈ M.E, M.Indep ({a, b} : Set α)

theorem matroidSimple_iff_loopless_and_indep_pairs {α : Type*} (M : Matroid α) :
    matroidSimple M ↔
      M.Loopless ∧ ∀ a ∈ M.E, ∀ b ∈ M.E, a ≠ b → M.Indep ({a, b} : Set α) := by
  constructor
  · intro h
    refine ⟨Matroid.loopless_iff_forall_isNonloop.mpr ?_, fun a ha b hb _ => h a ha b hb⟩
    intro a ha
    apply Matroid.indep_singleton.mp
    simpa using h a ha a ha
  · rintro ⟨h, hp⟩ a ha b hb
    by_cases hab : a = b
    · subst b
      simpa using (Matroid.loopless_iff_forall_isNonloop.mp h a ha).indep
    · exact hp a ha b hb hab

theorem matroidSimple_iff_smallSetsIndependent {α : Type*} [Fintype α] (M : Matroid α) :
    matroidSimple M ↔ matroidSmallSetsIndependent M 2 := by
  constructor
  · intro h I hI hcard
    have hg : (I : Set α) ⊆ M.E := by
      simpa only [Set.coe_toFinset] using
        (Finset.coe_subset.mpr hI : (I : Set α) ⊆ ↑M.E.toFinset)
    rcases (show I.card = 0 ∨ I.card = 1 ∨ I.card = 2 by omega) with hz | ho | ht
    · rw [Finset.card_eq_zero.mp hz, Finset.coe_empty]
      exact M.empty_indep
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp ho
      have ha := hg (by simp : a ∈ (↑({a} : Finset α) : Set α))
      simpa using h a ha a ha
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp ht
      have ha := hg (by simp : a ∈ (↑({a, b} : Finset α) : Set α))
      have hb := hg (by simp : b ∈ (↑({a, b} : Finset α) : Set α))
      simpa only [Finset.coe_insert, Finset.coe_singleton] using h a ha b hb
  · intro h a ha b hb
    have hsub : ({a, b} : Finset α) ⊆ M.E.toFinset :=
      Finset.insert_subset_iff.mpr ⟨Set.mem_toFinset.mpr ha,
        Finset.singleton_subset_iff.mpr (Set.mem_toFinset.mpr hb)⟩
    have hcard : ({a, b} : Finset α).card ≤ 2 := by
      by_cases hab : a = b <;> simp [hab]
    simpa only [Finset.coe_insert, Finset.coe_singleton] using h {a, b} hsub hcard

private theorem matroidSimple_groundRestriction {α : Type*} {M : Matroid α} (h : matroidSimple M) :
    matroidSimple (M.restrictSubtype M.E) := by
  intro a _ b _
  rw [Matroid.restrictSubtype_indep_iff, Set.image_insert_eq, Set.image_singleton]
  exact h a.val a.prop b.val b.prop

theorem matroidFixedGirthCandidate_simple (c d : ℕ) :
    matroidSimple (matroidFixedGirthCandidate c 2 d) :=
  (matroidSimple_iff_smallSetsIndependent _).mpr (matroidSmallSetsIndependent_fixedGirthCandidate c 2 d)

private abbrev groundRankOrder {α : Type*} (M : Matroid α) [Fintype M.E] : LinearOrder M.E :=
  LinearOrder.lift' (Fintype.equivFin M.E) (Fintype.equivFin M.E).injective

/-- The unrestricted lower bound and its equality cases use only the finite ground. -/
theorem finiteMatroidSphereCount_fixedRank_minimum {α : Type} (M : Matroid α) [M.Finite] :
    matroidBooleanBeta M.eRank.toNat ≤ (finiteMatroidSphereCount M : ℚ) ∧
      ((finiteMatroidSphereCount M : ℚ) = matroidBooleanBeta M.eRank.toNat ↔
        M.eRank.toNat < 3 ∨ Nonempty
          (MatroidGroundIso M (matroidFixedGirthCandidate M✶.eRank.toNat 0 M.eRank.toNat))) := by
  let : Fintype M.E := M.ground_finite.fintype
  let : LinearOrder M.E := groundRankOrder M
  let i := matroidGroundRestrictionIso M
  have h := matroidSphereCount_fixedRank_minimum (M.restrictSubtype M.E)
  dsimp only at h
  rw [matroidGroundRestriction_eRank, matroidGroundRestriction_dual_eRank,
    ← finiteMatroidSphereCount_eq_explicit, ← i.finiteMatroidSphereCount_eq] at h
  refine ⟨h.1, h.2.trans ?_⟩
  constructor
  · rintro (hr | hj)
    · exact Or.inl hr
    · exact Or.inr ⟨i.trans hj.some⟩
  · rintro (hr | hj)
    · exact Or.inl hr
    · exact Or.inr ⟨i.symm.trans hj.some⟩

theorem finiteMatroidSphereCount_eq_zero_of_rank_lt_three {α : Type} (M : Matroid α) [M.Finite]
    (hr : M.eRank.toNat < 3) : finiteMatroidSphereCount M = 0 := by
  let : Fintype M.E := M.ground_finite.fintype
  let : LinearOrder M.E := groundRankOrder M
  rw [(matroidGroundRestrictionIso M).finiteMatroidSphereCount_eq, finiteMatroidSphereCount_eq_explicit]
  exact matroidSphereCount_eq_zero_of_rank_lt_three _ (by rwa [matroidGroundRestriction_eRank])

/-- A rank-zero finite loopless matroid has empty ground. -/
theorem finiteMatroidLoopless_ground_eq_empty_of_rank_zero {α : Type*} (M : Matroid α) [M.Finite]
    (h : M.Loopless) (hr : M.eRank.toNat = 0) : M.E = ∅ := by
  have hfin : M.eRank ≠ ⊤ := (M.eRank_ne_top_iff).mpr inferInstance
  have hr' : M.eRank = 0 := by
    rw [← ENat.natCast_toNat hfin, hr, Nat.cast_zero]
  have hM := Matroid.eRank_eq_zero_iff.mp hr'
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hI := (Matroid.loopless_iff_forall_isNonloop.mp h a ha).indep
  rw [hM, Matroid.loopyOn_indep_iff] at hI
  exact Set.singleton_ne_empty a hI

theorem finiteMatroidSphereCount_loopless_minimum {α : Type} (M : Matroid α) [M.Finite]
    (h : M.Loopless) (hr : 1 ≤ M.eRank.toNat) :
    matroidLooplessMinimum M✶.eRank.toNat M.eRank.toNat ≤ (finiteMatroidSphereCount M : ℚ) := by
  let : Fintype M.E := M.ground_finite.fintype
  let : LinearOrder M.E := groundRankOrder M
  have hL : (M.restrictSubtype M.E).Loopless := by
    apply Matroid.loopless_iff_forall_isNonloop.mpr
    intro e _
    exact (matroidGroundRestriction_nonloop_iff M e).mpr
      (Matroid.loopless_iff_forall_isNonloop.mp h e.val e.prop)
  have hc := matroidSphereCount_loopless_minimum _ hL (by rwa [matroidGroundRestriction_eRank])
  rwa [matroidGroundRestriction_eRank, matroidGroundRestriction_dual_eRank,
    ← finiteMatroidSphereCount_eq_explicit,
    ← (matroidGroundRestrictionIso M).finiteMatroidSphereCount_eq] at hc

/-- The lower bound for simple finite matroids, with ground simplicity as the hypothesis. -/
theorem finiteMatroidSphereCount_simple_minimum {α : Type} (M : Matroid α) [M.Finite]
    (h : matroidSimple M) (hr : 2 ≤ M.eRank.toNat) :
    matroidSimpleMinimum M✶.eRank.toNat M.eRank.toNat ≤ (finiteMatroidSphereCount M : ℚ) := by
  let : Fintype M.E := M.ground_finite.fintype
  let : LinearOrder M.E := groundRankOrder M
  have hS := (matroidSimple_iff_smallSetsIndependent _).mp (matroidSimple_groundRestriction h)
  have hc := matroidSphereCount_simple_minimum _ hS (by rwa [matroidGroundRestriction_eRank])
  rwa [matroidGroundRestriction_eRank, matroidGroundRestriction_dual_eRank,
    ← finiteMatroidSphereCount_eq_explicit,
    ← (matroidGroundRestrictionIso M).finiteMatroidSphereCount_eq] at hc

/-- Passing between ambient types by an equivalence gives an isomorphism
on the actual matroid grounds. -/
def matroidGroundIso_mapEquiv {α β : Type*} (M : Matroid α) (e : α ≃ β) :
    MatroidGroundIso M (M.mapEquiv e) := by
  let f : M.E ≃ (M.mapEquiv e).E := e.image M.E
  apply MatroidGroundIso.ofIndepEquiv M (M.mapEquiv e) f
  intro I
  rw [Matroid.restrictSubtype_indep_iff, Matroid.restrictSubtype_indep_iff,
    Matroid.mapEquiv_indep_iff, Set.image_image]
  rw [Set.image_image]
  have hf : (fun x : M.E => e.symm (f x).val) = Subtype.val := by
    funext x
    exact e.symm_apply_apply x.val
  rw [hf]

private theorem matroidLoopless_mapEquiv {α β : Type*} {M : Matroid α} (h : M.Loopless) (e : α ≃ β) :
    (M.mapEquiv e).Loopless := by
  apply Matroid.loopless_iff_forall_isNonloop.mpr
  intro a ha
  apply Matroid.indep_singleton.mp
  rw [Matroid.mapEquiv_indep_iff, Set.image_singleton]
  have ha' : e.symm a ∈ M.E := by simpa using ha
  exact (Matroid.loopless_iff_forall_isNonloop.mp h (e.symm a) ha').indep

private theorem matroidSimple_mapEquiv {α β : Type*} {M : Matroid α} (h : matroidSimple M) (e : α ≃ β) :
    matroidSimple (M.mapEquiv e) := by
  intro a ha b hb
  rw [Matroid.mapEquiv_indep_iff, Set.image_insert_eq, Set.image_singleton]
  exact h (e.symm a) (by simpa using ha) (e.symm b) (by simpa using hb)

/-- The sphere counts of full-ground rank-r matroids on Fin n satisfying P. -/
def matroidFixedRankSphereValues (n r : ℕ) (P : Matroid (Fin n) → Prop) : Set ℚ :=
  {q | ∃ M : Matroid (Fin n), M.E = Set.univ ∧ M.eRank.toNat = r ∧ P M ∧
    (finiteMatroidSphereCount M : ℚ) = q}

/-- The uniform/free candidate on the labeled ground `Fin (c + p + d)`. -/
def matroidFixedGirthCandidateOnFin (c p d : ℕ) :
    Matroid (Fin (c + p + d)) :=
  (matroidFixedGirthCandidate c p d).mapEquiv finSumFinEquiv

theorem matroidFixedGirthCandidateOnFin_ground (c p d : ℕ) :
    (matroidFixedGirthCandidateOnFin c p d).E = Set.univ := by
  simp [matroidFixedGirthCandidateOnFin, matroidFixedGirthCandidate_ground]

theorem matroidFixedGirthCandidateOnFin_rank (c p d : ℕ) :
    (matroidFixedGirthCandidateOnFin c p d).eRank.toNat = p + d := by
  simp only [matroidFixedGirthCandidateOnFin, Matroid.mapEquiv_eq_map, Matroid.eRank_map,
    matroidFixedGirthCandidate_rank, ENat.toNat_natCast]

theorem matroidFixedGirthCandidateOnFin_sphereCount (c p d : ℕ) :
    finiteMatroidSphereCount (matroidFixedGirthCandidateOnFin c p d) =
      explicitGlobalSphereCount (matroidIndependenceFamily (matroidFixedGirthCandidate c p d)) := by
  rw [matroidFixedGirthCandidateOnFin, ← (matroidGroundIso_mapEquiv _ _).finiteMatroidSphereCount_eq,
    finiteMatroidSphereCount_eq_explicit]

private theorem fixedRankCorank {n r : ℕ} (M : Matroid (Fin n))
    (hE : M.E = Set.univ) (hr : M.eRank.toNat = r) : M✶.eRank.toNat = n - r := by
  have h := matroidRank_add_dual_rank M
  simp only [hE, Set.toFinset_univ, Finset.card_univ, Fintype.card_fin, hr] at h
  omega

/-- The Boolean bound is attained on a labeled ground of the prescribed size. -/
theorem matroidFixedRank_unrestricted_isLeast (c r : ℕ) :
    IsLeast (matroidFixedRankSphereValues (c + r) r (fun _ => True)) (matroidBooleanBeta r) := by
  constructor
  · refine ⟨matroidFixedGirthCandidateOnFin c 0 r, matroidFixedGirthCandidateOnFin_ground c 0 r, ?_, trivial, ?_⟩
    · simpa only [zero_add] using matroidFixedGirthCandidateOnFin_rank c 0 r
    · rw [matroidFixedGirthCandidateOnFin_sphereCount, matroidFixedGirthCandidate_unrestricted_value]
  · rintro q ⟨M, _, hr, _, rfl⟩
    simpa only [hr] using (finiteMatroidSphereCount_fixedRank_minimum M).1

/-- The loopless bound is attained at every positive rank and excess size. -/
theorem matroidFixedRank_loopless_isLeast (c d : ℕ) :
    IsLeast (matroidFixedRankSphereValues (c + 1 + d) (d + 1) Matroid.Loopless)
      (matroidLooplessMinimum c (d + 1)) := by
  constructor
  · refine ⟨matroidFixedGirthCandidateOnFin c 1 d, matroidFixedGirthCandidateOnFin_ground c 1 d, ?_, ?_, ?_⟩
    · rw [matroidFixedGirthCandidateOnFin_rank, add_comm]
    · exact matroidLoopless_mapEquiv (matroidFixedGirthCandidate_loopless c d) _
    · rw [matroidFixedGirthCandidateOnFin_sphereCount, matroidFixedGirthCandidate_loopless_value]
  · rintro q ⟨M, hE, hr, hL, rfl⟩
    have hc : M✶.eRank.toNat = c := (fixedRankCorank M hE hr).trans (by omega)
    have h := finiteMatroidSphereCount_loopless_minimum M hL (by omega)
    rwa [hr, hc] at h

/-- The simple bound is attained at every rank at least two and excess size. -/
theorem matroidFixedRank_simple_isLeast (c d : ℕ) :
    IsLeast (matroidFixedRankSphereValues (c + 2 + d) (d + 2) matroidSimple)
      (matroidSimpleMinimum c (d + 2)) := by
  constructor
  · refine ⟨matroidFixedGirthCandidateOnFin c 2 d, matroidFixedGirthCandidateOnFin_ground c 2 d, ?_, ?_, ?_⟩
    · rw [matroidFixedGirthCandidateOnFin_rank, add_comm]
    · exact matroidSimple_mapEquiv (matroidFixedGirthCandidate_simple c d) _
    · rw [matroidFixedGirthCandidateOnFin_sphereCount, matroidFixedGirthCandidate_simple_value]
  · rintro q ⟨M, hE, hr, hS, rfl⟩
    have hc : M✶.eRank.toNat = c := (fixedRankCorank M hE hr).trans (by omega)
    have h := finiteMatroidSphereCount_simple_minimum M hS (by omega)
    rwa [hr, hc] at h

/-- The simple minimum as a rank-truncated binomial sum. -/
theorem matroidSimpleMinimum_eq_rank_sum (c d : ℕ) :
    matroidSimpleMinimum c (d + 2) =
      ∑ k ∈ Finset.range (d + 2 + 1),
        ((d.choose k : ℚ) + ((c : ℚ) + 2) * (d.choose (k - 1) : ℚ) +
          ((c + 2).choose 2 : ℚ) * (d.choose (k - 2) : ℚ)) *
        ((k.choose 3 : ℚ) + ((k - 1).choose 3 : ℚ)) := by
  rw [matroidSimpleMinimum_eq_sum]
  let f (k : ℕ) : ℚ :=
    ((d.choose k : ℚ) +
      (if 1 ≤ k then ((c : ℚ) + 2) * (d.choose (k - 1) : ℚ) else 0) +
      (if 2 ≤ k then ((c + 2).choose 2 : ℚ) * (d.choose (k - 2) : ℚ) else 0)) *
    ((k.choose 3 : ℚ) + ((k - 1).choose 3 : ℚ))
  calc
    _ = ∑ k ∈ Finset.range (d + 2 + 1), f k := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
      intro k _ hk
      have hk' : d + 2 < k := by
        simp only [Finset.mem_range, not_lt] at hk
        omega
      simp only [f, Nat.choose_eq_zero_of_lt (by omega : d < k),
        Nat.choose_eq_zero_of_lt (by omega : d < k - 1),
        Nat.choose_eq_zero_of_lt (by omega : d < k - 2), Nat.cast_zero, mul_zero,
        ite_self, add_zero, zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : 2 ≤ k
      · simp only [f, ite_eq_left hk, ite_eq_left (by omega : 1 ≤ k)]
      · simp only [f, Nat.choose_eq_zero_of_lt (by omega : k < 3),
          Nat.choose_eq_zero_of_lt (by omega : k - 1 < 3), Nat.cast_zero, add_zero, mul_zero]

/-- All three sharp minima on the same labeled ground, with the exact gap
between the simple and loopless minima. -/
theorem matroidFixedRank_extremalHierarchy (n r : ℕ) (hr : 3 ≤ r) (hn : r ≤ n) :
    let c := n - r
    IsLeast (matroidFixedRankSphereValues n r (fun _ => True)) (matroidBooleanBeta r) ∧
    IsLeast (matroidFixedRankSphereValues n r Matroid.Loopless) (matroidLooplessMinimum c r) ∧
    IsLeast (matroidFixedRankSphereValues n r matroidSimple) (matroidSimpleMinimum c r) ∧
    matroidSimpleMinimum c r - matroidLooplessMinimum c r =
      (2 : ℚ)^r / 192 * c * ((c : ℚ)+1) * ((r : ℚ)-1) * ((r : ℚ)-2) * ((r : ℚ)+3) := by
  let c := n - r
  let d₁ := r - 1
  let d₂ := r - 2
  have hnr : c + r = n := Nat.sub_add_cancel hn
  have hr₁ : d₁ + 1 = r := Nat.sub_add_cancel (by omega)
  have hr₂ : d₂ + 2 = r := Nat.sub_add_cancel (by omega)
  have hn₁ : c + 1 + d₁ = n := by omega
  have hn₂ : c + 2 + d₂ = n := by omega
  have hu := matroidFixedRank_unrestricted_isLeast c r
  have hl := matroidFixedRank_loopless_isLeast c d₁
  have hs := matroidFixedRank_simple_isLeast c d₂
  rw [hnr] at hu
  rw [hn₁, hr₁] at hl
  rw [hn₂, hr₂] at hs
  exact ⟨hu, hl, hs, matroidSimpleMinimum_sub_loopless c r (by omega)⟩

open Polynomial in
/-- At each rank at least three, the sharp unrestricted minimum is constant
in the excess ground size, the loopless minimum is linear, and the simple
minimum is quadratic. The degrees are exact. -/
theorem matroidFixedRank_extremalHierarchy_polynomial (r : ℕ) (hr : 3 ≤ r) :
    ∃ (L S : Polynomial ℚ), L.natDegree = 1 ∧ S.natDegree = 2 ∧
      ∀ c : ℕ,
        IsLeast (matroidFixedRankSphereValues (c + r) r (fun _ => True)) (matroidBooleanBeta r) ∧
        IsLeast (matroidFixedRankSphereValues (c + r) r Matroid.Loopless) (L.eval (c : ℚ)) ∧
        IsLeast (matroidFixedRankSphereValues (c + r) r matroidSimple) (S.eval (c : ℚ)) := by
  let a := (2 : ℚ) ^ (r - 3) * (r.choose 3 : ℚ)
  let b := (2 : ℚ) ^ r * ((r : ℚ) - 1) * ((r : ℚ) - 2) / 192
  let L : Polynomial ℚ := C a * X + C (matroidBooleanBeta r)
  let S : Polynomial ℚ :=
    C (b * ((r : ℚ) + 3)) * X ^ 2 + C (b * (5 * (r : ℚ) + 3)) * X + C (matroidBooleanBeta r)
  have ha : 0 < a := by
    have hc : (0 : ℚ) < r.choose 3 := by exact_mod_cast Nat.choose_pos hr
    dsimp [a]
    positivity
  have hb : 0 < b * ((r : ℚ) + 3) := by
    have hrq : (3 : ℚ) ≤ r := by exact_mod_cast hr
    have h₁ : (0 : ℚ) < (r : ℚ) - 1 := by linarith
    have h₂ : (0 : ℚ) < (r : ℚ) - 2 := by linarith
    dsimp [b]
    positivity
  refine ⟨L, S, ?_, ?_, ?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · dsimp [L]
      compute_degree!
    · simpa [L, coeff_add, coeff_C_mul] using ha.ne'
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · dsimp [S]
      compute_degree!
    · dsimp [S]
      rw [coeff_C_mul, coeff_C_mul, coeff_X_pow,
        coeff_X_of_ne_one (by decide : (2 : ℕ) ≠ 1),
        coeff_C_of_ne_zero (by decide : (2 : ℕ) ≠ 0)]
      simpa only [ite_true, mul_one, mul_zero, add_zero] using hb.ne'
  · intro c
    have h := matroidFixedRank_extremalHierarchy (c + r) r hr (Nat.le_add_left r c)
    simp only [Nat.add_sub_cancel] at h
    have hL : L.eval (c : ℚ) = matroidLooplessMinimum c r := by
      simp only [L, a, eval_add, eval_mul, eval_C, eval_X, matroidLooplessMinimum]
      ring
    have hS : S.eval (c : ℚ) = matroidSimpleMinimum c r := by
      simp only [S, b, eval_add, eval_mul, eval_C, eval_X, eval_pow, matroidSimpleMinimum]
      ring
    exact ⟨h.1, hL.symm ▸ h.2.1, hS.symm ▸ h.2.2.1⟩

/-- All fixed-rank bounds apply to integral third homology of the actual
scale-two Rips realization. -/
theorem finiteMatroidScaleTwoRipsIntegralH3_finrank_fixedRank_bounds {α : Type}
    [DecidableEq α] (M : Matroid α) [M.Finite] :
    let r := M.eRank.toNat
    let c := M✶.eRank.toNat
    let b := (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ)
    (matroidBooleanBeta r ≤ b) ∧
    (b = matroidBooleanBeta r ↔
      r < 3 ∨ Nonempty (MatroidGroundIso M (matroidFixedGirthCandidate c 0 r))) ∧
    (r < 3 → b = 0) ∧
    (M.Loopless → 1 ≤ r → matroidLooplessMinimum c r ≤ b) ∧
    (matroidSimple M → 2 ≤ r → matroidSimpleMinimum c r ≤ b) := by
  dsimp only
  rw [finiteMatroidScaleTwoRipsIntegralH3_finrank]
  have h := finiteMatroidSphereCount_fixedRank_minimum M
  exact ⟨h.1, h.2, fun hr => by rw [finiteMatroidSphereCount_eq_zero_of_rank_lt_three M hr, Nat.cast_zero],
    finiteMatroidSphereCount_loopless_minimum M, finiteMatroidSphereCount_simple_minimum M⟩

end

end DaisyRips
