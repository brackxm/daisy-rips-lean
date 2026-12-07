/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.Shared.WeightedPairProfiles

open Finset
open scoped Classical Matroid
namespace DaisyRips
noncomputable section

def matroidClassTypeCount {α : Type*} [Fintype α] (N : Matroid α) (j : ℕ) : ℕ :=
  weightedTypeCount (matroidRankFlatFinsets N 1) (fun P => (matroidParallelClassOfFlat N P).card) j

/-- An actual line cap bounds the sum of any two distinct actual class masses. -/
theorem matroidClass_pair_mass_le_cap {α : Type*} [Fintype α] (N : Matroid α)
    (A : ℕ) (hcap : ∀ H∈matroidRankFlatFinsets N 2,matroidLineClassMass N H ≤ A)
    (P Q : Finset α) (hP : P∈matroidRankFlatFinsets N 1)
    (hQ : Q∈matroidRankFlatFinsets N 1) (hPQ : P≠Q) :
    (matroidParallelClassOfFlat N P).card+(matroidParallelClassOfFlat N Q).card ≤ A := by
  obtain ⟨H,hH,_⟩ := matroidDistinctRankOneFlats_unique_line N P Q hP hQ hPQ
  have hs : ({P,Q}:Finset (Finset α)) ⊆ matroidPointsOnLine N H := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_filter.mpr ⟨hP,hH.2.1⟩,Finset.mem_filter.mpr ⟨hQ,hH.2.2⟩⟩
  have he := Finset.sum_le_sum_of_subset hs (f := fun P => (matroidParallelClassOfFlat N P).card)
  have hf := hcap H hH.1
  have ht : (matroidParallelClassOfFlat N P).card+(matroidParallelClassOfFlat N Q).card ≤
      matroidLineClassMass N H := by simpa [hPQ,matroidLineClassMass,matroidPointsOnLine] using he
  exact ht.trans hf

theorem matroidRankThree_point_count_ge_two {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank=3) : 2 ≤ (matroidRankFlatFinsets N 1).card := by
  have hne := (matroidHyperplaneFinsets_nonempty_iff_rank_pos N).mpr (by simp [hr])
  rw [matroidHyperplaneFinsets_rank_three N hr] at hne
  obtain ⟨H,hH⟩ := hne
  exact (matroidPointsOnLine_card_ge_two N H hH).trans
    (Finset.card_le_card (matroidPointsOnLine_subset N H))

/-- Every dual class has a distinct partner. The mass of their line bounds
its size using the partner's positive mass. -/
theorem matroidRankThree_class_mass_lt_cap {α : Type*} [Fintype α] (N : Matroid α)
    (hr : N.eRank = 3) (A : ℕ)
    (hcap : ∀ H ∈ matroidRankFlatFinsets N 2, matroidLineClassMass N H ≤ A)
    (P : Finset α) (hP : P ∈ matroidRankFlatFinsets N 1) :
    (matroidParallelClassOfFlat N P).card < A := by
  obtain ⟨Q,hQ,hQP⟩ := Finset.exists_mem_ne (s := matroidRankFlatFinsets N 1)
    (by have h := matroidRankThree_point_count_ge_two N hr; omega) P
  have h := matroidClass_pair_mass_le_cap N A hcap P Q hP hQ hQP.symm
  have hQpos := matroidParallelClass_card_pos N Q hQ
  omega

theorem matroidCapFour_class_mass_bounds {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank=3)
    (hcap : ∀ H∈matroidRankFlatFinsets N 2,matroidLineClassMass N H ≤ 4) :
    ∀ P∈matroidRankFlatFinsets N 1, 1 ≤ (matroidParallelClassOfFlat N P).card ∧
      (matroidParallelClassOfFlat N P).card ≤ 3 := by
  intro P hP
  obtain ⟨Q,hQ,hQP⟩ := Finset.exists_mem_ne (s := matroidRankFlatFinsets N 1) (by have h:=matroidRankThree_point_count_ge_two N hr; omega) P
  have hpair := matroidClass_pair_mass_le_cap N 4 hcap P Q hP hQ hQP.symm
  have hp := matroidParallelClass_card_pos N P hP
  have hq := matroidParallelClass_card_pos N Q hQ
  exact ⟨hp,by omega⟩

/-- The cap-four class profile is derived from pair geometry: at most one
triple class, and if it occurs every other class is a singleton. -/
theorem matroidCapFour_class_profile {α : Type*} [Fintype α]
    (N : Matroid α) (hr : N.eRank=3)
    (hcap : ∀ H∈matroidRankFlatFinsets N 2,matroidLineClassMass N H ≤ 4) :
    matroidClassTypeCount N 3 ≤ 1 ∧
      (matroidClassTypeCount N 3=1 → matroidClassTypeCount N 2=0) ∧
      N.E.toFinset.card = N.loops.toFinset.card+matroidClassTypeCount N 1+
        2*matroidClassTypeCount N 2+3*matroidClassTypeCount N 3 := by
  have ht : ((matroidRankFlatFinsets N 1).filter (fun P => (matroidParallelClassOfFlat N P).card=3)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro P hP Q hQ
    obtain ⟨hP,hp⟩ := Finset.mem_filter.mp hP
    obtain ⟨hQ,hq⟩ := Finset.mem_filter.mp hQ
    by_contra he
    have h:=matroidClass_pair_mass_le_cap N 4 hcap P Q hP hQ he
    omega
  refine ⟨ht,?_,?_⟩
  · intro hc
    change ((matroidRankFlatFinsets N 1).filter (fun P => (matroidParallelClassOfFlat N P).card=3)).card=1 at hc
    obtain ⟨P,hP⟩ := Finset.card_eq_one.mp hc
    have hp : P∈(matroidRankFlatFinsets N 1).filter (fun P => (matroidParallelClassOfFlat N P).card=3) := by rw [hP]; simp
    obtain ⟨hP0,hp⟩ := Finset.mem_filter.mp hp
    change ((matroidRankFlatFinsets N 1).filter (fun Q => (matroidParallelClassOfFlat N Q).card=2)).card=0
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro Q hQ
    obtain ⟨hQ0,hq⟩ := Finset.mem_filter.mp hQ
    have he : P≠Q := by intro he; subst Q; omega
    have h:=matroidClass_pair_mass_le_cap N 4 hcap P Q hP0 hQ0 he
    omega
  · have hs:=finset_sum_three_types (matroidRankFlatFinsets N 1)
      (fun P => (matroidParallelClassOfFlat N P).card) (matroidCapFour_class_mass_bounds N hr hcap)
      (fun k => (k:ℚ))
    have hm:=matroidParallelClassSizeParts_sum N
    change (∑ P∈matroidRankFlatFinsets N 1,(matroidParallelClassOfFlat N P).card)=_ at hm
    have hground : N.loops.toFinset.card ≤ N.E.toFinset.card :=
      Finset.card_le_card (by intro x hx; exact Set.mem_toFinset.mpr (N.loops_subset_ground (Set.mem_toFinset.mp hx)))
    simp only [←Nat.cast_sum,Nat.cast_ofNat,Nat.cast_one,mul_one] at hs
    rw [hm,Nat.cast_sub hground] at hs
    exact_mod_cast (show (N.E.toFinset.card:ℚ)=(N.loops.toFinset.card:ℚ)+
      (matroidClassTypeCount N 1:ℚ)+2*(matroidClassTypeCount N 2:ℚ)+3*(matroidClassTypeCount N 3:ℚ) by dsimp only [matroidClassTypeCount]; linarith)

/-- Closed numerical pair baseline for the actual cap-four class profile. -/
def corankThreePairProfileValue (n ell p d t : ℕ) : ℚ :=
  let k := weightedPointPairValue n ell
  matroidBooleanBeta n-matroidFlatContribution n ell-
    ((p:ℚ)*matroidPointDifference n ell 1+(d:ℚ)*matroidPointDifference n ell 2+
      (t:ℚ)*matroidPointDifference n ell 3)+
    ((p:ℚ)*(p-1)/2*k 1 1+(d:ℚ)*(d-1)/2*k 2 2+(t:ℚ)*(t-1)/2*k 3 3+
      (p:ℚ)*d*k 1 2+(p:ℚ)*t*k 1 3+(d:ℚ)*t*k 2 3)

theorem matroidPairBaseline_cap_four_profile {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank=3)
    (hcap : ∀ H∈matroidRankFlatFinsets M✶ 2,matroidLineClassMass M✶ H ≤ 4) :
    matroidPairBaseline M = corankThreePairProfileValue M.E.toFinset.card M✶.loops.toFinset.card
      (matroidClassTypeCount M✶ 1) (matroidClassTypeCount M✶ 2) (matroidClassTypeCount M✶ 3) := by
  have hpos:=matroidCapFour_class_mass_bounds M✶ hr hcap
  rw [matroidPairBaseline,finset_sum_three_types _ _ hpos,weightedPairValue_sum_three_types _ _ _ _ hpos]
  rfl

end
end DaisyRips
