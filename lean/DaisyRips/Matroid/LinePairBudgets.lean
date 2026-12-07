/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.AdditiveFlatFormula

open Finset
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

/-- Actual rank-one flats contained in an actual or candidate flat. -/
def matroidPointsOnLine {α : Type*} [Fintype α] (N : Matroid α) (H : Finset α) :
    Finset (Finset α) := (matroidRankFlatFinsets N 1).filter (fun P => P ⊆ H)

theorem matroidPointsOnLine_subset {α : Type*} [Fintype α] (N : Matroid α) (H : Finset α) :
    matroidPointsOnLine N H ⊆ matroidRankFlatFinsets N 1 := Finset.filter_subset _ _

theorem matroidPointsOnLine_inter {α : Type*} [Fintype α] (N : Matroid α) (H : Finset α) :
    matroidRankFlatFinsets N 1 ∩ matroidPointsOnLine N H = matroidPointsOnLine N H :=
  Finset.inter_eq_right.mpr (matroidPointsOnLine_subset N H)

/-- Unordered pairs of selected actual class-points lying on a line. -/
def matroidSelectedLinePairs {α : Type*} [Fintype α] (N : Matroid α)
    (U : Finset (Finset α)) (H : Finset α) : Finset (Finset (Finset α)) :=
  (U ∩ matroidPointsOnLine N H).powersetCard 2

/-- The line of a genuine point pair is derived from matroid closure. -/
theorem matroidPointPair_unique_line {α : Type*} [Fintype α] (N : Matroid α)
    (T : Finset (Finset α)) (hT : T ∈ (matroidRankFlatFinsets N 1).powersetCard 2) :
    ∃! H : Finset α, H ∈ matroidRankFlatFinsets N 2 ∧
      T ∈ (matroidPointsOnLine N H).powersetCard 2 := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
  obtain ⟨P, Q, hPQ, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨H, hH, huniq⟩ := matroidDistinctRankOneFlats_unique_line N P Q
    (hsub (by simp)) (hsub (by simp)) hPQ
  have hmem (K : Finset α) :
      ({P, Q} : Finset (Finset α)) ∈ (matroidPointsOnLine N K).powersetCard 2 ↔
        P ⊆ K ∧ Q ⊆ K := by
    simp only [Finset.mem_powersetCard, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, matroidPointsOnLine, Finset.mem_filter]
    simp [hsub (by simp : P ∈ ({P, Q} : Finset (Finset α))),
      hsub (by simp : Q ∈ ({P, Q} : Finset (Finset α))), hPQ]
  refine ⟨H, ⟨hH.1, (hmem H).mpr hH.2⟩, ?_⟩
  intro K hK
  exact huniq K ⟨hK.1, (hmem K).mp hK.2⟩

theorem matroidSelectedLinePairs_pairwiseDisjoint {α : Type*} [Fintype α]
    (N : Matroid α) (U : Finset (Finset α)) :
    (↑(matroidRankFlatFinsets N 2) : Set (Finset α)).PairwiseDisjoint
      (matroidSelectedLinePairs N U) := by
  intro H hH K hK hHK
  apply Finset.disjoint_left.mpr
  intro T hTH hTK
  obtain ⟨hsubH, hcard⟩ := Finset.mem_powersetCard.mp hTH
  obtain ⟨hsubK, _⟩ := Finset.mem_powersetCard.mp hTK
  have hT : T ∈ (matroidRankFlatFinsets N 1).powersetCard 2 := by
    refine Finset.mem_powersetCard.mpr ⟨?_, hcard⟩
    intro P hP
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hsubH hP)).2).1
  obtain ⟨J, _, huniq⟩ := matroidPointPair_unique_line N T hT
  have he (F : Finset α) (hF : F ∈ matroidRankFlatFinsets N 2)
      (hs : T ⊆ U ∩ matroidPointsOnLine N F) : F = J :=
    huniq F ⟨hF, Finset.mem_powersetCard.mpr
      ⟨fun P hP => (Finset.mem_inter.mp (hs hP)).2, hcard⟩⟩
  exact hHK ((he H hH hsubH).trans (he K hK hsubK).symm)

/-- Every selected actual unordered point-pair occurs once, including proper grounds. -/
theorem matroidSelectedLinePairs_biUnion {α : Type*} [Fintype α] (N : Matroid α)
    (U : Finset (Finset α)) (hU : U ⊆ matroidRankFlatFinsets N 1) :
    (matroidRankFlatFinsets N 2).biUnion (matroidSelectedLinePairs N U) = U.powersetCard 2 := by
  ext T
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨H, _, hT⟩
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hT
    exact Finset.mem_powersetCard.mpr ⟨fun P hP => (Finset.mem_inter.mp (hs hP)).1, hc⟩
  · intro hT
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨H, hH, _⟩ := matroidPointPair_unique_line N T
      (Finset.mem_powersetCard.mpr ⟨hs.trans hU, hc⟩)
    refine ⟨H, hH.1, Finset.mem_powersetCard.mpr ⟨?_, hc⟩⟩
    intro P hP
    exact Finset.mem_inter.mpr ⟨hs hP, (Finset.mem_powersetCard.mp hH.2).1 hP⟩

/-- Exact weighted pair budget; no incidence counts are assumed. -/
theorem matroidSelectedLinePairs_sum {α : Type*} [Fintype α] (N : Matroid α)
    (U : Finset (Finset α)) (hU : U ⊆ matroidRankFlatFinsets N 1)
    {R : Type*} [AddCommMonoid R] (w : Finset (Finset α) → R) :
    (∑ H ∈ matroidRankFlatFinsets N 2, ∑ T ∈ matroidSelectedLinePairs N U H, w T) =
      ∑ T ∈ U.powersetCard 2, w T := by
  rw [← Finset.sum_biUnion (matroidSelectedLinePairs_pairwiseDisjoint N U),
    matroidSelectedLinePairs_biUnion N U hU]

theorem matroidSelectedLinePairs_card {α : Type*} [Fintype α] (N : Matroid α)
    (U : Finset (Finset α)) (hU : U ⊆ matroidRankFlatFinsets N 1) :
    (∑ H ∈ matroidRankFlatFinsets N 2,
      (U ∩ matroidPointsOnLine N H).card.choose 2) = U.card.choose 2 := by
  simpa only [matroidSelectedLinePairs, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_powersetCard, Nat.cast_id] using matroidSelectedLinePairs_sum N U hU (fun _ => (1 : ℕ))

/-- Discarding lines spends no more than the actual weighted pair resource. -/
theorem matroidSelectedLinePairs_weighted_budget {α : Type*} [Fintype α] (N : Matroid α)
    (U : Finset (Finset α)) (hU : U ⊆ matroidRankFlatFinsets N 1)
    (L : Finset (Finset α)) (hL : L ⊆ matroidRankFlatFinsets N 2)
    (w : Finset (Finset α) → ℚ) (hw : ∀ T ∈ U.powersetCard 2, 0 ≤ w T) :
    (∑ H ∈ L, ∑ T ∈ matroidSelectedLinePairs N U H, w T) ≤
      ∑ T ∈ U.powersetCard 2, w T := by
  rw [← matroidSelectedLinePairs_sum N U hU w]
  apply Finset.sum_le_sum_of_subset_of_nonneg hL
  intro H _ _
  apply Finset.sum_nonneg
  intro T hT
  obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hT
  exact hw T (Finset.mem_powersetCard.mpr
    ⟨fun P hP => (Finset.mem_inter.mp (hs hP)).1, hc⟩)

/-- A typed pair is oriented by its two disjoint types, hence counts an
unordered pair once rather than twice. -/
def matroidTypedLinePairs {α : Type*} [Fintype α] (N : Matroid α)
    (U V : Finset (Finset α)) (H : Finset α) : Finset (Finset α × Finset α) :=
  (U ∩ matroidPointsOnLine N H) ×ˢ (V ∩ matroidPointsOnLine N H)

theorem matroidTypedLinePairs_pairwiseDisjoint {α : Type*} [Fintype α]
    (N : Matroid α) (U V : Finset (Finset α)) (hUV : Disjoint U V) :
    (↑(matroidRankFlatFinsets N 2) : Set (Finset α)).PairwiseDisjoint
      (matroidTypedLinePairs N U V) := by
  intro H hH K hK hHK
  apply Finset.disjoint_left.mpr
  rintro ⟨P, Q⟩ hHpair hKpair
  obtain ⟨hPH, hQH⟩ := Finset.mem_product.mp hHpair
  obtain ⟨hPK, hQK⟩ := Finset.mem_product.mp hKpair
  obtain ⟨hPU, hPH⟩ := Finset.mem_inter.mp hPH
  obtain ⟨hQV, hQH⟩ := Finset.mem_inter.mp hQH
  obtain ⟨_, hPK⟩ := Finset.mem_inter.mp hPK
  obtain ⟨_, hQK⟩ := Finset.mem_inter.mp hQK
  obtain ⟨hP, hPH⟩ := Finset.mem_filter.mp hPH
  obtain ⟨hQ, hQH⟩ := Finset.mem_filter.mp hQH
  have hPQ : P ≠ Q := fun he => Finset.disjoint_left.mp hUV hPU (he ▸ hQV)
  obtain ⟨J, _, hu⟩ := matroidDistinctRankOneFlats_unique_line N P Q hP hQ hPQ
  exact hHK ((hu H ⟨hH, hPH, hQH⟩).trans
    (hu K ⟨hK, (Finset.mem_filter.mp hPK).2, (Finset.mem_filter.mp hQK).2⟩).symm)

theorem matroidTypedLinePairs_biUnion {α : Type*} [Fintype α] (N : Matroid α)
    (U V : Finset (Finset α)) (hU : U ⊆ matroidRankFlatFinsets N 1)
    (hV : V ⊆ matroidRankFlatFinsets N 1) (hUV : Disjoint U V) :
    (matroidRankFlatFinsets N 2).biUnion (matroidTypedLinePairs N U V) = U ×ˢ V := by
  ext T
  rcases T with ⟨P, Q⟩
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨H, _, hT⟩
    obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hT
    exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hP).1, (Finset.mem_inter.mp hQ).1⟩
  · intro hT
    obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hT
    have hPQ : P ≠ Q := fun he => Finset.disjoint_left.mp hUV hP (he ▸ hQ)
    obtain ⟨H, hH, _⟩ := matroidDistinctRankOneFlats_unique_line N P Q (hU hP) (hV hQ) hPQ
    refine ⟨H, hH.1, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_inter.mpr ⟨hP, Finset.mem_filter.mpr ⟨hU hP, hH.2.1⟩⟩
    · exact Finset.mem_inter.mpr ⟨hQ, Finset.mem_filter.mpr ⟨hV hQ, hH.2.2⟩⟩

theorem matroidTypedLinePairs_sum {α : Type*} [Fintype α] (N : Matroid α)
    (U V : Finset (Finset α)) (hU : U ⊆ matroidRankFlatFinsets N 1)
    (hV : V ⊆ matroidRankFlatFinsets N 1) (hUV : Disjoint U V)
    {R : Type*} [AddCommMonoid R] (w : Finset α × Finset α → R) :
    (∑ H ∈ matroidRankFlatFinsets N 2, ∑ T ∈ matroidTypedLinePairs N U V H, w T) =
      ∑ T ∈ U ×ˢ V, w T := by
  rw [← Finset.sum_biUnion (matroidTypedLinePairs_pairwiseDisjoint N U V hUV),
    matroidTypedLinePairs_biUnion N U V hU hV hUV]

theorem matroidTypedLinePairs_card {α : Type*} [Fintype α] (N : Matroid α)
    (U V : Finset (Finset α)) (hU : U ⊆ matroidRankFlatFinsets N 1)
    (hV : V ⊆ matroidRankFlatFinsets N 1) (hUV : Disjoint U V) :
    (∑ H ∈ matroidRankFlatFinsets N 2,
      (U ∩ matroidPointsOnLine N H).card * (V ∩ matroidPointsOnLine N H).card) =
      U.card * V.card := by
  simpa only [matroidTypedLinePairs, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_product, Nat.cast_id] using matroidTypedLinePairs_sum N U V hU hV hUV
      (fun _ => (1 : ℕ))

theorem matroidTypedLinePairs_budget {α : Type*} [Fintype α] (N : Matroid α)
    (U V : Finset (Finset α)) (hU : U ⊆ matroidRankFlatFinsets N 1)
    (hV : V ⊆ matroidRankFlatFinsets N 1) (hUV : Disjoint U V)
    (L : Finset (Finset α)) (hL : L ⊆ matroidRankFlatFinsets N 2) :
    (∑ H ∈ L, (U ∩ matroidPointsOnLine N H).card *
      (V ∩ matroidPointsOnLine N H).card) ≤ U.card * V.card := by
  rw [← matroidTypedLinePairs_card N U V hU hV hUV]
  exact Finset.sum_le_sum_of_subset hL

end
end DaisyRips
