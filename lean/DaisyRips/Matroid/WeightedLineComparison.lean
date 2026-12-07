/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.Shared.WeightedLineCapFour

open Finset
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

def matroidSingletonPoints {α : Type*} [Fintype α] (N : Matroid α) : Finset (Finset α) :=
  (matroidRankFlatFinsets N 1).filter (fun P => (matroidParallelClassOfFlat N P).card = 1)

def matroidDoublePoints {α : Type*} [Fintype α] (N : Matroid α) : Finset (Finset α) :=
  (matroidRankFlatFinsets N 1).filter (fun P => (matroidParallelClassOfFlat N P).card = 2)

theorem matroidSingletonPoints_subset {α : Type*} [Fintype α] (N : Matroid α) :
    matroidSingletonPoints N ⊆ matroidRankFlatFinsets N 1 := Finset.filter_subset _ _

theorem matroidDoublePoints_subset {α : Type*} [Fintype α] (N : Matroid α) :
    matroidDoublePoints N ⊆ matroidRankFlatFinsets N 1 := Finset.filter_subset _ _

theorem matroidSingletonDoublePoints_disjoint {α : Type*} [Fintype α] (N : Matroid α) :
    Disjoint (matroidSingletonPoints N) (matroidDoublePoints N) := by
  apply Finset.disjoint_left.mpr
  intro P hP hQ
  have hp := (Finset.mem_filter.mp hP).2
  have hq := (Finset.mem_filter.mp hQ).2
  omega

theorem matroidSingletonPoints_onLine {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) :
    weightedSingletonCount (matroidPointsOnLine N H) (fun P => (matroidParallelClassOfFlat N P).card) =
      (matroidSingletonPoints N ∩ matroidPointsOnLine N H).card := by
  unfold weightedSingletonCount
  congr 1
  ext P
  simp only [matroidPointsOnLine,matroidSingletonPoints,Finset.mem_filter,Finset.mem_inter]
  tauto

theorem matroidDoublePoints_onLine {α : Type*} [Fintype α]
    (N : Matroid α) (H : Finset α) :
    weightedDoubleCount (matroidPointsOnLine N H) (fun P => (matroidParallelClassOfFlat N P).card) =
      (matroidDoublePoints N ∩ matroidPointsOnLine N H).card := by
  unfold weightedDoubleCount
  congr 1
  ext P
  simp only [matroidPointsOnLine,matroidDoublePoints,Finset.mem_filter,Finset.mem_inter]
  tauto

/-- Exact singleton-pair resource on actual lines. -/
theorem matroidSingletonLinePairs_budget {α : Type*} [Fintype α] (N : Matroid α) :
    (∑ H ∈ matroidRankFlatFinsets N 2,
      (weightedSingletonCount (matroidPointsOnLine N H)
        (fun P => (matroidParallelClassOfFlat N P).card)).choose 2) =
      (matroidSingletonPoints N).card.choose 2 := by
  simp_rw [matroidSingletonPoints_onLine]
  exact matroidSelectedLinePairs_card N (matroidSingletonPoints N) (matroidSingletonPoints_subset N)

/-- Exact mixed singleton/double resource; the two types orient each
unordered mixed pair uniquely. -/
theorem matroidMixedLinePairs_budget {α : Type*} [Fintype α] (N : Matroid α) :
    (∑ H ∈ matroidRankFlatFinsets N 2,
      weightedSingletonCount (matroidPointsOnLine N H)
        (fun P => (matroidParallelClassOfFlat N P).card) *
      weightedDoubleCount (matroidPointsOnLine N H)
        (fun P => (matroidParallelClassOfFlat N P).card)) =
      (matroidSingletonPoints N).card * (matroidDoublePoints N).card := by
  simp_rw [matroidSingletonPoints_onLine,matroidDoublePoints_onLine]
  exact matroidTypedLinePairs_card N (matroidSingletonPoints N) (matroidDoublePoints N)
    (matroidSingletonPoints_subset N) (matroidDoublePoints_subset N)
    (matroidSingletonDoublePoints_disjoint N)

/-- Two genuine pair-budget lower bounds and decrease from the explicit
pair baseline. Neither an incidence inequality nor a cost sign is supplied. -/
theorem matroidSphereCount_dual_rank_three_cap_four_comparisons {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3)
    (hn : M✶.loops.toFinset.card + 8 ≤ M.E.toFinset.card)
    (hcap : ∀ H ∈ matroidRankFlatFinsets M✶ 2, matroidLineClassMass M✶ H ≤ 4) :
    let c := weightedLineDelta1111 M.E.toFinset.card M✶.loops.toFinset.card
    let q := c - 6*weightedLineDelta211 M.E.toFinset.card M✶.loops.toFinset.card
    let p := (matroidSingletonPoints M✶).card
    let d := (matroidDoublePoints M✶).card
    let b := (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ)
    matroidPairBaseline M + c/6*(p.choose 2:ℚ) - q/12*(p:ℚ)*d ≤ b ∧
      matroidPairBaseline M + (c-q)/6*(p.choose 2:ℚ) ≤ b ∧
      b ≤ matroidPairBaseline M ∧
      ((∃ H ∈ matroidRankFlatFinsets M✶ 2, 3 ≤ (matroidPointsOnLine M✶ H).card) →
        b < matroidPairBaseline M) := by
  classical
  dsimp only
  let delta := fun H => matroidWeightedLineDelta M.E.toFinset.card M✶.loops.toFinset.card
    (matroidPointsOnLine M✶ H) (fun P => (matroidParallelClassOfFlat M✶ P).card)
  let p := fun H => weightedSingletonCount (matroidPointsOnLine M✶ H)
    (fun P => (matroidParallelClassOfFlat M✶ P).card)
  let d := fun H => weightedDoubleCount (matroidPointsOnLine M✶ H)
    (fun P => (matroidParallelClassOfFlat M✶ P).card)
  let c := weightedLineDelta1111 M.E.toFinset.card M✶.loops.toFinset.card
  let q := c - 6*weightedLineDelta211 M.E.toFinset.card M✶.loops.toFinset.card
  have hlocal H (hH : H ∈ matroidRankFlatFinsets M✶ 2) :
      delta H ≤ 0 ∧ (3 ≤ (matroidPointsOnLine M✶ H).card → delta H < 0) ∧
      c/6*((p H).choose 2:ℚ) - q/12*(p H:ℚ)*d H ≤ delta H ∧
      (c-q)/6*((p H).choose 2:ℚ) ≤ delta H :=
    weightedLineCapFour_local_comparisons _ _ _ _ hn
      (fun P hP => matroidParallelClass_card_pos M✶ P (matroidPointsOnLine_subset M✶ H hP))
      (matroidPointsOnLine_card_ge_two M✶ H hH) (hcap H hH)
  have hs1 := Finset.sum_le_sum (fun H hH => (hlocal H hH).2.2.1)
  have hs2 := Finset.sum_le_sum (fun H hH => (hlocal H hH).2.2.2)
  have hb1 : (∑ H ∈ matroidRankFlatFinsets M✶ 2,
      (c/6*((p H).choose 2:ℚ) - q/12*(p H:ℚ)*d H)) =
      c/6*((matroidSingletonPoints M✶).card.choose 2:ℚ) -
        q/12*((matroidSingletonPoints M✶).card:ℚ)*(matroidDoublePoints M✶).card := by
    simp only [Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hdiag := congrArg (fun x : ℕ => (x:ℚ)) (matroidSingletonLinePairs_budget M✶)
    have hmix := congrArg (fun x : ℕ => (x:ℚ)) (matroidMixedLinePairs_budget M✶)
    simp only [Nat.cast_sum,Nat.cast_mul] at hdiag hmix
    change (∑ H ∈ matroidRankFlatFinsets M✶ 2, ((p H).choose 2:ℚ)) = _ at hdiag
    change (∑ H ∈ matroidRankFlatFinsets M✶ 2, (p H:ℚ)*(d H:ℚ)) = _ at hmix
    rw [hdiag,hmix]
  have hb2 : (∑ H ∈ matroidRankFlatFinsets M✶ 2, (c-q)/6*((p H).choose 2:ℚ)) =
      (c-q)/6*((matroidSingletonPoints M✶).card.choose 2:ℚ) := by
    rw [← Finset.mul_sum]
    congr 1
    exact_mod_cast matroidSingletonLinePairs_budget M✶
  rw [hb1] at hs1
  rw [hb2] at hs2
  have hnonpos : (∑ H ∈ matroidRankFlatFinsets M✶ 2, delta H) ≤ 0 :=
    Finset.sum_nonpos (fun H hH => (hlocal H hH).1)
  have he := matroidSphereCount_dual_rank_three_weighted_line_replacement M hr
  change (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) =
    matroidPairBaseline M + ∑ H ∈ matroidRankFlatFinsets M✶ 2, delta H at he
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rintro ⟨H,hH,hLong⟩
  have hstrict := Finset.sum_lt_sum (fun K hK => (hlocal K hK).1)
    ⟨H,hH,(hlocal H hH).2.1 hLong⟩
  simp only [Finset.sum_const_zero] at hstrict
  linarith

/-- Actual girth at cap four supplies both the nonloop-mass range and the
line cap; neither is supplied as a target statistic. -/
theorem matroidDualRankThree_cap_four_of_girth {α : Type*} [Fintype α]
    (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ) (hg : 4 ≤ g)
    (hn : M.E.toFinset.card = M✶.loops.toFinset.card + g + 4)
    (hgir : matroidGirth M = (g : ℕ∞)) :
    M✶.loops.toFinset.card + 8 ≤ M.E.toFinset.card ∧
      ∀ H ∈ matroidRankFlatFinsets M✶ 2, matroidLineClassMass M✶ H ≤ 4 := by
  have he := matroidGirth_dual_rank_three M hr
  rw [hgir] at he
  have heNat : g = M.E.toFinset.card - M✶.loops.toFinset.card -
      (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) := by exact_mod_cast he
  have hs : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) = 4 := by omega
  refine ⟨by omega, ?_⟩
  intro H hH
  have hle := Finset.le_sup (f := matroidLineClassMass M✶) hH
  omega

/-- Equality with the explicit pair baseline means that every actual line
has two class-points. This does not assert a realization of that baseline
for any independently prescribed weights. -/
theorem matroidSphereCount_cap_four_eq_pairBaseline_iff {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3)
    (hn : M✶.loops.toFinset.card + 8 ≤ M.E.toFinset.card)
    (hcap : ∀ H ∈ matroidRankFlatFinsets M✶ 2, matroidLineClassMass M✶ H ≤ 4) :
    (explicitGlobalSphereCount (matroidIndependenceFamily M):ℚ) = matroidPairBaseline M ↔
      ∀ H ∈ matroidRankFlatFinsets M✶ 2, (matroidPointsOnLine M✶ H).card = 2 := by
  constructor
  · intro he H hH
    have hge := matroidPointsOnLine_card_ge_two M✶ H hH
    by_contra hc
    have hl : 3 ≤ (matroidPointsOnLine M✶ H).card := by omega
    have hs := (matroidSphereCount_dual_rank_three_cap_four_comparisons M hr hn hcap).2.2.2
      ⟨H,hH,hl⟩
    rw [he] at hs
    exact lt_irrefl _ hs
  · intro hp
    rw [matroidSphereCount_dual_rank_three_weighted_line_replacement M hr]
    have hz : (∑ H ∈ matroidRankFlatFinsets M✶ 2,
        matroidWeightedLineDelta M.E.toFinset.card M✶.loops.toFinset.card
          (matroidPointsOnLine M✶ H) (fun P => (matroidParallelClassOfFlat M✶ P).card)) = 0 := by
      apply Finset.sum_eq_zero
      intro H hH
      exact matroidWeightedLineDelta_pair _ _ _ _ (hp H hH)
    rw [hz,add_zero]

theorem matroidScaleTwoRipsIntegralH3_finrank_dual_rank_three_cap_four_comparisons {α : Type}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3)
    (hn : M✶.loops.toFinset.card + 8 ≤ M.E.toFinset.card)
    (hcap : ∀ H ∈ matroidRankFlatFinsets M✶ 2, matroidLineClassMass M✶ H ≤ 4) :
    let c := weightedLineDelta1111 M.E.toFinset.card M✶.loops.toFinset.card
    let q := c - 6*weightedLineDelta211 M.E.toFinset.card M✶.loops.toFinset.card
    let p := (matroidSingletonPoints M✶).card
    let d := (matroidDoublePoints M✶).card
    let b := (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ)
    matroidPairBaseline M + c/6*(p.choose 2:ℚ) - q/12*(p:ℚ)*d ≤ b ∧
      matroidPairBaseline M + (c-q)/6*(p.choose 2:ℚ) ≤ b ∧
      b ≤ matroidPairBaseline M ∧
      ((∃ H ∈ matroidRankFlatFinsets M✶ 2, 3 ≤ (matroidPointsOnLine M✶ H).card) →
        b < matroidPairBaseline M) := by
  dsimp only
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M)]
  exact matroidSphereCount_dual_rank_three_cap_four_comparisons M hr hn hcap

theorem matroidSphereCount_dual_rank_three_girth_cap_four_comparisons {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3)
    (g : ℕ) (hg : 4 ≤ g)
    (hn : M.E.toFinset.card = M✶.loops.toFinset.card + g + 4)
    (hgir : matroidGirth M = (g : ℕ∞)) :
    let c := weightedLineDelta1111 M.E.toFinset.card M✶.loops.toFinset.card
    let q := c - 6*weightedLineDelta211 M.E.toFinset.card M✶.loops.toFinset.card
    let p := (matroidSingletonPoints M✶).card
    let d := (matroidDoublePoints M✶).card
    let b := (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ)
    matroidPairBaseline M + c/6*(p.choose 2:ℚ) - q/12*(p:ℚ)*d ≤ b ∧
      matroidPairBaseline M + (c-q)/6*(p.choose 2:ℚ) ≤ b ∧
      b ≤ matroidPairBaseline M ∧
      ((∃ H ∈ matroidRankFlatFinsets M✶ 2, 3 ≤ (matroidPointsOnLine M✶ H).card) →
        b < matroidPairBaseline M) := by
  obtain ⟨hn',hcap⟩ := matroidDualRankThree_cap_four_of_girth M hr g hg hn hgir
  exact matroidSphereCount_dual_rank_three_cap_four_comparisons M hr hn' hcap

theorem matroidScaleTwoRipsIntegralH3_finrank_dual_rank_three_girth_cap_four_comparisons {α : Type}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3)
    (g : ℕ) (hg : 4 ≤ g)
    (hn : M.E.toFinset.card = M✶.loops.toFinset.card + g + 4)
    (hgir : matroidGirth M = (g : ℕ∞)) :
    let c := weightedLineDelta1111 M.E.toFinset.card M✶.loops.toFinset.card
    let q := c - 6*weightedLineDelta211 M.E.toFinset.card M✶.loops.toFinset.card
    let p := (matroidSingletonPoints M✶).card
    let d := (matroidDoublePoints M✶).card
    let b := (Module.finrank ℤ (integralSingularHomology 3
      (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)))) : ℚ)
    matroidPairBaseline M + c/6*(p.choose 2:ℚ) - q/12*(p:ℚ)*d ≤ b ∧
      matroidPairBaseline M + (c-q)/6*(p.choose 2:ℚ) ≤ b ∧
      b ≤ matroidPairBaseline M ∧
      ((∃ H ∈ matroidRankFlatFinsets M✶ 2, 3 ≤ (matroidPointsOnLine M✶ H).card) →
        b < matroidPairBaseline M) := by
  obtain ⟨hn',hcap⟩ := matroidDualRankThree_cap_four_of_girth M hr g hg hn hgir
  exact matroidScaleTwoRipsIntegralH3_finrank_dual_rank_three_cap_four_comparisons M hr hn' hcap

end
end DaisyRips
