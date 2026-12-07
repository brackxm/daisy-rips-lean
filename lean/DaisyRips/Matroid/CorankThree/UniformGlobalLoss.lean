/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformPriceSigns

/-!
# Global cancellation of the corank-three pair potentials

Each pair of distinct rank-one flats belongs to exactly one line. The
normalized loss is the sum of the class terms minus the actual line
defects.
-/

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- Summing over the rank-two flats counts each distinct pair of
rank-one flats once. -/
theorem matroidPairSum_eq_sum_lines {α : Type*} [Fintype α] (N : Matroid α)
    (f : Finset α → Finset α → ℚ) (hf : ∀ P Q, f P Q = f Q P) :
    (∑ H ∈ matroidRankFlatFinsets N 2, corankThreePairSum (matroidPointsOnLine N H) f) =
      corankThreePairSum (matroidRankFlatFinsets N 1) f := by
  let w (T : Finset (Finset α)) := corankThreePairSum T f
  have he (S : Finset (Finset α)) : corankThreePairSum S f = ∑ T ∈ S.powersetCard 2, w T :=
    corankThreePairSum_eq_sum_powersetCard S f hf w
      (fun P _ Q _ hPQ => @corankThreePairSum_eq_pair _ (Classical.decEq _) P Q hPQ f hf)
  rw [Finset.sum_congr rfl (fun H _ => he (matroidPointsOnLine N H)), he (matroidRankFlatFinsets N 1)]
  have hp := matroidSelectedLinePairs_sum N (matroidRankFlatFinsets N 1) (Finset.Subset.refl _) w
  simpa only [matroidSelectedLinePairs, matroidPointsOnLine_inter] using hp

/-- The normalized pair baseline has contribution `-G` at each pair. -/
theorem matroidSphereCount_corankThree_normalized_lineReplacement {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) :
    let n := M.E.toFinset.card
    let ell := M✶.loops.toFinset.card
    let a := fun P => (matroidParallelClassOfFlat M✶ P).card
    let S := matroidRankFlatFinsets M✶ 1
    corankThreePriceScale ell *
        ((explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) - matroidBooleanBeta n) =
      -(corankThreePriceScale ell * (matroidFlatContribution n ell + ∑ P ∈ S, matroidPointDifference n ell (a P))) -
        corankThreePairSum S (fun P Q => corankThreeUniformPairTerm n ell (a P) (a Q)) +
        ∑ H ∈ matroidRankFlatFinsets M✶ 2, corankThreePriceScale ell *
          matroidWeightedLineDelta n ell (matroidPointsOnLine M✶ H) a := by
  let n := M.E.toFinset.card
  let ell := M✶.loops.toFinset.card
  let a := fun P => (matroidParallelClassOfFlat M✶ P).card
  let S := matroidRankFlatFinsets M✶ 1
  have hp := corankThreePairSum_eq_sum_powersetCard S
    (fun P Q => corankThreeUniformPairTerm n ell (a P) (a Q))
    (fun P Q => corankThreeUniformPairTerm_comm n ell (a P) (a Q))
    (fun T => -(corankThreePriceScale ell * matroidWeightedLineValue n ell T a))
    (fun P _ Q _ hPQ => (corankThreeUniformPairTerm_eq_lineValue n ell a P Q hPQ).symm)
  dsimp only
  rw [matroidSphereCount_dual_rank_three_weighted_line_replacement M hr, hp]
  simp only [matroidPairBaseline, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- Summing the local defects gives an exact correction to the global
class expression. The `G` terms cancel against the pair baseline. -/
theorem matroidSphereCount_corankThree_uniform_loss_add_defects {α : Type*}
    [Fintype α] [LinearOrder α] (M : Matroid α) (hr : M✶.eRank = 3) (A : ℕ) :
    let n := M.E.toFinset.card
    let ell := M✶.loops.toFinset.card
    let a := fun P => (matroidParallelClassOfFlat M✶ P).card
    let S := matroidRankFlatFinsets M✶ 1
    corankThreePriceScale ell *
        (matroidBooleanBeta n - (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ)) +
      (∑ H ∈ matroidRankFlatFinsets M✶ 2, corankThreeUniformPriceDefect n ell A
        (matroidPointsOnLine M✶ H) a) =
      corankThreePriceScale ell * (matroidFlatContribution n ell + (∑ P ∈ S, matroidPointDifference n ell (a P)) -
        corankThreeUniformLinePotential n ell A S a) := by
  let n := M.E.toFinset.card
  let ell := M✶.loops.toFinset.card
  let a := fun P => (matroidParallelClassOfFlat M✶ P).card
  let S := matroidRankFlatFinsets M✶ 1
  have hreplacement := matroidSphereCount_corankThree_normalized_lineReplacement M hr
  have hs : (∑ H ∈ matroidRankFlatFinsets M✶ 2, corankThreePriceScale ell *
      matroidWeightedLineDelta n ell (matroidPointsOnLine M✶ H) a) =
        corankThreePairSum S (fun P Q => corankThreeUniformFullMassPair n ell A (a P) (a Q)) +
          (∑ H ∈ matroidRankFlatFinsets M✶ 2, corankThreeUniformPriceDefect n ell A
            (matroidPointsOnLine M✶ H) a) := by
    have he (H : Finset α) :
        corankThreePriceScale ell * matroidWeightedLineDelta n ell (matroidPointsOnLine M✶ H) a =
          corankThreePairSum (matroidPointsOnLine M✶ H)
            (fun P Q => corankThreeUniformFullMassPair n ell A (a P) (a Q)) +
            corankThreeUniformPriceDefect n ell A (matroidPointsOnLine M✶ H) a := by
      have hh := corankThreeUniform_normalizedCost_eq_pairs_add_defect n ell A (matroidPointsOnLine M✶ H) a
      unfold matroidWeightedLineDelta at hh ⊢
      exact hh
    rw [Finset.sum_congr rfl (fun H _ => he H), Finset.sum_add_distrib, matroidPairSum_eq_sum_lines M✶ _
      (fun P Q => corankThreeUniformFullMassPair_comm n ell A (a P) (a Q))]
  dsimp only at hreplacement ⊢
  rw [hs, corankThreeUniformFullMassPair_sum n ell A S a] at hreplacement
  linarith only [hreplacement]

theorem matroidCorankThree_uniform_line_defect_nonneg {α : Type*} [Fintype α]
    (M : Matroid α) (A u : ℕ) (hA : 40 ≤ A)
    (hn : M.E.toFinset.card = M✶.loops.toFinset.card + A + u + 4)
    (H : Finset α) (hH : H ∈ matroidRankFlatFinsets M✶ 2) (hcap : matroidLineClassMass M✶ H ≤ A) :
    0 ≤ corankThreeUniformPriceDefect M.E.toFinset.card M✶.loops.toFinset.card A
      (matroidPointsOnLine M✶ H) (fun P => (matroidParallelClassOfFlat M✶ P).card) := by
  let a := fun P => (matroidParallelClassOfFlat M✶ P).card
  rw [hn]
  have h := corankThreeUniform_normalizedCost_ge_fullMassPairs M✶.loops.toFinset.card A u
    (matroidPointsOnLine M✶ H) a hA (matroidPointsOnLine_card_ge_two M✶ H hH) hcap
    (fun P hP => matroidParallelClass_card_pos M✶ P (matroidPointsOnLine_subset M✶ H hP))
  dsimp only at h
  rw [corankThreeUniform_normalizedCost_eq_pairs_add_defect _ _ A] at h
  linarith only [h]

/-- At the uniform caps the global class bound is sharp precisely when
every dual line has full mass. -/
theorem matroidCorankThree_uniform_sum_defect_eq_zero_iff {α : Type*} [Fintype α]
    (M : Matroid α) (A u : ℕ) (hA : 40 ≤ A)
    (hn : M.E.toFinset.card = M✶.loops.toFinset.card + A + u + 4)
    (hcap : ∀ H ∈ matroidRankFlatFinsets M✶ 2, matroidLineClassMass M✶ H ≤ A) :
    (∑ H ∈ matroidRankFlatFinsets M✶ 2, corankThreeUniformPriceDefect M.E.toFinset.card
      M✶.loops.toFinset.card A (matroidPointsOnLine M✶ H) (fun P => (matroidParallelClassOfFlat M✶ P).card)) = 0 ↔
      ∀ H ∈ matroidRankFlatFinsets M✶ 2, matroidLineClassMass M✶ H = A := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun H hH =>
    matroidCorankThree_uniform_line_defect_nonneg M A u hA hn H hH (hcap H hH))]
  constructor
  · intro h H hH
    rcases (hcap H hH).eq_or_lt with he | hlt
    · exact he
    · have hp := corankThreeUniform_priceDefect_pos_of_proper M✶.loops.toFinset.card A u
        (matroidLineClassMass M✶ H) (matroidPointsOnLine M✶ H)
        (fun P => (matroidParallelClassOfFlat M✶ P).card) hA hlt
        (matroidPointsOnLine_card_ge_two M✶ H hH) rfl
        (fun P hP => matroidParallelClass_card_pos M✶ P (matroidPointsOnLine_subset M✶ H hP))
      exact (hp.ne' (hn ▸ h H hH)).elim
  · intro h H hH
    let T := matroidPointsOnLine M✶ H
    let a := fun P => (matroidParallelClassOfFlat M✶ P).card
    have hm : ∑ P ∈ T, a P = A := h H hH
    have hc : 2 ≤ T.card := matroidPointsOnLine_card_ge_two M✶ H hH
    have ha (P : Finset α) (hP : P ∈ T) : a P < A := by
      obtain ⟨Q, hQ, hQP⟩ := Finset.exists_mem_ne (s := T) (by omega) P
      have hpq : ({P, Q} : Finset (Finset α)) ⊆ T := by simp [Finset.insert_subset_iff, hP, hQ]
      have hsum := Finset.sum_le_sum_of_subset (f := a) hpq
      rw [Finset.sum_pair hQP.symm, hm] at hsum
      have hq : 0 < a Q :=
        matroidParallelClass_card_pos M✶ Q (matroidPointsOnLine_subset M✶ H hQ)
      omega
    unfold corankThreeUniformPriceDefect
    rw [corankThreeUniform_full_mass _ _ A T a hm (by omega) ha, sub_self, mul_zero]

end
end DaisyRips
