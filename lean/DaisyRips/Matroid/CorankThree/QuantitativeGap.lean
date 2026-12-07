/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.CapBridge

/-! Quantitative sphere gaps from the full-mass pair potential. -/

open Finset
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β

private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

/-- The actual sphere-count gap is at least the scaled minimum bridge
gap at the origin for each cap from eight through forty. -/
theorem matroidSphereCount_corank_three_ge_published_gap {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ) (hg : 4 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞)) (A : ℕ)
    (hA : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) = A)
    (h₁ : 8 ≤ A) (h₂ : A ≤ 40) :
    corankThreeUniformScale M✶.loops.toFinset.card * corankThreePublishedGapConstant A ≤
      (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) -
        explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)) := by
  subst A
  let A := (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)
  let ell := M✶.loops.toFinset.card
  let n := M.E.toFinset.card
  let u := g - 4
  let S := matroidRankFlatFinsets M✶ 1
  let a := fun P => (matroidParallelClassOfFlat M✶ P).card
  let F := matroidRankFlatFinsets M✶ 2
  let V := corankThreeUniformVnorm ell A u
  let q := corankThreeUniformQ ell A u
  let C := corankThreeUniformC u
  let L := corankThreeUniformClassLoss A (u + 4) (q A + C) C V S a
  let Lstar := corankThreeUniformCandidateLoss A (u + 4) C (q 0) (q 1) (q 2)
  have hgu : g = u + 4 := by dsimp [u]; omega
  have hn := (matroidCorankThree_actual_cap_data M hr g hG).2
  change n = ell + g + A at hn
  have hnEq : n = ell + A + (u + 4) := by omega
  have hcap (H : Finset α) (hH : H ∈ F) : matroidLineClassMass M✶ H ≤ A :=
    Finset.le_sup (f := matroidLineClassMass M✶) hH
  have hm : ∑ P ∈ S, a P = A + g := matroidCorankThree_classMass_sum M hr g hG
  have hw (P : Finset α) (hP : P ∈ S) : 0 < a P ∧ a P < A :=
    ⟨matroidParallelClass_card_pos M✶ P hP,
      matroidRankThree_class_mass_lt_cap M✶ hr A hcap P hP⟩
  have hpair (P : Finset α) (hP : P ∈ S) (Q : Finset α) (hQ : Q ∈ S) (hne : P ≠ Q) :
      a P + a Q ≤ A := matroidClass_pair_mass_le_cap M✶ A hcap P Q hP hQ hne
  obtain ⟨z, hz, hzA, hL⟩ :=
    corankThreeBridge_classLoss_le_largest_class ell A u S a h₁ h₂ (hgu ▸ hm) hw hpair
  have hgap : corankThreePublishedGapConstant A ≤ Lstar - L :=
    (corankThreePublishedGap_le_scalarGap ell A u z h₁ h₂ hz hzA).trans (sub_le_sub_left hL _)
  let defect (H : Finset α) := corankThreeUniformPriceDefect n ell A (matroidPointsOnLine M✶ H) a
  have hd (H : Finset α) (hH : H ∈ F) : 0 ≤ defect H := by
    by_cases hlt : A < 40
    · have hlocal := corankThreeBridge_linePotential_le ell A u (matroidPointsOnLine M✶ H) a
        (by omega) hlt (matroidPointsOnLine_card_ge_two M✶ H hH) (hcap H hH)
        (fun P hP => (hw P (matroidPointsOnLine_subset M✶ H hP)).1)
      change 0 ≤ corankThreeUniformPriceDefect n ell A (matroidPointsOnLine M✶ H) a
      rw [hnEq]
      exact mul_nonneg (by unfold corankThreePriceScale; positivity) (sub_nonneg.mpr hlocal)
    · exact matroidCorankThree_uniform_line_defect_nonneg M A u (by omega) (by omega) H hH (hcap H hH)
  refine matroidSphereCount_corankThree_ge_scaled_gap_of_classLoss M hr g hg hG hd ?_
  change _ ≤ corankThreeUniformCandidateLoss A g C (q 0) (q 1) (q 2) -
    corankThreeUniformClassLoss A g (q A + C) C V S a
  rw [hgu]
  exact hgap

/-- The same lower bound holds for the third integral Betti rank. -/
theorem matroidScaleTwoRipsIntegralH3_finrank_corank_three_ge_published_gap
    {α : Type} [Fintype α] [LinearOrder α]
    (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ) (hg : 4 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞)) (A : ℕ)
    (hA : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) = A)
    (h₁ : 8 ≤ A) (h₂ : A ≤ 40) :
    corankThreeUniformScale M✶.loops.toFinset.card * corankThreePublishedGapConstant A ≤
      (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
        (matroidIndependenceFamily M))))) -
      (Module.finrank ℤ (integralSingularHomology 3 (geometricRealization (scaleTwoRipsComplex
        (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g))))) : ℚ) := by
  rw [scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed M)
    (matroidIndependenceFamily_nonempty M),
    scaleTwoRipsIntegralH3_finrank (matroidIndependenceFamily_downClosed _)
      (matroidIndependenceFamily_nonempty _)]
  exact matroidSphereCount_corank_three_ge_published_gap M hr g hg hG A hA h₁ h₂

end
end DaisyRips
