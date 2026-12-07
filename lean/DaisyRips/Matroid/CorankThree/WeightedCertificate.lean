/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.WeightedGeometry

/-! Strict comparison from the weight-profile gap certificate. -/

open scoped Classical Matroid

namespace DaisyRips.CorankThreeWeightedGap

noncomputable section

open CorankThreeCapTen (classCounts)

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β

private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

/-- A positive certificate for the count domains gives the strict
comparison with the uniform/free candidate at that dual line cap. -/
theorem sphereCount_certificate_strict {α : Type*} [Fintype α] [LinearOrder α]
    (A : ℕ) (hA₀ : 4 ≤ A) (scaleFactor minConstant : ℚ)
    (hscale : 0 < scaleFactor) (hMin : 0 < minConstant) (waiveLargest : Bool)
    (hLocal : (CorankThreeWeightedLine.localRows A scaleFactor).all
      CorankThreeWeightedLine.integerCubicRow = true)
    (hGlobal : (CorankThreeWeightedProfile.gapChambers A).all
      (rowValid A scaleFactor waiveLargest minConstant) = true)
    (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ) (hg : 4 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞))
    (hA : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) = A) :
    explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)) <
      explicitGlobalSphereCount (matroidIndependenceFamily M) := by
  let n := M.E.toFinset.card
  let ell := M✶.loops.toFinset.card
  let u := g - 4
  let b := (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ)
  let a := fun P => (matroidParallelClassOfFlat M✶ P).card
  have hn := (matroidCorankThree_actual_cap_data M hr g hG).2
  rw [hA] at hn
  have hgu : g = u + 4 := by dsimp [u]; omega
  have hnEq : n = ell + A + (u + 4) := by
    change n = ell + g + A at hn
    omega
  have hstrict : corankThreeCandidateValue n g < b := by
    by_cases hone : ∀ P ∈ matroidRankFlatFinsets M✶ 1, a P = 1
    · exact matroidSphereCount_corank_three_singletons_reference_strict M hr g hg hG hone (by omega)
    · push Not at hone
      have hnons : ∃ P ∈ matroidRankFlatFinsets M✶ 1, 1 < a P := by
        obtain ⟨P, hP, hne⟩ := hone
        have hpos := matroidParallelClass_card_pos M✶ P hP
        change 0 < a P at hpos
        exact ⟨P, hP, by omega⟩
      obtain ⟨f, S', hf, hf', _, _, hm, hns, hb⟩ :=
        normalizedPairBound_of_matroid A hA₀ hscale hLocal waiveLargest M hr g hg hG hA hnons
      let p := classCounts S' a 1
      let counts := classCounts S' a
      change normalizedPairBound A waiveLargest ell u f p counts ≤
        corankThreePriceScale ell * (b - matroidBooleanBeta n) at hb
      rw [hnEq] at hb
      have hgap := globalGap_ge_minimum_of_certificate A hA₀ scaleFactor waiveLargest minConstant
        ell u f p counts hGlobal hf hf' hm hns
      have hs := sphereGap_ge_globalGap_of_pairBound A (by omega) scaleFactor
        hscale waiveLargest ell u f p counts b hb
      rw [← hnEq, ← hgu] at hs
      have ht : 0 < globalGap A scaleFactor waiveLargest ell u f p counts := hMin.trans_le hgap
      exact sub_pos.mp (lt_of_lt_of_le (by positivity) hs)
  have he := matroidCorankThreeCandidate_sphere_value n g (by omega) (by omega)
  have hcomparison := he.trans_lt hstrict
  change (explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate n g)) : ℚ) <
    (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) at hcomparison
  exact_mod_cast hcomparison

end
end DaisyRips.CorankThreeWeightedGap
