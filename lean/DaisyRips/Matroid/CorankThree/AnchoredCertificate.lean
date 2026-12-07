/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.AnchoredGeometry
import DaisyRips.Certificates.CorankThree.AnchoredGap
import DaisyRips.Certificates.CorankThree.WeightedGeometry

/-! Strict comparison from the gap certificate with repaired prices. -/

open scoped Classical Matroid

namespace DaisyRips.CorankThreeWeightedGap

noncomputable section

open CorankThreeCapTen (classCounts smallerMass)
open CorankThreeWeightedProfile (residualMaxWeight residualMassThreshold)
open CorankThreeWeightedLine (anchoredPrice anchoredPrice_comm anchoredLocalRows anchoredPrice_line_bound)

private local instance {α β : Type*} [Fintype α] [Fintype β] : LinearOrder (α ⊕ β) :=
  finiteSumEnumerationOrder α β

private local instance {α β : Type*} [Fintype α] [Fintype β] : DecidableEq (α ⊕ β) :=
  (finiteSumEnumerationOrder α β).toDecidableEq

/-- A weighted profile gives a certified lower bound on the sphere-count gap. -/
theorem sphereCount_anchored_gap_bound {α : Type*} [Fintype α] [LinearOrder α]
    (A : ℕ) (hA₀ : 4 ≤ A) (scaleFactor minConstant : ℚ)
    (hscale : 0 < scaleFactor)
    (adjustment : ℕ → ℕ → ℚ) (hcomm : ∀ i j, adjustment i j = adjustment j i)
    (hLocal : (anchoredLocalRows A scaleFactor adjustment).all
      CorankThreeWeightedLine.integerCubicRow = true)
    (hGap : ∀ (ell u f p : ℕ) (counts : ℕ → ℕ), A / 2 ≤ f → f < A →
      p + smallerMass counts (residualMaxWeight A f) = u + residualMassThreshold A f →
      (f = A / 2 → ∃ j, 2 ≤ j ∧ j ≤ A / 2 ∧ 0 < counts j) →
      minConstant ≤ anchoredGap A scaleFactor adjustment ell u f p counts)
    (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ) (hg : 4 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞))
    (hA : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) = A)
    (hnons : ∃ P ∈ matroidRankFlatFinsets M✶ 1, 1 < (matroidParallelClassOfFlat M✶ P).card) :
    let ell := M✶.loops.toFinset.card
    ∃ (f p : ℕ) (counts : ℕ → ℕ),
      minConstant ≤ anchoredGap A scaleFactor adjustment ell (g - 4) f p counts ∧
      (2 : ℚ)^ell * anchoredGap A scaleFactor adjustment ell (g - 4) f p counts / (24 * scaleFactor) ≤
        (explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) -
          (explicitGlobalSphereCount (matroidIndependenceFamily
            (matroidCorankThreeCandidate M.E.toFinset.card g)) : ℚ) := by
  dsimp only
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
  let raw := fun l u => anchoredPrice A l u adjustment
  have hraw (l u i j : ℕ) : raw l u i j = raw l u j i := anchoredPrice_comm A l u adjustment hcomm i j
  obtain ⟨f, S', hf, hf', _, _, hm, hns, hb⟩ :=
    normalizedPairBound_of_matroid_using_price A hA₀ raw hraw
      (fun l u waive S a hlen hpos hcap hw =>
        anchoredPrice_line_bound A (by omega) hscale adjustment hcomm hLocal
          l u waive S a hlen hpos hcap hw)
      false M hr g hg hG hA hnons
  let p := classCounts S' a 1
  let counts := classCounts S' a
  change normalizedAnchoredPairBound A adjustment ell u f p counts ≤
    corankThreePriceScale ell * (b - matroidBooleanBeta n) at hb
  rw [hnEq] at hb
  have hgap := hGap ell u f p counts hf hf' hm hns
  have hs := sphereGap_ge_anchoredGap_of_pairBound A (by omega) scaleFactor
    hscale adjustment ell u f p counts b hb
  rw [← hnEq, ← hgu] at hs
  rw [← matroidCorankThreeCandidate_sphere_value n g (by omega) (by omega)] at hs
  exact ⟨f, p, counts, hgap, hs⟩

/-- A positive gap bound on the weighted profiles gives the strict comparison
with the uniform/free candidate at that dual line cap. -/
theorem sphereCount_anchored_gap_strict {α : Type*} [Fintype α] [LinearOrder α]
    (A : ℕ) (hA₀ : 4 ≤ A) (scaleFactor minConstant : ℚ)
    (hscale : 0 < scaleFactor) (hMin : 0 < minConstant)
    (adjustment : ℕ → ℕ → ℚ) (hcomm : ∀ i j, adjustment i j = adjustment j i)
    (hLocal : (anchoredLocalRows A scaleFactor adjustment).all
      CorankThreeWeightedLine.integerCubicRow = true)
    (hGap : ∀ (ell u f p : ℕ) (counts : ℕ → ℕ), A / 2 ≤ f → f < A →
      p + smallerMass counts (residualMaxWeight A f) = u + residualMassThreshold A f →
      (f = A / 2 → ∃ j, 2 ≤ j ∧ j ≤ A / 2 ∧ 0 < counts j) →
      minConstant ≤ anchoredGap A scaleFactor adjustment ell u f p counts)
    (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ) (hg : 4 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞))
    (hA : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) = A) :
    explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)) <
      explicitGlobalSphereCount (matroidIndependenceFamily M) := by
  let a := fun P => (matroidParallelClassOfFlat M✶ P).card
  by_cases hone : ∀ P ∈ matroidRankFlatFinsets M✶ 1, a P = 1
  · have hn := (matroidCorankThree_actual_cap_data M hr g hG).2
    rw [hA] at hn
    have hs := matroidSphereCount_corank_three_singletons_reference_strict M hr g hg hG hone (by omega)
    rw [← matroidCorankThreeCandidate_sphere_value M.E.toFinset.card g (by omega) (by omega)] at hs
    exact_mod_cast hs
  · push Not at hone
    have hnons : ∃ P ∈ matroidRankFlatFinsets M✶ 1, 1 < a P := by
      obtain ⟨P, hP, hne⟩ := hone
      have hpos := matroidParallelClass_card_pos M✶ P hP
      change 0 < a P at hpos
      exact ⟨P, hP, by omega⟩
    obtain ⟨f, p, counts, hgap, hbound⟩ := sphereCount_anchored_gap_bound A hA₀ scaleFactor minConstant
      hscale adjustment hcomm hLocal hGap M hr g hg hG hA hnons
    have hp := hMin.trans_le hgap
    have hcomparison := sub_pos.mp (lt_of_lt_of_le (by positivity) hbound)
    exact_mod_cast hcomparison

/-- A positive certificate for the count domains gives the strict
comparison with the uniform/free candidate at that dual line cap. -/
theorem sphereCount_anchored_certificate_strict {α : Type*} [Fintype α] [LinearOrder α]
    (A : ℕ) (hA₀ : 4 ≤ A) (scaleFactor minConstant : ℚ)
    (hscale : 0 < scaleFactor) (hMin : 0 < minConstant)
    (adjustment : ℕ → ℕ → ℚ) (hcomm : ∀ i j, adjustment i j = adjustment j i)
    (hLocal : (anchoredLocalRows A scaleFactor adjustment).all
      CorankThreeWeightedLine.integerCubicRow = true)
    (hGlobal : (CorankThreeWeightedProfile.gapChambers A).all
      (anchoredRowValid A scaleFactor adjustment minConstant) = true)
    (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ) (hg : 4 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞))
    (hA : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶) = A) :
    explicitGlobalSphereCount (matroidIndependenceFamily (matroidCorankThreeCandidate M.E.toFinset.card g)) <
      explicitGlobalSphereCount (matroidIndependenceFamily M) :=
  sphereCount_anchored_gap_strict A hA₀ scaleFactor minConstant hscale hMin adjustment hcomm hLocal
    (fun ell u f p counts =>
      anchoredGap_ge_minimum_of_certificate A hA₀ scaleFactor adjustment minConstant
        ell u f p counts hGlobal) M hr g hg hG hA

end
end DaisyRips.CorankThreeWeightedGap
