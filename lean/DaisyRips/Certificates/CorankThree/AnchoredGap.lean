/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.TruncatedHorner
import DaisyRips.Certificates.CorankThree.WeightedGapCounts
import DaisyRips.Certificates.CorankThree.AdjustedResourcePolynomials

/-! The gap change for a symmetric resource-price adjustment. -/

namespace DaisyRips.CorankThreeWeightedGap

open CorankThreeCapTen (Chamber smallerMass)
open CorankThreeWeightedProfile (residualMaxWeight residualMassThreshold)
open CorankThreeSparseGap
open CorankThreeWeightedLine (priceIncrementP eval_priceIncrementP anchoredPrice)

/-- Difference between the adjusted and original typed pair budgets. -/
def budgetIncrement (A : ℕ) (adjustment : ℕ → ℕ → ℚ) (ell u f : ℕ)
    (counts : ℕ → ℕ) : ℚ :=
  let anchor := corankThreeUniformSingletonAnchor (ell + A + (u+4)) ell A
  pairChargeSum A f (A - 1) counts (fun i j => anchor * adjustment i j)

def anchoredGap (A : ℕ) (scaleFactor : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (ell u f p : ℕ) (counts : ℕ → ℕ) : ℚ :=
  globalGap A scaleFactor false ell u f p counts -
    (scaleFactor / A.choose 2) * budgetIncrement A adjustment ell u f (familyCounts A f p counts)

def anchoredBudget (A : ℕ) (adjustment : ℕ → ℕ → ℚ) (ell u f : ℕ)
    (counts : ℕ → ℕ) : ℚ :=
  budgetUsingPrice A false (fun ell u => anchoredPrice A ell u adjustment) ell u f counts

theorem anchoredBudget_eq_add (A : ℕ) (adjustment : ℕ → ℕ → ℚ) (ell u f : ℕ)
    (counts : ℕ → ℕ) :
    anchoredBudget A adjustment ell u f counts =
      budget A false ell u f counts + budgetIncrement A adjustment ell u f counts := by
  let base := CorankThreeWeightedLine.baseResourcePrice A ell u
  let extra := fun i j => corankThreeUniformSingletonAnchor (ell + A + (u + 4)) ell A * adjustment i j
  change pairChargeSum A f (A - 1) counts (fun i j => base i j + extra i j) = _
  exact pairChargeSum_add A f (A - 1) counts base extra

def normalizedAnchoredPairBound (A : ℕ) (adjustment : ℕ → ℕ → ℚ)
    (ell u f p : ℕ) (counts : ℕ → ℕ) : ℚ :=
  let n := ell + A + (u+4)
  let a := familyCounts A f p counts
  (-baselineLoss A ell u f a) +
    (corankThreeUniformSingletonCost n ell A * (p.choose 2 : ℚ) -
      anchoredBudget A adjustment ell u f a) / (A.choose 2 : ℚ)

theorem anchoredGap_eq_scaled_pairBound (A : ℕ) (hA : 2 ≤ A) (scaleFactor : ℚ)
    (adjustment : ℕ → ℕ → ℚ) (ell u f p : ℕ) (counts : ℕ → ℕ) :
    let n := ell + A + (u+4)
    anchoredGap A scaleFactor adjustment ell u f p counts =
      scaleFactor * (corankThreePriceScale ell *
        (matroidBooleanBeta n - corankThreeCandidateValue n (u + 4)) +
        normalizedAnchoredPairBound A adjustment ell u f p counts) := by
  dsimp only
  rw [anchoredGap, globalGap_eq_scaled_pairBound A hA]
  simp only [normalizedAnchoredPairBound, normalizedPairBound, anchoredBudget_eq_add]
  ring


open CorankThreeWeightedLine (flatP pairP eval_flatP eval_pairP singletonCostP eval_singletonCostP
  anchoredPriceP eval_anchoredPriceP)

private def girthFirstTerm (term : CorankThreeBridgePoly.Term) : Poly :=
  if term.c = 0 then [] else
    [⟨if term.x = 0 ∧ term.y = 0 then [] else term.y :: Exponents.powerAt 0 term.x, term.c⟩]

private def girthFirst (p : CorankThreeBridgePoly.Poly) : Poly :=
  sum girthFirstTerm p

private theorem eval_girthFirstTerm (ell u : ℚ) (x : ℕ → ℚ) (hl : x 0 = ell)
    (term : CorankThreeBridgePoly.Term) :
    eval (Nat.casesOn · u x) (girthFirstTerm term) = CorankThreeBridgePoly.termEval ell u term := by
  by_cases hc : term.c = 0
  · simp [girthFirstTerm, CorankThreeBridgePoly.termEval, hc, eval]
  by_cases he : term.x = 0 ∧ term.y = 0
  · simp [girthFirstTerm, hc, he, eval, evalTerm, Exponents.value, CorankThreeBridgePoly.termEval]
  · simp only [girthFirstTerm, ite_eq_right hc, ite_eq_right he, eval, evalTerm, Exponents.value, add_zero,
      Exponents.value_powerAt, hl, CorankThreeBridgePoly.termEval]
    change term.c * (u ^ term.y * ell ^ term.x) = _
    ring

private theorem eval_girthFirst (ell u : ℚ) (x : ℕ → ℚ) (hl : x 0 = ell)
    (p : CorankThreeBridgePoly.Poly) :
    eval (Nat.casesOn · u x) (girthFirst p) = CorankThreeBridgePoly.eval ell u p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    change eval (Nat.casesOn · u x) (add (girthFirstTerm term) (girthFirst p)) = _
    rw [eval_add, eval_girthFirstTerm ell u x hl, ih, CorankThreeBridgePoly.eval]

private def baselineLossBeforeGirth (A family : ℕ) (counts : ℕ → Poly) : Poly :=
  baselineLossP A family girthFirst counts

private def budgetBeforeGirth (A : ℕ) (adjustment : ℕ → ℕ → ℚ) (f : ℕ) (counts : ℕ → Poly) : Poly :=
  pairSumP A f (A - 1) counts fun i j => girthFirst (anchoredPriceP A adjustment i j)

private theorem eval_budgetBeforeGirth (A : ℕ) (hA : 3 ≤ A) (ell u f : ℕ)
    (adjustment : ℕ → ℕ → ℚ) (x : ℕ → ℚ) (countsP : ℕ → Poly) (counts : ℕ → ℕ)
    (hl : x 0 = ell) (hc : ∀ i, eval (Nat.casesOn · (u : ℚ) x) (countsP i) = counts i) :
    eval (Nat.casesOn · (u : ℚ) x) (budgetBeforeGirth A adjustment f countsP) =
      anchoredBudget A adjustment ell u f counts := by
  refine eval_pairSumP A f (A - 1) _ countsP counts _ _ hc ?_
  intro i j hij
  rw [eval_girthFirst ell u x hl, eval_anchoredPriceP A hA ell u adjustment i j (hij.trans (Nat.sub_le A 1))]

/-- Collect the weighted gap while girth is still an independent coordinate. -/
def anchoredGapBeforeGirth (A : ℕ) (scaleFactor : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (family : ℕ) (C : Chamber) : Poly :=
  let counts := fun i => prependVariable (familyCountsP A family C i)
  let L := sub (girthFirst (CorankThreeBridgePoly.candidateLossP A)) (baselineLossBeforeGirth A family counts)
  let k := scaleFactor / (A.choose 2 : ℚ)
  sub (add (scale scaleFactor L)
      (scale k (mul (girthFirst (singletonCostP A)) (chooseTwo (counts 1)))))
    (scale k (budgetBeforeGirth A adjustment family counts))

/-- Substitute the affine girth of a count domain after collecting its powers. -/
def substituteGirth (C : Chamber) (p : Poly) : Poly :=
  horner (girthOffsetP C) (coefficientsInFirstVariable p)

def anchoredGapP (A : ℕ) (scaleFactor : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (family : ℕ) (C : Chamber) : Poly :=
  substituteGirth C (anchoredGapBeforeGirth A scaleFactor adjustment family C)

theorem eval_anchoredGapP (A : ℕ) (hA : 3 ≤ A) (scaleFactor : ℚ)
    (adjustment : ℕ → ℕ → ℚ) (ell : ℕ) (x : ℕ → ℕ) (family : ℕ) (C : Chamber) :
    eval (chamberVariables ell x) (anchoredGapP A scaleFactor adjustment family C) =
      anchoredGap A scaleFactor adjustment ell (C.girthOffset x) family (C.singletons x) (C.count x) := by
  let y := chamberVariables ell x
  let u := C.girthOffset x
  let counts := familyCounts A family (C.singletons x) (C.count x)
  have hc (i : ℕ) :
      eval (Nat.casesOn · (u : ℚ) y) (prependVariable (familyCountsP A family C i)) = counts i := by
    rw [eval_prependVariable]
    exact eval_familyCountsP A ell x family C i
  have hl : y 0 = ell := rfl
  have hp : counts 1 = C.singletons x := rfl
  change eval y (anchoredGapP A scaleFactor adjustment family C) = _
  rw [anchoredGapP, substituteGirth, eval_horner_first_variable, eval_girthOffsetP]
  change eval (Nat.casesOn · (u : ℚ) y) (anchoredGapBeforeGirth A scaleFactor adjustment family C) = _
  simp only [anchoredGapBeforeGirth, eval_sub, eval_add, eval_scale, eval_mul, eval_chooseTwo, hc, hp,
    eval_girthFirst ell u y hl, corankThreeBridge_eval_candidateLoss, eval_singletonCostP A hA,
    baselineLossBeforeGirth, eval_baselineLossP A ell u family _ _ _ counts (eval_girthFirst ell u y hl) hc,
    eval_budgetBeforeGirth A hA ell u family adjustment y _ counts hl hc, anchoredGap, globalGap,
    anchoredBudget_eq_add, Nat.cast_choose_two, u, counts]
  ring

/-- Check the full sign and integrality claims using only low-degree girth
substitutions and the sign of each discarded slice. -/
def anchoredRowCheck (C : Chamber) (raw : Poly) (minimum : ℚ) : Bool :=
  let u := girthOffsetP C
  let coefficients := coefficientsInFirstVariable raw
  coefficientsNonnegative u && coefficientsIntegral u && coefficients.all coefficientsIntegral &&
    truncatedHornerCheck u 2 coefficients minimum

private theorem anchoredRowCheck_coefficients (C : Chamber) (raw : Poly) (minimum : ℚ)
    (hrow : anchoredRowCheck C raw minimum = true) (d : ℕ →₀ ℕ) :
    0 ≤ (asPolynomial (substituteGirth C raw)).coeff d ∧
      ((asPolynomial (substituteGirth C raw)).coeff d).den = 1 := by
  simp only [anchoredRowCheck, Bool.and_eq_true] at hrow
  obtain ⟨⟨⟨hs, hi⟩, hci⟩, h⟩ := hrow
  exact ⟨coefficients_nonnegative_of_truncatedHornerCheck _ hs 2 _ minimum h d,
    coefficients_integral_horner _ hi _ hci d⟩

private theorem anchoredRowCheck_minimum (C : Chamber) (raw : Poly) (minimum : ℚ)
    (ell : ℕ) (x : ℕ → ℕ) (hrow : anchoredRowCheck C raw minimum = true) :
    minimum ≤ eval (chamberVariables ell x) (substituteGirth C raw) := by
  simp only [anchoredRowCheck, Bool.and_eq_true] at hrow
  exact minimum_le_eval_of_truncatedHornerCheck _
    (fun i => by unfold chamberVariables; split_ifs <;> positivity) _ (by rw [eval_girthOffsetP]; positivity)
    2 _ minimum hrow.2

def anchoredRowValid (A : ℕ) (scaleFactor : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (minimum : ℚ) (row : ℕ × Chamber) : Bool :=
  anchoredRowCheck row.2 (anchoredGapBeforeGirth A scaleFactor adjustment row.1 row.2) minimum

theorem anchoredGapP_nonnegative_integral_coefficients (A : ℕ) (scaleFactor : ℚ)
    (adjustment : ℕ → ℕ → ℚ) (minimum : ℚ) {family : ℕ} {C : Chamber}
    (hrow : anchoredRowValid A scaleFactor adjustment minimum (family, C) = true) (d : ℕ →₀ ℕ) :
    let c := (asPolynomial (anchoredGapP A scaleFactor adjustment family C)).coeff d
    0 ≤ c ∧ c.den = 1 := by
  have h := anchoredRowCheck_coefficients C
    (anchoredGapBeforeGirth A scaleFactor adjustment family C) minimum hrow d
  simpa only [anchoredGapP] using h

theorem anchoredGap_ge_minimum_of_mem (A : ℕ) (hA : 3 ≤ A) (scaleFactor : ℚ)
    (adjustment : ℕ → ℕ → ℚ) (minimum : ℚ) (ell : ℕ) (x : ℕ → ℕ)
    {family : ℕ} {C : Chamber}
    (hrow : anchoredRowValid A scaleFactor adjustment minimum (family, C) = true) :
    minimum ≤ anchoredGap A scaleFactor adjustment ell (C.girthOffset x) family (C.singletons x) (C.count x) := by
  rw [← eval_anchoredGapP A hA scaleFactor adjustment ell x family C]
  exact anchoredRowCheck_minimum C (anchoredGapBeforeGirth A scaleFactor adjustment family C) minimum ell x hrow

theorem anchoredGap_congr_counts (A : ℕ) (scaleFactor : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (ell u family p : ℕ) (counts₁ counts : ℕ → ℕ)
    (hx : ∀ i, 2 ≤ i → i ≤ residualMaxWeight A family → counts₁ i = counts i) :
    anchoredGap A scaleFactor adjustment ell u family p counts₁ =
      anchoredGap A scaleFactor adjustment ell u family p counts := by
  unfold anchoredGap
  rw [globalGap_congr_counts A scaleFactor false ell u family p counts₁ counts hx]
  congr 2
  unfold budgetIncrement
  exact sum_pairCharges_congr_counts A family p (A - 1) hx
    (fun i j => corankThreeUniformSingletonAnchor (ell + A + (u + 4)) ell A * adjustment i j)

/-- Every admissible count lies in one of the checked domains. -/
theorem anchoredGap_ge_minimum_of_certificate (A : ℕ) (hA : 4 ≤ A)
    (scaleFactor : ℚ) (adjustment : ℕ → ℕ → ℚ) (minimum : ℚ)
    (ell u f p : ℕ) (counts : ℕ → ℕ)
    (hcert : (CorankThreeWeightedProfile.gapChambers A).all
      (anchoredRowValid A scaleFactor adjustment minimum) = true)
    (hf : A / 2 ≤ f) (hf' : f < A)
    (hm : p + smallerMass counts (residualMaxWeight A f) = u + residualMassThreshold A f)
    (hn : f = A / 2 → ∃ j, 2 ≤ j ∧ j ≤ A / 2 ∧ 0 < counts j) :
    minimum ≤ anchoredGap A scaleFactor adjustment ell u f p counts :=
  gap_ge_minimum_of_checked_chambers A hA minimum _ (fun u p => anchoredGap A scaleFactor adjustment ell u f p)
    f p u counts hcert hf hf' hm hn
    (fun _ x h => anchoredGap_ge_minimum_of_mem A (by omega) scaleFactor adjustment minimum ell x h)
    (fun counts' hx => anchoredGap_congr_counts A scaleFactor adjustment ell u f p counts' counts hx)

theorem sphereGap_ge_anchoredGap_of_pairBound (A : ℕ) (hA : 2 ≤ A) (scaleFactor : ℚ)
    (hscale : 0 < scaleFactor) (adjustment : ℕ → ℕ → ℚ)
    (ell u family p : ℕ) (counts : ℕ → ℕ) (b : ℚ)
    (h : normalizedAnchoredPairBound A adjustment ell u family p counts ≤
      corankThreePriceScale ell * (b - matroidBooleanBeta (ell + A + (u + 4)))) :
    (2 : ℚ)^ell * anchoredGap A scaleFactor adjustment ell u family p counts / (24 * scaleFactor) ≤
      b - corankThreeCandidateValue (ell + A + (u + 4)) (u + 4) :=
  sphereGap_ge_of_normalizedPairBound ell hscale
    (anchoredGap_eq_scaled_pairBound A hA scaleFactor adjustment ell u family p counts) h

end DaisyRips.CorankThreeWeightedGap

/-! Precompute the two-variable inputs shared by every count domain at a cap. -/

namespace DaisyRips.CorankThreeWeightedGap

open CorankThreeCapTen (Chamber smallerMass)
open CorankThreeWeightedProfile (residualMaxWeight residualMassThreshold)
open CorankThreeSparseGap
open CorankThreeWeightedLine (flatP pairP singletonCostP anchoredPriceP)

private theorem getRange (n i : ℕ) :
    (List.range n)[i]? = if i < n then some i else none := by
  by_cases hi : i < n
  · rw [ite_eq_left hi, List.getElem?_range hi]
  · rw [ite_eq_right hi, List.getElem?_eq_none (by simpa using (Nat.le_of_not_gt hi))]

private def cachedLookup {β : Type*} (original : ℕ → β) (entries : List β) (i : ℕ) : β :=
  match entries[i]? with
  | some p => p
  | none => original i

private theorem cachedLookup_eq {β : Type*} (original : ℕ → β) (n : ℕ)
    (entries : List β) (h : entries = (List.range n).map original) :
    cachedLookup original entries = original := by
  subst entries
  funext i
  simp only [cachedLookup, List.getElem?_map, getRange]
  by_cases hi : i < n <;> simp [hi]

private def cachedPairLookup {β : Type*} (original : ℕ → ℕ → β) (entries : List (List β))
    (i : ℕ) : ℕ → β :=
  cachedLookup (original i) (entries[i]?.getD [])

private theorem cachedPairLookup_eq {β : Type*} (original : ℕ → ℕ → β) (n : ℕ)
    (entries : List (List β)) (h : entries = (List.range n).map fun i => (List.range n).map (original i)) :
    cachedPairLookup original entries = original := by
  subst entries
  funext i
  simp only [cachedPairLookup, List.getElem?_map, getRange]
  by_cases hi : i < n
  · simp only [ite_eq_left hi, Option.map_some, Option.getD_some]
    exact cachedLookup_eq _ n _ rfl
  · simp only [ite_eq_right hi, Option.map_none, Option.getD_none]
    rfl

private theorem dropEmptyMul (p q : Poly) : (if p.isEmpty then [] else mul p q) = mul p q := by
  cases p <;> rfl

deriving instance DecidableEq for DaisyRips.CorankThreeSparseGap.Term

/-- These polynomials use just the loop and the independent girth coordinate.
Every count domain uses this same table. -/
structure GapCoefficients where
  candidate : Poly
  flat : List Poly
  pair : List (List Poly)
  price : List (List Poly)
  singleton : Poly
  deriving DecidableEq

def gapCoefficients (A : ℕ) (adjustment : ℕ → ℕ → ℚ) : GapCoefficients :=
  let weights := List.range (A + 1)
  ⟨girthFirst (CorankThreeBridgePoly.candidateLossP A),
    weights.map (fun i => girthFirst (flatP A i)),
    weights.map (fun i => weights.map fun j => girthFirst (pairP A i j)),
    weights.map (fun i => weights.map fun j => girthFirst (anchoredPriceP A adjustment i j)),
    girthFirst (singletonCostP A)⟩

/-- Assemble the gap with precomputed loop/girth polynomials. -/
def anchoredGapBeforeGirth_precomputed (A : ℕ) (scaleFactor : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (coefficients : GapCoefficients) (family : ℕ) (C : Chamber) : Poly :=
  let counts := fun i => prependVariable (familyCountsP A family C i)
  let f := cachedLookup (fun i => girthFirst (flatP A i)) coefficients.flat
  let pair := cachedPairLookup (fun i j => girthFirst (pairP A i j)) coefficients.pair
  let price := cachedPairLookup (fun i j => girthFirst (anchoredPriceP A adjustment i j)) coefficients.price
  let k := scaleFactor / (A.choose 2 : ℚ)
  let point := fun i =>
    if (counts i).isEmpty then [] else mul (counts i) (sub (f i) (f 0))
  let charge := fun w (i, j) =>
    let m := multiplicityP counts i j
    if m.isEmpty then [] else mul m (w i j)
  let baseline := add (add (f 0) (sum point (familyWeights A family)))
    (sum (charge pair) (familyPairs A family A))
  let budget := sum (charge price) (familyPairs A family (A - 1))
  let L := sub coefficients.candidate baseline
  sub (add (scale scaleFactor L)
      (scale k (mul coefficients.singleton (chooseTwo (counts 1)))))
    (scale k budget)

theorem anchoredGapBeforeGirth_eq_precomputed (A : ℕ) (scaleFactor : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (coefficients : GapCoefficients) (h : coefficients = gapCoefficients A adjustment)
    (family : ℕ) (C : Chamber) :
    anchoredGapBeforeGirth A scaleFactor adjustment family C =
      anchoredGapBeforeGirth_precomputed A scaleFactor adjustment coefficients family C := by
  subst coefficients
  unfold anchoredGapBeforeGirth_precomputed
  dsimp only [gapCoefficients]
  rw [cachedLookup_eq _ (A + 1) _ rfl, cachedPairLookup_eq _ (A + 1) _ rfl,
    cachedPairLookup_eq _ (A + 1) _ rfl]
  simp only [dropEmptyMul]
  rfl


/-! ### Regrouped coefficients for the dense gap check -/

private def unnormalizedPairCount (counts : ℕ → Poly) (i j : ℕ) : Poly :=
  if i = j then mul (counts i) (sub (counts i) (scalar 1)) else mul (counts i) (counts j)

private def combinedPairCoefficient (A : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (i j : ℕ) : Poly :=
  let k := s / (A.choose 2 : ℚ)
  let charge := if i + j ≤ A - 1 then scale k (girthFirst (anchoredPriceP A adjustment i j)) else []
  let factor : ℚ := if i = j then 1 / 2 else 1
  scale factor (sub (scale (-s) (girthFirst (pairP A i j))) charge)

private theorem eval_combinedPair (A : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (x : ℕ → ℚ) (counts : ℕ → Poly) (i j : ℕ) :
    eval x (mul (unnormalizedPairCount counts i j) (combinedPairCoefficient A s adjustment i j)) =
      -s * (eval x (multiplicityP counts i j) * eval x (girthFirst (pairP A i j))) -
        (if i + j ≤ A - 1 then s / (A.choose 2 : ℚ) *
          (eval x (multiplicityP counts i j) * eval x (girthFirst (anchoredPriceP A adjustment i j))) else 0) := by
  by_cases hd : i = j
  · subst i
    by_cases hp : j + j ≤ A - 1 <;>
      simp [unnormalizedPairCount, combinedPairCoefficient, multiplicityP, hp, eval] <;> ring
  · by_cases hp : i + j ≤ A - 1 <;>
      simp [unnormalizedPairCount, combinedPairCoefficient, multiplicityP, hd, hp, eval] <;> ring

private theorem familyPairs_as_filter (A family cap : ℕ) (hcap : cap ≤ A) :
    familyPairs A family cap = (familyPairs A family A).filter (fun (i, j) => i + j ≤ cap) := by
  unfold familyPairs boundedPairs
  rw [List.filter_flatMap]
  apply congrArg ((familyWeights A family).flatMap)
  funext i
  rw [List.filter_map, List.filter_filter]
  apply congrArg (fun l : List ℕ => l.map (i, ·))
  apply congrArg ((familyWeights A family).filter ·)
  funext j
  change decide (i ≤ j ∧ i + j ≤ cap) =
    (decide (i + j ≤ cap) && decide (i ≤ j ∧ i + j ≤ A))
  by_cases hc : i + j ≤ cap
  · have hA := hc.trans hcap
    by_cases h : i ≤ j <;> simp [hc, hA, h]
  · simp [hc]

private theorem sum_with_filter {α : Type*} (p : α → Bool) (F : α → ℚ) (xs : List α) :
    (xs.map (fun x => if p x then F x else 0)).sum = ((xs.filter p).map F).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h, ih]

private theorem sum_map_sub_rat {α : Type*} (f g : α → ℚ) (xs : List α) :
    (xs.map (fun a => f a - g a)).sum = (xs.map f).sum - (xs.map g).sum := by
  simp only [sub_eq_add_neg, List.sum_map_add, List.sum_neg, List.map_map, Function.comp_def]

private theorem combinedPairSum_eq (A family : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (x : ℕ → ℚ) (counts : ℕ → Poly) :
    eval x (sum (fun p ↦ mul (unnormalizedPairCount counts p.1 p.2)
      (combinedPairCoefficient A s adjustment p.1 p.2)) (familyPairs A family A)) =
      -s * eval x (pairSumP A family A counts fun i j => girthFirst (pairP A i j)) -
        (s / (A.choose 2 : ℚ)) * eval x (budgetBeforeGirth A adjustment family counts) := by
  simp only [pairSumP, eval_sum, eval_combinedPair, sum_map_sub_rat, List.sum_map_mul_left]
  simp only [eval_mul]
  have hprice := sum_with_filter (fun p : ℕ × ℕ => decide (p.1 + p.2 ≤ A - 1))
    (fun p => s / (A.choose 2 : ℚ) * (eval x (multiplicityP counts p.1 p.2) *
      eval x (girthFirst (anchoredPriceP A adjustment p.1 p.2)))) (familyPairs A family A)
  simp only [decide_eq_true_eq] at hprice
  rw [hprice, ← familyPairs_as_filter A family (A - 1) (Nat.sub_le A 1),
    List.sum_map_mul_left, budgetBeforeGirth, pairSumP, eval_sum]
  simp only [eval_mul]

private theorem familyPairs_nodup_for_basis (A f cap : ℕ) (hf : A / 2 ≤ f) :
    (familyPairs A f cap).Nodup := by
  have hweights := familyWeights_nodup A f hf
  unfold familyPairs boundedPairs
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro j _
    exact (hweights.filter _).map (fun _ _ h => congrArg Prod.snd h)
  · apply hweights.imp
    intro i j hij
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y, _, hxy⟩ := List.mem_map.mp hq
    exact hij (congrArg Prod.fst hxy).symm

private theorem familyPairs_count_singletons (A f : ℕ) (hA : 4 ≤ A) (hf : A / 2 ≤ f) (hf' : f < A) :
    (familyPairs A f A).count (1, 1) = 1 := by
  apply List.nodup_iff_count_eq_one.mp (familyPairs_nodup_for_basis A f A hf)
  have hr : 0 < residualMaxWeight A f := by
    unfold residualMaxWeight
    split <;> omega
  have h₁ : 1 ∈ familyWeights A f := mem_familyWeights.mpr (Or.inl ⟨Nat.zero_lt_one, hr⟩)
  exact mem_boundedPairs.mpr ⟨h₁, h₁, le_rfl, by omega⟩

private theorem sum_select_eq_count {α : Type*} [DecidableEq α] (xs : List α) (a : α) (q : ℚ) :
    (xs.map fun x => if x = a then q else 0).sum = (xs.count a : ℚ) * q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = a
    · simp [h, ih]
      ring
    · simp [h, ih]

private def fusedPairCoefficient (A : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (i j : ℕ) : Poly :=
  add (combinedPairCoefficient A s adjustment i j)
    (if (i, j) = (1, 1) then
      scale (s / (A.choose 2 : ℚ) / 2) (girthFirst (singletonCostP A)) else [])

private theorem eval_fusedPair (A : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (x : ℕ → ℚ) (counts : ℕ → Poly) (p : ℕ × ℕ) :
    eval x (mul (unnormalizedPairCount counts p.1 p.2) (fusedPairCoefficient A s adjustment p.1 p.2)) =
      eval x (mul (unnormalizedPairCount counts p.1 p.2) (combinedPairCoefficient A s adjustment p.1 p.2)) +
        (if p = (1, 1) then s / (A.choose 2 : ℚ) *
          eval x (mul (girthFirst (singletonCostP A)) (chooseTwo (counts 1))) else 0) := by
  by_cases hp : p = (1, 1)
  · subst p
    simp [fusedPairCoefficient, unnormalizedPairCount, eval_chooseTwo]
    ring
  · rcases p with ⟨i, j⟩
    simp [fusedPairCoefficient, hp, eval]

private theorem fusedPairSum_eq (A f : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (x : ℕ → ℚ) (counts : ℕ → Poly) (hA : 4 ≤ A) (hf : A / 2 ≤ f) (hf' : f < A) :
    eval x (sum (fun p ↦ mul (unnormalizedPairCount counts p.1 p.2)
      (fusedPairCoefficient A s adjustment p.1 p.2)) (familyPairs A f A)) =
      eval x (sum (fun p ↦ mul (unnormalizedPairCount counts p.1 p.2)
        (combinedPairCoefficient A s adjustment p.1 p.2)) (familyPairs A f A)) +
        s / (A.choose 2 : ℚ) * eval x (mul (girthFirst (singletonCostP A)) (chooseTwo (counts 1))) := by
  simp only [eval_sum, eval_fusedPair, List.sum_map_add, sum_select_eq_count,
    familyPairs_count_singletons A f hA hf hf', Nat.cast_one, one_mul]

private def combinedPointCoefficient (A : ℕ) (s : ℚ) (i : ℕ) : Poly :=
  scale (-s) (sub (girthFirst (flatP A i)) (girthFirst (flatP A 0)))

private theorem combinedPointSum_eq (A family : ℕ) (s : ℚ)
    (x : ℕ → ℚ) (counts : ℕ → Poly) :
    eval x (sum (fun i => mul (counts i) (combinedPointCoefficient A s i)) (familyWeights A family)) =
      -s * eval x (sum (fun i => mul (counts i) (sub (girthFirst (flatP A i)) (girthFirst (flatP A 0))))
        (familyWeights A family)) := by
  rw [eval_sum, eval_sum, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [combinedPointCoefficient, eval_mul, eval_scale]
  ring

/-- Precompute the scaled point and pair contributions before using the
affine class counts. Pair terms with repeated weights incorporate the
factor of one half from the binomial coefficient. -/
structure CombinedGapCoefficients where
  fixed : Poly
  points : List Poly
  pairs : List (List Poly)
  deriving DecidableEq

def combinedGapCoefficients (A : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ) : CombinedGapCoefficients :=
  let weights := List.range (A + 1)
  ⟨scale s (sub (girthFirst (CorankThreeBridgePoly.candidateLossP A)) (girthFirst (flatP A 0))),
    weights.map (combinedPointCoefficient A s),
    weights.map (fun i => weights.map (fusedPairCoefficient A s adjustment i))⟩

def anchoredGapBeforeGirth_combined (A : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (table : CombinedGapCoefficients) (family : ℕ) (C : Chamber) : Poly :=
  let counts := fun i => prependVariable (familyCountsP A family C i)
  let point := cachedLookup (combinedPointCoefficient A s) table.points
  let pair := cachedPairLookup (fusedPairCoefficient A s adjustment) table.pairs
  let contribution := fun (i, j) =>
    let m := unnormalizedPairCount counts i j
    if m.isEmpty then [] else mul m (pair i j)
  let pointSum := sum (fun i => if (counts i).isEmpty then [] else mul (counts i) (point i))
    (familyWeights A family)
  add (add table.fixed pointSum) (sum contribution (familyPairs A family A))

theorem eval_anchoredGapBeforeGirth_combined (A : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (table : CombinedGapCoefficients) (h : table = combinedGapCoefficients A s adjustment)
    (family : ℕ) (C : Chamber) (x : ℕ → ℚ) (hA : 4 ≤ A)
    (hf : A / 2 ≤ family) (hf' : family < A) :
    eval x (anchoredGapBeforeGirth_combined A s adjustment table family C) =
      eval x (anchoredGapBeforeGirth A s adjustment family C) := by
  subst table
  unfold anchoredGapBeforeGirth_combined
  dsimp only [combinedGapCoefficients]
  rw [cachedLookup_eq _ (A + 1) _ rfl, cachedPairLookup_eq _ (A + 1) _ rfl]
  simp only [dropEmptyMul, eval_add, combinedPointSum_eq, fusedPairSum_eq _ _ _ _ _ _ hA hf hf',
    combinedPairSum_eq,
    anchoredGapBeforeGirth, baselineLossBeforeGirth, baselineLossP, eval_sub, eval_scale, eval_mul, eval_chooseTwo]
  ring

private theorem eval_combined_substituteGirth_eq (A : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (table : CombinedGapCoefficients) (h : table = combinedGapCoefficients A s adjustment)
    (family : ℕ) (C : Chamber) (x : ℕ → ℚ) (hA : 4 ≤ A)
    (hf : A / 2 ≤ family) (hf' : family < A) :
    eval x (substituteGirth C (anchoredGapBeforeGirth_combined A s adjustment table family C)) =
      eval x (anchoredGapP A s adjustment family C) := by
  simp only [anchoredGapP, substituteGirth, eval_horner_first_variable]
  exact eval_anchoredGapBeforeGirth_combined A s adjustment table h family C _ hA hf hf'

theorem combined_substituteGirth_eq (A : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (table : CombinedGapCoefficients) (h : table = combinedGapCoefficients A s adjustment)
    (family : ℕ) (C : Chamber) (hA : 4 ≤ A) (hf : A / 2 ≤ family) (hf' : family < A) :
    asPolynomial (substituteGirth C (anchoredGapBeforeGirth_combined A s adjustment table family C)) =
      asPolynomial (anchoredGapP A s adjustment family C) :=
  MvPolynomial.funext fun x => by
    simpa only [eval_asPolynomial] using
      eval_combined_substituteGirth_eq A s adjustment table h family C x hA hf hf'

def combinedRowValid (A : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ) (table : CombinedGapCoefficients)
    (minimum : ℚ) (row : ℕ × Chamber) : Bool :=
  anchoredRowCheck row.2 (anchoredGapBeforeGirth_combined A s adjustment table row.1 row.2) minimum

theorem combinedRow_nonnegative_integral_coefficients (A : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (table : CombinedGapCoefficients) (htable : table = combinedGapCoefficients A s adjustment)
    (minimum : ℚ) {family : ℕ} {C : Chamber} (hA : 4 ≤ A) (hf : A / 2 ≤ family) (hf' : family < A)
    (hrow : combinedRowValid A s adjustment table minimum (family, C) = true) (d : ℕ →₀ ℕ) :
    let c := (asPolynomial (anchoredGapP A s adjustment family C)).coeff d
    0 ≤ c ∧ c.den = 1 := by
  dsimp only
  rw [← combined_substituteGirth_eq A s adjustment table htable family C hA hf hf']
  exact anchoredRowCheck_coefficients C
    (anchoredGapBeforeGirth_combined A s adjustment table family C) minimum hrow d

theorem combinedGap_ge_minimum_of_mem (A : ℕ) (s : ℚ) (adjustment : ℕ → ℕ → ℚ)
    (table : CombinedGapCoefficients) (htable : table = combinedGapCoefficients A s adjustment)
    (minimum : ℚ) (ell : ℕ) (x : ℕ → ℕ) {family : ℕ} {C : Chamber}
    (hA : 4 ≤ A) (hf : A / 2 ≤ family) (hf' : family < A)
    (hrow : combinedRowValid A s adjustment table minimum (family, C) = true) :
    minimum ≤ anchoredGap A s adjustment ell (C.girthOffset x) family (C.singletons x) (C.count x) := by
  rw [← eval_anchoredGapP A (by omega) s adjustment ell x family C,
    ← eval_combined_substituteGirth_eq A s adjustment table htable family C _ hA hf hf']
  exact anchoredRowCheck_minimum C
    (anchoredGapBeforeGirth_combined A s adjustment table family C) minimum ell x hrow

theorem anchoredGap_ge_minimum_of_combined_certificate (A : ℕ) (hA : 4 ≤ A)
    (s : ℚ) (adjustment : ℕ → ℕ → ℚ) (table : CombinedGapCoefficients)
    (htable : table = combinedGapCoefficients A s adjustment)
    (minimum : ℚ) (ell u f p : ℕ) (counts : ℕ → ℕ)
    (hcert : (CorankThreeWeightedProfile.gapChambers A).all
      (combinedRowValid A s adjustment table minimum) = true)
    (hf : A / 2 ≤ f) (hf' : f < A)
    (hm : p + smallerMass counts (residualMaxWeight A f) = u + residualMassThreshold A f)
    (hn : f = A / 2 → ∃ j, 2 ≤ j ∧ j ≤ A / 2 ∧ 0 < counts j) :
    minimum ≤ anchoredGap A s adjustment ell u f p counts :=
  gap_ge_minimum_of_checked_chambers A hA minimum _ (fun u p => anchoredGap A s adjustment ell u f p)
    f p u counts hcert hf hf' hm hn
    (fun _ x h => combinedGap_ge_minimum_of_mem A s adjustment table htable minimum ell x hA hf hf' h)
    (fun counts' hx => anchoredGap_congr_counts A s adjustment ell u f p counts' counts hx)

end DaisyRips.CorankThreeWeightedGap
