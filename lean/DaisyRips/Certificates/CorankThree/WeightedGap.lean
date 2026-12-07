/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.SparseGapPolynomial
import DaisyRips.Matroid.CorankThree.UniformMinimum
import DaisyRips.Certificates.CorankThree.WeightedLines
import DaisyRips.Certificates.CorankThree.WeightedProfiles

/-! The gap polynomials from the weighted dual-line comparison. -/

namespace DaisyRips.CorankThreeWeightedGap

open CorankThreeCapTen (Chamber smallerMass)
open CorankThreeSparseGap
open CorankThreeWeightedLine (flatP pairP eval_flatP eval_pairP singletonCostP eval_singletonCostP priceP eval_priceP)
open CorankThreeWeightedProfile (residualMaxWeight residualMassThreshold)

private def countsMassP (w : ℕ) : Poly :=
  match w with
  | 0 | 1 => []
  | k + 2 => add (countsMassP (k + 1)) (scale (k + 2 : ℕ) (var (k + 3)))

/-- The girth minus four as a polynomial on a count domain. -/
def girthOffsetP (C : Chamber) : Poly :=
  if C.tailWeight = 0 then var 1 else
    add (add (add (var 1) (countsMassP (C.tailWeight - 1)))
      (scale (C.tailWeight : ℚ) (var 2))) (scalar C.offset)

private def singletonP (C : Chamber) : Poly :=
  if C.tailWeight = 0 then add (var 1) (scalar C.offset) else var 1

private def countP (C : Chamber) (j : ℕ) : Poly :=
  if j < C.tailWeight then var (j + 1)
  else if j = C.tailWeight then add (scalar C.shift) (var 2)
  else scalar ((C.fixedCounts.lookup j).getD 0)

/-- Put the dual loop count in coordinate zero and shift the count coordinates by one. -/
def chamberVariables (ell : ℕ) (x : ℕ → ℕ) : ℕ → ℚ := fun i =>
  if i = 0 then (ell : ℚ) else x (i - 1)

private theorem eval_countsMassP (ell : ℕ) (x : ℕ → ℕ) (w : ℕ) :
    eval (chamberVariables ell x) (countsMassP w) = smallerMass x w := by
  induction w using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more w _ ih =>
    simp only [countsMassP, eval_add, eval_scale, eval_var, ih, smallerMass, Nat.cast_add, Nat.cast_mul]
    rfl

theorem eval_girthOffsetP (ell : ℕ) (x : ℕ → ℕ) (C : Chamber) :
    eval (chamberVariables ell x) (girthOffsetP C) = C.girthOffset x := by
  have hm := eval_countsMassP ell x (C.tailWeight - 1)
  unfold girthOffsetP Chamber.girthOffset
  split_ifs <;> simp [hm, chamberVariables]

private theorem eval_singletonP (ell : ℕ) (x : ℕ → ℕ) (C : Chamber) :
    eval (chamberVariables ell x) (singletonP C) = C.singletons x := by
  unfold singletonP Chamber.singletons
  split_ifs <;> simp [chamberVariables]

private theorem eval_countP (ell : ℕ) (x : ℕ → ℕ) (C : Chamber) (j : ℕ) :
    eval (chamberVariables ell x) (countP C j) = C.count x j := by
  unfold countP Chamber.count
  split_ifs with hj hj'
  · rw [eval_var]
    simp [chamberVariables]
  · simp [chamberVariables]
  · simp

def familyWeights (A family : ℕ) : List ℕ :=
  (List.range (residualMaxWeight A family)).map (· + 1) ++ if family = A / 2 then [] else [family]

theorem mem_familyWeights {A family i : ℕ} :
    i ∈ familyWeights A family ↔
      (0 < i ∧ i ≤ residualMaxWeight A family) ∨ (i = family ∧ family ≠ A / 2) := by
  have hrange : i ∈ (List.range (residualMaxWeight A family)).map (· + 1) ↔
      0 < i ∧ i ≤ residualMaxWeight A family := by
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact ⟨by omega, List.mem_range.mp hj⟩
    · rintro ⟨hi, hmax⟩
      exact List.mem_map.mpr ⟨i - 1, List.mem_range.mpr (by omega), Nat.sub_add_cancel hi⟩
  rw [familyWeights, List.mem_append, hrange]
  by_cases hf : family = A / 2 <;> simp [hf]

theorem familyWeights_nodup (A family : ℕ) (hf : A / 2 ≤ family) :
    (familyWeights A family).Nodup := by
  unfold familyWeights
  have hn := (List.nodup_range (n := residualMaxWeight A family)).map
    (show Function.Injective (fun i : ℕ => i + 1) from fun _ _ h => Nat.add_right_cancel h)
  by_cases he : family = A / 2
  · simpa [he] using hn
  rw [ite_eq_right he]
  refine List.nodup_append.mpr ⟨hn, by simp, ?_⟩
  intro i hi j hj
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
  have hkle := List.mem_range.mp hk
  rw [residualMaxWeight, ite_eq_right he] at hkle
  have hjf : j = family := by simpa using hj
  omega

def boundedPairs (types : List ℕ) (cap : ℕ) : List (ℕ × ℕ) :=
  types.flatMap fun i => ((types.filter fun j => i ≤ j ∧ i + j ≤ cap).map (i, ·))

theorem mem_boundedPairs {types : List ℕ} {cap i j : ℕ} :
    (i, j) ∈ boundedPairs types cap ↔ i ∈ types ∧ j ∈ types ∧ i ≤ j ∧ i + j ≤ cap := by
  constructor
  · intro h
    obtain ⟨i', hi, hpair⟩ := List.mem_flatMap.mp h
    obtain ⟨j', hj, hp⟩ := List.mem_map.mp hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    simpa only [List.mem_filter, decide_eq_true_eq, and_assoc] using And.intro hi hj
  · rintro ⟨hi, hj, hle, hcap⟩
    exact List.mem_flatMap.mpr ⟨i, hi,
      List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨hj, decide_eq_true ⟨hle, hcap⟩⟩, rfl⟩⟩

def familyPairs (A family cap : ℕ) : List (ℕ × ℕ) :=
  boundedPairs (familyWeights A family) cap

theorem familyPair_mass_le_cap {A family cap : ℕ} {p : ℕ × ℕ} (h : p ∈ familyPairs A family cap) :
    p.1 + p.2 ≤ cap :=
  (mem_boundedPairs.mp (show (p.1, p.2) ∈ boundedPairs (familyWeights A family) cap from h)).2.2.2

/-- The number of unordered pairs of distinct classes with weights i and j. -/
def multiplicityP (counts : ℕ → Poly) (i j : ℕ) : Poly :=
  if i = j then chooseTwo (counts i) else mul (counts i) (counts j)

def multiplicity (counts : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if i = j then (counts i).choose 2 else counts i * counts j

/-- The sum of a rational pair charge with the multiplicities of its weight types. -/
def pairChargeSum (A family cap : ℕ) (counts : ℕ → ℕ) (charge : ℕ → ℕ → ℚ) : ℚ :=
  ((familyPairs A family cap).map fun (i, j) => (multiplicity counts i j : ℚ) * charge i j).sum

theorem pairChargeSum_add (A family cap : ℕ) (counts : ℕ → ℕ) (p q : ℕ → ℕ → ℚ) :
    pairChargeSum A family cap counts (fun i j => p i j + q i j) =
      pairChargeSum A family cap counts p + pairChargeSum A family cap counts q := by
  simp only [pairChargeSum, ← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i, j⟩ _
  exact mul_add _ _ _

theorem eval_multiplicityP (x : ℕ → ℚ) (countsP : ℕ → Poly) (counts : ℕ → ℕ)
    (h : ∀ j, eval x (countsP j) = counts j) (i j : ℕ) :
    eval x (multiplicityP countsP i j) = multiplicity counts i j := by
  unfold multiplicityP multiplicity
  split_ifs <;> simp [h, Nat.cast_choose_two]

/-- The class count of a given weight, including the distinguished largest class. -/
def familyCountsP (A family : ℕ) (C : Chamber) (i : ℕ) : Poly :=
  if i = 1 then singletonP C else if i = family ∧ family ≠ A / 2 then scalar 1 else countP C i

def familyCounts (A family p : ℕ) (counts : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 1 then p else if i = family ∧ family ≠ A / 2 then 1 else counts i

theorem eval_familyCountsP (A ell : ℕ) (x : ℕ → ℕ) (family : ℕ) (C : Chamber) (i : ℕ) :
    eval (chamberVariables ell x) (familyCountsP A family C i) =
      familyCounts A family (C.singletons x) (C.count x) i := by
  unfold familyCountsP familyCounts
  split_ifs <;> simp [eval_singletonP, eval_countP ell x C i]

private def candidateLossP (A : ℕ) (u : Poly) : Poly :=
  let g := add u (scalar 4)
  let a := add g (scalar 2)
  let b := add g (scalar 1)
  let C := substitute u CorankThreeBridgePoly.CP
  let q := fun i => substitute u (CorankThreeBridgePoly.qP A i)
  scale ((2 : ℚ)^A)
    (add (sub (scale (1 / 2) (mul (mul a b) (add (q 0) (scale (3 / 4) C))))
        (scale (1 / 2) (mul (mul g a) (add (q 1) C))))
      (scale (1 / 8) (mul (mul g b) (add (q 2) C))))

private theorem eval_candidateLossP (A ell u : ℕ) (x : ℕ → ℚ) (U : Poly)
    (hl : x 0 = ell) (hu : eval x U = u) :
    eval x (candidateLossP A U) =
      corankThreeUniformCandidateLoss A (u + 4) (corankThreeUniformC u)
        (corankThreeUniformQ ell A u 0) (corankThreeUniformQ ell A u 1)
        (corankThreeUniformQ ell A u 2) := by
  simp only [candidateLossP, eval_scale, eval_add, eval_sub, eval_mul, eval_scalar, eval_substitute,
    hl, hu, corankThreeBridge_eval_C, corankThreeBridge_eval_q, corankThreeUniformCandidateLoss,
    Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Sum a polynomial charge over the available pairs, with their class multiplicities. -/
def pairSumP (A family cap : ℕ) (counts : ℕ → Poly) (charge : ℕ → ℕ → Poly) : Poly :=
  sum (fun (i, j) => mul (multiplicityP counts i j) (charge i j)) (familyPairs A family cap)

theorem eval_pairSumP (A family cap : ℕ) (x : ℕ → ℚ) (countsP : ℕ → Poly) (counts : ℕ → ℕ)
    (chargeP : ℕ → ℕ → Poly) (charge : ℕ → ℕ → ℚ)
    (hc : ∀ i, eval x (countsP i) = counts i)
    (he : ∀ i j, i + j ≤ cap → eval x (chargeP i j) = charge i j) :
    eval x (pairSumP A family cap countsP chargeP) =
      pairChargeSum A family cap counts charge := by
  rw [pairSumP, eval_sum, pairChargeSum]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i, j⟩ hij
  simp only [eval_mul, eval_multiplicityP x countsP counts hc, he i j (familyPair_mass_le_cap hij)]

/-- Assemble the baseline using an embedding of the bivariate flat and pair polynomials. -/
def baselineLossP (A family : ℕ) (embed : CorankThreeBridgePoly.Poly → Poly)
    (counts : ℕ → Poly) : Poly :=
  let f := fun i => embed (flatP A i)
  add (add (f 0) (sum (fun i => mul (counts i) (sub (f i) (f 0))) (familyWeights A family)))
    (pairSumP A family A counts fun i j => embed (pairP A i j))

def baselineLoss (A ell u family : ℕ) (counts : ℕ → ℕ) : ℚ :=
  let n := ell + A + (u + 4)
  let f := corankThreeUniformFlatKernel n ell
  f 0 + ((familyWeights A family).map fun i => (counts i : ℚ) * (f i - f 0)).sum +
    pairChargeSum A family A counts (corankThreeUniformPairTerm n ell)

theorem eval_baselineLossP (A ell u family : ℕ) (x : ℕ → ℚ)
    (embed : CorankThreeBridgePoly.Poly → Poly) (countsP : ℕ → Poly) (counts : ℕ → ℕ)
    (he : ∀ p, eval x (embed p) = CorankThreeBridgePoly.eval ell u p)
    (hc : ∀ j, eval x (countsP j) = counts j) :
    eval x (baselineLossP A family embed countsP) = baselineLoss A ell u family counts := by
  have hpair := eval_pairSumP A family A x countsP counts
    (fun i j => embed (pairP A i j)) (corankThreeUniformPairTerm (ell + A + (u + 4)) ell) hc
    (fun i j hij => (he _).trans (eval_pairP A ell u i j hij))
  simp only [baselineLossP, baselineLoss, eval_add, hpair, eval_sum, eval_mul, eval_sub,
    he, eval_flatP, hc]

/-- Caps whose published proof waives the budget in the largest-weight
family use zero here. Other caps still charge for the available pairs. -/
def budgetP (A : ℕ) (waive : Bool) (family : ℕ) (u : Poly) (counts : ℕ → Poly) : Poly :=
  if waive && decide (family = A - 1) then [] else
    pairSumP A family (A - 1) counts fun i j => substitute u (priceP A i j)

def budgetUsingPrice (A : ℕ) (waive : Bool) (raw : ℕ → ℕ → ℕ → ℕ → ℚ)
    (ell u family : ℕ) (counts : ℕ → ℕ) : ℚ :=
  if waive && decide (family = A - 1) then 0 else
    pairChargeSum A family (A - 1) counts (raw ell u)

def budget (A : ℕ) (waive : Bool) (ell u family : ℕ) (counts : ℕ → ℕ) : ℚ :=
  budgetUsingPrice A waive (CorankThreeWeightedLine.baseResourcePrice A) ell u family counts

private theorem eval_budgetP (A : ℕ) (hA : 3 ≤ A) (waive : Bool)
    (ell u family : ℕ) (x : ℕ → ℚ) (U : Poly)
    (countsP : ℕ → Poly) (counts : ℕ → ℕ) (hl : x 0 = ell) (hu : eval x U = u)
    (hc : ∀ j, eval x (countsP j) = counts j) :
    eval x (budgetP A waive family U countsP) = budget A waive ell u family counts := by
  unfold budgetP budget budgetUsingPrice
  split_ifs
  · rfl
  · refine eval_pairSumP A family (A - 1) x countsP counts _ _ hc ?_
    intro i j hij
    exact (eval_substitute x U _).trans (by
      rw [hl, hu, eval_priceP A hA ell u i j (hij.trans (Nat.sub_le A 1))]
      rfl)

/-- The scaled gap derived from the candidate, the pair baseline, and the
triangular resource budget. -/
def globalGap (A : ℕ) (scaleFactor : ℚ) (waive : Bool)
    (ell u family p : ℕ) (counts : ℕ → ℕ) : ℚ :=
  let n := ell + A + (u + 4)
  let a := familyCounts A family p counts
  let q := corankThreeUniformQ ell A u
  let L := corankThreeUniformCandidateLoss A (u + 4) (corankThreeUniformC u) (q 0) (q 1) (q 2) -
    baselineLoss A ell u family a
  let k := scaleFactor / (A.choose 2 : ℚ)
  scaleFactor * L + k * corankThreeUniformSingletonCost n ell A * (p.choose 2 : ℚ) -
    k * budget A waive ell u family a

/-- Substitute a chamber's affine counts and girth into the gap. -/
def globalGapP (A : ℕ) (scaleFactor : ℚ) (waive : Bool) (family : ℕ) (C : Chamber) : Poly :=
  let u := girthOffsetP C
  let a := familyCountsP A family C
  let L := sub (candidateLossP A u) (baselineLossP A family (substitute u) a)
  let k := scaleFactor / (A.choose 2 : ℚ)
  sub (add (scale scaleFactor L)
      (scale k (mul (substitute u (singletonCostP A)) (chooseTwo (singletonP C)))))
    (scale k (budgetP A waive family u a))

theorem eval_globalGapP (A : ℕ) (hA : 3 ≤ A) (scaleFactor : ℚ) (waive : Bool)
    (ell : ℕ) (x : ℕ → ℕ) (family : ℕ) (C : Chamber) :
    eval (chamberVariables ell x) (globalGapP A scaleFactor waive family C) =
      globalGap A scaleFactor waive ell (C.girthOffset x) family (C.singletons x) (C.count x) := by
  have hl : chamberVariables ell x 0 = ell := by simp [chamberVariables]
  have hu := eval_girthOffsetP ell x C
  have hc := fun i => eval_familyCountsP A ell x family C i
  have he (p : CorankThreeBridgePoly.Poly) :
      eval (chamberVariables ell x) (substitute (girthOffsetP C) p) =
        CorankThreeBridgePoly.eval ell (C.girthOffset x) p := by
    rw [eval_substitute, hl, hu]
  simp only [globalGapP, globalGap, eval_sub, eval_add, eval_scale, eval_mul, eval_substitute,
    eval_chooseTwo, eval_singletonP, hl, hu, eval_singletonCostP A hA,
    eval_candidateLossP _ _ _ _ _ hl hu, eval_baselineLossP _ _ _ _ _ _ _ _ he hc,
    eval_budgetP _ hA _ _ _ _ _ _ _ _ hl hu hc, Nat.cast_choose_two]
  ring

/-- Check positivity and integrality of the nonzero coefficients and
the stated minimum constant. -/
def rowValid (A : ℕ) (scaleFactor : ℚ) (waive : Bool) (minConstant : ℚ)
    (row : ℕ × Chamber) : Bool :=
  let p := globalGapP A scaleFactor waive row.1 row.2
  (support p).all (fun t => t.coeff > 0 && t.coeff.den == 1) &&
    decide (minConstant ≤ constant p)

theorem globalGap_ge_minimum_of_mem (A : ℕ) (hA : 3 ≤ A)
    (scaleFactor : ℚ) (waive : Bool) (minConstant : ℚ)
    (ell : ℕ) (x : ℕ → ℕ) {family : ℕ} {C : Chamber}
    (hrow : rowValid A scaleFactor waive minConstant (family, C) = true) :
    minConstant ≤ globalGap A scaleFactor waive ell (C.girthOffset x) family (C.singletons x) (C.count x) := by
  simp only [rowValid, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hp, hconst⟩ := hrow
  rw [← eval_globalGapP A hA scaleFactor waive ell x family C]
  apply hconst.trans
  apply eval_ge_constant _ (fun i => by unfold chamberVariables; split_ifs <;> positivity)
  intro t ht
  by_cases hz : t.coeff = 0
  · simp [hz]
  · have hs : t ∈ support (globalGapP A scaleFactor waive family C) :=
      List.mem_filter.mpr ⟨ht, by simpa using hz⟩
    have hh := List.all_eq_true.mp hp t hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1.le

theorem familyCounts_congr (A family p : ℕ) {counts₁ counts : ℕ → ℕ}
    (hx : ∀ i, 2 ≤ i → i ≤ residualMaxWeight A family → counts₁ i = counts i)
    (i : ℕ) (hi : i ∈ familyWeights A family) :
    familyCounts A family p counts₁ i = familyCounts A family p counts i := by
  unfold familyCounts
  split_ifs with h₁ h₂
  · rfl
  · rfl
  · rcases mem_familyWeights.mp hi with ⟨_, hmax⟩ | hfamily
    · exact hx _ (by omega) hmax
    · exact (h₂ hfamily).elim


theorem familyPairMultiplicity_congr (A family p cap : ℕ) {counts₁ counts : ℕ → ℕ}
    (hx : ∀ i, 2 ≤ i → i ≤ residualMaxWeight A family → counts₁ i = counts i)
    {i j : ℕ} (h : (i, j) ∈ familyPairs A family cap) :
    multiplicity (familyCounts A family p counts₁) i j =
      multiplicity (familyCounts A family p counts) i j := by
  obtain ⟨hi, hj, _⟩ := mem_boundedPairs.mp
    (show (i, j) ∈ boundedPairs (familyWeights A family) cap from h)
  simp only [multiplicity, familyCounts_congr A family p hx i hi, familyCounts_congr A family p hx j hj]

/-- Pair charges depend only on counts of weights admitted by the family. -/
theorem sum_pairCharges_congr_counts (A family p cap : ℕ) {counts₁ counts : ℕ → ℕ}
    (hx : ∀ i, 2 ≤ i → i ≤ residualMaxWeight A family → counts₁ i = counts i)
    (charge : ℕ → ℕ → ℚ) :
    pairChargeSum A family cap (familyCounts A family p counts₁) charge =
      pairChargeSum A family cap (familyCounts A family p counts) charge := by
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i, j⟩ hij
  simp only [familyPairMultiplicity_congr A family p cap hx hij]

/-- Residual counts outside the weight range of a family do not affect its gap. -/
theorem globalGap_congr_counts (A : ℕ) (scaleFactor : ℚ) (waive : Bool)
    (ell u family p : ℕ) (counts₁ counts : ℕ → ℕ)
    (hx : ∀ i, 2 ≤ i → i ≤ residualMaxWeight A family → counts₁ i = counts i) :
    globalGap A scaleFactor waive ell u family p counts₁ =
      globalGap A scaleFactor waive ell u family p counts := by
  have hfsem := familyCounts_congr A family p hx
  have hb : baselineLoss A ell u family (familyCounts A family p counts₁) =
      baselineLoss A ell u family (familyCounts A family p counts) := by
    unfold baselineLoss
    dsimp only
    apply congrArg₂ (· + ·)
    · apply congrArg (corankThreeUniformFlatKernel (ell + A + (u + 4)) ell 0 + ·)
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      rw [hfsem i hi]
    · exact sum_pairCharges_congr_counts A family p A hx _
  have hv : budget A waive ell u family (familyCounts A family p counts₁) =
      budget A waive ell u family (familyCounts A family p counts) := by
    unfold budget budgetUsingPrice
    split_ifs
    · rfl
    · exact sum_pairCharges_congr_counts A family p (A - 1) hx _
  simp only [globalGap, hb, hv]

/-- Transfer a bound on checked chamber coordinates to a profile with the same relevant counts. -/
theorem gap_ge_minimum_of_checked_chambers (A : ℕ) (hA : 4 ≤ A)
    (minimum : ℚ) (row : ℕ × Chamber → Bool) (gap : ℕ → ℕ → (ℕ → ℕ) → ℚ)
    (f p u : ℕ) (counts : ℕ → ℕ)
    (hcert : (CorankThreeWeightedProfile.gapChambers A).all row = true)
    (hf : A / 2 ≤ f) (hf' : f < A)
    (hm : p + smallerMass counts (residualMaxWeight A f) = u + residualMassThreshold A f)
    (hn : f = A / 2 → ∃ j, 2 ≤ j ∧ j ≤ A / 2 ∧ 0 < counts j)
    (hrow : ∀ C x, row (f, C) = true → minimum ≤ gap (C.girthOffset x) (C.singletons x) (C.count x))
    (hcongr : ∀ counts', (∀ i, 2 ≤ i → i ≤ residualMaxWeight A f → counts' i = counts i) →
      gap u p counts' = gap u p counts) :
    minimum ≤ gap u p counts := by
  obtain ⟨C, hC, x, hp, hu, hx⟩ :=
    CorankThreeWeightedProfile.gapChambers_cover A f p u counts hA hf hf' hm hn
  have h := hrow C x (List.all_eq_true.mp hcert (f, C) hC)
  rwa [hp, hu, hcongr _ hx] at h

/-- The gap is bounded below for all admissible counts once each recursively
generated domain has been checked. -/
theorem globalGap_ge_minimum_of_certificate (A : ℕ) (hA : 4 ≤ A)
    (scaleFactor : ℚ) (waive : Bool) (minConstant : ℚ)
    (ell u family p : ℕ) (counts : ℕ → ℕ)
    (hcert : (CorankThreeWeightedProfile.gapChambers A).all
      (rowValid A scaleFactor waive minConstant) = true)
    (hf : A / 2 ≤ family) (hf' : family < A)
    (hm : p + smallerMass counts (residualMaxWeight A family) =
      u + residualMassThreshold A family)
    (hn : family = A / 2 → ∃ i, 2 ≤ i ∧ i ≤ A / 2 ∧ 0 < counts i) :
    minConstant ≤ globalGap A scaleFactor waive ell u family p counts :=
  gap_ge_minimum_of_checked_chambers A hA minConstant _ (fun u p => globalGap A scaleFactor waive ell u family p)
    family p u counts hcert hf hf' hm hn
    (fun _ x h => globalGap_ge_minimum_of_mem A (by omega) scaleFactor waive minConstant ell x h)
    (fun counts' hx => globalGap_congr_counts A scaleFactor waive ell u family p counts' counts hx)

/-- The normalized pair baseline with the correction from the resource budget. -/
def normalizedPairBound (A : ℕ) (waive : Bool) (ell u family p : ℕ) (counts : ℕ → ℕ) : ℚ :=
  let n := ell + A + (u + 4)
  let a := familyCounts A family p counts
  (-baselineLoss A ell u family a) +
    (corankThreeUniformSingletonCost n ell A * (p.choose 2 : ℚ) - budget A waive ell u family a) /
      (A.choose 2 : ℚ)

theorem globalGap_eq_scaled_pairBound (A : ℕ) (hA : 2 ≤ A) (scaleFactor : ℚ)
    (waive : Bool) (ell u family p : ℕ) (counts : ℕ → ℕ) :
    let n := ell + A + (u + 4)
    globalGap A scaleFactor waive ell u family p counts =
      scaleFactor * (corankThreePriceScale ell *
        (matroidBooleanBeta n - corankThreeCandidateValue n (u + 4)) +
        normalizedPairBound A waive ell u family p counts) := by
  dsimp only
  rw [corankThreeUniform_candidate_loss_eq ell A u hA, ← mul_assoc,
    corankThreeUniform_priceScale_mul_scale, one_mul]
  unfold globalGap normalizedPairBound
  ring

/-- Undo the price normalization and the scale of a pair-budget certificate. -/
theorem sphereGap_ge_of_normalizedPairBound (ell : ℕ)
    {scaleFactor gap pairBound beta candidate b : ℚ} (hscale : 0 < scaleFactor)
    (hgap : gap = scaleFactor * (corankThreePriceScale ell * (beta - candidate) + pairBound))
    (hbound : pairBound ≤ corankThreePriceScale ell * (b - beta)) :
    (2 : ℚ)^ell * gap / (24 * scaleFactor) ≤ b - candidate := by
  let s := corankThreeUniformScale ell
  let k := corankThreePriceScale ell
  have he : k * s = 1 := corankThreeUniform_priceScale_mul_scale ell
  have hB := mul_le_mul_of_nonneg_right hbound (corankThreeUniformScale_pos ell).le
  change pairBound * s ≤ k * (b - beta) * s at hB
  rw [mul_right_comm, he, one_mul] at hB
  rw [hgap, show (2 : ℚ)^ell = 24 * s by unfold s corankThreeUniformScale; ring,
    mul_mul_mul_comm, mul_div_cancel_left₀ _ (by positivity)]
  change s * (k * (beta - candidate) + pairBound) ≤ _
  rw [mul_add, ← mul_assoc, mul_comm s k, he, one_mul, mul_comm s pairBound]
  linarith only [hB]

/-- Translate a normalized lower bound into the actual sphere-count gap. -/
theorem sphereGap_ge_globalGap_of_pairBound (A : ℕ) (hA : 2 ≤ A) (scaleFactor : ℚ)
    (hscale : 0 < scaleFactor) (waive : Bool)
    (ell u family p : ℕ) (counts : ℕ → ℕ) (b : ℚ)
    (h : normalizedPairBound A waive ell u family p counts ≤
      corankThreePriceScale ell * (b - matroidBooleanBeta (ell + A + (u + 4)))) :
    (2 : ℚ)^ell * globalGap A scaleFactor waive ell u family p counts / (24 * scaleFactor) ≤
      b - corankThreeCandidateValue (ell + A + (u + 4)) (u + 4) :=
  sphereGap_ge_of_normalizedPairBound ell hscale
    (globalGap_eq_scaled_pairBound A hA scaleFactor waive ell u family p counts) h

end DaisyRips.CorankThreeWeightedGap
