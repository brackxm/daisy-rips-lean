/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.Shared.SingletonLineDensity
import DaisyRips.Certificates.CorankThree.CapBridge.Certificate
import DaisyRips.Matroid.CorankThree.UniformAnchorSigns

/-! Polynomial line costs and certificates for triangular resource prices. -/

open Finset
open scoped Classical

namespace DaisyRips

namespace CorankThreeWeightedGap

/-- A resource price is used only on pairs with room for a third point. -/
def cappedResourcePrice (A : ℕ) (raw : ℕ → ℕ → ℕ → ℕ → ℚ)
    (ell u : ℕ) (waive : Bool) (i j : ℕ) : ℚ :=
  if waive || decide (A ≤ i + j) then 0 else raw ell u i j

theorem cappedResourcePrice_comm (A : ℕ) (raw : ℕ → ℕ → ℕ → ℕ → ℚ)
    (hcomm : ∀ ell u i j, raw ell u i j = raw ell u j i)
    (ell u : ℕ) (waive : Bool) (i j : ℕ) :
    cappedResourcePrice A raw ell u waive i j = cappedResourcePrice A raw ell u waive j i := by
  simp only [cappedResourcePrice, Nat.add_comm i j]
  split <;> simp [hcomm]

end CorankThreeWeightedGap

namespace CorankThreeWeightedLine

open CorankThreeBridgePoly
open CorankThreeWeightedGap (cappedResourcePrice cappedResourcePrice_comm)

/-- All occurrences of unordered pairs of point weights, including repeated weights. -/
def weightPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | i :: rest => (rest.map fun j => (i, j)) ++ weightPairs rest

private theorem pairSum_insert {α : Type*} (S : Finset α)
    (w : α → α → ℚ) (hw : ∀ i j, w i j = w j i) (i : α) (hi : i ∉ S) :
    corankThreePairSum (insert i S) w = (∑ j ∈ S, w i j) + corankThreePairSum S w := by
  unfold corankThreePairSum
  rw [Finset.sum_insert hi, Finset.erase_insert hi]
  have hrow (j : α) (hj : j ∈ S) :
      ∑ k ∈ (insert i S).erase j, w j k = w i j + ∑ k ∈ S.erase j, w j k := by
    rw [Finset.erase_insert_of_ne (show i ≠ j by
      intro h
      exact hi (h.symm ▸ hj)), Finset.sum_insert (fun h => hi (Finset.mem_of_mem_erase h)), hw j i]
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  ring

private theorem weightedPairs_sum {α : Type*}
    (points : List α) (h : points.Nodup) (a : α → ℕ)
    (w : ℕ → ℕ → ℚ) (hw : ∀ i j, w i j = w j i) :
    ((weightPairs (points.map a)).map fun (i, j) => w i j).sum =
      corankThreePairSum points.toFinset (fun i j => w (a i) (a j)) := by
  induction points with
  | nil => simp [weightPairs, corankThreePairSum]
  | cons i rest ih =>
    obtain ⟨hi, hrest⟩ := List.nodup_cons.mp h
    simp only [List.map_cons, weightPairs, List.map_append, List.sum_append, List.map_map,
      List.toFinset_cons]
    rw [ih hrest, pairSum_insert rest.toFinset _ (fun j k => hw (a j) (a k)) i (by simpa using hi)]
    rw [← List.sum_toFinset _ hrest]
    rfl


private theorem pair_mass_le {p : ℕ × ℕ} {weights : List ℕ}
    (h : p ∈ weightPairs weights) : p.1 + p.2 ≤ weights.sum := by
  induction weights with
  | nil => simp [weightPairs] at h
  | cons i rest ih =>
    simp only [weightPairs, List.mem_append, List.mem_map, List.sum_cons] at h ⊢
    obtain ⟨j, hj, rfl⟩ | hp := h
    · exact Nat.add_le_add_left (List.le_sum_of_mem hj) _
    · exact (ih hp).trans (Nat.le_add_left _ _)

/-- Enumerate decreasing positive partitions of a mass, with a bound on the
largest part and fuel limiting the length. -/
private def partitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, m, _ => if m = 0 then [[]] else []
  | fuel + 1, m, b =>
    if m = 0 then [[]] else (List.range (min m b)).flatMap fun i =>
      (partitions fuel (m - (i + 1)) (i + 1)).map ((i + 1) :: ·)

private theorem partitions_sound {fuel b mass : ℕ} {weights : List ℕ}
    (h : weights ∈ partitions fuel mass b) :
    weights.sum = mass ∧ (∀ i ∈ weights, 0 < i ∧ i ≤ b) ∧ weights.Pairwise (· ≥ ·) := by
  induction fuel generalizing mass b weights with
  | zero =>
    by_cases hm : mass = 0
    · simp [partitions, hm] at h
      simp [h, hm]
    · simp [partitions, hm] at h
  | succ fuel ih =>
    by_cases hm : mass = 0
    · simp [partitions, hm] at h
      simp [h, hm]
    · simp only [partitions, hm, ite_false, List.mem_flatMap, List.mem_range, List.mem_map] at h
      obtain ⟨i, hi, rest, hr, rfl⟩ := h
      obtain ⟨hs, hp, hsort⟩ := ih hr
      have hib : i + 1 ≤ b := by omega
      refine ⟨by simp only [List.sum_cons, hs]; omega, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨by omega, hib⟩
        · exact ⟨(hp j hj).1, (hp j hj).2.trans hib⟩
      · exact List.pairwise_cons.mpr ⟨fun j hj => (hp j hj).2, hsort⟩


private theorem mem_partitions_of {weights : List ℕ} (fuel b : ℕ)
    (hlen : weights.length ≤ fuel) (hpos : ∀ i ∈ weights, 0 < i)
    (hb : ∀ i ∈ weights, i ≤ b) (hs : weights.Pairwise (· ≥ ·)) :
    weights ∈ partitions fuel weights.sum b := by
  induction weights generalizing fuel b with
  | nil => cases fuel <;> simp [partitions]
  | cons i rest ih =>
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      have hi := hpos i (by simp)
      have hib := hb i (by simp)
      have hsum : i + rest.sum ≠ 0 := by omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      simp only [List.sum_cons, partitions, hsum, ite_false, List.mem_flatMap, List.mem_range]
      refine ⟨j, by omega, List.mem_map.mpr ⟨rest, ?_, rfl⟩⟩
      rw [show j + 1 + rest.sum - (j + 1) = rest.sum by omega]
      exact ih fuel (j + 1) (by simpa using hlen)
        (fun i hi => hpos i (by simp [hi])) (List.pairwise_cons.mp hs).1 (List.pairwise_cons.mp hs).2

private theorem weight_le_mass {weights : List ℕ} {i : ℕ}
    (hi : i ∈ weights) : i ≤ weights.sum := List.le_sum_of_mem hi

private theorem length_le_mass {weights : List ℕ} (h : ∀ i ∈ weights, 0 < i) :
    weights.length ≤ weights.sum := by
  induction weights with
  | nil => simp
  | cons i rest ih =>
    have htail := ih fun i hi => h i (by simp [hi])
    have hi := h i (by simp)
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The long-line patterns at the given cap, in decreasing order of weights. -/
def patterns (A : ℕ) : List (List ℕ) :=
  ((List.range (A + 1)).flatMap fun b => partitions A b A).filter fun l => 3 ≤ l.length

private theorem mem_patterns_of (A : ℕ) {weights : List ℕ} (hlen : 3 ≤ weights.length)
    (hpos : ∀ i ∈ weights, 0 < i) (hcap : weights.sum ≤ A)
    (hs : weights.Pairwise (· ≥ ·)) : weights ∈ patterns A := by
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨weights.sum, List.mem_range.mpr (by omega), ?_⟩,
    decide_eq_true hlen⟩
  exact mem_partitions_of A A ((length_le_mass hpos).trans hcap)
    hpos (fun _ hi => (weight_le_mass hi).trans hcap) hs

theorem mem_patterns_iff (A : ℕ) {weights : List ℕ} :
    weights ∈ patterns A ↔ 3 ≤ weights.length ∧ (∀ i ∈ weights, 0 < i) ∧
      weights.sum ≤ A ∧ weights.Pairwise (· ≥ ·) := by
  constructor
  · intro h
    obtain ⟨hm, hl⟩ := List.mem_filter.mp h
    obtain ⟨m, hm, hw⟩ := List.mem_flatMap.mp hm
    obtain ⟨hs, hp, hsrt⟩ := partitions_sound hw
    exact ⟨of_decide_eq_true hl, fun i hi => (hp i hi).1,
      hs.trans_le (Nat.le_of_lt_succ (List.mem_range.mp hm)), hsrt⟩
  · rintro ⟨hl, hp, hm, hs⟩
    exact mem_patterns_of A hl hp hm hs


def mixedPatterns (A : ℕ) : List (List ℕ) := (patterns A).filter fun w => w.any (· > 1)

theorem mem_mixedPatterns (A : ℕ) {weights : List ℕ} (hlen : 3 ≤ weights.length)
    (hpos : ∀ i ∈ weights, 0 < i) (hcap : weights.sum ≤ A) (hs : weights.Pairwise (· ≥ ·))
    (hmixed : ∃ i ∈ weights, 1 < i) : weights ∈ mixedPatterns A := by
  refine List.mem_filter.mpr ⟨mem_patterns_of A hlen hpos hcap hs, ?_⟩
  obtain ⟨i, hi, hlt⟩ := hmixed
  exact List.any_eq_true.mpr ⟨i, hi, decide_eq_true hlt⟩

def pairTypes (A : ℕ) : List (ℕ × ℕ) :=
  (List.range (A - 2)).flatMap fun i =>
    ((List.range (A - 2)).filter fun j => i ≤ j ∧ i + j < A - 2).map fun j => (i + 1, j + 1)

private def sumP {α : Type*} (p : α → Poly) (xs : List α) : Poly :=
  (xs.map p).foldr add []

private theorem eval_sumP {α : Type*} (l u : ℚ) (p : α → Poly) (xs : List α) :
    eval l u (sumP p xs) = (xs.map (fun x => eval l u (p x))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change eval l u (add (p x) (sumP p xs)) = _
    rw [eval_add, ih]
    rfl

/-- The normalized flat kernel in the loop and girth parameters. -/
def flatP (A : ℕ) (z : ℕ) : Poly := scale (2 ^ z) (add (qP A (A - (z : ℚ))) CP)

theorem eval_flatP (A : ℕ) (ell u z : ℕ) :
    eval ell u (flatP A z) = corankThreeUniformFlatKernel (ell + A + (u + 4)) ell z := by
  simp only [flatP, eval_scale, eval_add, corankThreeBridge_eval_q, corankThreeBridge_eval_C]
  rw [corankThreeUniformFlatKernel, corankThreeUniformFlat_eq,
    ← mul_assoc, corankThreeUniform_priceScale_mul_scale, one_mul]

private def chooseP (A : ℕ) (b : ℕ) : Poly :=
  let Z := add yu (c (A - (b : ℚ)))
  scale 4 (mul (add Z (c 1)) (mul (add Z (c 2)) (add Z (c 3))))

private theorem eval_chooseP (A : ℕ) (ell u b : ℕ) (hb : b ≤ A) :
    eval ell u (chooseP A b) = 24 * (((ell + A + (u + 4)) - ell - b - 1).choose 3 : ℚ) := by
  have he : ell + A + (u + 4) - ell - b - 1 = u + (A - b) + 3 := by omega
  rw [he, candidateChooseThreeCast]
  simp only [chooseP, eval_scale, eval_mul, eval_add, eval_yu, eval_c,
    Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hb]
  ring

private def pointP (A : ℕ) (b z : ℕ) : Poly :=
  sub (sub (flatP A z) (flatP A 0)) (scale (w z) (chooseP A b))

private theorem eval_pointP (A : ℕ) (ell u b z : ℕ) (hb : b ≤ A) :
    eval ell u (pointP A b z) =
      corankThreePriceScale ell * corankThreeUniformV (ell + A + (u + 4)) ell b z := by
  rw [pointP, eval_sub, eval_sub, eval_flatP, eval_flatP, eval_scale, eval_chooseP A ell u b hb,
    corankThreeUniform_scaledV_eq_flatKernel]
  unfold w
  ring

/-- The normalized pair term in the loop and girth parameters. -/
def pairP (A : ℕ) (i j : ℕ) : Poly :=
  sub (add (sub (sub (flatP A (i + j)) (flatP A i)) (flatP A j)) (flatP A 0))
    (scale (w i * w j) (chooseP A (i + j)))

theorem eval_pairP (A : ℕ) (ell u i j : ℕ) (h : i + j ≤ A) :
    eval ell u (pairP A i j) = corankThreeUniformPairTerm (ell + A + (u + 4)) ell i j := by
  rw [pairP, eval_sub, eval_add, eval_sub, eval_sub, eval_flatP, eval_flatP,
    eval_flatP, eval_flatP, eval_scale, eval_chooseP A ell u (i + j) h,
    corankThreeUniformPairTerm_eq_flatKernel]
  unfold w
  ring

def costP (A : ℕ) (weights : List ℕ) : Poly :=
  let b := weights.sum
  add (sub (sumP (pointP A b) weights) (pointP A b b))
    (sumP (fun p => pairP A p.1 p.2) (weightPairs weights))

/-- The normalized replacement cost in point and pair form. -/
def lineCost (A : ℕ) (ell u : ℕ) (weights : List ℕ) : ℚ :=
  let n := ell + A + (u + 4)
  let b := weights.sum
  let V := fun i => corankThreePriceScale ell * corankThreeUniformV n ell b i
  (weights.map V).sum - V b +
    ((weightPairs weights).map fun (i, j) => corankThreeUniformPairTerm n ell i j).sum

/-- The list formula computes the genuine replacement cost of any finite
line whose points are enumerated without repetitions. -/
theorem lineCost_eq_normalizedDelta (A : ℕ) {α : Type*} (ell u : ℕ)
    (points : List α) (h : points.Nodup) (a : α → ℕ) :
    lineCost A ell u (points.map a) =
      corankThreePriceScale ell *
        matroidWeightedLineDelta (ell + A + (u + 4)) ell points.toFinset a := by
  have hm := (List.sum_toFinset a h).symm
  rw [corankThreeUniform_normalizedCost_eq_decomposition _ _ _ _ _ hm.symm]
  simp only [lineCost, List.map_map]
  rw [weightedPairs_sum points h a _ (corankThreeUniformPairTerm_comm _ _),
    ← List.sum_toFinset _ h]
  simp only [Function.comp_apply]
  ring


theorem eval_costP (A : ℕ) (ell u : ℕ) (weights : List ℕ) (hcap : weights.sum ≤ A) :
    eval ell u (costP A weights) = lineCost A ell u weights := by
  simp only [costP, lineCost, eval_add, eval_sub, eval_sumP, eval_pointP A ell u _ _ hcap]
  have he : ((weightPairs weights).map fun p => eval ell u (pairP A p.1 p.2)) =
      (weightPairs weights).map (fun p => corankThreeUniformPairTerm (ell + A + (u + 4)) ell p.1 p.2) := by
    apply List.map_congr_left
    intro p hp
    exact eval_pairP A ell u p.1 p.2 ((pair_mass_le hp).trans hcap)
  rw [he]

private def fullMassPairP (A : ℕ) (i j : ℕ) : Poly :=
  add (pairP A i j) (add (scale (-(j : ℚ)) (kP A i)) (scale (-(i : ℚ)) (kP A j)))

private theorem eval_fullMassPairP (A : ℕ) (ell u i j : ℕ) (h : i + j ≤ A) :
    eval ell u (fullMassPairP A i j) =
      corankThreeUniformFullMassPair (ell + A + (u + 4)) ell A i j := by
  rw [corankThreeUniformFullMassPair, fullMassPairP, eval_add, eval_add,
    eval_pairP A ell u i j h, eval_scale, eval_scale, corankThreeBridge_eval_k,
    corankThreeBridge_eval_k]
  have hk (z : ℕ) :
      corankThreePriceScale ell *
        (corankThreeUniformJ (ell + A + (u + 4)) ell A z / (A - (z : ℚ))) =
        -corankThreeBridgeK ell A u z := by
    rw [corankThreeUniformJ, corankThreeUniformV_eq, corankThreeUniformV_eq]
    have hs := corankThreeUniform_priceScale_mul_scale ell
    simp only [corankThreeBridgeK]
    linear_combination
      ((corankThreeUniformVnorm ell A u z - (z : ℚ) / A * corankThreeUniformVnorm ell A u A) /
        (A - (z : ℚ))) * hs
  rw [mul_add, ← mul_left_comm (i : ℚ), ← mul_left_comm (j : ℚ)]
  simp only [hk]
  ring

/-- The normalized cost of the full singleton line. -/
def singletonCostP (A : ℕ) : Poly := scale ((A.choose 2 : ℕ) : ℚ) (fullMassPairP A 1 1)

theorem eval_singletonCostP (A : ℕ) (hA : 3 ≤ A) (ell u : ℕ) :
    eval ell u (singletonCostP A) = corankThreeUniformSingletonCost (ell + A + (u + 4)) ell A := by
  rw [singletonCostP, eval_scale, eval_fullMassPairP A ell u 1 1 (by omega), corankThreeUniformSingletonCost]

private def referencePriceP (A : ℕ) (i j : ℕ) : Poly :=
  sub (if i = 1 ∧ j = 1 then singletonCostP A else c 0) (scale ((A.choose 2 : ℕ) : ℚ) (fullMassPairP A i j))

private theorem eval_referencePriceP (A : ℕ) (hA : 3 ≤ A) (ell u i j : ℕ) (h : i + j ≤ A) :
    eval ell u (referencePriceP A i j) =
      corankThreeUniformReferencePrice (ell + A + (u + 4)) ell A i j := by
  rw [referencePriceP, eval_sub, eval_scale, eval_fullMassPairP A ell u i j h,
    corankThreeUniformReferencePrice]
  split <;> simp [eval_singletonCostP A hA, eval_c]

private def anchorP (A : ℕ) : Poly := scale (2 / ((A : ℚ) - 3)) (referencePriceP A 1 2)

private theorem eval_anchorP (A : ℕ) (hA : 3 ≤ A) (ell u : ℕ) :
    eval ell u (anchorP A) = corankThreeUniformSingletonAnchor (ell + A + (u + 4)) ell A := by
  rw [anchorP, eval_scale, eval_referencePriceP A hA ell u 1 2 (by omega), corankThreeUniformSingletonAnchor]
  ring

/-- The triangular resource price in the loop and girth parameters. -/
def priceP (A : ℕ) (i j : ℕ) : Poly :=
  add (referencePriceP A i j) (scale (corankThreeUniformPriceAdjustment A i j) (anchorP A))

theorem eval_priceP (A : ℕ) (hA : 3 ≤ A) (ell u i j : ℕ) (h : i + j ≤ A) :
    eval ell u (priceP A i j) =
      corankThreeUniformFullMassPrice (ell + A + (u + 4)) ell A
        (corankThreeUniformSingletonAnchor (ell + A + (u + 4)) ell A) i j := by
  rw [priceP, eval_add, eval_referencePriceP A hA ell u i j h, eval_scale, eval_anchorP A hA,
    corankThreeUniformFullMassPrice, mul_comm (corankThreeUniformPriceAdjustment A i j)]

def slackP (A : ℕ) (weights : List ℕ) : Poly :=
  let a := (weights.count 1).choose 2
  sub (sumP (fun p => priceP A p.1 p.2) (weightPairs weights))
    (sub (scale a (singletonCostP A)) (scale ((A.choose 2 : ℕ) : ℚ) (costP A weights)))

/-- The total triangular price on the marked pairs minus the required price. -/
def slack (A : ℕ) (ell u : ℕ) (weights : List ℕ) : ℚ :=
  let n := ell + A + (u + 4)
  let anchor := corankThreeUniformSingletonAnchor n ell A
  ((weightPairs weights).map fun (i, j) => corankThreeUniformFullMassPrice n ell A anchor i j).sum -
    ((weights.count 1).choose 2 * corankThreeUniformSingletonCost n ell A - ((A.choose 2 : ℕ) : ℚ) * lineCost A ell u weights)

theorem eval_slackP (A : ℕ) (hA : 3 ≤ A) (ell u : ℕ) (weights : List ℕ) (hcap : weights.sum ≤ A) :
    eval ell u (slackP A weights) = slack A ell u weights := by
  simp only [slackP, slack, eval_sub, eval_sumP, eval_scale, eval_singletonCostP A hA, eval_costP A ell u _ hcap]
  congr 2
  apply List.map_congr_left
  intro p hp
  exact eval_priceP A hA ell u p.1 p.2 ((pair_mass_le hp).trans hcap)

def isZero (p : Poly) : Bool := p.all fun t => t.c == 0

theorem eval_eq_zero (l u : ℚ) (p : Poly) (hp : isZero p = true) : eval l u p = 0 := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hp
    simp [eval, termEval, hp.1, ih hp.2]

/-- The scaled singleton sign, pair prices, and nonzero mixed slacks for a price certificate. -/
def localRowsUsing (A : ℕ) (scaleFactor : ℚ) (pairPrice : ℕ → ℕ → Poly)
    (mixedSlack : List ℕ → Poly) : List Poly :=
  scale (-scaleFactor) (singletonCostP A) ::
    ((pairTypes A).map fun (i, j) => scale scaleFactor (pairPrice i j)) ++
    (((mixedPatterns A).map mixedSlack).filter fun p => !isZero p).map (scale scaleFactor)

def localRows (A : ℕ) (scaleFactor : ℚ) : List Poly :=
  localRowsUsing A scaleFactor (priceP A) (slackP A)

def nonzeroTerms (p : Poly) : Poly := p.filter fun t => t.c != 0

def integerCubicRow (p : Poly) : Bool :=
  let xs := nonzeroTerms p
  xs.length == 10 && xs.all (fun t => t.c > 0 && t.c.den == 1 && t.x + t.y ≤ 3) &&
    decide ((xs.map fun t => (t.x, t.y)).Nodup) && positiveConstant p

theorem eval_pos_of_integerCubicRow {p : Poly} (h : integerCubicRow p = true)
    (l u : ℚ) (hl : 0 ≤ l) (hu : 0 ≤ u) : 0 < eval l u p := by
  simp only [integerCubicRow, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, hterms⟩, _⟩, hconstant⟩ := h
  apply eval_pos l u hl hu p ?_ hconstant
  apply List.all_eq_true.mpr
  intro t ht
  by_cases hz : t.c = 0
  · simp [hz]
  · have hm : t ∈ nonzeroTerms p := List.mem_filter.mpr ⟨ht, by simpa using hz⟩
    have hh := List.all_eq_true.mp hterms t hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact decide_eq_true hh.1.1.le

private theorem localRow_pos {rows : List Poly}
    (hcheck : rows.all integerCubicRow = true) (ell u : ℕ) {p : Poly} (hp : p ∈ rows) :
    0 < eval ell u p :=
  eval_pos_of_integerCubicRow (List.all_eq_true.mp hcheck p hp) ell u (by positivity) (by positivity)

theorem singletonCost_neg_of_rows (A : ℕ) (hA : 3 ≤ A) {scaleFactor : ℚ}
    {pairPrice : ℕ → ℕ → Poly} {mixedSlack : List ℕ → Poly} (hscale : 0 < scaleFactor)
    (hcheck : (localRowsUsing A scaleFactor pairPrice mixedSlack).all integerCubicRow = true)
    (ell u : ℕ) : corankThreeUniformSingletonCost (ell + A + (u + 4)) ell A < 0 := by
  have h := localRow_pos hcheck ell u
    (show scale (-scaleFactor) (singletonCostP A) ∈ localRowsUsing A scaleFactor pairPrice mixedSlack by
      simp [localRowsUsing])
  rw [eval_scale, eval_singletonCostP A hA, neg_mul, neg_pos] at h
  exact neg_of_mul_neg_right h hscale.le

theorem singletonCost_neg (A : ℕ) (hA : 3 ≤ A) {scaleFactor : ℚ}
    (hscale : 0 < scaleFactor)
    (hcheck : (localRows A scaleFactor).all integerCubicRow = true) (ell u : ℕ) :
    corankThreeUniformSingletonCost (ell + A + (u + 4)) ell A < 0 :=
  singletonCost_neg_of_rows A hA hscale hcheck ell u

theorem pair_mem_pairTypes (A i j : ℕ) (hi : 0 < i) (hij : i ≤ j) (hcap : i + j < A) :
    (i, j) ∈ pairTypes A := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true (by omega : i ≤ j ∧ i + j < A - 2)⟩, rfl⟩⟩

theorem eval_price_pos_of_rows {A : ℕ} {scaleFactor : ℚ}
    {pairPrice : ℕ → ℕ → Poly} {mixedSlack : List ℕ → Poly} (hscale : 0 < scaleFactor)
    (hcheck : (localRowsUsing A scaleFactor pairPrice mixedSlack).all integerCubicRow = true)
    (ell u : ℕ) {i j : ℕ} (hij : (i, j) ∈ pairTypes A) : 0 < eval ell u (pairPrice i j) := by
  have hm : scale scaleFactor (pairPrice i j) ∈ localRowsUsing A scaleFactor pairPrice mixedSlack :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨(i, j), hij, rfl⟩))
  have h := localRow_pos hcheck ell u hm
  rw [eval_scale] at h
  exact pos_of_mul_pos_right h hscale.le

theorem eval_slack_eq_zero_or_pos_of_rows {A : ℕ} {scaleFactor : ℚ}
    {pairPrice : ℕ → ℕ → Poly} {mixedSlack : List ℕ → Poly} (hscale : 0 < scaleFactor)
    (hcheck : (localRowsUsing A scaleFactor pairPrice mixedSlack).all integerCubicRow = true)
    {weights : List ℕ} (hm : weights ∈ mixedPatterns A) :
    (∀ ell u : ℕ, eval ell u (mixedSlack weights) = 0) ∨
      (∀ ell u : ℕ, 0 < eval ell u (mixedSlack weights)) := by
  by_cases hz : isZero (mixedSlack weights) = true
  · exact Or.inl fun ell u => eval_eq_zero ell u _ hz
  · apply Or.inr
    intro ell u
    have hm' : mixedSlack weights ∈ ((mixedPatterns A).map mixedSlack).filter (fun p => !isZero p) :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem hm, by simp [hz]⟩
    have hp : scale scaleFactor (mixedSlack weights) ∈ localRowsUsing A scaleFactor pairPrice mixedSlack :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hm'))
    have h := localRow_pos hcheck ell u hp
    rw [eval_scale] at h
    exact pos_of_mul_pos_right h hscale.le

/-- Each checked resource price is strictly positive in every value of the
loop and girth parameters. -/
theorem price_pos (A : ℕ) (hA : 3 ≤ A) {scaleFactor : ℚ}
    (hscale : 0 < scaleFactor)
    (hcheck : (localRows A scaleFactor).all integerCubicRow = true)
    (ell u i j : ℕ) (hi : 0 < i) (hij : i ≤ j) (hcap : i + j < A) :
    let n := ell + A + (u + 4)
    0 < corankThreeUniformFullMassPrice n ell A (corankThreeUniformSingletonAnchor n ell A) i j := by
  simpa only [eval_priceP A hA ell u i j hcap.le] using
    (eval_price_pos_of_rows hscale hcheck ell u (pair_mem_pairTypes A i j hi hij hcap))

/-- Every checked mixed line has zero slack or slack that is positive for
every loop count and girth. -/
theorem mixed_slack_eq_zero_or_pos (A : ℕ) (hA : 3 ≤ A) {scaleFactor : ℚ}
    (hscale : 0 < scaleFactor)
    (hcheck : (localRows A scaleFactor).all integerCubicRow = true)
    (weights : List ℕ) (hlen : 3 ≤ weights.length) (hpos : ∀ i ∈ weights, 0 < i)
    (hcap : weights.sum ≤ A) (hs : weights.Pairwise (· ≥ ·))
    (hmixed : ∃ i ∈ weights, 1 < i) :
    (∀ ell u, slack A ell u weights = 0) ∨ (∀ ell u, 0 < slack A ell u weights) := by
  simpa only [eval_slackP A hA _ _ weights hcap] using
    (eval_slack_eq_zero_or_pos_of_rows hscale hcheck (mem_mixedPatterns A hlen hpos hcap hs hmixed))

def pureGapP (A b : ℕ) : Poly :=
  sub (scale (A.choose 2) (costP A (List.replicate b 1))) (scale (b.choose 2) (singletonCostP A))

def pureGapCheck (A : ℕ) : Bool :=
  (List.range (A - 3)).all (fun i =>
    nonnegCoeffs (pureGapP A (i + 3)) && positiveConstant (pureGapP A (i + 3)))

theorem pure_density (A : ℕ) (hcheck : pureGapCheck A = true) (ell u b : ℕ)
    (hb : 3 ≤ b) (hcap : b < A) :
    (b.choose 2 : ℚ) * corankThreeUniformSingletonCost (ell + A + (u + 4)) ell A <
      (A.choose 2 : ℚ) * lineCost A ell u (List.replicate b 1) := by
  have hm : b - 3 ∈ List.range (A - 3) := List.mem_range.mpr (by omega)
  have he := List.all_eq_true.mp hcheck (b - 3) hm
  rw [Nat.sub_add_cancel hb] at he
  simp only [Bool.and_eq_true] at he
  have hp := eval_pos ell u (by positivity) (by positivity) _ he.1 he.2
  have hmass : (List.replicate b 1).sum ≤ A := by simpa using hcap.le
  rw [pureGapP, eval_sub, eval_scale, eval_scale, eval_costP A ell u _ hmass,
    eval_singletonCostP A (by omega)] at hp
  exact sub_pos.mp hp

def baseResourcePrice (A ell u i j : ℕ) : ℚ :=
  let n := ell + A + (u + 4)
  corankThreeUniformFullMassPrice n ell A (corankThreeUniformSingletonAnchor n ell A) i j

theorem baseResourcePrice_comm (A ell u i j : ℕ) :
    baseResourcePrice A ell u i j = baseResourcePrice A ell u j i :=
  corankThreeUniformFullMassPrice_comm _ _ _ _ i j

/-- The price vanishes on full-mass pairs, or everywhere when the budget is waived. -/
def incidencePrice (A ell u : ℕ) (waivePrices : Bool) (i j : ℕ) : ℚ :=
  cappedResourcePrice A (baseResourcePrice A) ell u waivePrices i j

theorem incidencePrice_comm (A ell u : ℕ) (waivePrices : Bool) (i j : ℕ) :
    incidencePrice A ell u waivePrices i j = incidencePrice A ell u waivePrices j i :=
  cappedResourcePrice_comm A (baseResourcePrice A) (baseResourcePrice_comm A) ell u waivePrices i j

private theorem member_add_length_le {weights : List ℕ} (hpos : ∀ i ∈ weights, 0 < i)
    {i : ℕ} (hi : i ∈ weights) : i + weights.length ≤ weights.sum + 1 := by
  induction weights with
  | nil => simp at hi
  | cons j rest ih =>
    have hj := hpos j (by simp)
    have hrest : ∀ k ∈ rest, 0 < k := fun k hk => hpos k (by simp [hk])
    rcases List.mem_cons.mp hi with rfl | hi
    · have hlen := length_le_mass hrest
      simp only [List.length_cons, List.sum_cons]
      omega
    · have hh := ih hrest hi
      simp only [List.length_cons, List.sum_cons]
      omega

private theorem pair_add_length_le {weights : List ℕ} (hpos : ∀ i ∈ weights, 0 < i)
    {p : ℕ × ℕ} (hp : p ∈ weightPairs weights) :
    p.1 + p.2 + weights.length ≤ weights.sum + 2 := by
  induction weights with
  | nil => simp [weightPairs] at hp
  | cons i rest ih =>
    have hi := hpos i (by simp)
    have hrest : ∀ k ∈ rest, 0 < k := fun k hk => hpos k (by simp [hk])
    simp only [weightPairs, List.mem_append, List.mem_map] at hp
    obtain ⟨j, hj, rfl⟩ | hp := hp
    · have := member_add_length_le hrest hj
      simp only [List.length_cons, List.sum_cons]
      omega
    · have := ih hrest hp
      simp only [List.length_cons, List.sum_cons]
      omega

/-- A price certificate on sorted weight lists bounds the price on the actual line. -/
theorem line_bound_of_weighted_slack {α : Type*} (A ell u : ℕ) (waivePrices : Bool)
    (S : Finset α) (a : α → ℕ) (hlen : 2 ≤ S.card)
    (hpos : ∀ i ∈ S, 0 < a i) (hcap : (∑ i ∈ S, a i) ≤ A)
    (hwaive : waivePrices = true → ∀ i ∈ S, a i = 1 ∨ a i = A - 1)
    (raw : ℕ → ℕ → ℕ → ℕ → ℚ)
    (hc : corankThreeUniformSingletonCost (ell + A + (u + 4)) ell A < 0)
    (hraw_comm : ∀ l g i j, raw l g i j = raw l g j i)
    (hraw_pos : ∀ i j, 0 < i → i ≤ j → i + j < A → 0 < raw ell u i j)
    (hslack : ∀ weights : List ℕ, 3 ≤ weights.length →
      (∀ i ∈ weights, 0 < i) → weights.sum ≤ A → weights.Pairwise (· ≥ ·) →
      (∃ i ∈ weights, 1 < i) →
      ((weights.count 1).choose 2 : ℚ) * corankThreeUniformSingletonCost (ell + A + (u + 4)) ell A -
        (A.choose 2 : ℚ) * lineCost A ell u weights ≤
        ((weightPairs weights).map fun (i, j) => raw ell u i j).sum) :
    ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) *
        corankThreeUniformSingletonCost (ell + A + (u + 4)) ell A -
      corankThreePairSum S (fun i j => cappedResourcePrice A raw ell u waivePrices (a i) (a j)) ≤
      (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta (ell + A + (u + 4)) ell S a) := by
  let n := ell + A + (u + 4)
  let price := cappedResourcePrice A raw ell u waivePrices
  have hprice_nonneg (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : 0 ≤ price i j := by
    by_cases hw : waivePrices = true
    · simp [price, cappedResourcePrice, hw]
    by_cases hcap' : A ≤ i + j
    · simp [price, cappedResourcePrice, hcap']
    simp only [price, cappedResourcePrice, Bool.eq_false_iff.mpr hw, hcap',
      Bool.false_or, decide_false, Bool.false_eq_true, ite_false]
    rcases le_total i j with hij | hji
    · exact (hraw_pos i j hi hij (by omega)).le
    · rw [hraw_comm ell u i j]
      exact (hraw_pos j i hj hji (by omega)).le
  have hp : 0 ≤ corankThreePairSum S (fun i j => price (a i) (a j)) := by
    unfold corankThreePairSum
    exact div_nonneg (sum_nonneg fun i hi => sum_nonneg fun j hj =>
      hprice_nonneg (a i) (a j) (hpos i hi) (hpos j (mem_of_mem_erase hj))) (by norm_num)
  by_cases htwo : S.card = 2
  · have hz : matroidWeightedLineDelta n ell S a = 0 := by
      unfold matroidWeightedLineDelta
      rw [← htwo, Finset.powersetCard_self, Finset.sum_singleton, sub_self]
    change _ ≤ (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a)
    rw [hz, mul_zero, mul_zero]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hc.le).trans hp)
  by_cases hall : ∀ i ∈ S, a i = 1
  · have hcard : S.card ≤ A := by
      simpa [sum_congr rfl hall] using hcap
    have hC : corankThreeUniformSingletonCost n ell A =
        corankThreePriceScale ell * singletonLineDelta n ell A := by
      rw [corankThreeUniformSingletonCost_eq_normalizedDelta n ell A (by omega),
        matroidWeightedLineDelta_singletons _ _ _ _ (by simp)]
      simp
    have hd := singletonLineDelta_density_mono n ell S.card A hlen hcard (by omega)
    rw [div_le_div_iff₀ (singletonPairCount_pos _ (by omega)) (singletonPairCount_pos _ hlen)] at hd
    have hn := mul_le_mul_of_nonneg_left hd
      (show 0 ≤ corankThreePriceScale ell by unfold corankThreePriceScale; positivity)
    have hf : S.filter (fun i => a i = 1) = S := Finset.filter_eq_self.mpr hall
    change _ ≤ (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a)
    rw [matroidWeightedLineDelta_singletons _ _ _ _ hall, hf, hC]
    have hn' : (S.card.choose 2 : ℚ) *
        (corankThreePriceScale ell * singletonLineDelta n ell A) ≤
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * singletonLineDelta n ell S.card) := by
      linarith only [hn]
    exact (sub_le_self _ hp).trans hn'
  · let le : α → α → Bool := fun i j => decide (a j ≤ a i)
    let L := S.toList.mergeSort le
    let weights := L.map a
    have hperm : L.Perm S.toList := List.mergeSort_perm _ _
    have hN : L.Nodup := hperm.nodup_iff.mpr S.nodup_toList
    have hS : L.toFinset = S := by
      ext i
      simp [hperm.mem_iff]
    have hL : ∀ i, i ∈ L ↔ i ∈ S := fun i => by simpa using hperm.mem_iff (a := i)
    have hlen' : 3 ≤ weights.length := by
      simp only [weights, List.length_map, hperm.length_eq, Finset.length_toList]
      omega
    have hpos' (i : ℕ) (hi : i ∈ weights) : 0 < i := by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact hpos j ((hL j).mp hj)
    have hm : weights.sum ≤ A := by
      change (L.map a).sum ≤ A
      rw [← List.sum_toFinset _ hN, hS]
      exact hcap
    have hsort : weights.Pairwise (· ≥ ·) := by
      have hh := List.pairwise_mergeSort (le := le)
        (fun i j k hij hjk => decide_eq_true (Nat.le_trans (of_decide_eq_true hjk) (of_decide_eq_true hij)))
        (fun i j => by simpa [le] using le_total (a j) (a i)) S.toList
      simpa [weights, List.pairwise_map, le] using hh
    push Not at hall
    obtain ⟨i, hi, hne⟩ := hall
    have hbig : 1 < a i := by have := hpos i hi; omega
    have hmem : a i ∈ weights := List.mem_map.mpr ⟨i, (hL i).mpr hi, rfl⟩
    have hb : waivePrices = false := by
      cases h : waivePrices
      · rfl
      · have ha : a i = A - 1 := (hwaive h i hi).resolve_left hne
        have := member_add_length_le hpos' hmem
        omega
    have hcost : lineCost A ell u weights = corankThreePriceScale ell * matroidWeightedLineDelta n ell S a := by
      change lineCost A ell u (L.map a) = _
      rw [lineCost_eq_normalizedDelta A ell u L hN, hS]
    have hcount : weights.count 1 = (S.filter (fun i => a i = 1)).card := by
      change (L.map a).count 1 = _
      rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hN.filter _), List.toFinset_filter, hS]
      congr 1
    have hprices : ((weightPairs weights).map fun (i, j) => raw ell u i j).sum =
        corankThreePairSum S (fun i j => price (a i) (a j)) := by
      have hv := weightedPairs_sum L hN a price (cappedResourcePrice_comm A raw hraw_comm ell u waivePrices)
      rw [hS] at hv
      rw [← hv]
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨j, k⟩ hjk
      have hh := pair_add_length_le hpos' hjk
      change j + k + weights.length ≤ weights.sum + 2 at hh
      simp [price, cappedResourcePrice, hb, show ¬A ≤ j + k by omega]
    have hs := hslack weights hlen' hpos' hm hsort ⟨a i, hmem, hbig⟩
    rw [hcost, hcount, hprices] at hs
    exact sub_le_comm.mp hs

/-- On one weighted line the checked prices pay for the normalized replacement cost. -/
theorem incidencePrice_line_bound {α : Type*} (A : ℕ) (hA : 3 ≤ A) {scaleFactor : ℚ}
    (hscale : 0 < scaleFactor)
    (hcheck : (localRows A scaleFactor).all integerCubicRow = true)
    (ell u : ℕ) (waivePrices : Bool)
    (S : Finset α) (a : α → ℕ) (hlen : 2 ≤ S.card)
    (hpos : ∀ i ∈ S, 0 < a i) (hcap : (∑ i ∈ S, a i) ≤ A)
    (hwaive : waivePrices = true → ∀ i ∈ S, a i = 1 ∨ a i = A - 1) :
    let n := ell + A + (u + 4)
    ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) *
        corankThreeUniformSingletonCost n ell A -
      corankThreePairSum S (fun i j => incidencePrice A ell u waivePrices (a i) (a j)) ≤
      (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) := by
  refine line_bound_of_weighted_slack A ell u waivePrices S a hlen hpos hcap hwaive
    (baseResourcePrice A) (singletonCost_neg A hA hscale hcheck ell u) (baseResourcePrice_comm A)
    (price_pos A hA hscale hcheck ell u) ?_
  intro weights hlen' hpos' hm hsort hmixed
  have hs : 0 ≤ slack A ell u weights := by
    rcases mixed_slack_eq_zero_or_pos A hA hscale hcheck weights hlen' hpos' hm hsort hmixed with h | h
    · rw [h]
    · exact (h ell u).le
  exact sub_nonneg.mp hs

end CorankThreeWeightedLine
end DaisyRips

namespace DaisyRips.CorankThreeWeightedLine

private theorem partitions_nodup (fuel m b : ℕ) : (partitions fuel m b).Nodup := by
  induction fuel generalizing m b with
  | zero =>
    by_cases hm : m = 0 <;> simp [partitions, hm]
  | succ fuel ih =>
    by_cases hm : m = 0
    · simp [partitions, hm]
    · simp only [partitions, hm, ite_false]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro i _
        exact (ih (m - (i + 1)) (i + 1)).map (fun _ _ h => (List.cons.inj h).2)
      · apply List.nodup_range.imp
        intro i j hij
        apply List.disjoint_left.mpr
        intro weights hi hj
        obtain ⟨rest, _, rfl⟩ := List.mem_map.mp hi
        obtain ⟨other, _, he⟩ := List.mem_map.mp hj
        exact hij (Nat.add_right_cancel (List.cons.inj he).1).symm

/-- Each long-line pattern is generated exactly once, at every cap. -/
theorem patterns_nodup (A : ℕ) : (patterns A).Nodup := by
  unfold patterns
  refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨?_, ?_⟩)
  · intro m _
    exact partitions_nodup A m A
  · apply List.nodup_range.imp
    intro m n hmn
    apply List.disjoint_left.mpr
    intro weights hm hn
    exact hmn ((partitions_sound hm).1.symm.trans (partitions_sound hn).1)

end DaisyRips.CorankThreeWeightedLine
