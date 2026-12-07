/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.WeightedGap
import DaisyRips.Certificates.Shared.WeightedTypeProfiles

/-! Weighted pair budgets derived from the actual dual lines. -/

open Finset
open scoped Classical Matroid

namespace DaisyRips.CorankThreeWeightedGap

open CorankThreeCapTen (classCounts smallerMass)
open CorankThreeWeightedProfile (residualMaxWeight residualMassThreshold)

private theorem sum_boundedPairs (types : List ℕ) (hV : types.Nodup) (cap : ℕ) (w : ℕ → ℕ → ℚ) :
    ((boundedPairs types cap).map fun pair => w pair.1 pair.2).sum =
      ∑ i ∈ types.toFinset, ∑ j ∈ types.toFinset, if i ≤ j ∧ i + j ≤ cap then w i j else 0 := by
  simp only [boundedPairs, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def]
  rw [← List.sum_toFinset _ hV]
  apply Finset.sum_congr rfl
  intro i _
  rw [← List.sum_toFinset _ (hV.filter _), List.toFinset_filter, Finset.sum_filter]
  simp

/-- Compress a symmetric sum of weighted pairs, with diagonal occurrences
counted by binomial coefficients. -/
theorem profile_pair_sum (types : List ℕ) (hV : types.Nodup) (cap : ℕ)
    (c : ℕ → ℕ) (w : ℕ → ℕ → ℚ) (hw : ∀ i j, w i j = w j i) :
    let V := types.toFinset
    let q := fun i j => if i + j ≤ cap then w i j else 0
    ((∑ i ∈ V, (c i : ℚ) * ∑ j ∈ V, (c j : ℚ) * q i j) -
      ∑ i ∈ V, (c i : ℚ) * q i i) / 2 =
      ((boundedPairs types cap).map fun (i, j) => (multiplicity c i j : ℚ) * w i j).sum := by
  dsimp only
  let V := types.toFinset
  let q (i j : ℕ) := if i + j ≤ cap then w i j else 0
  let B (i j : ℕ) := (c i : ℚ) * (c j : ℚ) * q i j
  let U (i j : ℕ) := if i < j then B i j else 0
  let D (i j : ℕ) := if i = j then B i i else 0
  let d (i : ℕ) := (c i : ℚ) * q i i
  have hB (i j : ℕ) : B i j = B j i := by
    simp [B, q, Nat.add_comm i j, mul_comm (c i : ℚ), hw i j]
  have hsplit (i j : ℕ) : B i j = U i j + U j i + D i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [U, D, hij, hij.ne, not_lt_of_ge hij.le]
    · simp [U, D]
    · simp [U, D, hji, hji.ne.symm, not_lt_of_ge hji.le, hB j i]
  have hsum : (∑ i ∈ V, ∑ j ∈ V, B i j) =
      2 * (∑ i ∈ V, ∑ j ∈ V, U i j) + ∑ i ∈ V, B i i := by
    have hsym : (∑ i ∈ V, ∑ j ∈ V, U j i) = ∑ i ∈ V, ∑ j ∈ V, U i j :=
      Finset.sum_comm
    have hdiag : (∑ i ∈ V, ∑ j ∈ V, D i j) = ∑ i ∈ V, B i i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [D]
      simp [hi]
    calc
      _ = ∑ i ∈ V, ∑ j ∈ V, (U i j + U j i + D i j) := by simp only [← hsplit]
      _ = _ := by
        simp_rw [Finset.sum_add_distrib]
        rw [hsym, hdiag]
        ring
  have htri (i j : ℕ) :
      (if i ≤ j ∧ i + j ≤ cap then (multiplicity c i j : ℚ) * w i j else 0) =
        U i j + if i = j then (B i i - d i) / 2 else 0 := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · by_cases hm : i + j ≤ cap <;> simp [hij.le, hij.ne, hm, U, B, q, multiplicity, hij, Nat.cast_mul]
    · by_cases hm : i + i ≤ cap <;> simp [hm, U, B, q, d, multiplicity, Nat.cast_choose_two]; ring
    · simp [not_le_of_gt hji, hji.ne.symm, U, not_lt_of_ge hji.le]
  rw [sum_boundedPairs types hV cap (fun i j => (multiplicity c i j : ℚ) * w i j)]
  change ((∑ i ∈ V, (c i : ℚ) * ∑ j ∈ V, (c j : ℚ) * q i j) - ∑ i ∈ V, d i) / 2 = _
  simp_rw [Finset.mul_sum, ← mul_assoc]
  change ((∑ i ∈ V, ∑ j ∈ V, B i j) - ∑ i ∈ V, d i) / 2 = _
  rw [hsum]
  simp_rw [htri, Finset.sum_add_distrib]
  have hd : (∑ i ∈ V, ∑ j ∈ V, if i = j then (B i i - d i) / 2 else 0) =
      ((∑ i ∈ V, B i i) - ∑ i ∈ V, d i) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show (∑ j ∈ V, if i = j then (B i i - d i) / 2 else 0) =
      (if i ∈ V then (B i i - d i) / 2 else 0) by simp]
    exact ite_eq_left hi
  rw [hd]
  ring

private theorem typeCount_pairSum {α : Type*} (S : Finset α) (a : α → ℕ)
    (V : Finset ℕ) (ha : ∀ x ∈ S, a x ∈ V) (w : ℕ → ℕ → ℚ) :
    let c := classCounts S a
    corankThreePairSum S (fun x y => w (a x) (a y)) =
      ((∑ i ∈ V, (c i : ℚ) * ∑ j ∈ V, (c j : ℚ) * w i j) -
        ∑ i ∈ V, (c i : ℚ) * w i i) / 2 := by
  dsimp only
  unfold corankThreePairSum
  have he x (hx : x ∈ S) :
      ∑ y ∈ S.erase x, w (a x) (a y) =
        (∑ y ∈ S, w (a x) (a y)) - w (a x) (a x) :=
    Finset.sum_erase_eq_sub hx
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib]
  have hi x : (∑ y ∈ S, w (a x) (a y)) =
      ∑ j ∈ V, (classCounts S a j : ℚ) * w (a x) j :=
    finset_sum_weight_types S a V ha _
  simp_rw [hi]
  rw [finset_sum_weight_types S a V ha (fun i =>
    ∑ j ∈ V, (classCounts S a j : ℚ) * w i j),
    finset_sum_weight_types S a V ha (fun i => w i i)]
  rfl

/-- The weighted pair sum expressed through multiplicities of unordered
weight types. -/
theorem incidencePairSum_eq_profile {α : Type*} (S : Finset α) (a : α → ℕ)
    (types : List ℕ) (hV : types.Nodup) (cap : ℕ)
    (ha : ∀ i ∈ S, a i ∈ types)
    (w : ℕ → ℕ → ℚ) (hw : ∀ i j, w i j = w j i) :
    corankThreePairSum S (fun i j => if a i + a j ≤ cap then w (a i) (a j) else 0) =
      ((boundedPairs types cap).map fun (i, j) =>
        (multiplicity (classCounts S a) i j : ℚ) * w i j).sum := by
  rw [typeCount_pairSum S a types.toFinset (fun i hi => List.mem_toFinset.mpr (ha i hi))
    (fun i j => if i + j ≤ cap then w i j else 0)]
  exact profile_pair_sum types hV cap _ w hw

private theorem points_in_familyWeights {α : Type*} (S S' : Finset α) (a : α → ℕ)
    (A f : ℕ) (hA : 4 ≤ A) (hf : A / 2 ≤ f)
    (hS : if f = A / 2 then S' = S else ∃ i ∈ S, a i = f ∧ S' = S.erase i)
    (hb : ∀ i ∈ S', a i ≤ residualMaxWeight A f) (hpos : ∀ i ∈ S, 0 < a i) :
    (∀ i ∈ S, a i ∈ familyWeights A f) ∧
      (∀ j, classCounts S a j = familyCounts A f (classCounts S' a 1) (classCounts S' a) j) := by
  have hsmall i (hlo : 0 < a i) (hup : a i ≤ residualMaxWeight A f) : a i ∈ familyWeights A f :=
    mem_familyWeights.mpr (Or.inl ⟨hlo, hup⟩)
  by_cases he : f = A / 2
  · rw [ite_eq_left he] at hS
    subst S'
    exact ⟨fun i hi => hsmall i (hpos i hi) (hb i hi), fun j => by
      by_cases hj : j = 1 <;> simp [familyCounts, he, hj]⟩
  rw [ite_eq_right he] at hS
  obtain ⟨i, hi, hai, hSi⟩ := hS
  have hwhole : S = insert i S' := by
    rw [hSi]
    exact (Finset.insert_erase hi).symm
  have hnot : i ∉ S' := hSi ▸ Finset.notMem_erase i S
  have hsub : S' ⊆ S := by rw [hSi]; exact Finset.erase_subset _ _
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [hwhole, Finset.mem_insert] at hj
    rcases hj with rfl | hj
    · exact mem_familyWeights.mpr (Or.inr ⟨hai, he⟩)
    · exact hsmall j (hpos j (hsub hj)) (hb j hj)
  · intro j
    have hfilter : S.filter (fun x => a x = j) =
        if f = j then insert i (S'.filter (fun x => a x = j))
        else S'.filter (fun x => a x = j) := by
      rw [hwhole, Finset.filter_insert, hai]
    have hzero : classCounts S' a f = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx, hxf⟩ := Finset.mem_filter.mp hx
      have hxle := hb x hx
      simp only [residualMaxWeight, ite_eq_right he] at hxle
      omega
    by_cases hj : j = f
    · subst j
      simp [familyCounts, show f ≠ 1 by omega, he]
      rw [classCounts, hfilter, ite_eq_left rfl, Finset.card_insert_of_notMem
        (fun h => hnot (Finset.mem_filter.mp h).1)]
      change classCounts S' a f + 1 = 1
      rw [hzero]
    · have hcount : classCounts S a j = classCounts S' a j :=
        congrArg Finset.card (by rw [hfilter, ite_eq_right (Ne.symm hj)])
      rw [hcount]
      by_cases hj' : j = 1
      · simp [familyCounts, hj']
      · simp [familyCounts, hj, hj']

private theorem singleton_pair_sum {α : Type*} (S : Finset α) (a : α → ℕ) (c : ℚ) :
    corankThreePairSum S (fun i j => if a i = 1 ∧ a j = 1 then c else 0) =
      ((classCounts S a 1).choose 2 : ℚ) * c := by
  let t (i : α) : ℚ := if a i = 1 then 1 else 0
  have ht : (∑ i ∈ S, t i) = (classCounts S a 1 : ℚ) := by
    simp [t, classCounts]
  have ht' : (∑ i ∈ S, t i * t i) = (classCounts S a 1 : ℚ) := by
    have hid (i : α) : t i * t i = t i := by by_cases h : a i = 1 <;> simp [t, h]
    simpa only [hid] using ht
  have he (i j : α) : (if a i = 1 ∧ a j = 1 then c else 0) = c * (t i * t j) := by
    by_cases hi : a i = 1 <;> by_cases hj : a j = 1 <;> simp [t, hi, hj]
  simp_rw [he]
  rw [corankThreePairSum_mul_left, corankThreePairSum_prod, ht, ht', Nat.cast_choose_two]
  ring

def pairBoundUsingPrice (A : ℕ) (waive : Bool) (raw : ℕ → ℕ → ℕ → ℕ → ℚ)
    (ell u f p : ℕ) (counts : ℕ → ℕ) : ℚ :=
  let n := ell + A + (u+4)
  let a := familyCounts A f p counts
  (-baselineLoss A ell u f a) +
    (corankThreeUniformSingletonCost n ell A * (p.choose 2 : ℚ) -
      budgetUsingPrice A waive raw ell u f a) / (A.choose 2 : ℚ)

set_option maxHeartbeats 800000 in
/-- The actual weighted lines supply the normalized budget
for the count profile determined by a heavy point or by weights at most half the cap. -/
theorem normalizedPairBound_of_matroid_using_price {α : Type*} [Fintype α] [LinearOrder α]
    (A : ℕ) (hA₀ : 4 ≤ A) (raw : ℕ → ℕ → ℕ → ℕ → ℚ)
    (hcomm : ∀ ell u i j, raw ell u i j = raw ell u j i)
    (hlineBudget : ∀ ell u : ℕ, ∀ waive : Bool, ∀ S : Finset (Finset α), ∀ a : Finset α → ℕ,
      2 ≤ S.card → (∀ i ∈ S, 0 < a i) → (∑ i ∈ S, a i) ≤ A →
      (waive = true → ∀ i ∈ S, a i = 1 ∨ a i = A - 1) →
      let n := ell + A + (u + 4)
      ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        corankThreePairSum S (fun i j => cappedResourcePrice A raw ell u waive (a i) (a j)) ≤
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a))
    (waiveLargest : Bool)
    (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ) (hg : 4 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞))
    (hA : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)  = A)
    (hn : ∃ P ∈ matroidRankFlatFinsets M✶ 1, 1 < (matroidParallelClassOfFlat M✶ P).card) :
    let n := M.E.toFinset.card
    let ell := M✶.loops.toFinset.card
    let S := matroidRankFlatFinsets M✶ 1
    let a := fun P => (matroidParallelClassOfFlat M✶ P).card
    ∃ f : ℕ, ∃ S' : Finset (Finset α), A / 2 ≤ f ∧ f < A ∧
      (if f = A / 2 then S' = S else ∃ i ∈ S, a i = f ∧ S' = S.erase i) ∧
      (∀ i ∈ S', a i ≤ residualMaxWeight A f) ∧
      classCounts S' a 1 + smallerMass (classCounts S' a) (residualMaxWeight A f) =
        g - 4 + residualMassThreshold A f ∧
      (f = A / 2 → ∃ j, 2 ≤ j ∧ j ≤ A / 2 ∧ 0 < classCounts S' a j) ∧
      pairBoundUsingPrice A waiveLargest raw ell (g - 4) f (classCounts S' a 1) (classCounts S' a) ≤
        corankThreePriceScale ell * ((explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) -
          matroidBooleanBeta n) := by
  classical
  dsimp only
  let N := M✶
  let n := M.E.toFinset.card
  let ell := N.loops.toFinset.card
  let u := g - 4
  let S := matroidRankFlatFinsets N 1
  let a := fun P => (matroidParallelClassOfFlat N P).card
  have hn' := (matroidCorankThree_actual_cap_data M hr g hG).2
  rw [hA] at hn'
  change n = ell + g + A at hn'
  have hgEq : g = u + 4 := by dsimp [u]; omega
  have hnEq : n = ell + A + (u + 4) := by omega
  have hcap H (hH : H ∈ matroidRankFlatFinsets N 2) : matroidLineClassMass N H ≤ A :=
    (Finset.le_sup (f := matroidLineClassMass N) hH).trans hA.le
  have hpos : ∀ i ∈ S, 0 < a i := matroidParallelClass_card_pos N
  have hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i + a j ≤ A :=
    fun P hP Q hQ hne => matroidClass_pair_mass_le_cap N A hcap P Q hP hQ hne
  have hm := matroidParallelClassSizeParts_sum N
  change (∑ P ∈ S, a P) = N.E.toFinset.card - N.loops.toFinset.card at hm
  have hm' : (∑ P ∈ S, a P) = u + (A + 4) := by
    rw [show N.E = M.E from Matroid.dual_ground] at hm
    change (∑ P ∈ S, a P) = n - ell at hm
    omega
  obtain ⟨f, S', hf, hf', hS, hb, hmass, hns⟩ :=
    CorankThreeWeightedProfile.point_profile_in_family A hA₀ S a u (matroidRankThree_point_count_ge_two N hr) hpos hpair hm' hn
  obtain ⟨hweights, hcounts⟩ := points_in_familyWeights S S' a A f hA₀ hf hS hb hpos
  refine ⟨f, S', hf, hf', ?_, hb, hmass, hns, ?_⟩
  · by_cases hf : f = A / 2
    · simpa only [ite_eq_left hf] using hS
    · rw [ite_eq_right hf] at hS ⊢
      obtain ⟨i, hi, hif, rfl⟩ := hS
      refine ⟨i, hi, hif, ?_⟩
      ext j
      simp only [Finset.mem_erase]
      rfl
  · let c := corankThreeUniformSingletonCost n ell A
    let waive := waiveLargest && decide (f = A - 1)
    let price (P Q : Finset α) := cappedResourcePrice A raw ell u waive (a P) (a Q)
    let w (P Q : Finset α) := if a P = 1 ∧ a Q = 1 then c else 0
    let pts := matroidPointsOnLine N
    let F := matroidRankFlatFinsets N 2
    let delta (H : Finset α) := corankThreePriceScale ell * matroidWeightedLineDelta n ell (pts H) a
    have hwaive (h : waive = true) i (hi : i ∈ S) : a i = 1 ∨ a i = A - 1 := by
      simp only [waive, Bool.and_eq_true, decide_eq_true_eq] at h
      have hh := h.2
      have hfbase : f ≠ A / 2 := by omega
      rw [ite_eq_right hfbase] at hS
      obtain ⟨j, hj, haj, hSj⟩ := hS
      by_cases he : i = j
      · right
        rwa [he, haj]
      · left
        rw [hSj] at hb
        have hle : a i ≤ residualMaxWeight A f := by
          apply hb i
          simp [he, hi]
        simp only [residualMaxWeight, ite_eq_right hfbase] at hle
        have := hpos i hi
        omega
    have hnodup := familyWeights_nodup A f hf
    have hline (H : Finset α) (hH : H ∈ F) :
        corankThreePairSum (pts H) w - corankThreePairSum (pts H) price ≤ (A.choose 2 : ℚ) * delta H := by
      have h := hlineBudget ell u waive (pts H) a
        (matroidPointsOnLine_card_ge_two N H hH)
        (fun i hi => hpos i (matroidPointsOnLine_subset N H hi))
        (hcap H hH) (fun h i hi => hwaive h i (matroidPointsOnLine_subset N H hi))
      dsimp only at h
      simp only [w, singleton_pair_sum, classCounts, c, price, delta, hnEq]
      convert h using 3
    have hsum := Finset.sum_le_sum hline
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
      matroidPairSum_eq_sum_lines N w (fun P Q => by simp [w, and_comm]),
      matroidPairSum_eq_sum_lines N price (fun P Q => cappedResourcePrice_comm A raw hcomm _ _ _ _ _)] at hsum
    have htypes : corankThreePairSum S price =
        budgetUsingPrice A waiveLargest raw ell u f (familyCounts A f (classCounts S' a 1) (classCounts S' a)) := by
      unfold budgetUsingPrice
      by_cases hw : waive = true
      · rw [ite_eq_left (show (waiveLargest && decide (f = A - 1)) = true from hw)]
        simp [price, cappedResourcePrice, hw, corankThreePairSum]
      rw [ite_eq_right (show (waiveLargest && decide (f = A - 1)) ≠ true from hw)]
      have hp : price = fun i j => if a i + a j ≤ A - 1 then raw ell u (a i) (a j) else 0 := by
        funext i j
        have hw' : waive = false := Bool.eq_false_iff.mpr hw
        by_cases hj : a i + a j ≤ A - 1
        · simp [price, cappedResourcePrice, hw', hj, show ¬A ≤ a i + a j by omega]
        · simp [price, cappedResourcePrice, hw', hj, show A ≤ a i + a j by omega]
      rw [hp, incidencePairSum_eq_profile S a (familyWeights A f) hnodup (A - 1) hweights (raw ell u) (hcomm ell u)]
      simp only [pairChargeSum, familyPairs, multiplicity, hcounts]
    have hGpair : corankThreePairSum S (fun P Q => corankThreeUniformPairTerm n ell (a P) (a Q)) =
        ((familyPairs A f A).map fun (i, j) =>
          (multiplicity (classCounts S a) i j : ℚ) * corankThreeUniformPairTerm n ell i j).sum := by
      let W := corankThreeUniformPairTerm n ell
      trans corankThreePairSum S (fun P Q => if a P + a Q ≤ A then W (a P) (a Q) else 0)
      · unfold corankThreePairSum
        apply congrArg (fun x : ℚ => x / 2)
        apply Finset.sum_congr rfl
        intro P hP
        apply Finset.sum_congr rfl
        intro Q hQ
        simp only [Finset.mem_erase] at hQ
        dsimp only
        rw [ite_eq_left (hpair P hP Q hQ.2 hQ.1.symm)]
      · exact incidencePairSum_eq_profile S a (familyWeights A f) hnodup A hweights W
          (corankThreeUniformPairTerm_comm n ell)
    have hBase : baselineLoss A ell u f (familyCounts A f (classCounts S' a 1) (classCounts S' a)) =
        corankThreePriceScale ell * (matroidFlatContribution n ell + ∑ P ∈ S, matroidPointDifference n ell (a P)) +
          corankThreePairSum S (fun P Q => corankThreeUniformPairTerm n ell (a P) (a Q)) := by
      rw [hGpair]
      unfold baselineLoss pairChargeSum
      dsimp only
      simp_rw [multiplicity, ← hcounts]
      rw [← hnEq]
      have hadm i (hi : i ∈ S) : a i ∈ (familyWeights A f).toFinset := List.mem_toFinset.mpr (hweights i hi)
      have hs := finset_sum_weight_types S a (familyWeights A f).toFinset hadm
        (fun j => matroidPointDifference n ell j)
      have hflat (i : ℕ) :
          corankThreeUniformFlatKernel n ell i - corankThreeUniformFlatKernel n ell 0 =
            corankThreePriceScale ell * matroidPointDifference n ell i := by
        unfold corankThreeUniformFlatKernel matroidPointDifference
        simp only [Nat.add_zero]
        ring
      rw [← List.sum_toFinset _ hnodup]
      simp_rw [hflat]
      rw [hs, mul_add, Finset.mul_sum]
      simp only [corankThreeUniformFlatKernel, Nat.add_zero, classCounts, weightedTypeCount]
      simp_rw [mul_left_comm _ (corankThreePriceScale ell)]
    have hExp := matroidSphereCount_corankThree_normalized_lineReplacement M hr
    change corankThreePriceScale ell *
        ((explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) - matroidBooleanBeta n) =
      -(corankThreePriceScale ell * (matroidFlatContribution n ell + ∑ P ∈ S, matroidPointDifference n ell (a P))) -
        corankThreePairSum S (fun P Q => corankThreeUniformPairTerm n ell (a P) (a Q)) + ∑ H ∈ F, delta H at hExp
    rw [show corankThreePairSum S w = ((classCounts S a 1).choose 2 : ℚ) * c from singleton_pair_sum S a c,
      htypes] at hsum
    have hsingle : classCounts S a 1 = classCounts S' a 1 := by simpa [familyCounts] using hcounts 1
    rw [hsingle] at hsum
    change pairBoundUsingPrice A waiveLargest raw ell u f (classCounts S' a 1) (classCounts S' a) ≤ _
    unfold pairBoundUsingPrice
    dsimp only
    rw [hBase, ← hnEq]
    have hchoose : 0 < (A.choose 2 : ℚ) := singletonPairCount_pos A (by omega)
    rw [mul_comm (A.choose 2 : ℚ)] at hsum
    have hdelta := (div_le_iff₀ hchoose).2 hsum
    rw [hExp]
    simp only [neg_add, sub_eq_add_neg]
    apply add_le_add_right
    simpa only [c, sub_eq_add_neg, mul_comm (corankThreeUniformSingletonCost n ell A)] using hdelta

set_option maxHeartbeats 800000 in
/-- The actual weighted lines supply the normalized budget
for the count profile determined by a heavy point or by weights at most half the cap. -/
theorem normalizedPairBound_of_matroid {α : Type*} [Fintype α] [LinearOrder α]
    (A : ℕ) (hA₀ : 4 ≤ A) {scaleFactor : ℚ} (hscale : 0 < scaleFactor)
    (hcheck : (CorankThreeWeightedLine.localRows A scaleFactor).all
      CorankThreeWeightedLine.integerCubicRow = true)
    (waiveLargest : Bool)
    (M : Matroid α) (hr : M✶.eRank = 3) (g : ℕ) (hg : 4 ≤ g)
    (hG : matroidGirth M = (g : ℕ∞))
    (hA : (matroidRankFlatFinsets M✶ 2).sup (matroidLineClassMass M✶)  = A)
    (hn : ∃ P ∈ matroidRankFlatFinsets M✶ 1, 1 < (matroidParallelClassOfFlat M✶ P).card) :
    let n := M.E.toFinset.card
    let ell := M✶.loops.toFinset.card
    let S := matroidRankFlatFinsets M✶ 1
    let a := fun P => (matroidParallelClassOfFlat M✶ P).card
    ∃ f : ℕ, ∃ S' : Finset (Finset α), A / 2 ≤ f ∧ f < A ∧
      (if f = A / 2 then S' = S else ∃ i ∈ S, a i = f ∧ S' = S.erase i) ∧
      (∀ i ∈ S', a i ≤ residualMaxWeight A f) ∧
      classCounts S' a 1 + smallerMass (classCounts S' a) (residualMaxWeight A f) =
        g - 4 + residualMassThreshold A f ∧
      (f = A / 2 → ∃ j, 2 ≤ j ∧ j ≤ A / 2 ∧ 0 < classCounts S' a j) ∧
      normalizedPairBound A waiveLargest ell (g - 4) f (classCounts S' a 1) (classCounts S' a) ≤
        corankThreePriceScale ell * ((explicitGlobalSphereCount (matroidIndependenceFamily M) : ℚ) -
          matroidBooleanBeta n) := by
  exact normalizedPairBound_of_matroid_using_price A hA₀ (CorankThreeWeightedLine.baseResourcePrice A)
    (CorankThreeWeightedLine.baseResourcePrice_comm A)
    (fun ell u waive S a hlen hpos hcap hw =>
      CorankThreeWeightedLine.incidencePrice_line_bound A (by omega) hscale hcheck
        ell u waive S a hlen hpos hcap hw)
    waiveLargest M hr g hg hG hA hn

end DaisyRips.CorankThreeWeightedGap
