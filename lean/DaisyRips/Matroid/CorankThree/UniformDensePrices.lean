/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformAnchorSigns
import DaisyRips.Matroid.CorankThree.UniformDenseSlack

/-!
# Simultaneous dense-weight anchors

The changes to the triangular prices can be summed over the pairs of a
weighted point set. At full mass, the resulting slack is nonnegative.
-/

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private def weightIndicator (w i : ℕ) : ℚ := if i = w then 1 else 0

private def densePairAdjustment (A w i j : ℕ) : ℚ :=
  corankThreeUniformDenseGamma A w *
    (weightIndicator 1 i * weightIndicator w j + weightIndicator w i * weightIndicator 1 j) -
    corankThreeUniformDenseDelta A w * (weightIndicator w i * weightIndicator w j)

/-- Simultaneous changes at the selected heavier weights. Each change
raises the singleton/weight price and lowers the diagonal price. -/
def corankThreeUniformDensePrice (n ell A : ℕ) (anchor : ℚ) (W : Finset ℕ) (i j : ℕ) : ℚ :=
  corankThreeUniformFullMassPrice n ell A anchor i j +
    anchor * ∑ w ∈ W, densePairAdjustment A w i j

theorem corankThreeUniformDensePrice_comm (n ell A : ℕ) (anchor : ℚ) (W : Finset ℕ) (i j : ℕ) :
    corankThreeUniformDensePrice n ell A anchor W i j =
      corankThreeUniformDensePrice n ell A anchor W j i := by
  unfold corankThreeUniformDensePrice
  rw [corankThreeUniformFullMassPrice_comm n ell A anchor j i]
  congr 2
  exact Finset.sum_congr rfl fun w _ => by unfold densePairAdjustment; ring

theorem corankThreeUniformDensePrice_eq_fullMassPrice (n ell A : ℕ) (anchor : ℚ) (W : Finset ℕ)
    (i j : ℕ) (hi : i = 1 → j ∉ W) (hj : j = 1 → i ∉ W) (hd : i = j → i ∉ W) :
    corankThreeUniformDensePrice n ell A anchor W i j =
      corankThreeUniformFullMassPrice n ell A anchor i j := by
  have hz (a b c d : ℕ) (hn : ¬ (a = b ∧ c = d)) : weightIndicator b a * weightIndicator d c = 0 := by
    by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [weightIndicator, hab, hcd] at hn ⊢
  have he (w : ℕ) (hw : w ∈ W) : densePairAdjustment A w i j = 0 := by
    have h₁ : ¬ (i = 1 ∧ j = w) := fun ⟨hi₁, hjw⟩ => hi hi₁ (hjw ▸ hw)
    have h₂ : ¬ (i = w ∧ j = 1) := fun ⟨hiw, hj₁⟩ => hj hj₁ (hiw ▸ hw)
    have h₃ : ¬ (i = w ∧ j = w) := fun ⟨hiw, hjw⟩ => hd (hiw.trans hjw.symm) (hiw ▸ hw)
    simp only [densePairAdjustment, hz i 1 j w h₁, hz i w j 1 h₂, hz i w j w h₃,
      add_zero, mul_zero, sub_zero]
  unfold corankThreeUniformDensePrice
  rw [Finset.sum_eq_zero he, mul_zero, add_zero]

private theorem pairSum_finset_sum {ι κ : Type*} (S : Finset ι) (W : Finset κ)
    (f : κ → ι → ι → ℚ) :
    corankThreePairSum S (fun i j => ∑ w ∈ W, f w i j) =
      ∑ w ∈ W, corankThreePairSum S (f w) := by
  unfold corankThreePairSum
  rw [← Finset.sum_div]
  congr 1
  have he (i : ι) : (∑ j ∈ S.erase i, ∑ w ∈ W, f w i j) =
      ∑ w ∈ W, ∑ j ∈ S.erase i, f w i j := Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm]

private theorem sum_weightIndicator {ι : Type*} (S : Finset ι) (a : ι → ℕ) (w : ℕ) :
    (∑ i ∈ S, weightIndicator w (a i)) = ((S.filter (fun i => a i = w)).card : ℚ) := by
  simp [weightIndicator]

private theorem mixedIndicator_sum {ι : Type*} (S : Finset ι) (a : ι → ℕ) (v w : ℕ) (hvw : v ≠ w) :
    corankThreePairSum S (fun i j => weightIndicator v (a i) * weightIndicator w (a j) +
      weightIndicator w (a i) * weightIndicator v (a j)) =
      ((S.filter (fun i => a i = v)).card : ℚ) * ((S.filter (fun i => a i = w)).card : ℚ) := by
  have hd (i : ι) : weightIndicator v (a i) * weightIndicator w (a i) = 0 := by
    by_cases h : a i = v
    · simp [weightIndicator, h, hvw]
    · simp [weightIndicator, h]
  have hd' (i : ι) : weightIndicator w (a i) * weightIndicator v (a i) = 0 := by
    rw [mul_comm, hd]
  simp only [corankThreePairSum_add, corankThreePairSum_prod, hd, hd', sum_const_zero,
    sum_weightIndicator, sub_zero]
  ring

private theorem densePairAdjustment_sum {ι : Type*} (A w : ℕ) (S : Finset ι)
    (a : ι → ℕ) (hw : 3 ≤ w) :
    corankThreePairSum S (fun i j => densePairAdjustment A w (a i) (a j)) =
      ((S.filter (fun i => a i = 1)).card : ℚ) *
        (corankThreeUniformDenseGamma A w * ((S.filter (fun i => a i = w)).card : ℚ)) -
      corankThreeUniformDenseDelta A w * (((S.filter (fun i => a i = w)).card.choose 2) : ℚ) := by
  have hd (i : ι) : weightIndicator w (a i) * weightIndicator w (a i) =
      weightIndicator w (a i) := by
    by_cases h : a i = w <;> simp [weightIndicator, h]
  simp only [densePairAdjustment, sub_eq_add_neg, ← neg_mul, corankThreePairSum_add,
    corankThreePairSum_mul_left, mixedIndicator_sum S a 1 w (by omega), corankThreePairSum_prod,
    hd, sum_weightIndicator, Nat.cast_choose_two ℚ]
  ring

private theorem sum_heavy_weights {ι : Type*} (S : Finset ι) (a : ι → ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ S.filter (fun i => 3 ≤ a i), f (a i)) =
      ∑ w ∈ (S.filter (fun i => 3 ≤ a i)).image a, f w * (S.filter (fun i => a i = w)).card := by
  let U := S.filter (fun i => 3 ≤ a i)
  have hm : ∀ i ∈ U, a i ∈ U.image a := fun i hi => Finset.mem_image_of_mem a hi
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
  have hw' := (Finset.mem_filter.mp hi).2
  have hf : U.filter (fun j => a j = a i) = S.filter (fun j => a j = a i) := by
    ext j
    simp only [U, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hj, _⟩, he⟩
      exact ⟨hj, he⟩
    · rintro ⟨hj, he⟩
      exact ⟨⟨hj, he ▸ hw'⟩, he⟩
  rw [hf]
  calc
    _ = ∑ _j ∈ S.filter (fun j => a j = a i), f (a i) :=
      Finset.sum_congr rfl (fun j hj => congrArg f (Finset.mem_filter.mp hj).2)
    _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

private theorem fullMass_weight_counts {ι : Type*} (S : Finset ι) (a : ι → ℕ)
    (ha : ∀ i ∈ S, 0 < a i) :
    ∑ i ∈ S, a i = (S.filter (fun i => a i = 1)).card + 2 * (S.filter (fun i => a i = 2)).card +
      ∑ w ∈ (S.filter (fun i => 3 ≤ a i)).image a, w * (S.filter (fun i => a i = w)).card := by
  have he (i : ι) (hi : i ∈ S) :
      a i = (if a i = 1 then 1 else 0) + (if a i = 2 then 2 else 0) + (if 3 ≤ a i then a i else 0) := by
    have := ha i hi
    split_ifs <;> omega
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
  have hh := sum_heavy_weights S a id
  simp only [id_eq] at hh
  rw [Nat.mul_comm _ 2, hh]

private theorem denseSum_eq_support (W T : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ w ∈ W, w ∉ T → f w = 0) :
    (∑ w ∈ W, f w) = ∑ w ∈ T, if w ∈ W then f w else 0 := by
  rw [← Finset.sum_filter]
  have he : T.filter (· ∈ W) = W.filter (· ∈ T) := by ext w; simp [and_comm]
  rw [he]
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hn => hf w hw
    (fun ht => hn (Finset.mem_filter.mpr ⟨hw, ht⟩))).symm

/-- Summing the revised prices adds the exact dense slack times the
singleton anchor to the full-mass requirement. -/
theorem corankThreeUniform_densePrice_sum {ι : Type*} (n ell A : ℕ) (anchor : ℚ)
    (W : Finset ℕ) (S : Finset ι) (a : ι → ℕ) (hA : 0 < A) (hW : ∀ w ∈ W, 3 ≤ w)
    (hs : ∑ i ∈ S, a i = A) (ha₀ : ∀ i ∈ S, 0 < a i) (ha : ∀ i ∈ S, a i < A) :
    let T := (S.filter (fun i => 3 ≤ a i)).image a
    let p := (S.filter (fun i => a i = 1)).card
    let x := (S.filter (fun i => a i = 2)).card
    let count := fun w => (S.filter (fun i => a i = w)).card
    corankThreePairSum S (fun i j => corankThreeUniformDensePrice n ell A anchor W (a i) (a j)) =
      (p.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) +
        anchor * corankThreeUniformDenseSlack A p x T W count := by
  let T := (S.filter (fun i => 3 ≤ a i)).image a
  let p := (S.filter (fun i => a i = 1)).card
  let x := (S.filter (fun i => a i = 2)).card
  let count (w : ℕ) := (S.filter (fun i => a i = w)).card
  have hc (w : ℕ) (hw : w ∈ W) (hn : w ∉ T) : count w = 0 := by
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨hiS, hiw⟩ := Finset.mem_filter.mp hi
    exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hiw.symm ▸ hW w hw⟩, hiw⟩)
  have hcard := sum_heavy_weights S a (fun _ => 1)
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, one_mul] at hcard
  change (S.filter (fun i => 3 ≤ a i)).card = ∑ w ∈ T, count w at hcard
  unfold corankThreeUniformDensePrice
  rw [corankThreePairSum_add, corankThreePairSum_mul_left, pairSum_finset_sum,
    corankThreeUniform_fullMassPrice_sum n ell A anchor S a hA hs ha₀ ha, hcard]
  have hadj :
      (∑ w ∈ W, corankThreePairSum S (fun i j => densePairAdjustment A w (a i) (a j))) =
        (p : ℚ) * (∑ w ∈ T, (if w ∈ W then corankThreeUniformDenseGamma A w else 0) * count w) -
        ∑ w ∈ T, (if w ∈ W then corankThreeUniformDenseDelta A w else 0) * ((count w).choose 2 : ℚ) := by
    rw [Finset.sum_congr rfl (fun w hw => densePairAdjustment_sum A w S a (hW w hw))]
    change (∑ w ∈ W, ((p : ℚ) * (corankThreeUniformDenseGamma A w * count w) -
      corankThreeUniformDenseDelta A w * ((count w).choose 2 : ℚ))) = _
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [denseSum_eq_support W T (fun w => corankThreeUniformDenseGamma A w * count w)
      (fun w hw hn => by simp [hc w hw hn])]
    rw [denseSum_eq_support W T (fun w => corankThreeUniformDenseDelta A w * ((count w).choose 2 : ℚ))
      (fun w hw hn => by simp [hc w hw hn])]
    simp only [ite_mul, zero_mul]
  rw [hadj]
  unfold corankThreeUniformDenseSlack
  ring

/-- The selected dense anchors are simultaneously feasible for every
full-mass weighted point set. -/
theorem corankThreeUniform_densePrice_feasible {ι : Type*} (ell A u : ℕ)
    (W : Finset ℕ) (S : Finset ι) (a : ι → ℕ) (hA : 9 ≤ A)
    (hW : ∀ w ∈ W, 3 ≤ w ∧ 3 * w ≤ A)
    (hs : ∑ i ∈ S, a i = A) (ha : ∀ i ∈ S, 0 < a i) (hlt : ∀ i ∈ S, a i < A) :
    let n := ell + A + u + 4
    ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) ≤
      corankThreePairSum S (fun i j => corankThreeUniformDensePrice n ell A
        (corankThreeUniformSingletonAnchor n ell A) W (a i) (a j)) := by
  let T := (S.filter (fun i => 3 ≤ a i)).image a
  let p := (S.filter (fun i => a i = 1)).card
  let x := (S.filter (fun i => a i = 2)).card
  let count (w : ℕ) := (S.filter (fun i => a i = w)).card
  have hc : ∀ w ∈ T, 0 < count w := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, rfl⟩⟩
  have hm : p + 2 * x + ∑ w ∈ T, w * count w = A :=
    (fullMass_weight_counts S a ha).symm.trans hs
  dsimp only
  rw [corankThreeUniform_densePrice_sum _ ell A _ W S a (by omega) (fun w hw => (hW w hw).1) hs ha hlt]
  exact le_add_of_nonneg_right (mul_nonneg (corankThreeUniformSingletonAnchor_pos ell A u (by omega)).le
    (corankThreeUniform_denseSlack_nonneg A p x T W count hA hc hW hm))

/-- The two densest patterns using a selected heavy weight and singletons
saturate the revised full-mass inequality. -/
theorem corankThreeUniform_densePrice_eq_at_denseLine {ι : Type*} (n ell A w : ℕ) (anchor : ℚ)
    (W : Finset ℕ) (S : Finset ι) (a : ι → ℕ)
    (hW : ∀ v ∈ W, 3 ≤ v) (hw : w ∈ W) (hA : 3 * w ≤ A)
    (hs : ∑ i ∈ S, a i = A) (ha : ∀ i ∈ S, a i = 1 ∨ a i = w)
    (hdense : let y := (S.filter (fun i => a i = w)).card; y = A / w ∨ y + 1 = A / w) :
    corankThreePairSum S (fun i j => corankThreeUniformDensePrice n ell A anchor W (a i) (a j)) =
      ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) := by
  let y := (S.filter (fun i => a i = w)).card
  let p := (S.filter (fun i => a i = 1)).card
  let T := (S.filter (fun i => 3 ≤ a i)).image a
  have hw₃ := hW w hw
  have hk : 3 ≤ A / w := (Nat.le_div_iff_mul_le (by omega)).mpr hA
  have hy : 0 < y := by change y = A / w ∨ y + 1 = A / w at hdense; omega
  have hp₀ (i : ι) (hi : i ∈ S) : 0 < a i := by
    rcases ha i hi with h | h <;> omega
  have hlt (i : ι) (hi : i ∈ S) : a i < A := by
    rcases ha i hi with h | h <;> omega
  have hT : T = {w} := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hiS, hi₃⟩ := Finset.mem_filter.mp hi
      have h : a i = w := by rcases ha i hiS with h | h <;> omega
      exact Finset.mem_singleton.mpr h
    · intro hv
      obtain rfl := Finset.mem_singleton.mp hv
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hy
      obtain ⟨hiS, he⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, he.symm ▸ hw₃⟩, he⟩
  have hx : (S.filter (fun i => a i = 2)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨hiS, he⟩ := Finset.mem_filter.mp hi
    rcases ha i hiS with h | h <;> omega
  have hm := fullMass_weight_counts S a hp₀
  rw [hs] at hm
  change A = p + 2 * (S.filter (fun i => a i = 2)).card +
    ∑ v ∈ T, v * (S.filter (fun i => a i = v)).card at hm
  rw [hx, hT, Finset.sum_singleton, mul_zero, add_zero] at hm
  have hp : (p : ℚ) = (A : ℚ) - (w : ℚ) * y := by
    have hm' : (A : ℚ) = (p : ℚ) + (w : ℚ) * y := by exact_mod_cast hm
    linarith only [hm']
  have hz := corankThreeUniform_densePureSlack_eq A w y hw₃ hA
  have hprod : ((y : ℚ) - (A / w : ℕ)) * ((y : ℚ) - (A / w : ℕ) + 1) = 0 := by
    change y = A / w ∨ y + 1 = A / w at hdense
    rcases hdense with he | he
    · have h : (y : ℚ) = (A / w : ℕ) := by exact_mod_cast he
      simp only [h, sub_self, zero_mul]
    · have h : (y : ℚ) + 1 = (A / w : ℕ) := by exact_mod_cast he
      have h₀ : (y : ℚ) - (A / w : ℕ) + 1 = 0 := by linarith only [h]
      rw [h₀, mul_zero]
  rw [mul_assoc (A.choose 2 : ℚ), hprod, mul_zero, zero_div] at hz
  rw [corankThreeUniform_densePrice_sum n ell A anchor W S a (by omega) hW hs hp₀ hlt]
  change _ + anchor * corankThreeUniformDenseSlack A p _ T W _ = _
  unfold corankThreeUniformDenseSlack
  simp only [hx, hT, Finset.sum_singleton, ite_eq_left hw, hp]
  linear_combination anchor * hz

theorem corankThreeUniformDensePrice_one_weight (n ell A w : ℕ) (anchor : ℚ) (W : Finset ℕ)
    (hW : ∀ v ∈ W, 3 ≤ v) (hw : w ∈ W) :
    corankThreeUniformDensePrice n ell A anchor W 1 w =
      corankThreeUniformFullMassPrice n ell A anchor 1 w + anchor * corankThreeUniformDenseGamma A w := by
  have hw₁ : w ≠ 1 := by have := hW w hw; omega
  unfold corankThreeUniformDensePrice
  rw [Finset.sum_eq_single w _ (fun h => (h hw).elim)]
  · simp [densePairAdjustment, weightIndicator, hw₁, hw₁.symm]
  · intro v hv hne
    have hv₁ : 1 ≠ v := by have := hW v hv; omega
    simp [densePairAdjustment, weightIndicator, hv₁, hne.symm]

theorem corankThreeUniformDensePrice_diagonal (n ell A w : ℕ) (anchor : ℚ) (W : Finset ℕ)
    (hW : ∀ v ∈ W, 3 ≤ v) (hw : w ∈ W) :
    corankThreeUniformDensePrice n ell A anchor W w w =
      corankThreeUniformFullMassPrice n ell A anchor w w - anchor * corankThreeUniformDenseDelta A w := by
  have hw₁ : w ≠ 1 := by have := hW w hw; omega
  unfold corankThreeUniformDensePrice
  rw [Finset.sum_eq_single w _ (fun h => (h hw).elim)]
  · simp [densePairAdjustment, weightIndicator, hw₁, sub_eq_add_neg]
  · intro v _ hne
    simp [densePairAdjustment, weightIndicator, hne.symm]

/-- At the densest full-mass pattern for a selected weight, the revised
diagonal price is exactly the anchor determined by the other prices. -/
theorem corankThreeUniformDensePrice_diagonal_anchor (n ell A w : ℕ) (anchor : ℚ) (W : Finset ℕ)
    (hW : ∀ v ∈ W, 3 ≤ v) (hw : w ∈ W) (hA : 3 * w ≤ A) :
    let k := A / w
    let r := A % w
    corankThreeUniformDensePrice n ell A anchor W w w =
      ((k.choose 2 : ℚ) * corankThreeUniformReferencePrice n ell A w w +
        (r : ℚ) * k * corankThreeUniformReferencePrice n ell A 1 w -
        (r.choose 2 : ℚ) * anchor -
        (r : ℚ) * k * corankThreeUniformDensePrice n ell A anchor W 1 w) / (k.choose 2 : ℚ) := by
  let k := A / w
  let r := A % w
  have hw₀ : 0 < w := by have := hW w hw; omega
  have hk : 3 ≤ k := (Nat.le_div_iff_mul_le hw₀).mpr hA
  have hk₂ : (0 : ℚ) < k.choose 2 := by exact_mod_cast Nat.choose_pos (show 2 ≤ k by omega)
  have hw₁ : w ≠ 1 := by have := hW w hw; omega
  have hw₂ : w ≠ 2 := by have := hW w hw; omega
  have hm : (A : ℚ) = (w : ℚ) * k + r := by
    exact_mod_cast (Nat.div_add_mod A w).symm
  have hz := corankThreeUniform_densePureSlack_eq A w k (hW w hw) hA
  change corankThreeUniformFullMassSlack A 0 k +
      corankThreeUniformDenseGamma A w * k * ((A : ℚ) - (w : ℚ) * k) -
        corankThreeUniformDenseDelta A w * (k.choose 2 : ℚ) =
      _ * ((k : ℚ) - k) * ((k : ℚ) - k + 1) / _ at hz
  simp only [sub_self, mul_zero, zero_mul, zero_div] at hz
  apply (eq_div_iff hk₂.ne').mpr
  rw [corankThreeUniformDensePrice_diagonal n ell A w anchor W hW hw,
    corankThreeUniformDensePrice_one_weight n ell A w anchor W hW hw]
  unfold corankThreeUniformFullMassPrice corankThreeUniformPriceAdjustment
  simp [hw₁, hw₂]
  have he : (((A % w).choose 2 : ℕ) : ℚ) * anchor +
        (((A / w).choose 2 : ℕ) : ℚ) * anchor * (((A : ℚ) - 1) * ((A : ℚ) - w - w) / 2) +
        ((A % w : ℕ) : ℚ) * (A / w : ℕ) * anchor * (-((A : ℚ) - w - 1) / 2) =
      anchor * corankThreeUniformFullMassSlack A 0 k := by
    unfold corankThreeUniformFullMassSlack
    simp only [Nat.cast_zero, zero_add, mul_zero, zero_mul, add_zero, Nat.choose_zero_succ, sub_zero]
    rw [Nat.cast_choose_two ℚ A, Nat.cast_choose_two ℚ (A % w), Nat.cast_choose_two ℚ (A / w)]
    dsimp only [k, r] at hm ⊢
    rw [hm]
    ring
  have hr : (A : ℚ) - (w : ℚ) * k = r := by linarith only [hm]
  rw [hr] at hz
  linear_combination he + anchor * hz

/-- The uniform price vector with the three dense changes and a discount
of `anchor * theta` at resource `(3,4)`. -/
def corankThreeUniformDiscountedPrice (n ell A : ℕ) (anchor theta : ℚ) (i j : ℕ) : ℚ :=
  corankThreeUniformDensePrice n ell A anchor corankThreeUniformDiscountWeights i j -
    (anchor * theta) * (weightIndicator 3 i * weightIndicator 4 j + weightIndicator 4 i * weightIndicator 3 j)

private theorem mixed34Indicator_eq (i j : ℕ) :
    weightIndicator 3 i * weightIndicator 4 j + weightIndicator 4 i * weightIndicator 3 j =
      if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1 else 0 := by
  by_cases hi₃ : i = 3 <;> by_cases hi₄ : i = 4 <;>
    by_cases hj₃ : j = 3 <;> by_cases hj₄ : j = 4 <;>
    first | (exfalso; omega) | simp [weightIndicator, hi₃, hi₄, hj₃, hj₄]

theorem corankThreeUniformDiscountedPrice_eq (n ell A : ℕ) (anchor theta : ℚ) (i j : ℕ) :
    corankThreeUniformDiscountedPrice n ell A anchor theta i j =
      corankThreeUniformDensePrice n ell A anchor corankThreeUniformDiscountWeights i j -
        (if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then anchor * theta else 0) := by
  simp only [corankThreeUniformDiscountedPrice, mixed34Indicator_eq, mul_ite, mul_one, mul_zero]

theorem corankThreeUniformDiscountedPrice_comm (n ell A : ℕ) (anchor theta : ℚ) (i j : ℕ) :
    corankThreeUniformDiscountedPrice n ell A anchor theta i j =
      corankThreeUniformDiscountedPrice n ell A anchor theta j i := by
  unfold corankThreeUniformDiscountedPrice
  rw [corankThreeUniformDensePrice_comm n ell A anchor corankThreeUniformDiscountWeights j i]
  ring

/-- Summing the discounted prices subtracts the discount once for each
pair of a point of weight three and a point of weight four. -/
theorem corankThreeUniform_discountedPrice_sum {ι : Type*} (n ell A : ℕ) (anchor theta : ℚ)
    (S : Finset ι) (a : ι → ℕ) :
    corankThreePairSum S (fun i j => corankThreeUniformDiscountedPrice n ell A anchor theta (a i) (a j)) =
      corankThreePairSum S (fun i j => corankThreeUniformDensePrice n ell A anchor
        corankThreeUniformDiscountWeights (a i) (a j)) -
      anchor * theta * (((S.filter (fun i => a i = 3)).card : ℚ) * ((S.filter (fun i => a i = 4)).card : ℚ)) := by
  simp only [corankThreeUniformDiscountedPrice, sub_eq_add_neg, ← neg_mul,
    corankThreePairSum_add, corankThreePairSum_mul_left, mixedIndicator_sum S a 3 4 (by decide)]

/-- The total price change from the reference vector, in units of the
singleton anchor. -/
def corankThreeUniformDiscountDeviation (A : ℕ) (theta : ℚ) (i j : ℕ) : ℚ :=
  corankThreeUniformPriceAdjustment A i j +
    (∑ w ∈ corankThreeUniformDiscountWeights, densePairAdjustment A w i j) -
    theta * (weightIndicator 3 i * weightIndicator 4 j + weightIndicator 4 i * weightIndicator 3 j)

theorem corankThreeUniformDiscountDeviation_comm (A : ℕ) (theta : ℚ) (i j : ℕ) :
    corankThreeUniformDiscountDeviation A theta i j = corankThreeUniformDiscountDeviation A theta j i := by
  have he (i j : ℕ) :
      corankThreeUniformDiscountedPrice 0 0 A 1 theta i j =
        corankThreeUniformReferencePrice 0 0 A i j + corankThreeUniformDiscountDeviation A theta i j := by
    unfold corankThreeUniformDiscountedPrice corankThreeUniformDensePrice corankThreeUniformFullMassPrice
      corankThreeUniformDiscountDeviation
    ring
  have h := corankThreeUniformDiscountedPrice_comm 0 0 A 1 theta i j
  rw [he, he] at h
  have hr : corankThreeUniformReferencePrice 0 0 A i j = corankThreeUniformReferencePrice 0 0 A j i := by
    simp only [corankThreeUniformReferencePrice, and_comm,
      corankThreeUniformFullMassPair_comm 0 0 A i j]
  exact add_left_cancel (hr ▸ h)

@[simp] theorem corankThreeUniformDiscountDeviation_one_one (A : ℕ) (theta : ℚ) :
    corankThreeUniformDiscountDeviation A theta 1 1 = 1 := by
  norm_num [corankThreeUniformDiscountDeviation, corankThreeUniformDiscountWeights,
    corankThreeUniformPriceAdjustment, densePairAdjustment, weightIndicator]

theorem corankThreeUniformDiscountDeviation_one_weight (A w : ℕ) (theta : ℚ) (hw : 2 ≤ w) :
    corankThreeUniformDiscountDeviation A theta 1 w =
      -((A : ℚ) - w - 1) / 2 + (if w = 2 then corankThreeUniformMixedMultiplier A else 0) +
        (if w ∈ corankThreeUniformDiscountWeights then corankThreeUniformDenseGamma A w else 0) := by
  have hw₁ : w ≠ 1 := by omega
  have he :
      ∑ v ∈ corankThreeUniformDiscountWeights, densePairAdjustment A v 1 w =
        if w ∈ corankThreeUniformDiscountWeights then corankThreeUniformDenseGamma A w else 0 := by
    rw [← Finset.sum_ite_eq corankThreeUniformDiscountWeights w]
    apply Finset.sum_congr rfl
    intro v hv
    have hv₁ : 1 ≠ v := by
      have hh := (corankThreeUniform_discountWeights_bounds 40 (by decide) v hv).1
      omega
    by_cases h : w = v <;> simp [densePairAdjustment, weightIndicator, hw₁, hv₁, h]
  rw [corankThreeUniformDiscountDeviation, he, mixed34Indicator_eq]
  norm_num [corankThreeUniformPriceAdjustment, hw₁]

private theorem discountDeviation_nonSingleton_eq (A : ℕ) (theta : ℚ) (i j : ℕ)
    (hi : 2 ≤ i) (hj : 2 ≤ j) :
    corankThreeUniformDiscountDeviation A theta i j =
      corankThreeUniformPriceAdjustment A i j -
        (if i = j ∧ i ∈ corankThreeUniformDiscountWeights then corankThreeUniformDenseDelta A i else 0) -
        (if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then theta else 0) := by
  have hi₁ : i ≠ 1 := by omega
  have hj₁ : j ≠ 1 := by omega
  unfold corankThreeUniformDiscountDeviation
  have he :
      ∑ v ∈ corankThreeUniformDiscountWeights, densePairAdjustment A v i j =
        -(if i = j ∧ i ∈ corankThreeUniformDiscountWeights then corankThreeUniformDenseDelta A i else 0) := by
    by_cases h : i = j
    · subst j
      simp only [true_and]
      rw [← Finset.sum_ite_eq corankThreeUniformDiscountWeights i, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : i = v
      · subst v
        simp [densePairAdjustment, weightIndicator, hi₁]
      · simp [densePairAdjustment, weightIndicator, hi₁, hv]
    · simp only [h, false_and, ite_false, neg_zero]
      apply Finset.sum_eq_zero
      intro v _
      by_cases hv : i = v
      · have hv' : j ≠ v := by omega
        simp [densePairAdjustment, weightIndicator, hj₁, hv, hv']
      · simp [densePairAdjustment, weightIndicator, hi₁, hj₁, hv]
  rw [he, mixed34Indicator_eq]
  simp only [mul_ite, mul_one, mul_zero, sub_eq_add_neg]

private theorem mixedMultiplier_le_half_cap (A : ℕ) (hA : 6 ≤ A) :
    corankThreeUniformMixedMultiplier A ≤ ((A : ℚ) - 1) / 2 := by
  have hA' : (6 : ℚ) ≤ A := by exact_mod_cast hA
  have hb := corankThreeUniform_denseMixedCoefficient_bound A hA
  rw [Nat.cast_choose_two ℚ A] at hb
  apply le_of_mul_le_mul_right _ (show (0 : ℚ) < (A : ℚ) - 2 by linarith)
  nlinarith only [hb, hA']

/-- For a singleton paired with a heavier point the combined bonus lies
between zero and half the cap minus one. -/
theorem corankThreeUniform_discountDeviation_one_weight_bounds (A w : ℕ) (theta : ℚ)
    (hA : 40 ≤ A) (hw : 2 ≤ w) :
    -((A : ℚ) - w - 1) / 2 ≤ corankThreeUniformDiscountDeviation A theta 1 w ∧
      corankThreeUniformDiscountDeviation A theta 1 w ≤ (w : ℚ) / 2 := by
  rw [corankThreeUniformDiscountDeviation_one_weight A w theta hw]
  by_cases h : w = 2
  · subst w
    have hW : 2 ∉ corankThreeUniformDiscountWeights := by decide
    simp only [ite_true, ite_eq_right hW, add_zero, Nat.cast_two]
    have hb := (corankThreeUniform_mixedMultiplier_bounds A (by omega)).1
    have hb' := mixedMultiplier_le_half_cap A (by omega)
    constructor <;> linarith only [hb, hb']
  · simp only [ite_eq_right h, add_zero]
    split_ifs with hW
    · obtain ⟨hl, hu⟩ := corankThreeUniform_denseGamma_bounds A w
        (corankThreeUniform_discountWeights_bounds A hA w hW).1
        (corankThreeUniform_discountWeights_bounds A hA w hW).2
      constructor <;> linarith only [hl, hu]
    · have hA' : (40 : ℚ) ≤ A := by exact_mod_cast hA
      constructor <;> linarith only [hA']

private theorem denseDiagonalDeviation_nonneg (A w : ℕ) (hw : 3 ≤ w) (hA : 3 * w ≤ A) :
    0 ≤ ((A : ℚ) - 1) * ((A : ℚ) - w - w) / 2 - corankThreeUniformDenseDelta A w := by
  let k := A / w
  let r := A % w
  have hw₀ : 0 < w := by omega
  have hk : 3 ≤ k := (Nat.le_div_iff_mul_le hw₀).mpr hA
  have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have hA' : (3 : ℚ) * w ≤ A := by exact_mod_cast hA
  have hw' : (3 : ℚ) ≤ w := by exact_mod_cast hw
  have h₀ : (0 : ℚ) < k := by linarith
  have h₁ : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have h₂ : (0 : ℚ) < (A : ℚ) - w := by linarith
  have hm : (A : ℚ) = (w : ℚ) * k + r := by exact_mod_cast (Nat.div_add_mod A w).symm
  have he : ((A : ℚ) - 1) * ((A : ℚ) - w - w) / 2 - corankThreeUniformDenseDelta A w =
      ((A : ℚ) - 1) * r * ((r : ℚ) + w) / ((k : ℚ) * ((A : ℚ) - w) * ((k : ℚ) - 1)) := by
    unfold corankThreeUniformDenseDelta corankThreeUniformDenseGamma
    rw [Nat.cast_choose_two ℚ A]
    dsimp only [k, r] at *
    field_simp [h₀.ne', h₁.ne', h₂.ne']
    rw [hm]
    ring
  rw [he]
  have hA₁ : (0 : ℚ) ≤ (A : ℚ) - 1 := by linarith only [hA', hw']
  positivity

private theorem doublePairAdjustment_nonneg (A : ℕ) (hA : 6 ≤ A) :
    0 ≤ corankThreeUniformPriceAdjustment A 2 2 := by
  let h := A / 2
  have hh : (3 : ℚ) ≤ h := by exact_mod_cast (show 3 ≤ A / 2 by omega)
  have he : (A : ℚ) = 2 * h + (A % 2 : ℕ) := by exact_mod_cast (Nat.div_add_mod A 2).symm
  have hn : (h : ℚ) ≠ 0 := by linarith
  have hf : corankThreeUniformPriceAdjustment A 2 2 =
      ((A : ℚ) - 1) * ((A % 2 : ℕ) : ℚ) / h := by
    norm_num [corankThreeUniformPriceAdjustment, Nat.cast_choose_two ℚ A]
    change ((A : ℚ) - 1) * ((A : ℚ) - 2 - 2) / 2 -
      ((A : ℚ) * ((A : ℚ) - 1) / 2) * ((h : ℚ) - 2) / h = _
    rcases Nat.mod_two_eq_zero_or_one A with hA₀ | hA₁
    · rw [hA₀, Nat.cast_zero, add_zero] at he
      rw [hA₀, he]
      push_cast
      field_simp [hn]
      ring
    · rw [hA₁, Nat.cast_one] at he
      rw [hA₁, he]
      push_cast
      field_simp [hn]
      ring
  rw [hf]
  have hA₁ : (0 : ℚ) ≤ (A : ℚ) - 1 := by
    have hA' : (6 : ℚ) ≤ A := by exact_mod_cast hA
    linarith only [hA']
  positivity

/-- All pairs of nonsingletons have nonnegative deviations from the
reference prices whenever their total weight fits within the cap. -/
theorem corankThreeUniform_discountDeviation_nonSingleton_nonneg (A : ℕ) (theta : ℚ) (i j : ℕ)
    (hA : 40 ≤ A) (hθ : theta ≤ (A : ℚ) - 1) (hi : 2 ≤ i) (hj : 2 ≤ j) (hij : i + j ≤ A) :
    0 ≤ corankThreeUniformDiscountDeviation A theta i j := by
  have hA₄₀ : (40 : ℚ) ≤ A := by exact_mod_cast hA
  have hA₁ : (0 : ℚ) ≤ (A : ℚ) - 1 := by linarith only [hA₄₀]
  have hmass : (0 : ℚ) ≤ (A : ℚ) - i - j := by
    have h : (i : ℚ) + j ≤ A := by exact_mod_cast hij
    linarith only [h]
  rw [discountDeviation_nonSingleton_eq A theta i j hi hj]
  by_cases hd : i = j
  · subst j
    have hc : ¬ ((i = 3 ∧ i = 4) ∨ (i = 4 ∧ i = 3)) := by omega
    simp only [true_and, ite_eq_right hc, sub_zero]
    by_cases h2 : i = 2
    · subst i
      have hW : 2 ∉ corankThreeUniformDiscountWeights := by decide
      simpa only [ite_eq_right hW, sub_zero] using doublePairAdjustment_nonneg A (by omega)
    · have h1 : i ≠ 1 := by omega
      simp only [corankThreeUniformPriceAdjustment, h1, h2, and_self, or_self, ite_false, sub_zero]
      split_ifs with hW
      · exact denseDiagonalDeviation_nonneg A i (corankThreeUniform_discountWeights_bounds A hA i hW).1
          (corankThreeUniform_discountWeights_bounds A hA i hW).2
      · exact sub_nonneg.mpr (by positivity)
  have hi₁ : i ≠ 1 := by omega
  have hj₁ : j ≠ 1 := by omega
  have h22 : ¬ (i = 2 ∧ j = 2) := by omega
  simp only [hd, false_and, ite_false, sub_zero, corankThreeUniformPriceAdjustment, hi₁, hj₁, h22]
  split_ifs with h2 h34 h34
  · omega
  · have hb := mixedMultiplier_le_half_cap A (by omega)
    have h := mul_le_mul_of_nonneg_left hb hmass
    linarith only [h]
  · have hmass' : (A : ℚ) - i - j = (A : ℚ) - 7 := by
      rcases h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num <;> ring
    rw [hmass']
    have h := mul_nonneg hA₁ (show (0 : ℚ) ≤ (A : ℚ) - 9 by linarith only [hA₄₀])
    nlinarith only [h, hθ]
  · simpa only [sub_zero] using div_nonneg (mul_nonneg hA₁ hmass) (by norm_num : (0 : ℚ) ≤ 2)

/-- At every mass the slack for the discounted prices is the sum of the
cap defect and the deviations from the reference pair prices. -/
theorem corankThreeUniform_discountedPrice_slack_eq {ι : Type*}
    (n ell A : ℕ) (anchor theta : ℚ) (S : Finset ι) (a : ι → ℕ) :
    corankThreePairSum S (fun i j => corankThreeUniformDiscountedPrice n ell A anchor theta (a i) (a j)) -
        (((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
          (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a)) =
      (A.choose 2 : ℚ) * corankThreeUniformPriceDefect n ell A S a +
        anchor * corankThreePairSum S (fun i j => corankThreeUniformDiscountDeviation A theta (a i) (a j)) := by
  have he (i j : ℕ) : corankThreeUniformDiscountedPrice n ell A anchor theta i j =
      corankThreeUniformReferencePrice n ell A i j + anchor * corankThreeUniformDiscountDeviation A theta i j := by
    unfold corankThreeUniformDiscountedPrice corankThreeUniformDensePrice corankThreeUniformFullMassPrice
      corankThreeUniformDiscountDeviation
    ring
  simp only [he, corankThreePairSum_add, corankThreePairSum_mul_left,
    corankThreeUniform_referencePrice_sum_eq_requirement_add_defect]
  ring

/-- Every full-mass line remains feasible after the maximum allowable
`(3,4)` discount, and hence after every smaller discount. -/
theorem corankThreeUniform_discountedPrice_feasible {ι : Type*} (ell A u : ℕ) (theta : ℚ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hθ : theta ≤ (A : ℚ) - 1)
    (hs : ∑ i ∈ S, a i = A) (ha : ∀ i ∈ S, 0 < a i) (hlt : ∀ i ∈ S, a i < A) :
    let n := ell + A + u + 4
    ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) ≤
      corankThreePairSum S (fun i j => corankThreeUniformDiscountedPrice n ell A
        (corankThreeUniformSingletonAnchor n ell A) theta (a i) (a j)) := by
  let T := (S.filter (fun i => 3 ≤ a i)).image a
  let p := (S.filter (fun i => a i = 1)).card
  let x := (S.filter (fun i => a i = 2)).card
  let count (w : ℕ) := (S.filter (fun i => a i = w)).card
  let anchor := corankThreeUniformSingletonAnchor (ell + A + u + 4) ell A
  have hc : ∀ w ∈ T, 0 < count w := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, rfl⟩⟩
  have hsupport (w : ℕ) (hw : 3 ≤ w) (hpos : 0 < count w) : w ∈ T := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    obtain ⟨hiS, hiw⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hiw.symm ▸ hw⟩, hiw⟩
  have hm : p + 2 * x + ∑ w ∈ T, w * count w = A :=
    (fullMass_weight_counts S a ha).symm.trans hs
  have hpay := corankThreeUniform_denseSlack_covers_discount A p x T count hA hc hsupport hm
  have hmult := mul_le_mul_of_nonneg_right hθ (show (0 : ℚ) ≤ (count 3 : ℚ) * count 4 by positivity)
  have he : theta * ((count 3 : ℚ) * count 4) ≤
      corankThreeUniformDenseSlack A p x T corankThreeUniformDiscountWeights count := by
    linarith only [hmult, hpay]
  have hanchor : 0 ≤ anchor := (corankThreeUniformSingletonAnchor_pos ell A u (by omega)).le
  have hp := mul_le_mul_of_nonneg_left he hanchor
  dsimp only
  rw [corankThreeUniform_discountedPrice_sum,
    corankThreeUniform_densePrice_sum _ ell A _ _ S a (by omega)
      (fun w hw => (corankThreeUniform_discountWeights_bounds A hA w hw).1) hs ha hlt]
  linarith only [hp]

end
end DaisyRips
