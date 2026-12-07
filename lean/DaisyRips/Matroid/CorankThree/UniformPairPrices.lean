/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformPotential

/-!
# The corank-three reference pair prices

The pair terms use the normalized replacement cost
and count each unordered pair once. The reference-price sum is exact
at full mass.
-/

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The sum of a symmetric weight over unordered distinct pairs. -/
def corankThreePairSum {ι : Type*} (S : Finset ι) (w : ι → ι → ℚ) : ℚ :=
  (∑ x ∈ S, ∑ y ∈ S.erase x, w x y) / 2

private theorem sum_pair_offDiag {ι : Type*} (S : Finset ι) (w : ι → ι → ℚ) :
    (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2), w p.1 p.2) =
      ∑ x ∈ S, ∑ y ∈ S.erase x, w x y := by
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter]
  congr 1
  ext y
  simp only [Finset.mem_erase, Finset.mem_filter]
  exact ⟨fun ⟨h, hn⟩ => ⟨Ne.symm hn, h⟩, fun ⟨hn, h⟩ => ⟨h, Ne.symm hn⟩⟩

/-- An unordered-pair sum can be computed on actual two-element subsets. -/
theorem corankThreePairSum_eq_sum_powersetCard {ι : Type*} (S : Finset ι) (w : ι → ι → ℚ)
    (hw : ∀ x y, w x y = w y x) (f : Finset ι → ℚ)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f {x, y} = w x y) :
    corankThreePairSum S w = ∑ T ∈ S.powersetCard 2, f T := by
  let D := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  let pair (p : ι × ι) : Finset ι := {p.1, p.2}
  have hm : ∀ p ∈ D, pair p ∈ S.powersetCard 2 := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hp, hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩, Finset.card_pair hn⟩
  have he : (∑ p ∈ D, w p.1 p.2) = 2 * ∑ T ∈ S.powersetCard 2, f T := by
    rw [← Finset.sum_fiberwise_of_maps_to hm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    obtain ⟨hTS, hcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    have hx : x ∈ S := hTS (by simp)
    have hy : y ∈ S := hTS (by simp)
    have heq : D.filter (fun p => pair p = {x, y}) = {(x, y), (y, x)} := by
      ext p
      obtain ⟨a, b⟩ := p
      constructor
      · intro hp
        obtain ⟨hD, hP⟩ := Finset.mem_filter.mp hp
        have hn : a ≠ b := (Finset.mem_filter.mp hD).2
        change ({a, b} : Finset ι) = {x, y} at hP
        have ha : a ∈ ({x, y} : Finset ι) := hP ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp ha with ha | ha
        · subst a
          have hb : b ∈ ({x, y} : Finset ι) := hP ▸ (by simp)
          rcases Finset.mem_insert.mp hb with hb | hb
          · exact (hn hb.symm).elim
          · have hby := Finset.mem_singleton.mp hb
            subst b
            exact Finset.mem_insert_self _ _
        · have hay := Finset.mem_singleton.mp ha
          subst a
          have hb : b ∈ ({x, y} : Finset ι) := hP ▸ (by simp)
          rcases Finset.mem_insert.mp hb with hb | hb
          · subst b
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact (hn (Finset.mem_singleton.mp hb).symm).elim
      · intro hp
        rcases Finset.mem_insert.mp hp with he | h
        · cases he
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩
        · obtain he := Finset.mem_singleton.mp h
          cases he
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hxy.symm⟩,
            Finset.pair_comm _ _⟩
    rw [heq, Finset.sum_pair (show (x, y) ≠ (y, x) from fun he => hxy (congrArg Prod.fst he)),
      hf x hx y hy hxy, hw y x]
    ring
  unfold corankThreePairSum
  rw [← sum_pair_offDiag S w]
  change (∑ p ∈ D, w p.1 p.2) / 2 = _
  rw [he]
  ring

theorem corankThreePairSum_eq_pair {ι : Type*} [DecidableEq ι] (i j : ι) (hij : i ≠ j)
    (f : ι → ι → ℚ) (hf : ∀ x y, f x y = f y x) :
    corankThreePairSum {i, j} f = f i j := by
  have hp := corankThreePairSum_eq_sum_powersetCard {i, j} f hf (fun _ => f i j)
    (by
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact (hxy (hx.trans hy.symm)).elim
      · rw [hx, hy]
      · rw [hx, hy, hf i j]
      · exact (hxy (hx.trans hy.symm)).elim)
  rw [hp, ← Finset.card_pair hij, Finset.powersetCard_self, Finset.sum_singleton]

private theorem sum_erase_flip {ι : Type*} (S : Finset ι) (w : ι → ι → ℚ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, w j i) = ∑ i ∈ S, ∑ j ∈ S.erase i, w i j := by
  have he (i : ι) : S.erase i = S.filter (· ≠ i) := by ext j; simp [and_comm]
  simp_rw [he, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [ne_comm]

theorem corankThreePairSum_add {ι : Type*} (S : Finset ι) (w v : ι → ι → ℚ) :
    corankThreePairSum S (fun i j => w i j + v i j) =
      corankThreePairSum S w + corankThreePairSum S v := by
  simp only [corankThreePairSum, Finset.sum_add_distrib, add_div]

theorem corankThreePairSum_mul_left {ι : Type*} (S : Finset ι) (c : ℚ) (w : ι → ι → ℚ) :
    corankThreePairSum S (fun i j => c * w i j) = c * corankThreePairSum S w := by
  simp only [corankThreePairSum, ← Finset.mul_sum, mul_div_assoc]

theorem corankThreePairSum_add_flip {ι : Type*} (S : Finset ι) (w : ι → ι → ℚ) :
    corankThreePairSum S (fun i j => w i j + w j i) = ∑ i ∈ S, ∑ j ∈ S.erase i, w i j := by
  simp only [corankThreePairSum, Finset.sum_add_distrib]
  rw [sum_erase_flip S w]
  ring

theorem corankThreePairSum_prod {ι : Type*} (S : Finset ι) (f g : ι → ℚ) :
    corankThreePairSum S (fun i j => f i * g j) =
      ((∑ i ∈ S, f i) * (∑ i ∈ S, g i) - ∑ i ∈ S, f i * g i) / 2 := by
  unfold corankThreePairSum
  congr 1
  calc
    _ = ∑ i ∈ S, f i * ((∑ j ∈ S, g j) - g i) := by
      exact Finset.sum_congr rfl fun i hi => by rw [← Finset.mul_sum, Finset.sum_erase_eq_sub hi]
    _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

theorem corankThreePairSum_average_flip {ι : Type*} (S : Finset ι) (w : ι → ι → ℚ) :
    corankThreePairSum S (fun i j => (w i j + w j i) / 2) = corankThreePairSum S w := by
  simp only [corankThreePairSum, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [sum_erase_flip S w]
  ring

/-- The factor `24 / 2^ell` that converts replacement costs to the normalized
`μ` coefficients. -/
def corankThreePriceScale (ell : ℕ) : ℚ := 24 / (2 : ℚ) ^ ell

/-- The normalized flat contribution `f(z)` at offset `z`. -/
def corankThreeUniformFlatKernel (n ell z : ℕ) : ℚ :=
  corankThreePriceScale ell * matroidFlatContribution n (ell + z)

theorem corankThreeUniformFlatKernel_eq_cubic (n ell z : ℕ) :
    corankThreeUniformFlatKernel n ell z =
      let t := ((ell + z : ℕ) : ℚ)
      (2 : ℚ)^z * ((2 * n - t - 3) * (t^2 - 4 * t * n + 9 * t + 4 * (n : ℚ)^2 - 12 * n + 8)) := by
  simp only [corankThreeUniformFlatKernel, corankThreePriceScale, matroidFlatContribution, pow_add]
  field_simp

private theorem priceScale_mul_pow (ell : ℕ) : corankThreePriceScale ell * (2 : ℚ)^ell = 24 :=
  div_mul_cancel₀ _ (by positivity)

theorem corankThreeUniform_scaledV_eq_flatKernel (n ell b z : ℕ) :
    corankThreePriceScale ell * corankThreeUniformV n ell b z =
      corankThreeUniformFlatKernel n ell z - corankThreeUniformFlatKernel n ell 0 -
        24 * ((2 : ℚ)^z - 1) * ((n - ell - b - 1).choose 3 : ℚ) := by
  simp only [corankThreeUniformV, matroidPointDifference, corankThreeUniformFlatKernel, Nat.add_zero]
  linear_combination -((2 : ℚ)^z - 1) * ((n - ell - b - 1).choose 3 : ℚ) * priceScale_mul_pow ell

/-- The normalized pair term `G(i,j)` for point weights `i` and `j`. -/
def corankThreeUniformPairTerm (n ell i j : ℕ) : ℚ :=
  corankThreePriceScale ell * (matroidPointDifference n ell (i + j) -
    matroidPointDifference n ell i - matroidPointDifference n ell j -
    (2 : ℚ) ^ ell * ((2 : ℚ) ^ i - 1) * ((2 : ℚ) ^ j - 1) * ((n - ell - (i + j) - 1).choose 3 : ℚ))

theorem corankThreeUniformPairTerm_eq_flatKernel (n ell i j : ℕ) :
    corankThreeUniformPairTerm n ell i j =
      corankThreeUniformFlatKernel n ell (i + j) - corankThreeUniformFlatKernel n ell i -
        corankThreeUniformFlatKernel n ell j + corankThreeUniformFlatKernel n ell 0 -
        24 * ((2 : ℚ)^i - 1) * ((2 : ℚ)^j - 1) * ((n - ell - (i + j) - 1).choose 3 : ℚ) := by
  simp only [corankThreeUniformPairTerm, matroidPointDifference, corankThreeUniformFlatKernel,
    Nat.add_zero]
  linear_combination -((2 : ℚ)^i - 1) * ((2 : ℚ)^j - 1) *
    ((n - ell - (i + j) - 1).choose 3 : ℚ) * priceScale_mul_pow ell

theorem corankThreeUniformPairTerm_comm (n ell i j : ℕ) :
    corankThreeUniformPairTerm n ell i j = corankThreeUniformPairTerm n ell j i := by
  unfold corankThreeUniformPairTerm
  rw [Nat.add_comm j i]
  ring

theorem corankThreeUniformPairTerm_eq_lineValue {ι : Type*} (n ell : ℕ) (a : ι → ℕ)
    (i j : ι) (hij : i ≠ j) :
    corankThreeUniformPairTerm n ell (a i) (a j) =
      -(corankThreePriceScale ell * matroidWeightedLineValue n ell {i, j} a) := by
  simp only [corankThreeUniformPairTerm, matroidWeightedLineValue, Finset.sum_pair hij, pow_add]
  ring

/-- The normalized replacement cost splits into a line term, its point
terms, and the sum of the reference pair terms `G`. -/
theorem corankThreeUniform_normalizedCost_eq_decomposition {ι : Type*}
    (n ell b : ℕ) (S : Finset ι) (a : ι → ℕ) (hb : ∑ i ∈ S, a i = b) :
    corankThreePriceScale ell * matroidWeightedLineDelta n ell S a =
      -(corankThreePriceScale ell * corankThreeUniformV n ell b b) +
      (∑ i ∈ S, corankThreePriceScale ell * corankThreeUniformV n ell b (a i)) +
      corankThreePairSum S (fun i j => corankThreeUniformPairTerm n ell (a i) (a j)) := by
  have hp := corankThreePairSum_eq_sum_powersetCard S
    (fun i j => corankThreeUniformPairTerm n ell (a i) (a j))
    (fun i j => corankThreeUniformPairTerm_comm n ell (a i) (a j))
    (fun T => -(corankThreePriceScale ell * matroidWeightedLineValue n ell T a))
    (fun i _ j _ hij => (corankThreeUniformPairTerm_eq_lineValue n ell a i j hij).symm)
  rw [hp]
  simp only [matroidWeightedLineDelta, matroidWeightedLineValue, hb, corankThreeUniformV,
    Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- The full-mass pair potential `H(i,j)`. -/
def corankThreeUniformFullMassPair (n ell A i j : ℕ) : ℚ :=
  corankThreeUniformPairTerm n ell i j +
    corankThreePriceScale ell *
      ((j : ℚ) * (corankThreeUniformJ n ell A i / ((A : ℚ) - i)) +
        (i : ℚ) * (corankThreeUniformJ n ell A j / ((A : ℚ) - j)))

theorem corankThreeUniformFullMassPair_comm (n ell A i j : ℕ) :
    corankThreeUniformFullMassPair n ell A i j = corankThreeUniformFullMassPair n ell A j i := by
  unfold corankThreeUniformFullMassPair
  rw [corankThreeUniformPairTerm_comm n ell j i]
  ring

/-- The normalized replacement cost remaining after the full-mass
potential has been charged to the pairs. -/
def corankThreeUniformPriceDefect {ι : Type*} (n ell A : ℕ) (S : Finset ι) (a : ι → ℕ) : ℚ :=
  corankThreePriceScale ell *
    (matroidWeightedLineValue n ell S a - corankThreeUniformLinePotential n ell A S a)

/-- The normalized mass-deficit identity, with the cap potential used on
a line of any admissible mass. -/
theorem corankThreeUniform_priceDefect_eq {ι : Type*}
    (n ell A s : ℕ) (S : Finset ι) (a : ι → ℕ)
    (hs : ∑ i ∈ S, a i = s) (hA : 0 < A) (ha : ∀ i ∈ S, a i < A) :
    let V := fun z => corankThreePriceScale ell * corankThreeUniformV n ell A z
    corankThreeUniformPriceDefect n ell A S a =
      V A / A * (∑ i ∈ S, (a i : ℚ) * ((s : ℚ) - a i) / ((A : ℚ) - a i)) - V s +
      ((A : ℚ) - s) * (∑ i ∈ S, V (a i) / ((A : ℚ) - a i)) +
      24 * (((n - ell - s - 1).choose 3 : ℚ) - ((n - ell - A - 1).choose 3 : ℚ)) *
        ((2 : ℚ)^s - 1 - ∑ i ∈ S, ((2 : ℚ)^(a i) - 1)) := by
  dsimp only [corankThreeUniformPriceDefect]
  rw [corankThreeUniform_line_defect n ell A s S a hs hA ha]
  simp only [mul_div_assoc, ← Finset.mul_sum]
  linear_combination
    ((((n - ell - s - 1).choose 3 : ℚ) - ((n - ell - A - 1).choose 3 : ℚ)) *
      ((2 : ℚ)^s - 1 - ∑ i ∈ S, ((2 : ℚ)^(a i) - 1))) * priceScale_mul_pow ell

/-- The extra terms in the full-cap pair potential sum to the line
potential, for every set of weighted points. -/
theorem corankThreeUniformFullMassPair_sum {ι : Type*} (n ell A : ℕ)
    (S : Finset ι) (a : ι → ℕ) :
    corankThreePairSum S (fun i j => corankThreeUniformFullMassPair n ell A (a i) (a j)) =
      corankThreePairSum S (fun i j => corankThreeUniformPairTerm n ell (a i) (a j)) +
        corankThreePriceScale ell * corankThreeUniformLinePotential n ell A S a := by
  let J (i : ι) := corankThreeUniformJ n ell A (a i) / ((A : ℚ) - a i)
  have hpot : (∑ i ∈ S, ∑ j ∈ S.erase i, (a j : ℚ) * J i) =
      corankThreeUniformLinePotential n ell A S a := by
    unfold corankThreeUniformLinePotential
    simp only [← Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [Finset.sum_erase_eq_sub hi]
  unfold corankThreeUniformFullMassPair
  change corankThreePairSum S (fun i j => corankThreeUniformPairTerm n ell (a i) (a j) +
    corankThreePriceScale ell * ((a j : ℚ) * J i + (a i : ℚ) * J j)) = _
  rw [corankThreePairSum_add, corankThreePairSum_mul_left, corankThreePairSum_add_flip, hpot]

/-- At every mass the full-mass pair prices account for the replacement
cost up to the exact normalized defect. -/
theorem corankThreeUniform_normalizedCost_eq_pairs_add_defect {ι : Type*}
    (n ell A : ℕ) (S : Finset ι) (a : ι → ℕ) :
    corankThreePriceScale ell * matroidWeightedLineDelta n ell S a =
      corankThreePairSum S (fun i j => corankThreeUniformFullMassPair n ell A (a i) (a j)) +
        corankThreeUniformPriceDefect n ell A S a := by
  have hp := corankThreePairSum_eq_sum_powersetCard S
    (fun i j => corankThreeUniformPairTerm n ell (a i) (a j))
    (fun i j => corankThreeUniformPairTerm_comm n ell (a i) (a j))
    (fun T => -(corankThreePriceScale ell * matroidWeightedLineValue n ell T a))
    (fun i _ j _ hij => (corankThreeUniformPairTerm_eq_lineValue n ell a i j hij).symm)
  rw [corankThreeUniformFullMassPair_sum, hp]
  simp only [corankThreeUniformPriceDefect, matroidWeightedLineDelta, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  ring

/-- On a full-mass line the normalized cost is exactly the sum of the
full-mass pair potentials. -/
theorem corankThreeUniform_normalizedCost_eq_fullMassPairs {ι : Type*}
    (n ell A : ℕ) (S : Finset ι) (a : ι → ℕ) (hs : ∑ i ∈ S, a i = A)
    (hA : 0 < A) (ha : ∀ i ∈ S, a i < A) :
    corankThreePriceScale ell * matroidWeightedLineDelta n ell S a =
      corankThreePairSum S (fun i j => corankThreeUniformFullMassPair n ell A (a i) (a j)) := by
  rw [corankThreeUniform_normalizedCost_eq_pairs_add_defect, corankThreeUniformPriceDefect,
    corankThreeUniform_full_mass n ell A S a hs hA ha, sub_self, mul_zero, add_zero]

/-- The normalized full-mass singleton cost `c = N H(1,1)`. -/
def corankThreeUniformSingletonCost (n ell A : ℕ) : ℚ :=
  (A.choose 2 : ℚ) * corankThreeUniformFullMassPair n ell A 1 1

theorem corankThreeUniformSingletonCost_eq_normalizedDelta (n ell A : ℕ) (hA : 1 < A) :
    corankThreeUniformSingletonCost n ell A =
      corankThreePriceScale ell *
        matroidWeightedLineDelta n ell (Finset.univ : Finset (Fin A)) (fun _ => 1) := by
  have he := corankThreeUniform_normalizedCost_eq_fullMassPairs n ell A
    (Finset.univ : Finset (Fin A)) (fun _ => 1) (by simp) (by omega) (fun _ _ => hA)
  unfold matroidWeightedLineDelta at he ⊢
  rw [he]
  rw [corankThreePairSum_eq_sum_powersetCard _ _ (fun _ _ => rfl)
    (fun _ => corankThreeUniformFullMassPair n ell A 1 1) (fun _ _ _ _ _ => rfl)]
  simp [corankThreeUniformSingletonCost, nsmul_eq_mul]

/-- The exact reference price `E(i,j)` of a pair of class weights. -/
def corankThreeUniformReferencePrice (n ell A i j : ℕ) : ℚ :=
  (if i = 1 ∧ j = 1 then corankThreeUniformSingletonCost n ell A else 0) -
    (A.choose 2 : ℚ) * corankThreeUniformFullMassPair n ell A i j

@[simp] theorem corankThreeUniformReferencePrice_one_one (n ell A : ℕ) :
    corankThreeUniformReferencePrice n ell A 1 1 = 0 := by
  simp [corankThreeUniformReferencePrice, corankThreeUniformSingletonCost]

private theorem referencePrice_sum_eq_pairs {ι : Type*}
    (n ell A : ℕ) (S : Finset ι) (a : ι → ℕ) :
    corankThreePairSum S (fun i j => corankThreeUniformReferencePrice n ell A (a i) (a j)) =
      ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        (A.choose 2 : ℚ) * corankThreePairSum S (fun i j =>
          corankThreeUniformFullMassPair n ell A (a i) (a j)) := by
  let c := corankThreeUniformSingletonCost n ell A
  have hn := corankThreePairSum_eq_sum_powersetCard S
    (fun i j => if a i = 1 ∧ a j = 1 then c else 0)
    (fun i j => by simp only [and_comm])
    (fun T => if ∀ i ∈ T, a i = 1 then c else 0)
    (fun i _ j _ _ => by simp)
  have hf : (S.powersetCard 2).filter (fun T => ∀ i ∈ T, a i = 1) =
      (S.filter (fun i => a i = 1)).powersetCard 2 := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hs, hc⟩, ha⟩
      exact ⟨fun i hi => Finset.mem_filter.mpr ⟨hs hi, ha i hi⟩, hc⟩
    · rintro ⟨hs, hc⟩
      exact ⟨⟨fun i hi => (Finset.mem_filter.mp (hs hi)).1, hc⟩,
        fun i hi => (Finset.mem_filter.mp (hs hi)).2⟩
  rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard] at hn
  dsimp only [c] at hn
  simp only [corankThreeUniformReferencePrice, sub_eq_add_neg, ← neg_mul]
  rw [corankThreePairSum_add, hn, corankThreePairSum_mul_left]

theorem corankThreeUniform_referencePrice_sum_eq_requirement_add_defect {ι : Type*}
    (n ell A : ℕ) (S : Finset ι) (a : ι → ℕ) :
    corankThreePairSum S (fun i j => corankThreeUniformReferencePrice n ell A (a i) (a j)) =
      ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) +
        (A.choose 2 : ℚ) * corankThreeUniformPriceDefect n ell A S a := by
  rw [referencePrice_sum_eq_pairs, corankThreeUniform_normalizedCost_eq_pairs_add_defect]
  ring

theorem corankThreeUniform_referencePrice_sum {ι : Type*}
    (n ell A : ℕ) (S : Finset ι) (a : ι → ℕ) (hs : ∑ i ∈ S, a i = A)
    (hA : 0 < A) (ha : ∀ i ∈ S, a i < A) :
    corankThreePairSum S (fun i j => corankThreeUniformReferencePrice n ell A (a i) (a j)) =
      ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) := by
  rw [corankThreeUniform_referencePrice_sum_eq_requirement_add_defect, corankThreeUniformPriceDefect,
    corankThreeUniform_full_mass n ell A S a hs hA ha, sub_self, mul_zero, mul_zero, add_zero]

end
end DaisyRips
