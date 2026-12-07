/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.CorankThree.UniformProperDefect
import DaisyRips.Matroid.CorankThree.UniformDensePrices

/-!
# Strict corank-three price feasibility below the uniform cap
-/

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

private theorem pairSum_le {ι : Type*} (S : Finset ι) (f g : ι → ι → ℚ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i j ≤ g i j) :
    corankThreePairSum S f ≤ corankThreePairSum S g := by
  unfold corankThreePairSum
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
    h i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm

private theorem five_mul_counts_le (p q : ℕ) (h : 3 ≤ p + q) :
    (5 : ℚ) * p * q ≤ ((p : ℚ) + 2 * q)^2 - (p + 4 * (q : ℚ)) := by
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have hq0 : (0 : ℚ) ≤ q := by positivity
  have hp0' : 0 ≤ (p : ℚ) * ((p : ℚ) - 1) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · norm_num
    · exact mul_nonneg hp0 (sub_nonneg.mpr (by exact_mod_cast hp))
  by_cases hq : q = 0
  · subst q
    norm_num
    nlinarith only [hp0']
  by_cases hq' : q = 1
  · subst q
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    norm_num
    nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr hp2)]
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  rcases le_or_gt p q with hpq | hqp
  · have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
    have h1 := mul_nonneg hq0 (sub_nonneg.mpr hpq')
    have h2 := mul_nonneg hq0 (show (0 : ℚ) ≤ 3 * (q : ℚ) - 4 by linarith only [hq2])
    nlinarith only [hp0', h1, h2]
  · have hqp' : (q : ℚ) + 1 ≤ p := by exact_mod_cast hqp
    have h1 := mul_nonneg hp0 (show (0 : ℚ) ≤ (p : ℚ) - 1 - q by linarith only [hqp'])
    have h2 := mul_nonneg hq0 (show (0 : ℚ) ≤ (q : ℚ) - 1 by linarith only [hq2])
    nlinarith only [h1, h2]

/-- Every long line has at least five units of ordered pair weight per
singleton/nonsingleton pair. -/
theorem corankThreeUniform_massProduct_ge_five_mixed {ι : Type*} (s : ℕ)
    (S : Finset ι) (a : ι → ℕ) (hS : 3 ≤ S.card) (hs : ∑ i ∈ S, a i = s)
    (ha : ∀ i ∈ S, 0 < a i) :
    let p := (S.filter (fun i => a i = 1)).card
    let q := (S.filter (fun i => a i ≠ 1)).card
    (5 : ℚ) * p * q ≤ corankThreeUniformMassProduct s S a := by
  let p := (S.filter (fun i => a i = 1)).card
  let q := (S.filter (fun i => a i ≠ 1)).card
  let b (i : ι) : ℚ := if a i = 1 then 1 else 2
  have hpq : p + q = S.card := by
    dsimp only [p, q]
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      by_cases h : a i = 1 <;> simp [h]
    · exact Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  have hn : ∀ i ∈ S, b i ≤ (a i : ℚ) := by
    intro i hi
    have hpos := ha i hi
    by_cases h : a i = 1
    · simp [b, h]
    · simp only [b, ite_eq_right h]
      exact_mod_cast (show 2 ≤ a i by omega)
  have he : (∑ i ∈ S, b i) = (p : ℚ) + 2 * q := by
    simp [b, p, q, Finset.sum_ite, nsmul_eq_mul, mul_comm]
  have he₂ : (∑ i ∈ S, b i * b i) = (p : ℚ) + 4 * q := by
    have hh (i : ι) : b i * b i = if a i = 1 then 1 else 4 := by
      by_cases h : a i = 1 <;> norm_num [b, h]
    simp [hh, p, q, Finset.sum_ite, nsmul_eq_mul, mul_comm]
  have hpair := pairSum_le S (fun i j => b i * b j) (fun i j => (a i : ℚ) * a j)
    (fun i hi j hj _ => mul_le_mul (hn i hi) (hn j hj) (by dsimp only [b]; positivity) (by positivity))
  change (5 : ℚ) * p * q ≤ _
  calc
    _ ≤ ((p : ℚ) + 2 * q)^2 - (p + 4 * (q : ℚ)) :=
      five_mul_counts_le p q (by omega)
    _ = 2 * corankThreePairSum S (fun i j => b i * b j) := by
      rw [corankThreePairSum_prod, he, he₂]
      ring
    _ ≤ _ := by
      rw [corankThreeUniform_massProduct_eq_pairSum s S a hs]
      exact mul_le_mul_of_nonneg_left hpair (by norm_num)

private theorem discountDeviation_sum_lower {ι : Type*} (A s : ℕ) (theta : ℚ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hθ : theta ≤ (A : ℚ) - 1)
    (hsA : s ≤ A) (hs : ∑ i ∈ S, a i = s) (ha : ∀ i ∈ S, 0 < a i) :
    let p := (S.filter (fun i => a i = 1)).card
    let q := (S.filter (fun i => a i ≠ 1)).card;
    -((A : ℚ) - 1) / 2 * p * q ≤
      corankThreePairSum S (fun i j => corankThreeUniformDiscountDeviation A theta (a i) (a j)) := by
  let p := (S.filter (fun i => a i = 1)).card
  let q := (S.filter (fun i => a i ≠ 1)).card
  let one (i : ι) : ℚ := if a i = 1 then 1 else 0
  let other (i : ι) : ℚ := if a i ≠ 1 then 1 else 0
  let f (i j : ι) : ℚ := one i * other j + other i * one j
  have hone : (∑ i ∈ S, one i) = p := by simp [one, p]
  have hother : (∑ i ∈ S, other i) = q := by
    dsimp only [other]
    rw [← Finset.sum_filter]
    simp [q, nsmul_eq_mul]
  have hzero (i : ι) : one i * other i = 0 := by
    by_cases h : a i = 1 <;> simp [one, other, h]
  have hzero' (i : ι) : other i * one i = 0 := by rw [mul_comm, hzero]
  have hcount : corankThreePairSum S f = (p : ℚ) * q := by
    simp only [f, corankThreePairSum_add, corankThreePairSum_prod, hzero, hzero',
      Finset.sum_const_zero, sub_zero, hone, hother]
    ring
  have h (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) (hij : i ≠ j) :
      -((A : ℚ) - 1) / 2 * f i j ≤ corankThreeUniformDiscountDeviation A theta (a i) (a j) := by
    have hip := ha i hi
    have hjp := ha j hj
    by_cases hi₁ : a i = 1 <;> by_cases hj₁ : a j = 1
    · simp [f, one, other, hi₁, hj₁]
    · have h := (corankThreeUniform_discountDeviation_one_weight_bounds A (a j) theta hA (by omega)).1
      have hf : f i j = 1 := by simp [f, one, other, hi₁, hj₁]
      rw [hf, mul_one, hi₁]
      linarith only [h, show (0 : ℚ) ≤ a j by positivity]
    · have h := (corankThreeUniform_discountDeviation_one_weight_bounds A (a i) theta hA (by omega)).1
      have hf : f i j = 1 := by simp [f, one, other, hi₁, hj₁]
      rw [hf, mul_one, corankThreeUniformDiscountDeviation_comm A theta (a i) (a j), hj₁]
      linarith only [h, show (0 : ℚ) ≤ a i by positivity]
    · have hsub : ({i, j} : Finset ι) ⊆ S := by simp [Finset.insert_subset_iff, hi, hj]
      have hsum : a i + a j ≤ s := by
        simpa only [Finset.sum_pair hij, hs] using Finset.sum_le_sum_of_subset (f := a) hsub
      have hf : f i j = 0 := by simp [f, one, other, hi₁, hj₁]
      rw [hf, mul_zero]
      exact corankThreeUniform_discountDeviation_nonSingleton_nonneg A theta (a i) (a j) hA hθ
        (by omega) (by omega) (hsum.trans hsA)
  have hh := pairSum_le S _ _ h
  rw [corankThreePairSum_mul_left, hcount] at hh
  change -((A : ℚ) - 1) / 2 * p * q ≤ _
  linarith only [hh]

/-- At least eleven units below the cap, every long line satisfies
the strict discounted-price inequality. -/
theorem corankThreeUniform_far_discountedPrice_strict {ι : Type*} (ell A u s : ℕ) (theta : ℚ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hsA : s < A) (hr : 11 ≤ A - s)
    (hθ : theta ≤ (A : ℚ) - 1) (hS : 3 ≤ S.card) (hs : ∑ i ∈ S, a i = s)
    (ha : ∀ i ∈ S, 0 < a i) :
    let n := ell + A + u + 4
    ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) <
      corankThreePairSum S (fun i j => corankThreeUniformDiscountedPrice n ell A
        (corankThreeUniformSingletonAnchor n ell A) theta (a i) (a j)) := by
  let n := ell + A + u + 4
  let p := (S.filter (fun i => a i = 1)).card
  let q := (S.filter (fun i => a i ≠ 1)).card
  let D := corankThreeUniformMassProduct s S a
  let V := corankThreeUniformVnorm ell A u A
  let N : ℚ := A.choose 2
  let anchor := corankThreeUniformSingletonAnchor n ell A
  let deviation := corankThreePairSum S (fun i j => corankThreeUniformDiscountDeviation A theta (a i) (a j))
  have hA' : (40 : ℚ) ≤ A := by exact_mod_cast hA
  have hA₁ : (0 : ℚ) < (A : ℚ) - 1 := by linarith only [hA']
  have hA₀ : (0 : ℚ) < A := by linarith only [hA']
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast Nat.choose_pos (show 2 ≤ A by omega)
  have hD : 0 ≤ D := corankThreeUniform_massProduct_nonneg s S a hs
  have hanchor : 0 ≤ anchor := (corankThreeUniformSingletonAnchor_pos ell A u (by omega)).le
  have hR : (22 / 25 : ℚ) * V / (A : ℚ)^2 * D < corankThreeUniformPriceDefect n ell A S a :=
    corankThreeUniform_far_priceDefect_strict ell A u s S a hA hsA hr hS hs ha
  have hΓ : -((A : ℚ) - 1) * D / 10 ≤ deviation := by
    have hc : (5 : ℚ) * p * q ≤ D := corankThreeUniform_massProduct_ge_five_mixed s S a hS hs ha
    have hd : -((A : ℚ) - 1) / 2 * p * q ≤ deviation :=
      discountDeviation_sum_lower A s theta S a hA hθ hsA.le hs ha
    have hh := mul_le_mul_of_nonneg_left hc hA₁.le
    linarith only [hd, hh]
  have haBound : anchor * (((A : ℚ) - 1) * D / 10) ≤ N * ((22 / 25 : ℚ) * V / (A : ℚ)^2 * D) := by
    have hupper : anchor / N ≤ 44 * V / (5 * (A : ℚ)^2 * ((A : ℚ) - 1)) :=
      (corankThreeUniform_singletonAnchor_upper ell A u hA).le
    calc
      _ = N * (anchor / N * (((A : ℚ) - 1) * D / 10)) := by field_simp [hN.ne']
      _ ≤ N * (44 * V / (5 * (A : ℚ)^2 * ((A : ℚ) - 1)) * (((A : ℚ) - 1) * D / 10)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hupper (by positivity)) hN.le
      _ = _ := by field_simp [hA₀.ne', hA₁.ne']; ring
  dsimp only
  apply sub_pos.mp
  rw [corankThreeUniform_discountedPrice_slack_eq]
  have h1 := mul_lt_mul_of_pos_left hR hN
  have h2 := mul_le_mul_of_nonneg_left hΓ hanchor
  change 0 < N * corankThreeUniformPriceDefect n ell A S a + anchor * deviation
  linarith only [h1, h2, haBound]

private theorem pairSum_map {ι κ : Type*} (e : ι ↪ κ) (S : Finset ι) (f : κ → κ → ℚ) :
    corankThreePairSum (S.map e) f = corankThreePairSum S (fun i j => f (e i) (e j)) := by
  unfold corankThreePairSum
  rw [Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.map_erase, Finset.sum_map]

private theorem pairSum_union {ι : Type*} (S T : Finset ι) (f : ι → ι → ℚ)
    (hST : Disjoint S T) (hf : ∀ i j, f i j = f j i) :
    corankThreePairSum (S ∪ T) f = corankThreePairSum S f + corankThreePairSum T f +
      ∑ i ∈ S, ∑ j ∈ T, f i j := by
  have hs (i : ι) (hi : i ∈ S) :
      (∑ j ∈ (S ∪ T).erase i, f i j) = (∑ j ∈ S.erase i, f i j) + ∑ j ∈ T, f i j := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (fun hj => Finset.disjoint_left.mp hST hi hj),
      Finset.sum_union (hST.mono_left (Finset.erase_subset _ _))]
  have ht (i : ι) (hi : i ∈ T) :
      (∑ j ∈ (S ∪ T).erase i, f i j) = (∑ j ∈ S, f i j) + ∑ j ∈ T.erase i, f i j := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (fun hj => Finset.disjoint_left.mp hST hj hi),
      Finset.sum_union (hST.mono_right (Finset.erase_subset _ _))]
  have hcross : (∑ i ∈ T, ∑ j ∈ S, f i j) = ∑ i ∈ S, ∑ j ∈ T, f i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hf j i
  unfold corankThreePairSum
  rw [Finset.sum_union hST, Finset.sum_congr rfl hs, Finset.sum_congr rfl ht]
  simp only [Finset.sum_add_distrib, hcross]
  ring

private theorem padded_deviation_lower {ι : Type*} (ell A u s r : ℕ) (theta : ℚ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hθ : theta ≤ (A : ℚ) - 1)
    (hAr : A = s + r) (hsA : s < A) (hs : ∑ i ∈ S, a i = s) (ha : ∀ i ∈ S, 0 < a i) :
    -((r : ℚ) * A) ≤
      corankThreePairSum S (fun i j => corankThreeUniformDiscountDeviation A theta (a i) (a j)) := by
  let _ : DecidableEq (ι ⊕ Fin r) := Classical.decEq _
  let L : Finset (ι ⊕ Fin r) := S.map Function.Embedding.inl
  let U : Finset (ι ⊕ Fin r) := (Finset.univ : Finset (Fin r)).map Function.Embedding.inr
  let b : ι ⊕ Fin r → ℕ := Sum.elim a fun _ => 1
  let G := corankThreeUniformDiscountDeviation A theta
  let n := ell + A + u + 4
  let anchor := corankThreeUniformSingletonAnchor n ell A
  have hanchor : 0 < anchor := corankThreeUniformSingletonAnchor_pos ell A u (by omega)
  have hd : Disjoint L U := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨k, _, he⟩ := Finset.mem_map.mp hj
    change (Sum.inr k : ι ⊕ Fin r) = Sum.inl j at he
    cases he
  have hm : ∑ i ∈ L ∪ U, b i = A := by
    rw [Finset.sum_union hd]
    simpa [L, U, b, hs] using hAr.symm
  have hb (i : ι ⊕ Fin r) (hi : i ∈ L ∪ U) : 0 < b i ∧ b i < A := by
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      have hjle : a j ≤ s := hs ▸ Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hj
      exact ⟨ha j hj, hjle.trans_lt hsA⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact ⟨Nat.one_pos, by change 1 < A; omega⟩
  have hfeas := corankThreeUniform_discountedPrice_feasible ell A u theta (L ∪ U) b hA hθ hm
    (fun i hi => (hb i hi).1) (fun i hi => (hb i hi).2)
  dsimp only at hfeas
  have hh := sub_nonneg.mpr hfeas
  rw [corankThreeUniform_discountedPrice_slack_eq, corankThreeUniformPriceDefect,
    corankThreeUniform_full_mass n ell A (L ∪ U) b hm (by omega) (fun i hi => (hb i hi).2),
    sub_self, mul_zero, mul_zero, zero_add] at hh
  have hfull : 0 ≤ corankThreePairSum (L ∪ U) (fun i j => G (b i) (b j)) :=
    nonneg_of_mul_nonneg_right hh hanchor
  rw [pairSum_union L U (fun i j => G (b i) (b j)) hd
    (fun i j => corankThreeUniformDiscountDeviation_comm A theta (b i) (b j))] at hfull
  have hleft : corankThreePairSum L (fun i j => G (b i) (b j)) =
      corankThreePairSum S (fun i j => G (a i) (a j)) := by
    dsimp only [L]
    rw [pairSum_map]
    rfl
  have hright : corankThreePairSum U (fun i j => G (b i) (b j)) = (r.choose 2 : ℚ) := by
    dsimp only [U]
    rw [pairSum_map]
    change corankThreePairSum (Finset.univ : Finset (Fin r)) (fun _ _ => G 1 1) = _
    simp only [G, corankThreeUniformDiscountDeviation_one_one]
    have hh := corankThreePairSum_prod (Finset.univ : Finset (Fin r)) (fun _ => (1 : ℚ)) (fun _ => 1)
    simp only [one_mul] at hh
    rw [hh]
    simp [Nat.cast_choose_two ℚ, nsmul_eq_mul]
    ring
  have hx : (∑ i ∈ L, ∑ j ∈ U, G (b i) (b j)) ≤ (r : ℚ) * s := by
    have hg (i : ι) (hi : i ∈ S) : G (a i) 1 ≤ (a i : ℚ) := by
      by_cases h : a i = 1
      · simp [G, h]
      · have hai := ha i hi
        dsimp only [G]
        rw [corankThreeUniformDiscountDeviation_comm A theta (a i) 1]
        have hle := (corankThreeUniform_discountDeviation_one_weight_bounds A (a i) theta hA (by omega)).2
        linarith only [hle, (show (0 : ℚ) ≤ a i by positivity)]
    calc
      _ = ∑ i ∈ S, (r : ℚ) * G (a i) 1 := by simp [L, U, b, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, (r : ℚ) * (a i : ℚ) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i hi) (by positivity)
      _ = _ := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, hs]
  have hr : (r.choose 2 : ℚ) ≤ (r : ℚ)^2 := by
    rw [Nat.cast_choose_two ℚ r]
    nlinarith only [sq_nonneg (r : ℚ), show (0 : ℚ) ≤ r by positivity]
  have hAr' : (A : ℚ) = (s : ℚ) + r := by exact_mod_cast hAr
  rw [hleft, hright] at hfull
  change -((r : ℚ) * A) ≤ corankThreePairSum S (fun i j => G (a i) (a j))
  rw [hAr']
  linarith only [hfull, hr, hx]

/-- At most ten units below the cap, padding by singletons transfers
full-mass feasibility to a strict inequality for the original line. -/
theorem corankThreeUniform_near_discountedPrice_strict {ι : Type*} (ell A u s : ℕ) (theta : ℚ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hsA : s < A) (hr : A - s ≤ 10)
    (hθ : theta ≤ (A : ℚ) - 1) (hS : 3 ≤ S.card) (hs : ∑ i ∈ S, a i = s)
    (ha : ∀ i ∈ S, 0 < a i) :
    let n := ell + A + u + 4
    ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) <
      corankThreePairSum S (fun i j => corankThreeUniformDiscountedPrice n ell A
        (corankThreeUniformSingletonAnchor n ell A) theta (a i) (a j)) := by
  let n := ell + A + u + 4
  let anchor := corankThreeUniformSingletonAnchor n ell A
  have hp := padded_deviation_lower ell A u s (A - s) theta S a hA hθ (by omega) hsA hs ha
  have hf := corankThreeUniform_near_priceDefect_strict ell A u s S a hA hsA hr hS hs ha
  have ha₀ : 0 ≤ anchor := (corankThreeUniformSingletonAnchor_pos ell A u (by omega)).le
  have h := mul_le_mul_of_nonneg_left hp ha₀
  dsimp only
  apply sub_pos.mp
  rw [corankThreeUniform_discountedPrice_slack_eq]
  dsimp only [anchor, n] at h
  linarith only [h, hf]

/-- Every proper-mass long line has strict slack for the discounted
uniform price vector. -/
theorem corankThreeUniform_proper_discountedPrice_strict {ι : Type*} (ell A u s : ℕ) (theta : ℚ)
    (S : Finset ι) (a : ι → ℕ) (hA : 40 ≤ A) (hsA : s < A)
    (hθ : theta ≤ (A : ℚ) - 1) (hS : 3 ≤ S.card) (hs : ∑ i ∈ S, a i = s)
    (ha : ∀ i ∈ S, 0 < a i) :
    let n := ell + A + u + 4
    ((S.filter (fun i => a i = 1)).card.choose 2 : ℚ) * corankThreeUniformSingletonCost n ell A -
        (A.choose 2 : ℚ) * (corankThreePriceScale ell * matroidWeightedLineDelta n ell S a) <
      corankThreePairSum S (fun i j => corankThreeUniformDiscountedPrice n ell A
        (corankThreeUniformSingletonAnchor n ell A) theta (a i) (a j)) := by
  by_cases hr : A - s ≤ 10
  · exact corankThreeUniform_near_discountedPrice_strict ell A u s theta S a hA hsA hr hθ hS hs ha
  · exact corankThreeUniform_far_discountedPrice_strict ell A u s theta S a hA hsA (by omega) hθ hS hs ha

end
end DaisyRips
