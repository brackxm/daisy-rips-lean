/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.GraphIndependenceRecurrence
import Mathlib.Combinatorics.SimpleGraph.Hasse

open Polynomial Finset SimpleGraph
open scoped Classical

namespace DaisyRips

/-- Two distinct positions are adjacent when their distance is at most p. -/
def spacingGraph (p n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val ≤ j.val + p ∧ j.val ≤ i.val + p
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1 rfl

theorem spacingGraph_one (n : ℕ) : spacingGraph 1 n = SimpleGraph.pathGraph n := by
  ext i j
  rw [SimpleGraph.pathGraph_adj]
  change i ≠ j ∧ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 ↔ _
  rw [ne_eq, Fin.ext_iff]
  omega

/-- The selected positions are separated by at least p unselected positions. -/
theorem mem_spacingGraph_independenceFamily (p n : ℕ) (S : Finset (Fin n)) :
    S ∈ graphIndependenceFamily (spacingGraph p n) ↔
      ∀ i ∈ S, ∀ j ∈ S, i < j → i.val + p < j.val := by
  constructor
  · intro h i hi j hj hij
    by_contra! hle
    exact h hi hj (ne_of_lt hij) ⟨ne_of_lt hij, by omega, hle⟩
  · intro h i hi j hj hne hadj
    rcases lt_or_gt_of_ne hne with hil | hjl
    · exact (not_le_of_gt (h i hi j hj hil)) hadj.2.2
    · exact (not_le_of_gt (h j hj i hi hjl)) hadj.2.1

private theorem indep_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Finset V) :
    S.map e.toEquiv.toEmbedding ∈ graphIndependenceFamily H ↔ S ∈ graphIndependenceFamily G := by
  constructor
  · intro h i hi j hj hne hadj
    exact h (Finset.mem_map.mpr ⟨i, hi, rfl⟩) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
      (fun he => hne (e.injective he)) (e.map_rel_iff.mpr hadj)
  · intro h i hi j hj hne hadj
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
    exact h hi' hj' (fun he => hne (congrArg e he)) (e.map_rel_iff.mp hadj)

/-- Relabeling the vertices by a graph isomorphism preserves all face coefficients. -/
theorem graphIndependencePolynomial_eq_of_iso {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    faceEnumerator (graphIndependenceFamily G) = faceEnumerator (graphIndependenceFamily H) := by
  unfold faceEnumerator
  apply Finset.sum_bij (fun S _ => S.map e.toEquiv.toEmbedding)
  · intro S hS
    exact Set.mem_toFinset.mpr ((indep_map_iso e S).mpr (Set.mem_toFinset.mp hS))
  · intro S _ T _ h
    exact Finset.map_injective _ h
  · intro T hT
    let S := T.map e.symm.toEquiv.toEmbedding
    have he : S.map e.toEquiv.toEmbedding = T := by
      ext w
      simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
        simpa
      · intro hw
        exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
    refine ⟨S, Set.mem_toFinset.mpr ((indep_map_iso e S).mp ?_), he⟩
    rw [he]
    exact Set.mem_toFinset.mp hT
  · intro S _
    rw [Finset.card_map]

private def spacingTailIso (p N d : ℕ) (s : Set (Fin N))
    (hs : ∀ i : Fin N, i ∈ s ↔ d ≤ i.val) :
    spacingGraph p (N - d) ≃g (spacingGraph p N).induce s := by
  let e : Fin (N - d) ≃ s :=
    { toFun := fun i =>
        ⟨⟨d + i.val, by have := i.isLt; omega⟩, (hs _).mpr (by simp)⟩
      invFun := fun i =>
        ⟨i.val.val - d, by have h := (hs _).mp i.prop; have := i.val.isLt; omega⟩
      left_inv := fun i => Fin.ext (by simp)
      right_inv := fun i => Subtype.ext (Fin.ext (by
        have h := (hs _).mp i.prop
        change d + (i.val.val - d) = i.val.val
        omega)) }
  refine ⟨e, ?_⟩
  intro i j
  change (⟨d + i.val, _⟩ : Fin N) ≠ ⟨d + j.val, _⟩ ∧
    d + i.val ≤ d + j.val + p ∧ d + j.val ≤ d + i.val + p ↔
      i ≠ j ∧ i.val ≤ j.val + p ∧ j.val ≤ i.val + p
  simp only [ne_eq, Fin.ext_iff]
  omega

/-- The independence enumerator of the linearly spaced supports. -/
noncomputable def spacingEnumerator (p n : ℕ) : Polynomial ℚ :=
  faceEnumerator (graphIndependenceFamily (spacingGraph p n))

theorem spacingEnumerator_zero (p : ℕ) : spacingEnumerator p 0 = 1 := by
  have he : (graphIndependenceFamily (spacingGraph p 0)).toFinset = {∅} := by
    ext S
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem (fun i => Fin.elim0 i)
    subst S
    change (∅ : Finset (Fin 0)) ∈ (graphIndependenceFamily (spacingGraph p 0)).toFinset ↔ _
    rw [Set.mem_toFinset]
    simp [graphIndependenceFamily]
  rw [spacingEnumerator, faceEnumerator, he]
  simp

/-- Conditioning on the first coordinate also works when p exceeds the remaining length. -/
theorem spacingEnumerator_succ (p n : ℕ) :
    spacingEnumerator p (n + 1) = spacingEnumerator p n + X * spacingEnumerator p (n - p) := by
  let G := spacingGraph p (n + 1)
  have hd : ∀ i : Fin (n + 1), i ∈ ({x | x ≠ 0} : Set _) ↔ 1 ≤ i.val := by
    intro i
    change i ≠ 0 ↔ _
    rw [ne_eq, Fin.ext_iff]
    simp only [Fin.val_zero]
    omega
  have hc : ∀ i : Fin (n + 1), i ∈ graphOutsideClosedNeighborhood G 0 ↔ p + 1 ≤ i.val := by
    intro i
    change (i ≠ 0 ∧ ¬((0 : Fin (n + 1)) ≠ i ∧ (0 : ℕ) ≤ i.val + p ∧ i.val ≤ 0 + p)) ↔ _
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, zero_le, true_and, zero_add]
    omega
  have hD := graphIndependencePolynomial_eq_of_iso (spacingTailIso p (n + 1) 1 _ hd)
  have hC := graphIndependencePolynomial_eq_of_iso (spacingTailIso p (n + 1) (p + 1) _ hc)
  change faceEnumerator (graphIndependenceFamily G) = _
  rw [graphIndependencePolynomial_delete_neighborhood G 0, ← hD, ← hC]
  change spacingEnumerator p (n + 1 - 1) + X * spacingEnumerator p (n + 1 - (p + 1)) = _
  rw [show n + 1 - 1 = n by omega, show n + 1 - (p + 1) = n - p by omega]

theorem spacingEnumerator_coeff (p n k : ℕ) :
    (spacingEnumerator p n).coeff k = ((n - p * (k - 1)).choose k : ℚ) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    cases n with
    | zero => cases k <;> simp [spacingEnumerator_zero, coeff_one]
    | succ n =>
      rw [spacingEnumerator_succ, coeff_add, ih n (by omega)]
      cases k with
      | zero => simp
      | succ k =>
        rw [coeff_X_mul, ih (n - p) (by omega)]
        cases k with
        | zero => simp [Nat.choose_one_right]
        | succ k =>
          have he : n - p - p * k = n - p * (k + 1) := by
            rw [Nat.sub_sub, Nat.mul_succ, Nat.add_comm]
          simp only [Nat.succ_sub_one, he]
          by_cases h : p * (k + 1) ≤ n
          · rw [show n + 1 - p * (k + 1) = (n - p * (k + 1)) + 1 by omega,
              Nat.choose_succ_succ, Nat.cast_add, add_comm]
          · rw [show n - p * (k + 1) = 0 by omega, show n + 1 - p * (k + 1) = 0 by omega]
            simp

/-- The coefficient of X^k counts the actual faces of size k. -/
theorem faceEnumerator_coeff_card {α : Type*} [Fintype α] [DecidableEq α]
    (D : Set (Finset α)) (k : ℕ) :
    (faceEnumerator D).coeff k = ((D.toFinset.filter (fun S => S.card = k)).card : ℚ) := by
  simp only [faceEnumerator, finsetSum_coeff, coeff_X_pow, card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : k = S.card <;> simp [h, eq_comm]

theorem spacingGraph_independentSets_card (p n k : ℕ) :
    ((graphIndependenceFamily (spacingGraph p n)).toFinset.filter (fun S => S.card = k)).card =
      (n - p * (k - 1)).choose k := by
  exact_mod_cast ((faceEnumerator_coeff_card (graphIndependenceFamily (spacingGraph p n)) k).symm.trans
    (spacingEnumerator_coeff p n k))

private theorem spacing_choose_eq_zero {p n k : ℕ} (hk : (n + p) / (p + 1) < k) :
    (n - p * (k - 1)).choose k = 0 := by
  have hh : n + p < k * (p + 1) := by
    exact Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt hk) ((Nat.le_div_iff_mul_le (by omega)).2 h))
  cases k with
  | zero => simp at hk
  | succ k =>
    have he : (k + 1) * (p + 1) = p * k + (k + 1) + p := by ring
    simp only [Nat.add_sub_cancel] at *
    exact Nat.choose_eq_zero_of_lt (by omega)

/-- The finite binomial sum for the actual sphere count of the linear p-cube. -/
theorem spacingSphereCount_eq_sum (p n : ℕ) :
    explicitGlobalSphereCount (graphIndependenceFamily (spacingGraph p n)) =
      ∑ k ∈ Finset.Icc 3 ((n + p) / (p + 1)),
        (n - p * (k - 1)).choose k * (k.choose 3 + (k - 1).choose 3) := by
  let D := graphIndependenceFamily (spacingGraph p n)
  let K := (n + p) / (p + 1)
  let w (k : ℕ) := k.choose 3 + (k - 1).choose 3
  have hmap : ∀ S ∈ D.toFinset, S.card ∈ Finset.range (K + 1) := by
    intro S hS
    apply Finset.mem_range.mpr
    by_contra! h
    have hz := spacing_choose_eq_zero (p := p) (n := n) (k := S.card) (by omega)
    have ht := (spacingGraph_independentSets_card p n S.card).trans hz
    have hm : S ∈ D.toFinset.filter (fun T => T.card = S.card) :=
      Finset.mem_filter.mpr ⟨hS, rfl⟩
    exact (Finset.card_pos.mpr ⟨S, hm⟩).ne' ht
  change explicitGlobalSphereCount D = ∑ k ∈ Finset.Icc 3 K, _ * w k
  rw [explicitGlobalSphereCount_graphIndependenceFamily, faceSizeSphereCount]
  change (∑ S ∈ D.toFinset, w S.card) = _
  rw [← Finset.sum_fiberwise_of_maps_to' hmap w]
  have hfilter : (Finset.range (K + 1)).filter (fun k => 3 ≤ k) = Finset.Icc 3 K := by
    ext k
    simp [Finset.mem_Icc]
    omega
  rw [← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  have hDk : (D.toFinset.filter (fun S => S.card = k)).card =
      (n - p * (k - 1)).choose k := spacingGraph_independentSets_card p n k
  simp only [Finset.sum_const, nsmul_eq_mul, hDk]
  by_cases hk : 3 ≤ k
  · rw [ite_eq_left hk]
    simp
  · have hw : w k = 0 := by
      simp only [w, Nat.choose_eq_zero_of_lt (by omega : k < 3),
        Nat.choose_eq_zero_of_lt (by omega : k - 1 < 3), Nat.add_zero]
    rw [ite_eq_right hk, hw, mul_zero]

open _root_.ContinuousMap in
theorem spacingSphereModel (p n : ℕ) :
    Nonempty
      (geometricRealization (scaleTwoRipsComplex (graphIndependenceFamily (spacingGraph p n))) ≃ₕ
        SphereBouquetThree (explicitGlobalSphereCount (graphIndependenceFamily (spacingGraph p n)))) := by
  apply scaleTwoRips_countedSphereModel (graphIndependenceFamily_downClosed _)
  exact ⟨∅, by simp [graphIndependenceFamily]⟩

end DaisyRips
