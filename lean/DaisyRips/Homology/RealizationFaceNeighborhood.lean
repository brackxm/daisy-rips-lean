/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.RealizationFaceUnion
import DaisyRips.Topology.StarConeTopology
import Mathlib.Topology.Order.Lattice

open Convexity
open scoped ContinuousMap

namespace DaisyRips

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

private def outsideVertices (S : Finset α) : Finset (Option α) :=
  insert none ((Sᶜ : Finset α).image some)

private theorem outsideVertices_nonempty (S : Finset α) : (outsideVertices S).Nonempty :=
  ⟨none, Finset.mem_insert_self _ _⟩

private def outsideWeight (S : Finset α) (x : StdSimplex ℝ α) : ℝ :=
  (outsideVertices S).sup' (outsideVertices_nonempty S) (fun i => i.elim 0 x.weights)

private theorem outsideWeight_nonneg (S : Finset α) (x : StdSimplex ℝ α) :
    0 ≤ outsideWeight S x := by
  exact Finset.le_sup' (fun i : Option α => i.elim 0 x.weights)
    (show none ∈ outsideVertices S from Finset.mem_insert_self _ _)

private theorem weight_le_outsideWeight (S : Finset α) (x : StdSimplex ℝ α) {j : α} (hj : j ∉ S) :
    x.weights j ≤ outsideWeight S x := by
  exact Finset.le_sup' (fun i : Option α => i.elim 0 x.weights)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_compl.mpr hj)))

private theorem outsideWeight_lt_iff (S : Finset α) (x : StdSimplex ℝ α) {t : ℝ} (ht : 0 < t) :
    outsideWeight S x < t ↔ ∀ j ∉ S, x.weights j < t := by
  rw [outsideWeight, Finset.sup'_lt_iff]
  constructor
  · intro h j hj
    exact h (some j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_compl.mpr hj)))
  · intro h i hi
    cases i with
    | none => exact ht
    | some j =>
      have hmem : some j ∈ (Sᶜ : Finset α).image some :=
        (Finset.mem_insert.mp hi).resolve_left (by simp)
      obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hmem
      cases Option.some.inj hkj
      exact h j (Finset.mem_compl.mp hk)

private theorem outsideWeight_eq_zero_of_mem (S : Finset α) (x : StdSimplex ℝ α)
    (hx : x ∈ simplexCoordinateFace S) : outsideWeight S x = 0 := by
  apply le_antisymm _ (outsideWeight_nonneg S x)
  apply Finset.sup'_le
  intro i hi
  cases i with
  | none => exact le_rfl
  | some j =>
    have hmem : some j ∈ (Sᶜ : Finset α).image some :=
      (Finset.mem_insert.mp hi).resolve_left (by simp)
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hmem
    cases Option.some.inj hkj
    have hz : x.weights j = 0 := Finsupp.notMem_support_iff.mp (fun h => Finset.mem_compl.mp hk (hx h))
    exact hz.le

private theorem continuous_outsideWeight (S : Finset α) : Continuous (outsideWeight S) := by
  change Continuous (fun x : StdSimplex ℝ α => (outsideVertices S).sup' (outsideVertices_nonempty S)
    (fun i => i.elim 0 x.weights))
  apply Continuous.finset_sup'_apply (outsideVertices_nonempty S)
  intro i _
  cases i with
  | none => exact continuous_const
  | some j => exact StdSimplex.continuous_weights_apply ℝ j

private def faceUnionThreshold (F : Finset (Finset α)) (x : StdSimplex ℝ α) : ℝ :=
  if h : F.Nonempty then F.inf' h (fun S => outsideWeight S x) else 1

private theorem faceUnionThreshold_nonneg (F : Finset (Finset α)) (x : StdSimplex ℝ α) :
    0 ≤ faceUnionThreshold F x := by
  unfold faceUnionThreshold
  split
  · exact Finset.le_inf' _ _ fun S _ => outsideWeight_nonneg S x
  · exact zero_le_one

private theorem continuous_faceUnionThreshold (F : Finset (Finset α)) : Continuous (faceUnionThreshold F) := by
  change Continuous (fun x => faceUnionThreshold F x)
  by_cases h : F.Nonempty
  · simp only [faceUnionThreshold, dite_eq_left h]
    exact Continuous.finset_inf'_apply h (fun S _ => continuous_outsideWeight S)
  · simp only [faceUnionThreshold, dite_eq_right h]
    exact continuous_const

omit [DecidableEq α] in
private theorem weight_le_one (x : StdSimplex ℝ α) (i : α) : x.weights i ≤ 1 := by
  rw [← x.total_of_fintype]
  exact Finset.single_le_sum (fun j _ => x.weights_nonneg j) (Finset.mem_univ _)

/-- The open neighborhood where, for some face of the union, an inside
weight is bigger than all weights outside that face. -/
def simplexFaceUnionNeighborhood (F : Finset (Finset α)) : Set (StdSimplex ℝ α) :=
  {x | ∃ i, faceUnionThreshold F x < x.weights i}

theorem simplexFaceUnionNeighborhood_isOpen (F : Finset (Finset α)) :
    IsOpen (simplexFaceUnionNeighborhood F) := by
  have h : simplexFaceUnionNeighborhood F = ⋃ i : α,
      Set.ofPred (fun x : StdSimplex ℝ α => faceUnionThreshold F x < x.weights i) := by
    ext x
    simp only [simplexFaceUnionNeighborhood, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [h]
  exact isOpen_iUnion fun i => isOpen_lt (continuous_faceUnionThreshold F)
    (StdSimplex.continuous_weights_apply ℝ i)

theorem mem_simplexFaceUnionNeighborhood (F : Finset (Finset α)) (x : StdSimplex ℝ α) :
    x ∈ simplexFaceUnionNeighborhood F ↔
      ∃ S ∈ F, ∃ i, 0 < x.weights i ∧ ∀ j ∉ S, x.weights j < x.weights i := by
  by_cases hF : F.Nonempty
  · change (∃ i, faceUnionThreshold F x < x.weights i) ↔ _
    rw [show faceUnionThreshold F x = F.inf' hF (fun S => outsideWeight S x) by simp [faceUnionThreshold, hF]]
    obtain ⟨S, hS, hmin⟩ := Finset.exists_mem_eq_inf' hF (fun S => outsideWeight S x)
    constructor
    · rintro ⟨i, hi⟩
      rw [hmin] at hi
      have hp := (outsideWeight_nonneg S x).trans_lt hi
      exact ⟨S, hS, i, hp, (outsideWeight_lt_iff S x hp).mp hi⟩
    · rintro ⟨T, hT, i, hp, hi⟩
      exact ⟨i, (Finset.inf'_le _ hT).trans_lt ((outsideWeight_lt_iff T x hp).mpr hi)⟩
  · constructor
    · rintro ⟨i, hi⟩
      simp only [faceUnionThreshold, dite_eq_right hF] at hi
      exact (hi.not_ge (weight_le_one x i)).elim
    · rintro ⟨S, hS, _⟩
      exact (hF ⟨S, hS⟩).elim

omit [Fintype α] [DecidableEq α] in
private theorem mem_coordinateUnion_iff (F : Finset (Finset α)) (x : StdSimplex ℝ α) :
    x ∈ F.sup simplexCoordinateFace ↔ ∃ S ∈ F, x.weights.support ⊆ S := by
  rw [Finset.sup_eq_iSup]
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, simplexCoordinateFace, Set.mem_ofPred_eq, exists_prop]

theorem simplexCoordinateUnion_subset_neighborhood (F : Finset (Finset α)) :
    F.sup simplexCoordinateFace ⊆ simplexFaceUnionNeighborhood F := by
  intro x hx
  obtain ⟨S, hS, hsub⟩ := (mem_coordinateUnion_iff F x).mp hx
  obtain ⟨i, hi⟩ := x.support_weights_nonempty
  have hp := lt_of_le_of_ne (x.weights_nonneg i) (Finsupp.mem_support_iff.mp hi).symm
  apply (mem_simplexFaceUnionNeighborhood F x).mpr
  refine ⟨S, hS, i, hp, fun j hj => ?_⟩
  rw [Finsupp.notMem_support_iff.mp (fun h => hj (hsub h))]
  exact hp

/-- The neighborhoods preserve intersections of finite face unions. -/
theorem simplexFaceUnionNeighborhood_inter (F G : Finset (Finset α)) :
    simplexFaceUnionNeighborhood F ∩ simplexFaceUnionNeighborhood G =
      simplexFaceUnionNeighborhood ((F ×ˢ G).image fun p => p.1 ∩ p.2) := by
  ext x
  simp only [Set.mem_inter_iff, mem_simplexFaceUnionNeighborhood, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨S, hS, i, hi, hSi⟩, ⟨T, hT, k, hk, hTk⟩⟩
    obtain hil | hki := le_total (x.weights i) (x.weights k)
    · refine ⟨S ∩ T, ⟨(S, T), ⟨hS, hT⟩, rfl⟩, k, hk, ?_⟩
      intro j hj
      simp only [Finset.mem_inter, not_and_or] at hj
      exact hj.elim (fun h => (hSi j h).trans_le hil) (hTk j)
    · refine ⟨S ∩ T, ⟨(S, T), ⟨hS, hT⟩, rfl⟩, i, hi, ?_⟩
      intro j hj
      simp only [Finset.mem_inter, not_and_or] at hj
      exact hj.elim (hSi j) (fun h => (hTk j h).trans_le hki)
  · rintro ⟨_, ⟨⟨S, T⟩, ⟨hS, hT⟩, rfl⟩, i, hi, hST⟩
    exact ⟨⟨S, hS, i, hi, fun j hj => hST j (fun h => hj (Finset.mem_inter.mp h).1)⟩,
      ⟨T, hT, i, hi, fun j hj => hST j (fun h => hj (Finset.mem_inter.mp h).2)⟩⟩

private theorem threshold_minimizer {F : Finset (Finset α)} {x : StdSimplex ℝ α}
    (hx : x ∈ simplexFaceUnionNeighborhood F) :
    ∃ S ∈ F, faceUnionThreshold F x = outsideWeight S x := by
  obtain ⟨S, hS, _⟩ := (mem_simplexFaceUnionNeighborhood F x).mp hx
  have hF : F.Nonempty := ⟨S, hS⟩
  simpa only [faceUnionThreshold, dite_eq_left hF] using
    Finset.exists_mem_eq_inf' hF (fun S => outsideWeight S x)

private theorem faceUnionThreshold_eq_zero_of_mem {F : Finset (Finset α)} {x : StdSimplex ℝ α}
    (hx : x ∈ F.sup simplexCoordinateFace) : faceUnionThreshold F x = 0 := by
  obtain ⟨S, hS, hsub⟩ := (mem_coordinateUnion_iff F x).mp hx
  apply le_antisymm _ (faceUnionThreshold_nonneg F x)
  simp only [faceUnionThreshold, dite_eq_left (show F.Nonempty from ⟨S, hS⟩)]
  exact (Finset.inf'_le _ hS).trans (outsideWeight_eq_zero_of_mem S x hsub).le

private def clipWeight (F : Finset (Finset α)) (x : StdSimplex ℝ α) (i : α) : ℝ :=
  max (x.weights i - faceUnionThreshold F x) 0

private theorem clipWeight_nonneg (F : Finset (Finset α)) (x : StdSimplex ℝ α) (i : α) :
    0 ≤ clipWeight F x i := le_max_right _ _

private theorem clipWeight_eq_zero {F : Finset (Finset α)} {x : StdSimplex ℝ α} {i : α}
    (hi : x.weights i ≤ faceUnionThreshold F x) : clipWeight F x i = 0 :=
  max_eq_right (sub_nonpos.mpr hi)

private theorem clipTotal_pos {F : Finset (Finset α)} {x : StdSimplex ℝ α}
    (hx : x ∈ simplexFaceUnionNeighborhood F) : 0 < ∑ i, clipWeight F x i := by
  obtain ⟨i, hi⟩ := hx
  exact ((sub_pos.mpr hi).trans_le (le_max_left _ _)).trans_le
    (Finset.single_le_sum (fun j _ => clipWeight_nonneg F x j) (Finset.mem_univ i))

private def clipSimplex {F : Finset (Finset α)} (x : simplexFaceUnionNeighborhood F) :
    StdSimplex ℝ α := by
  let w : α → ℝ := fun i => clipWeight F x.val i / ∑ j, clipWeight F x.val j
  refine ⟨Finsupp.equivFunOnFinite.symm w, fun i => ?_, ?_⟩
  · exact div_nonneg (clipWeight_nonneg F x.val i) (clipTotal_pos x.prop).le
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ i, w i) = 1
    dsimp [w]
    rw [← Finset.sum_div, div_self (clipTotal_pos x.prop).ne']

private theorem clipSimplex_weights {F : Finset (Finset α)} (x : simplexFaceUnionNeighborhood F) (i : α) :
    (clipSimplex x).weights i = clipWeight F x.val i / ∑ j, clipWeight F x.val j := rfl

private theorem continuous_clipSimplex (F : Finset (Finset α)) :
    Continuous (clipSimplex (F := F)) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ α).continuous_iff.mpr
  apply continuous_pi
  intro i
  change Continuous (fun x : simplexFaceUnionNeighborhood F =>
    clipWeight F x.val i / ∑ j, clipWeight F x.val j)
  have h (j : α) : Continuous (fun x : simplexFaceUnionNeighborhood F => clipWeight F x.val j) := by
    change Continuous (fun x : simplexFaceUnionNeighborhood F =>
      max (x.val.weights j - faceUnionThreshold F x.val) 0)
    exact (((StdSimplex.continuous_weights_apply ℝ j).sub
      (continuous_faceUnionThreshold F)).comp continuous_subtype_val).max continuous_const
  exact (h i).div (continuous_finsetSum Finset.univ fun j _ => h j)
    (fun x => (clipTotal_pos x.prop).ne')

private theorem clipSimplex_support_subset {F : Finset (Finset α)} (x : simplexFaceUnionNeighborhood F) :
    (clipSimplex x).weights.support ⊆ x.val.weights.support := by
  intro j hj
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact (Finsupp.mem_support_iff.mp hj) (by
    rw [clipSimplex_weights, clipWeight_eq_zero (hz ▸ faceUnionThreshold_nonneg F x.val), zero_div])

private theorem clipSimplex_mem {F : Finset (Finset α)} (x : simplexFaceUnionNeighborhood F) :
    clipSimplex x ∈ F.sup simplexCoordinateFace := by
  obtain ⟨S, hS, hs⟩ := threshold_minimizer x.prop
  apply (mem_coordinateUnion_iff F _).mpr
  refine ⟨S, hS, fun j hj => ?_⟩
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hj) (by
    rw [clipSimplex_weights, clipWeight_eq_zero (hs ▸ weight_le_outsideWeight S x.val hn), zero_div])

private theorem clipSimplex_eq_self {F : Finset (Finset α)} (x : simplexFaceUnionNeighborhood F)
    (hx : x.val ∈ F.sup simplexCoordinateFace) : clipSimplex x = x.val := by
  have hw (j : α) : clipWeight F x.val j = x.val.weights j := by
    unfold clipWeight
    rw [faceUnionThreshold_eq_zero_of_mem hx, sub_zero, max_eq_left (x.val.weights_nonneg j)]
  ext j
  simp only [clipSimplex_weights, hw, x.val.total_of_fintype, div_one]

private theorem mix_lt (t : unitInterval) {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (1-(t:ℝ))*a + (t:ℝ)*c < (1-(t:ℝ))*b + (t:ℝ)*d := by
  obtain ht | ht := eq_or_lt_of_le t.prop.1
  · simpa only [← ht, sub_zero, one_mul, zero_mul, add_zero] using hab
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hab.le (sub_nonneg.mpr t.prop.2))
      (mul_lt_mul_of_pos_left hcd ht)

private theorem clipSegment_mem {F : Finset (Finset α)} (x : simplexFaceUnionNeighborhood F)
    (t : unitInterval) : simplexSegment t x.val (clipSimplex x) ∈ simplexFaceUnionNeighborhood F := by
  obtain ⟨i, hi⟩ := x.prop
  obtain ⟨S, hS, hs⟩ := threshold_minimizer x.prop
  have hpos : 0 < (clipSimplex x).weights i := by
    rw [clipSimplex_weights]
    exact div_pos ((sub_pos.mpr hi).trans_le (le_max_left _ _)) (clipTotal_pos x.prop)
  have hw (j : α) : (simplexSegment t x.val (clipSimplex x)).weights j =
      (1-(t:ℝ))*x.val.weights j + (t:ℝ)*(clipSimplex x).weights j := by
    simp only [simplexSegment, StdSimplex.weights_convexCombPair,
      Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  apply (mem_simplexFaceUnionNeighborhood F _).mpr
  refine ⟨S, hS, i, ?_, fun j hj => ?_⟩
  · rw [hw]
    simpa only [mul_zero, add_zero] using mix_lt t ((faceUnionThreshold_nonneg F x.val).trans_lt hi) hpos
  · have hj' : x.val.weights j ≤ faceUnionThreshold F x.val :=
      hs ▸ weight_le_outsideWeight S x.val hj
    have hz : (clipSimplex x).weights j = 0 := by
      rw [clipSimplex_weights, clipWeight_eq_zero hj', zero_div]
    rw [hw, hw]
    exact mix_lt t (hj'.trans_lt hi) (hz ▸ hpos)

/-- A face union is a deformation retract of its neighborhood inside any
larger face union. The forward map is the subspace inclusion. -/
def simplexFaceUnionNeighborhoodHomotopyEquiv (F H : Finset (Finset α))
    (hFH : F.sup simplexCoordinateFace ⊆ H.sup simplexCoordinateFace) :
    (F.sup simplexCoordinateFace : Set (StdSimplex ℝ α)) ≃ₕ
      {x : ↥(H.sup simplexCoordinateFace : Set (StdSimplex ℝ α)) //
        x.val ∈ simplexFaceUnionNeighborhood F} := by
  let P := F.sup simplexCoordinateFace
  let Q := H.sup simplexCoordinateFace
  let U := simplexFaceUnionNeighborhood F
  let W : Set Q := {x | x.val ∈ U}
  let WtoU : C(W, U) := ⟨fun x => ⟨x.val.val, x.prop⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let inc : C(P, W) := ⟨fun x => ⟨⟨x.val, hFH x.prop⟩, simplexCoordinateUnion_subset_neighborhood F x.prop⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let retract : C(W, P) := ⟨fun x => ⟨clipSimplex (WtoU x), clipSimplex_mem (WtoU x)⟩,
    ((continuous_clipSimplex F).comp WtoU.continuous).subtype_mk _⟩
  refine ⟨inc, retract, ?_, ?_⟩
  · have he : retract.comp inc = ContinuousMap.id P := by
      apply ContinuousMap.ext
      intro x
      exact Subtype.ext (clipSimplex_eq_self (WtoU (inc x)) x.prop)
    rw [he]
  · let f : C(W, StdSimplex ℝ α) := (ContinuousMap.subtypeVal Q).comp (ContinuousMap.subtypeVal W)
    let g : C(W, StdSimplex ℝ α) := (ContinuousMap.subtypeVal P).comp retract
    let homotopy := simplexSegmentHomotopy f g
    have hQ (z : unitInterval × W) : homotopy z ∈ Q := by
      obtain ⟨S, hS, hsub⟩ := (mem_coordinateUnion_iff H z.2.val.val).mp z.2.val.prop
      apply (mem_coordinateUnion_iff H _).mpr
      refine ⟨S, hS, ?_⟩
      exact (simplexSegment_support_subset z.1 z.2.val.val (clipSimplex (WtoU z.2))).trans
        ((Finset.union_subset_iff.mpr ⟨Finset.Subset.rfl, clipSimplex_support_subset (WtoU z.2)⟩).trans hsub)
    have hU (z : unitInterval × W) : homotopy z ∈ U := clipSegment_mem (WtoU z.2) z.1
    refine ⟨(show (ContinuousMap.id W).Homotopy (inc.comp retract) from
      { toFun := fun z => ⟨⟨homotopy z, hQ z⟩, hU z⟩
        continuous_toFun := (homotopy.continuous.subtype_mk hQ).subtype_mk _
        map_zero_left := fun x => Subtype.ext (Subtype.ext (homotopy.map_zero_left x))
        map_one_left := fun x => Subtype.ext (Subtype.ext (homotopy.map_one_left x)) }).symm⟩

@[simp]
theorem simplexFaceUnionNeighborhoodHomotopyEquiv_apply_coe (F H : Finset (Finset α))
    (hFH : F.sup simplexCoordinateFace ⊆ H.sup simplexCoordinateFace)
    (x : ↥(F.sup simplexCoordinateFace : Set (StdSimplex ℝ α))) :
    (simplexFaceUnionNeighborhoodHomotopyEquiv F H hFH x).val.val = x.val := rfl

end
end DaisyRips
