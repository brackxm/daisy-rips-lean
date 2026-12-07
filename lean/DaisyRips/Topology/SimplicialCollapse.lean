/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.Collapsibility
import DaisyRips.Topology.Realization
import Mathlib.Topology.Order.Lattice

open ContinuousMap Convexity
open scoped Classical

namespace DaisyRips

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev FaceFamilyRealization (K : Set (Finset V)) :=
  {x : StdSimplex ℝ V // x.weights.support ∈ K}

private def freeFaceShift (F : Finset V) (hne : F.Nonempty) (v : V)
    (t : unitInterval) (x : StdSimplex ℝ V) : V → ℝ :=
  let δ := (t : ℝ) * F.inf' hne x.weights
  fun i => x.weights i - (if i ∈ F then δ else 0) +
    if i = v then (F.card : ℝ) * δ else 0

private def freeFaceDeform (F : Finset V) (hne : F.Nonempty) (v : V)
    (t : unitInterval) (x : StdSimplex ℝ V) : StdSimplex ℝ V := by
  let δ := (t : ℝ) * F.inf' hne x.weights
  have hm : 0 ≤ F.inf' hne x.weights := Finset.le_inf' _ _ (fun i _ => x.weights_nonneg i)
  have hδ : 0 ≤ δ := mul_nonneg t.prop.1 hm
  have hle : δ ≤ F.inf' hne x.weights := by
    simpa [δ] using mul_le_mul_of_nonneg_right t.prop.2 hm
  refine ⟨Finsupp.equivFunOnFinite.symm (freeFaceShift F hne v t x), fun i => ?_, ?_⟩
  · change 0 ≤ freeFaceShift F hne v t x i
    unfold freeFaceShift
    have hminus : 0 ≤ x.weights i - (if i ∈ F then δ else 0) := by
      split_ifs with hi
      · exact sub_nonneg.mpr (hle.trans (Finset.inf'_le _ hi))
      · simp
    exact add_nonneg hminus (by split_ifs <;> positivity)
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ i, freeFaceShift F hne v t x i) = 1
    have hsub : (∑ i : V, if i ∈ F then δ else 0) = (F.card : ℝ) * δ := by
      rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ F) = F by ext; simp]
      simp [nsmul_eq_mul]
    change (∑ i : V, (x.weights i - (if i ∈ F then δ else 0) +
      (if i = v then (F.card : ℝ) * δ else 0))) = 1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsub, x.total_of_fintype]
    simp

private theorem freeFaceDeform_continuous (F : Finset V) (hne : F.Nonempty) (v : V) :
    Continuous (fun p : unitInterval × StdSimplex ℝ V => freeFaceDeform F hne v p.1 p.2) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous_iff.mpr
  apply continuous_pi
  intro i
  change Continuous (fun p : unitInterval × StdSimplex ℝ V =>
    freeFaceShift F hne v p.1 p.2 i)
  have hδ : Continuous (fun p : unitInterval × StdSimplex ℝ V =>
      (p.1 : ℝ) * F.inf' hne p.2.weights) :=
    (continuous_subtype_val.comp continuous_fst).mul
      ((Continuous.finset_inf'_apply hne (fun j _ => StdSimplex.continuous_weights_apply ℝ j)).comp
        continuous_snd)
  unfold freeFaceShift
  split_ifs <;> fun_prop

private theorem freeFaceDeform_zero (F : Finset V) (hne : F.Nonempty) (v : V)
    (x : StdSimplex ℝ V) : freeFaceDeform F hne v 0 x = x := by
  ext i
  change freeFaceShift F hne v 0 x i = x.weights i
  simp [freeFaceShift]

private theorem freeFaceDeform_fixed (F : Finset V) (hne : F.Nonempty) (v : V)
    (t : unitInterval) (x : StdSimplex ℝ V) (hx : ¬ F ⊆ x.weights.support) :
    freeFaceDeform F hne v t x = x := by
  obtain ⟨i, hi, hix⟩ := Finset.not_subset.mp hx
  have hz : x.weights i = 0 := Finsupp.notMem_support_iff.mp hix
  have hMin : F.inf' hne x.weights = 0 := le_antisymm
    (hz ▸ Finset.inf'_le x.weights hi) (Finset.le_inf' _ _ fun j _ => x.weights_nonneg j)
  ext j
  change freeFaceShift F hne v t x j = x.weights j
  simp [freeFaceShift, hMin]

private theorem freeFaceDeform_support_subset (F : Finset V) (hne : F.Nonempty) (v : V)
    (t : unitInterval) (x : StdSimplex ℝ V) (hx : F ⊆ x.weights.support) :
    (freeFaceDeform F hne v t x).weights.support ⊆ insert v x.weights.support := by
  intro i hi
  by_contra hn
  have hiv : i ≠ v := fun he => hn (Finset.mem_insert.mpr (Or.inl he))
  have hix : i ∉ x.weights.support := fun h => hn (Finset.mem_insert_of_mem h)
  have hif : i ∉ F := fun hf => hix (hx hf)
  apply (Finsupp.mem_support_iff.mp hi)
  change freeFaceShift F hne v t x i = 0
  simp [freeFaceShift, hif, hiv, Finsupp.notMem_support_iff.mp hix]

private theorem freeFaceDeform_one (F : Finset V) (hne : F.Nonempty) {v : V} (hv : v ∉ F)
    (x : StdSimplex ℝ V) : ¬ F ⊆ (freeFaceDeform F hne v 1 x).weights.support := by
  obtain ⟨i, hi, hMin⟩ := Finset.exists_mem_eq_inf' hne x.weights
  intro h
  apply Finsupp.mem_support_iff.mp (h hi)
  change freeFaceShift F hne v 1 x i = 0
  have hiv : i ≠ v := fun he => hv (he ▸ hi)
  simp [freeFaceShift, hi, hiv, hMin]

private def freeFaceCollapseEquiv {K : Set (Finset V)} {F : Finset V} {v : V}
    (hv : v ∉ F) (hU : insert v F ∈ K) (hne : F.Nonempty)
    (hfree : ∀ T ∈ K, F ⊆ T → T ⊆ insert v F)
    (hK : ∀ ⦃S T⦄, S ⊆ T → T ∈ K → S ∈ K) :
    FaceFamilyRealization K ≃ₕ FaceFamilyRealization {T ∈ K | ¬ F ⊆ T} := by
  let X := FaceFamilyRealization K
  let Y := FaceFamilyRealization {T ∈ K | ¬ F ⊆ T}
  have hStay (t : unitInterval) (x : X) :
      (freeFaceDeform F hne v t x.val).weights.support ∈ K := by
    by_cases h : F ⊆ x.val.weights.support
    · exact hK ((freeFaceDeform_support_subset F hne v t x.val h).trans
        (Finset.insert_subset (Finset.mem_insert_self _ _) (hfree _ x.prop h))) hU
    · rw [freeFaceDeform_fixed F hne v t x.val h]
      exact x.prop
  let project : unitInterval × X → unitInterval × StdSimplex ℝ V :=
    fun p => (p.1, p.2.val)
  have hProject : Continuous project := continuous_fst.prodMk
    ((continuous_subtype_val (p := fun x : StdSimplex ℝ V => x.weights.support ∈ K)).comp
      (continuous_snd : Continuous (Prod.snd : unitInterval × X → X)))
  let H : C(unitInterval × X, StdSimplex ℝ V) :=
    ⟨(fun p : unitInterval × StdSimplex ℝ V => freeFaceDeform F hne v p.1 p.2) ∘ project,
      (freeFaceDeform_continuous F hne v).comp hProject⟩
  let retraction : C(X, Y) := ⟨fun x => ⟨H (1, x), hStay 1 x, freeFaceDeform_one F hne hv x.val⟩,
    ((H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _)⟩
  let inclusion : C(Y, X) :=
    ⟨fun y => ⟨y.val, y.prop.1⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨retraction, inclusion, ?_, ?_⟩
  · apply Nonempty.intro
    apply ContinuousMap.Homotopy.symm
    refine ⟨⟨fun p => ⟨H p, hStay p.1 p.2⟩, H.continuous.subtype_mk _⟩, ?_, ?_⟩
    · intro x
      exact Subtype.ext (freeFaceDeform_zero F hne v x.val)
    · intro x
      rfl
  · have hId : retraction.comp inclusion = ContinuousMap.id Y := by
      apply ContinuousMap.ext
      intro y
      exact Subtype.ext (freeFaceDeform_fixed F hne v 1 y.val y.prop.2)
    rw [hId]

private theorem SimplicialCollapse.realization_equiv {K L : Set (Finset V)}
    (h : SimplicialCollapse K L) (hK : ∀ ⦃S T⦄, S ⊆ T → T ∈ K → S ∈ K) :
    Nonempty (FaceFamilyRealization K ≃ₕ FaceFamilyRealization L) ∧
      ∀ ⦃S T⦄, S ⊆ T → T ∈ L → S ∈ L := by
  induction h with
  | refl => exact ⟨⟨ContinuousMap.HomotopyEquiv.refl _⟩, fun _ _ hst ht => hK hst ht⟩
  | step hv hF hU hne hfree _ ih =>
    obtain ⟨⟨e⟩, hL⟩ := ih (fun _ _ hst ht => ⟨hK hst ht.1, fun hs => ht.2 (hs.trans hst)⟩)
    exact ⟨⟨(freeFaceCollapseEquiv hv hU hne hfree (fun _ _ hst ht => hK hst ht)).trans e⟩, fun _ _ hst ht => hL hst ht⟩

/-- A positive collapsibility bound gives a barycentric realization
homotopy equivalent to a complex whose faces have at most that many vertices. -/
theorem geometricRealization_homotopy_dimension_of_collapsible (K : AbstractSimplicialComplex V)
    {d : ℕ} (hd : 0 < d) (h : FaceCollapsible d ({F | F = ∅ ∨ F ∈ K} : Set (Finset V))) :
    ∃ L : PreAbstractSimplicialComplex V, (∀ F ∈ L.faces, F.card ≤ d) ∧
      Nonempty (geometricRealization K ≃ₕ {x : StdSimplex ℝ V // x.weights.support ∈ L.faces}) := by
  let A : Set (Finset V) := {F | F = ∅ ∨ F ∈ K}
  have hA : ∀ ⦃S T⦄, S ⊆ T → T ∈ A → S ∈ A := by
    intro S T hST hT
    by_cases hs : S = ∅
    · exact Or.inl hs
    · rcases hT with rfl | hT
      · exact (hs (Finset.subset_empty.mp hST)).elim
      · exact Or.inr ((K.isRelLowerSet_faces hT).2 hST (Finset.nonempty_iff_ne_empty.mpr hs))
  obtain ⟨B, hAB, hdB⟩ := h.exists_simplicialCollapse_card_le hd (fun _ _ hst ht => hA hst ht)
  obtain ⟨⟨e⟩, hB⟩ := hAB.realization_equiv (fun _ _ hst ht => hA hst ht)
  let L : PreAbstractSimplicialComplex V :=
    { faces := {F | F ∈ B ∧ F.Nonempty}
      isRelLowerSet_faces := fun {_} hF => ⟨hF.2, fun {_} h hne => ⟨hB h hF.1, hne⟩⟩ }
  have heA : {x : StdSimplex ℝ V | x.weights.support ∈ K} =
      {x : StdSimplex ℝ V | x.weights.support ∈ A} := by
    ext x
    change x.weights.support ∈ K ↔ x.weights.support = ∅ ∨ x.weights.support ∈ K
    exact ⟨Or.inr, fun hx => hx.resolve_left x.support_weights_nonempty.ne_empty⟩
  let eA : geometricRealization K ≃ₜ FaceFamilyRealization A := Homeomorph.setCongr heA
  have heB : {x : StdSimplex ℝ V | x.weights.support ∈ B} =
      {x : StdSimplex ℝ V | x.weights.support ∈ L.faces} := by
    ext x
    exact ⟨fun hx => ⟨hx, x.support_weights_nonempty⟩, And.left⟩
  let eB : FaceFamilyRealization B ≃ₜ {x : StdSimplex ℝ V // x.weights.support ∈ L.faces} :=
    Homeomorph.setCongr heB
  exact ⟨L, fun F hF => hdB F hF.1, ⟨eA.toHomotopyEquiv.trans (e.trans eB.toHomotopyEquiv)⟩⟩

end
end DaisyRips
