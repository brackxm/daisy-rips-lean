/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.AttachmentPushout
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import DaisyRips.Topology.MappingConeEquiv

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped ContinuousMap

universe w

namespace DaisyRips

noncomputable section

/-- The existing explicit quotient realizes the categorical topological pushout
of arbitrary continuous maps, including a noninjective attaching map. -/
theorem attachmentPushout_isPushout {A X B : TopCat.{w}} (i : A ⟶ X) (j : A ⟶ B) :
    IsPushout i j
      (TopCat.ofHom (attachmentPushoutInl i.hom j.hom))
      (TopCat.ofHom (attachmentPushoutInr i.hom j.hom)) := by
  let L : X ⟶ TopCat.of (AttachmentPushout i.hom j.hom) :=
    TopCat.ofHom (attachmentPushoutInl i.hom j.hom)
  let R : B ⟶ TopCat.of (AttachmentPushout i.hom j.hom) :=
    TopCat.ofHom (attachmentPushoutInr i.hom j.hom)
  have w : i ≫ L = j ≫ R := TopCat.hom_ext (attachmentPushout_boundary_commutes i.hom j.hom)
  let desc (s : PushoutCocone i j) : TopCat.of (AttachmentPushout i.hom j.hom) ⟶ s.pt :=
    TopCat.ofHom (attachmentPushoutMap i.hom j.hom s.inl.hom s.inr.hom (congrArg TopCat.Hom.hom s.condition))
  refine IsPushout.of_isColimit' ⟨w⟩ (PushoutCocone.IsColimit.mk w desc (fun _ => rfl) (fun _ => rfl) ?_)
  intro s m hL hR
  apply TopCat.hom_ext
  apply attachmentPushout_hom_ext i.hom j.hom
  · exact congrArg TopCat.Hom.hom (hL.trans (show L ≫ desc s = s.inl from rfl).symm)
  · exact congrArg TopCat.Hom.hom (hR.trans (show R ≫ desc s = s.inr from rfl).symm)

section Subspace

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {A : Set B} (i : C(A, X))

private abbrev boundaryInclusion (A : Set B) : C(A, B) := ContinuousMap.subtypeVal A
private abbrev Attached := AttachmentPushout i (boundaryInclusion A)
private abbrev left := attachmentPushoutInl i (boundaryInclusion A)
private abbrev right := attachmentPushoutInr i (boundaryInclusion A)

/-- Each quotient point has either an old representative or a unique
interior representative. A glued boundary point uses its attaching image. -/
private def attachmentRepresentative : Attached i → X ⊕ (Aᶜ : Set B) := by
  classical
  refine Quot.lift (Sum.elim Sum.inl
    (fun b => if hb : b ∈ A then Sum.inl (i ⟨b, hb⟩) else Sum.inr ⟨b, hb⟩)) ?_
  intro u v h
  cases h with
  | glue a => simp [boundaryInclusion, a.prop]

@[simp]
private theorem attachmentRepresentative_left (x : X) :
    attachmentRepresentative i (left i x) = .inl x := rfl

private theorem attachmentRepresentative_boundary (b : B) (hb : b ∈ A) :
    attachmentRepresentative i (right i b) = .inl (i ⟨b, hb⟩) := by
  classical
  change (if hb' : b ∈ A then Sum.inl (i ⟨b, hb'⟩) else Sum.inr (⟨b, hb'⟩ : (Aᶜ : Set B))) = _
  rw [dite_eq_left hb]

private theorem attachmentRepresentative_interior (b : B) (hb : b ∉ A) :
    attachmentRepresentative i (right i b) = .inr ⟨b, hb⟩ := by
  classical
  change (if hb' : b ∈ A then Sum.inl (i ⟨b, hb'⟩) else Sum.inr (⟨b, hb'⟩ : (Aᶜ : Set B))) = _
  rw [dite_eq_right hb]

private theorem attachmentLeft_injective : Function.Injective (left i) := by
  intro x y he
  exact Sum.inl.inj (congrArg (attachmentRepresentative i) he)

private theorem attachmentRight_preimage_interiorImage (T : Set B) (hT : T ⊆ Aᶜ) :
    (Quot.mk (AttachmentGlue i (boundaryInclusion A))) ⁻¹' (right i '' T) = Sum.inr '' T := by
  ext p
  constructor
  · rintro ⟨b, hb, hp⟩
    have hb' : b ∉ A := hT hb
    have he := congrArg (attachmentRepresentative i) hp
    cases p with
    | inl x =>
      change attachmentRepresentative i (right i b) = attachmentRepresentative i (left i x) at he
      rw [attachmentRepresentative_interior i b hb', attachmentRepresentative_left] at he
      cases he
    | inr c =>
      change attachmentRepresentative i (right i b) = attachmentRepresentative i (right i c) at he
      rw [attachmentRepresentative_interior i b hb'] at he
      by_cases hc : c ∈ A
      · rw [attachmentRepresentative_boundary i c hc] at he
        cases he
      · rw [attachmentRepresentative_interior i c hc] at he
        have hbc : b = c := congrArg Subtype.val (Sum.inr.inj he)
        exact ⟨b, hb, congrArg Sum.inr hbc⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩

/-- The interior of the attached piece embeds as an open subset. No
injectivity of the attaching map is required. -/
theorem attachmentInterior_isOpenEmbedding (hA : IsClosed A) :
    IsOpenEmbedding (fun b : (Aᶜ : Set B) => right i b.val) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (right i).continuous.comp continuous_subtype_val
  · intro b c h
    have h' := congrArg (attachmentRepresentative i) h
    rw [attachmentRepresentative_interior i b.val b.prop, attachmentRepresentative_interior i c.val c.prop] at h'
    exact Sum.inr.inj h'
  · intro U hU
    let T : Set B := Subtype.val '' U
    have hT : T ⊆ Aᶜ := by rintro _ ⟨b, _, rfl⟩; exact b.prop
    have hOpen : IsOpen T :=
      hA.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ hU
    change IsOpen ((right i ∘ Subtype.val) '' U)
    have he : Set.image (right i : B → Attached i) T =
        Set.image ((right i : B → Attached i) ∘ (Subtype.val : (Aᶜ : Set B) → B)) U :=
      Set.image_image _ _ _
    rw [← he,
      ← (isQuotientMap_quot_mk (r := AttachmentGlue i (boundaryInclusion A))).isOpen_preimage,
      attachmentRight_preimage_interiorImage i T hT]
    exact isOpenMap_inr _ hOpen

/-- The open attached piece retains its original interior topology. -/
def attachmentInteriorHomeomorph (hA : IsClosed A) :
    (Aᶜ : Set B) ≃ₜ Set.range (fun b : (Aᶜ : Set B) => right i b.val) :=
  (attachmentInterior_isOpenEmbedding i hA).isEmbedding.toHomeomorph

private theorem attachmentLeft_preimage_image (T : Set X) :
    (Quot.mk (AttachmentGlue i (boundaryInclusion A))) ⁻¹' (left i '' T) =
      Sum.inl '' T ∪ Sum.inr '' (Subtype.val '' (i ⁻¹' T)) := by
  ext p
  cases p with
  | inl x =>
    constructor
    · rintro ⟨y, hy, he⟩
      have hxy : y = x := attachmentLeft_injective i he
      exact Or.inl ⟨y, hy, congrArg Sum.inl hxy⟩
    · rintro (⟨y, hy, hyx⟩ | ⟨b, _, hbx⟩)
      · exact ⟨y, hy, congrArg (Quot.mk _) hyx⟩
      · cases hbx
  | inr b =>
    constructor
    · rintro ⟨x, hx, he⟩
      have h := congrArg (attachmentRepresentative i) he
      change attachmentRepresentative i (left i x) = attachmentRepresentative i (right i b) at h
      rw [attachmentRepresentative_left] at h
      by_cases hb : b ∈ A
      · rw [attachmentRepresentative_boundary i b hb] at h
        have hb' : i ⟨b, hb⟩ = x := (Sum.inl.inj h).symm
        exact Or.inr ⟨b, ⟨⟨b, hb⟩, (by simpa only [Set.mem_preimage, hb'] using hx), rfl⟩, rfl⟩
      · rw [attachmentRepresentative_interior i b hb] at h
        cases h
    · rintro (⟨x, _, hxb⟩ | ⟨b', ⟨a, ha, rfl⟩, hb⟩)
      · cases hxb
      · exact ⟨i a, ha, (Quot.sound (AttachmentGlue.glue a)).trans (congrArg (Quot.mk _) hb)⟩

/-- The old piece embeds as a closed subset when the attaching boundary
is closed in the new piece. -/
theorem attachmentOld_isClosedEmbedding (hA : IsClosed A) : IsClosedEmbedding (left i) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (left i).continuous (attachmentLeft_injective i)
  intro T hT
  rw [← (isQuotientMap_quot_mk (r := AttachmentGlue i (boundaryInclusion A))).isCoinducing.isClosed_preimage,
    attachmentLeft_preimage_image i T]
  exact (isClosedMap_inl _ hT).union
    (isClosedMap_inr _ (hA.isClosedEmbedding_subtypeVal.isClosedMap _ (hT.preimage i.continuous)))

/-- The old piece together with the image of a prescribed boundary neighborhood. -/
def attachmentOpenNeighborhood (U : Set B) : Set (Attached i) :=
  Set.range (left i) ∪ right i '' U

/-- Membership of the image of the new piece in the attachment neighborhood
is exactly membership in the original neighborhood. -/
theorem attachmentRight_mem_neighborhood (U : Set B) (hAU : A ⊆ U) (b : B) :
    right i b ∈ attachmentOpenNeighborhood i U ↔ b ∈ U := by
  constructor
  · intro h
    by_cases hb : b ∈ A
    · exact hAU hb
    · rcases h with ⟨x, hx⟩ | ⟨c, hc, hcb⟩
      · have he := congrArg (attachmentRepresentative i) hx
        rw [attachmentRepresentative_left, attachmentRepresentative_interior i b hb] at he
        cases he
      · have he := congrArg (attachmentRepresentative i) hcb
        rw [attachmentRepresentative_interior i b hb] at he
        by_cases hc' : c ∈ A
        · rw [attachmentRepresentative_boundary i c hc'] at he
          cases he
        · rw [attachmentRepresentative_interior i c hc'] at he
          have hbc : c = b := congrArg Subtype.val (Sum.inr.inj he)
          exact hbc ▸ hc
  · exact fun hb => Or.inr ⟨b, hb, rfl⟩

/-- A boundary neighborhood remains open after adjoining the old piece. -/
theorem attachmentOpenNeighborhood_isOpen (U : Set B) (hAU : A ⊆ U) (hU : IsOpen U) :
    IsOpen (attachmentOpenNeighborhood i U) := by
  rw [← (isQuotientMap_quot_mk (r := AttachmentGlue i (boundaryInclusion A))).isOpen_preimage]
  have he : (Quot.mk (AttachmentGlue i (boundaryInclusion A))) ⁻¹' (attachmentOpenNeighborhood i U) =
      (Set.range Sum.inl : Set (X ⊕ B)) ∪ Sum.inr '' U := by
    ext x
    cases x with
    | inl x =>
      exact iff_of_true (Or.inl ⟨x, rfl⟩) (Or.inl ⟨x, rfl⟩)
    | inr b =>
      change right i b ∈ attachmentOpenNeighborhood i U ↔ Sum.inr b ∈ Set.range Sum.inl ∪ Sum.inr '' U
      rw [attachmentRight_mem_neighborhood i U hAU]
      simp
  rw [he]
  exact (isOpenMap_inl.isOpen_range).union (isOpenMap_inr _ hU)

/-- A continuous family of maps of the new piece, stationary on its attaching
boundary, extends by the identity across the actual gluing quotient. -/
def attachmentParametrizedMap {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    (H : C(T × B, B)) (hA : ∀ (t : T) (a : A), H (t, a.val) = a.val) :
    C(T × Attached i, Attached i) :=
  attachmentPushoutFamilyDesc i (boundaryInclusion A)
    ((left i).comp ⟨Prod.snd, continuous_snd⟩) ((right i).comp H) (by
      intro t a
      change left i (i a) = right i (H (t, a.val))
      rw [hA t a]
      exact Quot.sound (AttachmentGlue.glue a))

@[simp]
theorem attachmentParametrizedMap_left {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    (H : C(T × B, B)) (hA : ∀ (t : T) (a : A), H (t, a.val) = a.val) (t : T) (x : X) :
    attachmentParametrizedMap i H hA (t, left i x) = left i x := rfl

@[simp]
theorem attachmentParametrizedMap_right {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    (H : C(T × B, B)) (hA : ∀ (t : T) (a : A), H (t, a.val) = a.val) (t : T) (b : B) :
    attachmentParametrizedMap i H hA (t, right i b) = right i (H (t, b)) := rfl

end Subspace

/-- A deformation of the ambient space that fixes a subspace and retracts
an invariant neighborhood gives a homotopy equivalence by inclusion. -/
def subspaceDeformationHomotopyEquiv {Y : Type*} [TopologicalSpace Y] {P U : Set Y}
    (hPU : P ⊆ U) (H : C(unitInterval × Y, Y)) (hzero : ∀ y, H (0, y) = y)
    (hfix : ∀ (t : unitInterval) (y : P), H (t, y.val) = y.val)
    (hU : ∀ (t : unitInterval) (y : U), H (t, y.val) ∈ U)
    (hone : ∀ y : U, H (1, y.val) ∈ P) : P ≃ₕ U := by
  let inc : C(P, U) := ⟨fun x => ⟨x.val, hPU x.prop⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(U, P) := ⟨fun x => ⟨H (1, x.val), hone x⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  refine ⟨inc, r, ?_, ?_⟩
  · have hir : r.comp inc = ContinuousMap.id P := by
      apply ContinuousMap.ext
      intro y
      exact Subtype.ext (hfix 1 y)
    rw [hir]
  · let deformation : (ContinuousMap.id U).Homotopy (inc.comp r) :=
      { toFun := fun p => ⟨H (p.1, p.2.val), hU p.1 p.2⟩
        continuous_toFun := (H.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (hzero x.val)
        map_one_left := fun _ => rfl }
    exact ⟨deformation.symm⟩

@[simp]
theorem subspaceDeformationHomotopyEquiv_apply_coe {Y : Type*} [TopologicalSpace Y] {P U : Set Y}
    (hPU : P ⊆ U) (H : C(unitInterval × Y, Y)) (hzero : ∀ y, H (0, y) = y)
    (hfix : ∀ (t : unitInterval) (y : P), H (t, y.val) = y.val)
    (hU : ∀ (t : unitInterval) (y : U), H (t, y.val) ∈ U)
    (hone : ∀ y : U, H (1, y.val) ∈ P) (y : P) :
    (subspaceDeformationHomotopyEquiv hPU H hzero hfix hU hone y).val = y.val := rfl

section Subspace

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {A : Set B} (i : C(A, X))

/-- A relative deformation in the new piece retracts the corresponding
neighborhood of the old piece in the attachment. The forward map is the
actual inclusion of the old piece's image. -/
def attachmentNeighborhoodHomotopyEquiv (U : Set B) (H : C(unitInterval × B, B))
    (hzero : ∀ b, H (0, b) = b) (hfix : ∀ (t : unitInterval) (a : A), H (t, a.val) = a.val)
    (hU : ∀ (t : unitInterval) (b : U), H (t, b.val) ∈ U) (hone : ∀ b : U, H (1, b.val) ∈ A) :
    Set.range (left i) ≃ₕ attachmentOpenNeighborhood i U := by
  apply subspaceDeformationHomotopyEquiv Set.subset_union_left (attachmentParametrizedMap i H hfix)
  · intro q
    refine Quot.inductionOn q ?_
    rintro (x | b)
    · rfl
    · change right i (H (0, b)) = right i b
      rw [hzero]
  · rintro t ⟨_, x, rfl⟩
    exact attachmentParametrizedMap_left i H hfix t x
  · rintro t ⟨_, ⟨x, rfl⟩ | ⟨b, hb, rfl⟩⟩
    · rw [attachmentParametrizedMap_left]
      exact Or.inl ⟨x, rfl⟩
    · rw [attachmentParametrizedMap_right]
      exact Or.inr ⟨H (t, b), hU t ⟨b, hb⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩ | ⟨b, hb, rfl⟩⟩
    · rw [attachmentParametrizedMap_left]
      exact ⟨x, rfl⟩
    · rw [attachmentParametrizedMap_right]
      let a : A := ⟨H (1, b), hone ⟨b, hb⟩⟩
      exact ⟨i a, Quot.sound (AttachmentGlue.glue a)⟩

@[simp]
theorem attachmentNeighborhoodHomotopyEquiv_apply_coe (U : Set B) (H : C(unitInterval × B, B))
    (hzero : ∀ b, H (0, b) = b) (hfix : ∀ (t : unitInterval) (a : A), H (t, a.val) = a.val)
    (hU : ∀ (t : unitInterval) (b : U), H (t, b.val) ∈ U) (hone : ∀ b : U, H (1, b.val) ∈ A)
    (x : Set.range (left i)) : (attachmentNeighborhoodHomotopyEquiv i U H hzero hfix hU hone x).val = x.val := rfl

end Subspace
end
end DaisyRips
