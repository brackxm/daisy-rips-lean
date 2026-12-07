/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Data.Finset.Sort

open CategoryTheory CategoryTheory.Limits Opposite Convexity
open scoped Simplicial Classical

namespace DaisyRips

noncomputable section

/-- The inclusion of one subset into another, with their subspace topologies. -/
def topSetInclusion {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) :
    TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩

private def topSetEmbedding {X : TopCat.{0}} (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Two closed subspaces glue along their intersection to their union in TopCat. -/
theorem topCatClosedUnion_isPushout {X : TopCat.{0}} (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) :
    IsPushout (topSetInclusion (Set.inter_subset_left : A ∩ B ⊆ A))
      (topSetInclusion (Set.inter_subset_right : A ∩ B ⊆ B))
      (topSetInclusion (Set.subset_union_left : A ⊆ A ∪ B))
      (topSetInclusion (Set.subset_union_right : B ⊆ A ∪ B)) := by
  let i : TopCat.of (A ∩ B : Set X) ⟶ TopCat.of A := topSetInclusion Set.inter_subset_left
  let j : TopCat.of (A ∩ B : Set X) ⟶ TopCat.of B := topSetInclusion Set.inter_subset_right
  let k : TopCat.of A ⟶ TopCat.of (A ∪ B : Set X) := topSetInclusion Set.subset_union_left
  let l : TopCat.of B ⟶ TopCat.of (A ∪ B : Set X) := topSetInclusion Set.subset_union_right
  have hw : i ≫ k = j ≫ l := by ext x; rfl
  let F (s : PushoutCocone i j) (x : ↥(A ∪ B : Set X)) : s.pt :=
    if h : x.val ∈ A then s.inl ⟨x.val, h⟩ else s.inr ⟨x.val, x.prop.resolve_left h⟩
  have hleft (s : PushoutCocone i j) (x : A) : F s (k x) = s.inl x := by
    change (if h : x.val ∈ A then s.inl ⟨x.val, h⟩ else _) = _
    rw [dite_eq_left x.prop]
  have hright (s : PushoutCocone i j) (x : B) : F s (l x) = s.inr x := by
    change (if h : x.val ∈ A then s.inl ⟨x.val, h⟩ else _) = _
    by_cases h : x.val ∈ A
    · rw [dite_eq_left h]
      exact congrArg (fun f : TopCat.of (A ∩ B : Set X) ⟶ s.pt => f ⟨x.val, h, x.prop⟩) s.condition
    · rw [dite_eq_right h]
      rfl
  let desc (s : PushoutCocone i j) : TopCat.of (A ∪ B : Set X) ⟶ s.pt := TopCat.ofHom ⟨F s, by
    let A' : Set ↥(A ∪ B : Set X) := Subtype.val ⁻¹' A
    let B' : Set ↥(A ∪ B : Set X) := Subtype.val ⁻¹' B
    have hc : A' ∪ B' = Set.univ := Set.eq_univ_of_forall fun x => x.prop
    rw [← continuousOn_univ, ← hc]
    apply ContinuousOn.union_of_isClosed _ _ (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      have h := s.inl.hom.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x : A' => x.prop))
      convert h using 1
      funext x
      exact hleft s ⟨x.val.val, x.prop⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have h := s.inr.hom.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x : B' => x.prop))
      convert h using 1
      funext x
      exact hright s ⟨x.val.val, x.prop⟩⟩
  refine IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.IsColimit.mk hw desc ?_ ?_ ?_)
  · intro s
    exact TopCat.hom_ext (ContinuousMap.ext (hleft s))
  · intro s
    exact TopCat.hom_ext (ContinuousMap.ext (hright s))
  · intro s m hmA hmB
    apply TopCat.hom_ext
    ext x
    rcases x.prop with hx | hx
    · change m x = F s x
      rw [show x = k ⟨x.val, hx⟩ from rfl, hleft]
      exact congrArg (fun f : TopCat.of A ⟶ s.pt => f ⟨x.val, hx⟩) hmA
    · change m x = F s x
      rw [show x = l ⟨x.val, hx⟩ from rfl, hright]
      exact congrArg (fun f : TopCat.of B ⟶ s.pt => f ⟨x.val, hx⟩) hmB

/-- The geometric simplex face where all coordinates outside S vanish. -/
def simplexCoordinateFace {α : Type*} (S : Finset α) : Set (StdSimplex ℝ α) :=
  {x | x.weights.support ⊆ S}

theorem simplexCoordinateFace_isClosed {α : Type*} (S : Finset α) :
    IsClosed (simplexCoordinateFace S) := by
  have h : simplexCoordinateFace S = ⋂ (a : α) (_ : a ∉ S), (Set.ofPred fun x : StdSimplex ℝ α => x.weights a = 0) := by
    ext x
    simp only [simplexCoordinateFace, Set.mem_ofPred_eq, Set.mem_iInter, Finset.subset_iff, Finsupp.mem_support_iff]
    change (∀ ⦃i : α⦄, x.weights i ≠ 0 → i ∈ S) ↔ ∀ i ∉ S, x.weights i = 0
    exact ⟨fun h i hi => not_ne_iff.mp (fun hn => hi (h hn)),
      fun h i hi => by_contra (fun hn => hi (h i hn))⟩
  rw [h]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_eq (StdSimplex.continuous_weights_apply ℝ a) continuous_const

theorem simplexCoordinateFace_inter {α : Type*} [DecidableEq α] (S T : Finset α) :
    simplexCoordinateFace S ∩ simplexCoordinateFace T = simplexCoordinateFace (S ∩ T) := by
  ext x
  exact Finset.subset_inter_iff.symm

private theorem simplexCoordinateFace_empty {α : Type*} :
    simplexCoordinateFace (∅ : Finset α) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨a, ha⟩ := x.support_weights_nonempty
  exact Finset.notMem_empty a (hx ha)

private theorem stdSimplexMap_injective {α β : Type*} (f : α → β) (hf : Function.Injective f) :
    Function.Injective (StdSimplex.map (R := ℝ) f) := by
  intro x y he
  apply StdSimplex.ext
  exact Finsupp.mapDomain_injective hf (congrArg StdSimplex.weights he)

private theorem range_simplexMap_of_injective {α β : Type*} (f : α → β) (hf : Function.Injective f) :
    Set.range (StdSimplex.map (R := ℝ) f) =
      Set.ofPred (fun x : StdSimplex ℝ β => ↑x.weights.support ⊆ Set.range f) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
    exact ⟨a, rfl⟩
  · intro hx
    let w := Finsupp.comapDomain f x.weights hf.injOn
    have hmap : Finsupp.mapDomain f w = x.weights := Finsupp.mapDomain_comapDomain f hf x.weights hx
    refine ⟨⟨w, fun a => ?_, ?_⟩, StdSimplex.ext hmap⟩
    · change 0 ≤ x.weights (f a)
      exact x.weights_nonneg _
    · rw [← x.total, ← hmap, Finsupp.sum_mapDomain_index] <;> simp

/-- The map from the realization of a subcomplex of a standard simplex to
the standard simplex of barycentric coordinates. -/
def simplexSubcomplexCoordinates {n : ℕ} (K : (Δ[n] : SSet.{0}).Subcomplex) :
    SSet.toTop.obj (K : SSet) ⟶ TopCat.of (StdSimplex ℝ (Fin (n+1))) :=
  SSet.toTop.map K.ι ≫ TopCat.ofHom ⟨⦋n⦌.toTopHomeo, ⦋n⦌.toTopHomeo.continuous⟩

theorem simplexSubcomplexCoordinates_comp {n : ℕ} {K L : (Δ[n] : SSet.{0}).Subcomplex}
    (h : K ≤ L) :
    SSet.toTop.map (SSet.Subcomplex.homOfLE h) ≫ simplexSubcomplexCoordinates L =
      simplexSubcomplexCoordinates K := by
  rw [simplexSubcomplexCoordinates, ← Category.assoc, ← Functor.map_comp, SSet.Subcomplex.homOfLE_ι]
  rfl

private theorem realization_bot_isEmpty {X : SSet.{0}} :
    IsEmpty (SSet.toTop.obj ((⊥ : X.Subcomplex) : SSet)) := by
  let h := (SSet.Subcomplex.isInitialBot (X := X)).isInitialObj SSet.toTop
  exact ⟨fun x => (h.to (TopCat.of PEmpty) x).elim⟩

/-- A single simplicial face realizes as the matching closed coordinate face. -/
theorem simplexFaceCoordinates (n : ℕ) (S : Finset (Fin (n+1))) :
    Topology.IsClosedEmbedding (simplexSubcomplexCoordinates (SSet.stdSimplex.face S)) ∧
      Set.range (simplexSubcomplexCoordinates (SSet.stdSimplex.face S)) = simplexCoordinateFace S := by
  have : T2Space (TopCat.of (StdSimplex ℝ (Fin (n+1)))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).t2Space
  by_cases hS : S.Nonempty
  · let m := S.card - 1
    let e := S.orderIsoOfFin (show S.card = m+1 by dsimp [m]; have := Finset.card_pos.mpr hS; omega)
    let f : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk
      ((OrderHom.Subtype.val (· ∈ S)).comp e.toOrderEmbedding.toOrderHom)
    let E : (Δ[m] : SSet.{0}) ≅ (SSet.stdSimplex.face S : SSet.{0}) :=
      SSet.stdSimplex.isoOfRepresentableBy (SSet.stdSimplex.faceRepresentableBy S m e)
    let H := TopCat.homeoOfIso (SSet.toTop.mapIso E)
    have hE : E.hom ≫ (SSet.stdSimplex.face S).ι = SSet.stdSimplex.map f := rfl
    have hmap (x : SSet.toTop.obj (Δ[m] : SSet.{0})) :
        simplexSubcomplexCoordinates (SSet.stdSimplex.face S) (H x) =
          StdSimplex.map f (⦋m⦌.toTopHomeo x) := by
      change ⦋n⦌.toTopHomeo ((SSet.toTop.map (SSet.stdSimplex.face S).ι) ((SSet.toTop.map E.hom) x)) = _
      rw [← TopCat.comp_app, ← Functor.map_comp, hE]
      exact SimplexCategory.toTopHomeo_naturality_apply f x
    have hf : Function.Injective f := Subtype.val_injective.comp e.injective
    have hr : Set.range f = (S : Set (Fin (n+1))) := by
      ext a
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun ha => ⟨e.symm ⟨a, ha⟩,
        congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)⟩⟩
    have : CompactSpace (SSet.toTop.obj (Δ[m] : SSet.{0})) :=
      ⦋m⦌.toTopHomeo.symm.compactSpace
    have : CompactSpace (SSet.toTop.obj (SSet.stdSimplex.face S : SSet.{0})) :=
      H.compactSpace
    have hcont := (simplexSubcomplexCoordinates (SSet.stdSimplex.face S)).hom.continuous
    refine ⟨hcont.isClosedEmbedding ?_, ?_⟩
    · intro x y hxy
      obtain ⟨a, rfl⟩ := H.surjective x
      obtain ⟨b, rfl⟩ := H.surjective y
      rw [hmap, hmap] at hxy
      exact congrArg H (⦋m⦌.toTopHomeo.injective (stdSimplexMap_injective f hf hxy))
    · calc
        _ = Set.range (StdSimplex.map (R := ℝ) f) := by
          ext x
          constructor
          · rintro ⟨y, rfl⟩
            obtain ⟨z, rfl⟩ := H.surjective y
            exact ⟨_, (hmap z).symm⟩
          · rintro ⟨y, rfl⟩
            obtain ⟨z, rfl⟩ := ⦋m⦌.toTopHomeo.surjective y
            exact ⟨H z, hmap z⟩
        _ = _ := by
          rw [range_simplexMap_of_injective f hf, hr]
          rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, SSet.stdSimplex.face_empty, simplexCoordinateFace_empty]
    have := realization_bot_isEmpty (X := (Δ[n] : SSet.{0}))
    exact ⟨(simplexSubcomplexCoordinates (⊥ : (Δ[n] : SSet.{0}).Subcomplex)).hom.continuous.isClosedEmbedding
      (fun x => isEmptyElim x), Set.range_eq_empty _⟩

private abbrev SimplexCoordinatesData {n : ℕ} (K : (Δ[n] : SSet.{0}).Subcomplex)
    (P : Set (StdSimplex ℝ (Fin (n+1)))) : Prop :=
  Topology.IsClosedEmbedding (simplexSubcomplexCoordinates K) ∧
    Set.range (simplexSubcomplexCoordinates K) = P

private def simplexCoordinatesIso {n : ℕ} {K : (Δ[n] : SSet.{0}).Subcomplex}
    {P : Set (StdSimplex ℝ (Fin (n+1)))} (h : SimplexCoordinatesData K P) :
    SSet.toTop.obj (K : SSet) ≅ TopCat.of P :=
  TopCat.isoOfHomeo (h.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.2))

private theorem simplexCoordinatesIso_hom_comp {n : ℕ} {K : (Δ[n] : SSet.{0}).Subcomplex}
    {P : Set (StdSimplex ℝ (Fin (n+1)))} (h : SimplexCoordinatesData K P) :
    (simplexCoordinatesIso h).hom ≫
      topSetEmbedding (X := TopCat.of (StdSimplex ℝ (Fin (n+1)))) P = simplexSubcomplexCoordinates K := rfl

private theorem simplexCoordinatesIso_natural {n : ℕ} {K L : (Δ[n] : SSet.{0}).Subcomplex}
    {P Q : Set (StdSimplex ℝ (Fin (n+1)))} (hP : SimplexCoordinatesData K P)
    (hQ : SimplexCoordinatesData L Q) (hKL : K ≤ L) (hPQ : P ⊆ Q) :
    (simplexCoordinatesIso hP).hom ≫
      topSetInclusion (X := TopCat.of (StdSimplex ℝ (Fin (n+1)))) hPQ =
      SSet.toTop.map (SSet.Subcomplex.homOfLE hKL) ≫ (simplexCoordinatesIso hQ).hom := by
  have hw := (simplexCoordinatesIso_hom_comp hP).trans
    ((simplexSubcomplexCoordinates_comp hKL).symm.trans
      (congrArg (SSet.toTop.map (SSet.Subcomplex.homOfLE hKL) ≫ ·)
        (simplexCoordinatesIso_hom_comp hQ).symm))
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun f : SSet.toTop.obj (K : SSet) ⟶ TopCat.of (StdSimplex ℝ (Fin (n+1))) => f x) hw

private theorem simplexCoordinates_sup {n : ℕ} {K L : (Δ[n] : SSet.{0}).Subcomplex}
    {P Q : Set (StdSimplex ℝ (Fin (n+1)))} (hP : SimplexCoordinatesData K P)
    (hQ : SimplexCoordinatesData L Q) (hI : SimplexCoordinatesData (K ⊓ L) (P ∩ Q)) :
    SimplexCoordinatesData (K ⊔ L) (P ∪ Q) := by
  let sq : SSet.Subcomplex.BicartSq (K ⊓ L) K L (K ⊔ L) := ⟨rfl, rfl⟩
  have hS := sq.isPushout.map SSet.toTop
  have hsP : IsClosed P := hP.2 ▸ hP.1.isClosed_range
  have hsQ : IsClosed Q := hQ.2 ▸ hQ.1.isClosed_range
  let X := TopCat.of (StdSimplex ℝ (Fin (n+1)))
  have hT := (topCatClosedUnion_isPushout (X := X) P Q hsP hsQ).of_iso'
    (simplexCoordinatesIso hI) (simplexCoordinatesIso hP) (simplexCoordinatesIso hQ) (Iso.refl _)
    (simplexCoordinatesIso_natural hI hP sq.le₁₂ Set.inter_subset_left)
    (simplexCoordinatesIso_natural hI hQ sq.le₁₃ Set.inter_subset_right)
    (Category.comp_id _).symm (Category.comp_id _).symm
  let e : SSet.toTop.obj ((K ⊔ L : (Δ[n] : SSet.{0}).Subcomplex) : SSet) ≅ TopCat.of (P ∪ Q : Set X) :=
    hS.isColimit.coconePointUniqueUpToIso hT.isColimit
  let j := topSetEmbedding (X := X) (P ∪ Q)
  have he : e.hom ≫ j = simplexSubcomplexCoordinates (K ⊔ L) := by
    have hl : SSet.toTop.map (SSet.Subcomplex.homOfLE sq.le₂₄) ≫ e.hom =
        (simplexCoordinatesIso hP).hom ≫ topSetInclusion (X := X) Set.subset_union_left :=
      hS.isColimit.comp_coconePointUniqueUpToIso_hom hT.isColimit WalkingSpan.left
    have hr : SSet.toTop.map (SSet.Subcomplex.homOfLE sq.le₃₄) ≫ e.hom =
        (simplexCoordinatesIso hQ).hom ≫ topSetInclusion (X := X) Set.subset_union_right :=
      hS.isColimit.comp_coconePointUniqueUpToIso_hom hT.isColimit WalkingSpan.right
    apply hS.hom_ext
    · refine (Category.assoc _ e.hom j).symm.trans ((congrArg (· ≫ j) hl).trans ?_)
      refine (Category.assoc _ _ j).trans ?_
      exact (simplexCoordinatesIso_hom_comp hP).trans (simplexSubcomplexCoordinates_comp sq.le₂₄).symm
    · refine (Category.assoc _ e.hom j).symm.trans ((congrArg (· ≫ j) hr).trans ?_)
      refine (Category.assoc _ _ j).trans ?_
      exact (simplexCoordinatesIso_hom_comp hQ).trans (simplexSubcomplexCoordinates_comp sq.le₃₄).symm
  unfold SimplexCoordinatesData
  rw [← he]
  refine ⟨(hsP.union hsQ).isClosedEmbedding_subtypeVal.comp (TopCat.homeoOfIso e).isClosedEmbedding, ?_⟩
  change Set.range (Subtype.val ∘ TopCat.homeoOfIso e) = P ∪ Q
  rw [(TopCat.homeoOfIso e).surjective.range_comp, Subtype.range_coe]

/-- Intersecting a face with a finite face union intersects each of its faces. -/
theorem simplexFace_inf_faceUnion {n : ℕ} (S : Finset (Fin (n+1)))
    (F : Finset (Finset (Fin (n+1)))) :
    SSet.stdSimplex.face.{0} S ⊓ F.sup SSet.stdSimplex.face =
      (F.image (S ∩ ·)).sup SSet.stdSimplex.face := by
  rw [Finset.sup_image, Finset.sup_eq_iSup, Finset.sup_eq_iSup, inf_comm, Subfunctor.iSup_min]
  refine iSup_congr fun T => ?_
  rw [Subfunctor.iSup_min]
  exact iSup_congr fun _ => (inf_comm _ _).trans (SSet.stdSimplex.face_inter_face S T)

/-- The realization map of a finite union of simplicial faces is a closed
embedding with image the corresponding union of coordinate faces. -/
theorem simplexFaceUnionCoordinates {n : ℕ} (F : Finset (Finset (Fin (n+1)))) :
    Topology.IsClosedEmbedding (simplexSubcomplexCoordinates (F.sup SSet.stdSimplex.face)) ∧
      Set.range (simplexSubcomplexCoordinates (F.sup SSet.stdSimplex.face)) =
        F.sup simplexCoordinateFace := by
  change SimplexCoordinatesData (F.sup SSet.stdSimplex.face) (F.sup simplexCoordinateFace)
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    by_cases hF : F.Nonempty
    · obtain ⟨S, hS⟩ := hF
      let G := F.erase S
      have hG : G.card < k := hcard ▸ Finset.card_erase_lt_of_mem hS
      have hJ : (G.image (S ∩ ·)).card < k := Finset.card_image_le.trans_lt hG
      have hK := ih _ hG G rfl
      have hI := ih _ hJ (G.image (S ∩ ·)) rfl
      have hPS : simplexCoordinateFace S ⊓ G.sup simplexCoordinateFace =
          (G.image (S ∩ ·)).sup simplexCoordinateFace := by
        rw [Finset.sup_image, Finset.sup_inf_distrib_left]
        refine Finset.sup_congr rfl fun T _ => ?_
        change simplexCoordinateFace S ∩ simplexCoordinateFace T = simplexCoordinateFace (S ∩ T)
        exact simplexCoordinateFace_inter S T
      rw [← simplexFace_inf_faceUnion, ← hPS] at hI
      rw [← F.insert_erase hS, Finset.sup_insert, Finset.sup_insert]
      exact simplexCoordinates_sup (simplexFaceCoordinates n S) hK hI
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sup_empty, Finset.sup_empty,
        ← SSet.stdSimplex.face_empty]
      change SimplexCoordinatesData (SSet.stdSimplex.face ∅) ∅
      rw [← simplexCoordinateFace_empty]
      exact simplexFaceCoordinates n ∅

/-- Every subcomplex of a standard simplex is a finite union of its faces. -/
theorem simplexSubcomplex_eq_sup_faces {n : ℕ} (K : (Δ[n] : SSet.{0}).Subcomplex) :
    K = (Finset.univ.filter fun S => SSet.stdSimplex.face S ≤ K).sup SSet.stdSimplex.face := by
  let F : Finset (Finset (Fin (n+1))) := Finset.univ.filter fun S => SSet.stdSimplex.face S ≤ K
  refine le_antisymm ?_ (Finset.sup_le fun S hS => (Finset.mem_filter.mp hS).2)
  apply (SSet.Subcomplex.le_iff_contains_nonDegenerate _ _).mpr
  intro d x hx
  let S := (SSet.stdSimplex.nonDegenerateEquiv' x).val
  have hS : SSet.stdSimplex.face S = SSet.Subcomplex.ofSimplex x.val :=
    SSet.stdSimplex.face_nonDegenerateEquiv' x
  have hl : SSet.stdSimplex.face S ≤ K := by
    rw [hS]
    exact (SSet.Subcomplex.ofSimplex_le_iff x.val K).mpr hx
  have hm : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
  exact (Finset.le_sup (f := SSet.stdSimplex.face) hm) _ (hS ▸ SSet.Subcomplex.mem_ofSimplex_obj x.val)

/-- The subspace of the geometric simplex covered by the faces of a
simplicial subcomplex. -/
def simplexSubcomplexCoordinateSet {n : ℕ} (K : (Δ[n] : SSet.{0}).Subcomplex) :
    Set (StdSimplex ℝ (Fin (n+1))) :=
  (Finset.univ.filter fun S => SSet.stdSimplex.face S ≤ K).sup simplexCoordinateFace

/-- Realizing a subcomplex of a standard simplex gives a closed embedding
whose image is the union of its coordinate faces. -/
theorem simplexSubcomplexCoordinates_isClosedEmbedding {n : ℕ} (K : (Δ[n] : SSet.{0}).Subcomplex) :
    Topology.IsClosedEmbedding (simplexSubcomplexCoordinates K) ∧
      Set.range (simplexSubcomplexCoordinates K) = simplexSubcomplexCoordinateSet K := by
  have h := simplexFaceUnionCoordinates (Finset.univ.filter fun S => SSet.stdSimplex.face S ≤ K)
  rw [← simplexSubcomplex_eq_sup_faces K] at h
  exact h

/-- The canonical homeomorphism of a realized subcomplex onto its union of
coordinate faces. -/
def simplexSubcomplexCoordinatesHomeomorph {n : ℕ} (K : (Δ[n] : SSet.{0}).Subcomplex) :
    SSet.toTop.obj (K : SSet) ≃ₜ simplexSubcomplexCoordinateSet K :=
  TopCat.homeoOfIso (simplexCoordinatesIso (simplexSubcomplexCoordinates_isClosedEmbedding K))

@[simp]
theorem simplexSubcomplexCoordinatesHomeomorph_apply_coe {n : ℕ}
    (K : (Δ[n] : SSet.{0}).Subcomplex) (x : SSet.toTop.obj (K : SSet)) :
    (simplexSubcomplexCoordinatesHomeomorph K x : StdSimplex ℝ (Fin (n+1))) =
      simplexSubcomplexCoordinates K x := rfl

/-- The coordinate boundary consists of the points with a vanishing
barycentric coordinate. -/
def simplexCoordinateBoundary (n : ℕ) : Set (StdSimplex ℝ (Fin (n+1))) :=
  {x | ∃ i, x.weights i = 0}

/-- The canonical realization map of a simplex boundary is a closed embedding
whose image is the coordinate boundary. -/
theorem simplexBoundaryCoordinates (n : ℕ) :
    Topology.IsClosedEmbedding (simplexSubcomplexCoordinates (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex)) ∧
      Set.range (simplexSubcomplexCoordinates (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex)) =
        simplexCoordinateBoundary n := by
  let F : Finset (Finset (Fin (n+1))) := Finset.univ.image fun i : Fin (n+1) => {i}ᶜ
  have hK : F.sup SSet.stdSimplex.face = ∂Δ[n] := by
    rw [SSet.boundary_eq_iSup, Finset.sup_image, Finset.sup_eq_iSup]
    simp
  have hP : F.sup simplexCoordinateFace = simplexCoordinateBoundary n := by
    ext x
    rw [Finset.sup_image, Finset.sup_eq_iSup]
    simp only [Finset.mem_univ, iSup_pos, Set.iSup_eq_iUnion, Set.mem_iUnion]
    change (∃ i : Fin (n+1), x.weights.support ⊆ ({i}ᶜ : Finset _)) ↔ ∃ i, x.weights i = 0
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, not_ne_iff.mp (fun h => ?_)⟩
      simpa using hi (Finsupp.mem_support_iff.mpr h)
    · rintro ⟨i, hi⟩
      refine ⟨i, fun j hj => ?_⟩
      rw [Finset.mem_compl, Finset.mem_singleton]
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hj) hi
  rw [← hK, ← hP]
  exact simplexFaceUnionCoordinates F

/-- Geometric realization identifies the simplicial boundary with the
coordinate boundary through its actual inclusion in the standard simplex. -/
def simplexBoundaryCoordinatesHomeomorph (n : ℕ) :
    SSet.toTop.obj (∂Δ[n] : SSet.{0}) ≃ₜ simplexCoordinateBoundary n :=
  TopCat.homeoOfIso (simplexCoordinatesIso (simplexBoundaryCoordinates n))

@[simp]
theorem simplexBoundaryCoordinatesHomeomorph_apply_coe (n : ℕ)
    (x : SSet.toTop.obj (∂Δ[n] : SSet.{0})) :
    (simplexBoundaryCoordinatesHomeomorph n x : StdSimplex ℝ (Fin (n+1))) =
      simplexSubcomplexCoordinates (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex) x := rfl

end
end DaisyRips
