/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.RealizationFaceNeighborhood
import DaisyRips.Homology.RealizationUnionComparison

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity HomologicalComplex
open scoped Simplicial ContinuousMap

namespace DaisyRips

noncomputable section

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

private abbrev FaceFamily (n : ℕ) := Finset (Finset (Fin (n+1)))

private def faceUnionHomeomorph {n : ℕ} (F : FaceFamily n)
    {K : (Δ[n] : SSet.{0}).Subcomplex} (h : F.sup SSet.stdSimplex.face = K) :
    SSet.toTop.obj (K : SSet) ≃ₜ ↥(F.sup simplexCoordinateFace : Set (StdSimplex ℝ (Fin (n+1)))) :=
  let e := simplexFaceUnionCoordinates F
  let e' : Topology.IsClosedEmbedding (simplexSubcomplexCoordinates K) ∧
      Set.range (simplexSubcomplexCoordinates K) = F.sup simplexCoordinateFace := h ▸ e
  e'.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr e'.2)

private def faceNeighborhoodEquiv {n : ℕ} (F H : FaceFamily n)
    {K L : (Δ[n] : SSet.{0}).Subcomplex}
    (hK : F.sup SSet.stdSimplex.face = K) (hL : H.sup SSet.stdSimplex.face = L)
    (hFH : F.sup simplexCoordinateFace ⊆ H.sup simplexCoordinateFace)
    (U : Set (SSet.toTop.obj (L : SSet)))
    (hU : ∀ x, x ∈ U ↔ (faceUnionHomeomorph H hL x).val ∈ simplexFaceUnionNeighborhood F) :
    SSet.toTop.obj (K : SSet) ≃ₕ U :=
  (faceUnionHomeomorph F hK).toHomotopyEquiv.trans
    ((simplexFaceUnionNeighborhoodHomotopyEquiv F H hFH).trans
      ((faceUnionHomeomorph H hL).subtype hU).symm.toHomotopyEquiv)

private theorem faceNeighborhoodEquiv_natural {n : ℕ} (F H : FaceFamily n)
    {K L : (Δ[n] : SSet.{0}).Subcomplex}
    (hK : F.sup SSet.stdSimplex.face = K) (hL : H.sup SSet.stdSimplex.face = L)
    (hFH : F.sup simplexCoordinateFace ⊆ H.sup simplexCoordinateFace)
    (U : Set (SSet.toTop.obj (L : SSet)))
    (hU : ∀ x, x ∈ U ↔ (faceUnionHomeomorph H hL x).val ∈ simplexFaceUnionNeighborhood F)
    (hKL : K ≤ L) :
    TopCat.ofHom (faceNeighborhoodEquiv F H hK hL hFH U hU).toFun ≫ smallSubsetSpaceInclusion _ U =
      SSet.toTop.map (SSet.Subcomplex.homOfLE hKL) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  let e := faceUnionHomeomorph H hL
  apply e.injective
  apply Subtype.ext
  let eU : U ≃ₜ {z : ↥(H.sup simplexCoordinateFace : Set (StdSimplex ℝ (Fin (n+1)))) //
      z.val ∈ simplexFaceUnionNeighborhood F} := e.subtype hU
  let y := simplexFaceUnionNeighborhoodHomotopyEquiv F H hFH (faceUnionHomeomorph F hK x)
  change (e (eU.symm y).val).val = (e (SSet.toTop.map (SSet.Subcomplex.homOfLE hKL) x)).val
  calc
    _ = (eU (eU.symm y)).val.val := rfl
    _ = y.val.val := congrArg (fun z => z.val.val) (eU.apply_symm_apply y)
    _ = simplexSubcomplexCoordinates K x := rfl
    _ = _ := (congrArg (fun f : SSet.toTop.obj (K : SSet) ⟶
      TopCat.of (StdSimplex ℝ (Fin (n+1))) => f x) (simplexSubcomplexCoordinates_comp hKL)).symm

private theorem comparison_quasiIso_of_iso {X Y : SSet.{0}} (e : X ≅ Y)
    (hX : QuasiIso (realizationSingularComparison ℤₘ X)) :
    QuasiIso (realizationSingularComparison ℤₘ Y) := by
  have h := realizationSingularComparison_naturality ℤₘ e.hom
  rw [← quasiIso_iff_comp_left (SSet.chainComplexMap e.hom ℤₘ), h]
  exact quasiIso_comp _ _ (hφ := hX)

private theorem comparison_bot_quasiIso {n : ℕ} :
    QuasiIso (realizationSingularComparison ℤₘ ((⊥ : (Δ[n] : SSet.{0}).Subcomplex) : SSet)) := by
  let X := ((⊥ : (Δ[n] : SSet.{0}).Subcomplex) : SSet)
  let Y := SSet.toTop.obj X
  have h := simplexFaceUnionCoordinates (n := n) ∅
  rw [Finset.sup_empty, Finset.sup_empty] at h
  have hY : IsEmpty Y := ⟨fun x =>
    (Set.eq_empty_iff_forall_notMem.mp h.2) (simplexSubcomplexCoordinates (n := n) ⊥ x)
      (Set.mem_range_self x)⟩
  have : IsIso (sSetTopAdj.unit.app X) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    refine ⟨fun x => x.prop.elim, fun z => ?_⟩
    let σ : SimplexCategory.toTop.obj d.unop ⟶ Y := z.down
    exact (hY.false (σ (ULift.up (StdSimplex.single 0)))).elim
  change QuasiIso (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map (sSetTopAdj.unit.app X))
  infer_instance

private theorem comparison_face_quasiIso {n : ℕ} (S : Finset (Fin (n+1))) :
    QuasiIso (realizationSingularComparison ℤₘ (SSet.stdSimplex.face S : SSet.{0})) := by
  by_cases hS : S.Nonempty
  · let m := S.card - 1
    let e := S.orderIsoOfFin (show S.card = m+1 by dsimp [m]; have := Finset.card_pos.mpr hS; omega)
    let E : (Δ[m] : SSet.{0}) ≅ (SSet.stdSimplex.face S : SSet.{0}) :=
      SSet.stdSimplex.isoOfRepresentableBy (SSet.stdSimplex.faceRepresentableBy S m e)
    exact comparison_quasiIso_of_iso E (realizationSimplexComparison_quasiIso ℤₘ m)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, SSet.stdSimplex.face_empty]
    exact comparison_bot_quasiIso

private theorem comparison_add_face_quasiIso {n : ℕ} (S : Finset (Fin (n+1))) (G : FaceFamily n)
    (hG : QuasiIso (realizationSingularComparison ℤₘ (G.sup SSet.stdSimplex.face).toSSet))
    (hJ : QuasiIso (realizationSingularComparison ℤₘ ((G.image (S ∩ ·)).sup SSet.stdSimplex.face).toSSet)) :
    QuasiIso (realizationSingularComparison ℤₘ ((insert S G).sup SSet.stdSimplex.face).toSSet) := by
  let A : (Δ[n] : SSet.{0}).Subcomplex := SSet.stdSimplex.face S
  let B : (Δ[n] : SSet.{0}).Subcomplex := G.sup SSet.stdSimplex.face
  let J := G.image (S ∩ ·)
  let H := insert S G
  have hA : ({S} : FaceFamily n).sup SSet.stdSimplex.face = A := Finset.sup_singleton
  have hK : H.sup SSet.stdSimplex.face = A ⊔ B := Finset.sup_insert
  have hI : J.sup SSet.stdSimplex.face = A ⊓ B := (simplexFace_inf_faceUnion S G).symm
  have hPH : H.sup simplexCoordinateFace =
      ({S} : FaceFamily n).sup simplexCoordinateFace ∪ G.sup simplexCoordinateFace := by
    rw [show H = insert S G from rfl, Finset.sup_insert, Finset.sup_singleton]
  have haP : ({S} : FaceFamily n).sup simplexCoordinateFace ⊆ H.sup simplexCoordinateFace :=
    hPH ▸ Set.subset_union_left
  have hbP : G.sup simplexCoordinateFace ⊆ H.sup simplexCoordinateFace := hPH ▸ Set.subset_union_right
  have hiP : J.sup simplexCoordinateFace ⊆ H.sup simplexCoordinateFace := by
    refine Finset.sup_le ?_
    intro T ht
    obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp ht
    exact (show simplexCoordinateFace (S ∩ T') ⊆ ({S} : FaceFamily n).sup simplexCoordinateFace by
      rw [Finset.sup_singleton, ← simplexCoordinateFace_inter]
      exact Set.inter_subset_left).trans haP
  let e := faceUnionHomeomorph H hK
  let Y := SSet.toTop.obj ((A ⊔ B : (Δ[n] : SSet.{0}).Subcomplex) : SSet)
  let U : Set Y := (fun x => (e x).val) ⁻¹' simplexFaceUnionNeighborhood ({S} : FaceFamily n)
  let V : Set Y := (fun x => (e x).val) ⁻¹' simplexFaceUnionNeighborhood G
  have he : Continuous (fun x => (e x).val) := continuous_subtype_val.comp e.continuous
  have hu : IsOpen U := (simplexFaceUnionNeighborhood_isOpen _).preimage he
  have hv : IsOpen V := (simplexFaceUnionNeighborhood_isOpen _).preimage he
  have hc : U ∪ V = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx := le_of_eq hPH (e x).prop
    exact hx.elim (fun h => Or.inl (simplexCoordinateUnion_subset_neighborhood _ h))
      (fun h => Or.inr (simplexCoordinateUnion_subset_neighborhood _ h))
  have huv (x : Y) : x ∈ U ∩ V ↔ (e x).val ∈ simplexFaceUnionNeighborhood J := by
    change (e x).val ∈ (simplexFaceUnionNeighborhood ({S} : FaceFamily n) ∩
      simplexFaceUnionNeighborhood G) ↔ _
    rw [simplexFaceUnionNeighborhood_inter]
    have hp : ((({S} : FaceFamily n) ×ˢ G).image fun p => p.1 ∩ p.2) = J := by
      ext T
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_singleton]
      aesop
    rw [hp]
  let ea := faceNeighborhoodEquiv ({S} : FaceFamily n) H hA hK haP U (fun _ => Iff.rfl)
  let eb := faceNeighborhoodEquiv G H rfl hK hbP V (fun _ => Iff.rfl)
  let ei := faceNeighborhoodEquiv J H hI hK hiP (U ∩ V) huv
  rw [hK]
  apply realizationUnionComparison_quasiIso_of_openCover A B U V hu hv hc
    (TopCat.ofHom ea.toFun) (TopCat.ofHom eb.toFun) (TopCat.ofHom ei.toFun)
  · exact faceNeighborhoodEquiv_natural _ _ hA hK haP U (fun _ => Iff.rfl) le_sup_left
  · exact faceNeighborhoodEquiv_natural _ _ rfl hK hbP V (fun _ => Iff.rfl) le_sup_right
  · exact faceNeighborhoodEquiv_natural _ _ hI hK hiP (U ∩ V) huv (inf_le_left.trans le_sup_left)
  · exact comparison_face_quasiIso S
  · exact hG
  · rw [← hI]
    exact hJ
  · exact (singularChainHomotopyEquivOfHomotopyEquiv ℤₘ ea).quasiIso_hom
  · exact (singularChainHomotopyEquivOfHomotopyEquiv ℤₘ eb).quasiIso_hom
  · exact (singularChainHomotopyEquivOfHomotopyEquiv ℤₘ ei).quasiIso_hom

/-- The actual realization comparison is an integral quasi-isomorphism for
any finite union of faces of a standard simplex. -/
theorem realizationFaceUnionComparison_quasiIso {n : ℕ} (F : Finset (Finset (Fin (n+1)))) :
    QuasiIso (realizationSingularComparison ℤₘ (F.sup SSet.stdSimplex.face).toSSet) := by
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    by_cases hF : F.Nonempty
    · obtain ⟨S, hS⟩ := hF
      let G := F.erase S
      have hG : G.card < k := hcard ▸ Finset.card_erase_lt_of_mem hS
      have hJ : (G.image (S ∩ ·)).card < k := Finset.card_image_le.trans_lt hG
      rw [← F.insert_erase hS]
      exact comparison_add_face_quasiIso S G (ih _ hG G rfl) (ih _ hJ _ rfl)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sup_empty]
      exact comparison_bot_quasiIso

/-- In particular, the canonical comparison applies to all subcomplexes of
standard simplices, including their boundaries in every dimension. -/
theorem realizationSimplexSubcomplexComparison_quasiIso {n : ℕ} (K : (Δ[n] : SSet.{0}).Subcomplex) :
    QuasiIso (realizationSingularComparison ℤₘ (K : SSet)) := by
  rw [simplexSubcomplex_eq_sup_faces K]
  exact realizationFaceUnionComparison_quasiIso _

/-- The canonical integral chain comparison for the simplex boundary. -/
theorem realizationSimplexBoundaryComparison_quasiIso (n : ℕ) :
    QuasiIso (realizationSingularComparison ℤₘ (∂Δ[n] : SSet.{0})) :=
  realizationSimplexSubcomplexComparison_quasiIso (∂Δ[n])

/-- The homology isomorphism induced by the canonical comparison for a simplex boundary. -/
def realizationSimplexBoundaryComparisonHomologyIso (n k : ℕ) :
    (∂Δ[n] : SSet.{0}).homology ℤₘ k ≅
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).obj (SSet.toTop.obj (∂Δ[n] : SSet.{0}))) := by
  change ((∂Δ[n] : SSet.{0}).chainComplex ℤₘ).homology k ≅
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).obj
      (SSet.toTop.obj (∂Δ[n] : SSet.{0})))).homology k
  let f := homologyMap (realizationSingularComparison ℤₘ (∂Δ[n] : SSet.{0})) k
  have hf : IsIso f := (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    ((realizationSimplexBoundaryComparison_quasiIso n).quasiIsoAt k)
  exact @asIso _ _ _ _ f hf

@[simp]
theorem realizationSimplexBoundaryComparisonHomologyIso_hom (n k : ℕ) :
    (realizationSimplexBoundaryComparisonHomologyIso n k).hom =
      homologyMap (realizationSingularComparison ℤₘ (∂Δ[n] : SSet.{0})) k := rfl

end
end DaisyRips
