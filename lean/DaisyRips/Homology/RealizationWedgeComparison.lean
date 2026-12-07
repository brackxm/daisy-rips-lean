/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.RealizationUnionComparison
import DaisyRips.Homology.SimplicialWedgeHomology
import DaisyRips.Topology.PointedWedgeOpenCover

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open scoped Simplicial ContinuousMap

namespace DaisyRips

noncomputable section

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

/-- The distinguished point in the geometric realization of a pointed simplicial set. -/
def realizedSimplicialBasepoint {X : SSet.{0}} (p : (Δ[0] : SSet.{0}) ⟶ X) :
    SSet.toTop.obj X := SSet.toTop.map p default

private theorem pointedWedge_isPushout {X Y Z : TopCat.{0}} [Subsingleton Z]
    (f : Z ⟶ X) (g : Z ⟶ Y) (z : Z) :
    IsPushout f g
      (TopCat.ofHom (pointedWedgeLeft (f z) (g z)))
      (TopCat.ofHom (pointedWedgeRight (f z) (g z))) := by
  let p := f z
  let q := g z
  let L : X ⟶ TopCat.of (PointedWedge p q) := TopCat.ofHom (pointedWedgeLeft p q)
  let R : Y ⟶ TopCat.of (PointedWedge p q) := TopCat.ofHom (pointedWedgeRight p q)
  have w : f ≫ L = g ≫ R := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rw [Subsingleton.elim x z]
    exact pointedWedge_glue p q
  let desc (s : PushoutCocone f g) : TopCat.of (PointedWedge p q) ⟶ s.pt :=
    TopCat.ofHom (pointedWedgeDesc p q s.inl.hom s.inr.hom
      (congrArg (fun h : Z ⟶ s.pt => h z) s.condition))
  refine IsPushout.of_isColimit' ⟨w⟩ (PushoutCocone.IsColimit.mk w desc (fun _ => rfl) (fun _ => rfl) ?_)
  intro s m hL hR
  apply TopCat.hom_ext
  apply attachmentPushout_hom_ext (ContinuousMap.const Unit p) (ContinuousMap.const Unit q)
  · exact congrArg TopCat.Hom.hom (hL.trans (show L ≫ desc s = s.inl from rfl).symm)
  · exact congrArg TopCat.Hom.hom (hR.trans (show R ≫ desc s = s.inr from rfl).symm)

/-- Realization of the simplicial pushout over a vertex is the topological
pointed wedge of the two realizations. -/
def realizationWedgeIso {X Y : SSet.{0}} (p : (Δ[0] : SSet.{0}) ⟶ X) (q : (Δ[0] : SSet.{0}) ⟶ Y) :
    SSet.toTop.obj (simplicialWedge p q) ≅
      TopCat.of (PointedWedge (realizedSimplicialBasepoint p) (realizedSimplicialBasepoint q)) :=
  ((IsPushout.of_hasPushout p q).map SSet.toTop).isColimit.coconePointUniqueUpToIso
    (pointedWedge_isPushout (SSet.toTop.map p) (SSet.toTop.map q) default).isColimit

@[reassoc (attr := simp)]
theorem realizationWedgeIso_inl {X Y : SSet.{0}} (p : (Δ[0] : SSet.{0}) ⟶ X) (q : (Δ[0] : SSet.{0}) ⟶ Y) :
    SSet.toTop.map (pushout.inl p q) ≫ (realizationWedgeIso p q).hom =
      TopCat.ofHom (pointedWedgeLeft (realizedSimplicialBasepoint p) (realizedSimplicialBasepoint q)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    ((IsPushout.of_hasPushout p q).map SSet.toTop).isColimit
    (pointedWedge_isPushout (SSet.toTop.map p) (SSet.toTop.map q) default).isColimit WalkingSpan.left

@[reassoc (attr := simp)]
theorem realizationWedgeIso_inr {X Y : SSet.{0}} (p : (Δ[0] : SSet.{0}) ⟶ X) (q : (Δ[0] : SSet.{0}) ⟶ Y) :
    SSet.toTop.map (pushout.inr p q) ≫ (realizationWedgeIso p q).hom =
      TopCat.ofHom (pointedWedgeRight (realizedSimplicialBasepoint p) (realizedSimplicialBasepoint q)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    ((IsPushout.of_hasPushout p q).map SSet.toTop).isColimit
    (pointedWedge_isPushout (SSet.toTop.map p) (SSet.toTop.map q) default).isColimit WalkingSpan.right

/-- The realization of the glued vertex is the basepoint of the topological wedge. -/
theorem realizationWedgeIso_basepoint {X Y : SSet.{0}} (p : (Δ[0] : SSet.{0}) ⟶ X)
    (q : (Δ[0] : SSet.{0}) ⟶ Y) :
    (realizationWedgeIso p q).hom (realizedSimplicialBasepoint (p ≫ pushout.inl p q)) =
      pointedWedgePoint (realizedSimplicialBasepoint p) (realizedSimplicialBasepoint q) := by
  have h : SSet.toTop.map (p ≫ pushout.inl p q) ≫ (realizationWedgeIso p q).hom =
      SSet.toTop.map p ≫ TopCat.ofHom
        (pointedWedgeLeft (realizedSimplicialBasepoint p) (realizedSimplicialBasepoint q)) := by
    calc
      _ = (SSet.toTop.map p ≫ SSet.toTop.map (pushout.inl p q)) ≫ (realizationWedgeIso p q).hom :=
        congrArg (· ≫ (realizationWedgeIso p q).hom) (SSet.toTop.map_comp p (pushout.inl p q))
      _ = _ := (Category.assoc _ _ _).trans (congrArg (SSet.toTop.map p ≫ ·) (realizationWedgeIso_inl p q))
  exact congrArg (fun f => f (default : SSet.toTop.obj (Δ[0] : SSet.{0}))) h

/-- The canonical integral chain comparison for a pointed wedge follows from
the comparisons of its summands and stationary contractions at their vertices. -/
theorem realizationWedgeComparison_quasiIso {X Y : SSet.{0}}
    (p : (Δ[0] : SSet.{0}) ⟶ X) (q : (Δ[0] : SSet.{0}) ⟶ Y)
    [CompactSpace (SSet.toTop.obj X)] [CompactSpace (SSet.toTop.obj Y)]
    [T2Space (SSet.toTop.obj X)] [T2Space (SSet.toTop.obj Y)]
    (CX : PointedOpenContraction (realizedSimplicialBasepoint p))
    (CY : PointedOpenContraction (realizedSimplicialBasepoint q))
    (hX : QuasiIso (realizationSingularComparison ℤₘ X))
    (hY : QuasiIso (realizationSingularComparison ℤₘ Y)) :
    QuasiIso (realizationSingularComparison ℤₘ (simplicialWedge p q)) := by
  let a := realizedSimplicialBasepoint p
  let b := realizedSimplicialBasepoint q
  let W := TopCat.of (PointedWedge a b)
  let U : Set W := wedgeOpenLeft a b CY
  let V : Set W := wedgeOpenRight a b CX
  let C := wedgePointedOpenContraction a b CX CY
  let H₁ := (wedgeOpenLeftHomotopyEquiv a b CY).symm
  let H₂ := (wedgeOpenRightHomotopyEquiv a b CX).symm
  let H₀ : (SSet.toTop.obj (Δ[0] : SSet.{0})) ≃ₕ ↥(U ∩ V : Set W) :=
    { toFun := ContinuousMap.const _ ⟨pointedWedgePoint a b, C.mem_point⟩
      invFun := ContinuousMap.const _ default
      left_inv := by
        have : ContinuousMap.comp (ContinuousMap.const ↥(U ∩ V : Set W) (default : SSet.toTop.obj (Δ[0] : SSet.{0})))
            (ContinuousMap.const (SSet.toTop.obj (Δ[0] : SSet.{0})) (⟨pointedWedgePoint a b, C.mem_point⟩ : ↥(U ∩ V : Set W))) =
            ContinuousMap.id _ := Subsingleton.elim _ _
        rw [this]
      right_inv := ⟨C.contraction.symm⟩ }
  apply realizationPushoutComparison_quasiIso_of_openCover (IsPushout.of_hasPushout p q)
    (simplicialWedge_chainShortExact ℤₘ p q) (realizationWedgeIso p q) U V
    (wedgeOpenLeft_isOpen a b CY) (wedgeOpenRight_isOpen a b CX) (wedgeOpenCover a b CX CY)
    (TopCat.ofHom H₁.toFun) (TopCat.ofHom H₂.toFun) (TopCat.ofHom H₀.toFun)
  · rw [realizationWedgeIso_inl]
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact (pointedWedgeAxesHomeomorph a b).symm_apply_apply (pointedWedgeLeft a b x)
  · rw [realizationWedgeIso_inr]
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact (pointedWedgeAxesHomeomorph a b).symm_apply_apply (pointedWedgeRight a b x)
  · apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    rw [Subsingleton.elim z default]
    exact (realizationWedgeIso_basepoint p q).symm
  · exact hX
  · exact hY
  · exact realizationSimplexComparison_quasiIso ℤₘ 0
  · exact (singularChainHomotopyEquivOfHomotopyEquiv ℤₘ H₁).quasiIso_hom
  · exact (singularChainHomotopyEquivOfHomotopyEquiv ℤₘ H₂).quasiIso_hom
  · exact (singularChainHomotopyEquivOfHomotopyEquiv ℤₘ H₀).quasiIso_hom

end
end DaisyRips
