/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.RealizationWedgeComparison
import DaisyRips.Homology.RealizationBoundarySphere
import DaisyRips.Homology.SimplexBoundarySingularComparison
import DaisyRips.Homology.SimplicialBouquetHomology
import DaisyRips.Topology.SphereBouquetOpenNeighborhood
import DaisyRips.Topology.SpherePointFold

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open scoped Simplicial ContinuousMap

namespace DaisyRips

noncomputable section

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

private def sphereBasepointHomeomorph (d : ℕ) (x : EuclideanSphereModel d) :
    BasedHomeomorph x (euclideanSphereBasepoint d) := by
  let p := euclideanSphereBasepoint d
  let e := (ℝ ∙ (x.val - p.val))ᗮ.reflection
  have hx : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.prop
  have hp : ‖p.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.prop
  have hn := hx.trans hp.symm
  exact ⟨sphereLinearIsometryHomeomorph d e, Subtype.ext (Submodule.reflection_sub hn)⟩

/-- The homeomorphism from a realized boundary to the Euclidean sphere may
be chosen to carry any specified point to the canonical sphere point. -/
def realizationSimplexBoundaryBasedSphereHomeomorph (d : ℕ)
    (x : SSet.toTop.obj (∂Δ[d+1] : SSet.{0})) : BasedHomeomorph x (euclideanSphereBasepoint d) := by
  let e := realizationSimplexBoundarySphereHomeomorph d
  exact (⟨e, rfl⟩ : BasedHomeomorph x (e x)).trans (sphereBasepointHomeomorph d (e x))

/-- The canonical boundary comparison transported to the concrete Euclidean sphere. -/
def simplexBoundaryEuclideanChainComparison (d : ℕ) :
    (∂Δ[d+1] : SSet.{0}).chainComplex ℤₘ ⟶
      ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).obj (TopCat.of (EuclideanSphereModel d)) :=
  realizationSingularComparison ℤₘ (∂Δ[d+1] : SSet.{0}) ≫
    ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map
      (TopCat.isoOfHomeo (realizationSimplexBoundarySphereHomeomorph d)).hom

theorem simplexBoundaryEuclideanChainComparison_quasiIso (d : ℕ) :
    QuasiIso (simplexBoundaryEuclideanChainComparison d) := by
  unfold simplexBoundaryEuclideanChainComparison
  exact quasiIso_comp _ _ (hφ := realizationSimplexBoundaryComparison_quasiIso (d+1))

/-- Transport a stationary contraction of an open neighborhood along a
point-preserving homeomorphism. -/
def PointedOpenContraction.pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X} {q : Y} (e : BasedHomeomorph p q) (C : PointedOpenContraction q) :
    PointedOpenContraction p := by
  let U := e.toHomeomorph ⁻¹' C.carrier
  have hp : p ∈ U := by
    change e.toHomeomorph p ∈ C.carrier
    rw [e.map_point]
    exact C.mem_point
  let E : U ≃ₜ C.carrier := e.toHomeomorph.sets rfl
  have he : E ⟨p,hp⟩ = ⟨q,C.mem_point⟩ := Subtype.ext e.map_point
  refine ⟨U, C.isOpen.preimage e.toHomeomorph.continuous, hp, ?_, ?_⟩
  · refine { toFun := fun z => E.symm (C.contraction (z.1, E z.2))
             continuous_toFun := ?_
             map_zero_left := ?_
             map_one_left := ?_ }
    · exact E.symm.continuous.comp (C.contraction.continuous.comp
        (continuous_fst.prodMk (E.continuous.comp continuous_snd)))
    · intro z
      exact (congrArg E.symm (C.contraction.map_zero_left (E z))).trans (E.symm_apply_apply z)
    · intro z
      exact (congrArg E.symm (C.contraction.map_one_left (E z))).trans
        ((congrArg E.symm he.symm).trans (E.symm_apply_apply _))
  · intro t
    change E.symm (C.contraction (t,E ⟨p,hp⟩)) = _
    rw [he, C.stationary, ← he, Homeomorph.symm_apply_apply]

private def realizedBoundaryFourBasedSphereHomeomorph :
    BasedHomeomorph (realizedSimplicialBasepoint simplicialBoundaryFourPoint.{0}) (euclideanSphereBasepoint 3) :=
  realizationSimplexBoundaryBasedSphereHomeomorph 3 (realizedSimplicialBasepoint simplicialBoundaryFourPoint)

/-- The actual simplicial three-sphere bouquet realizes as the Euclidean
bouquet with the same number of summands, with the specified points matched. -/
def realizationThreeBouquetBasedHomeomorph : (n : ℕ) →
    BasedHomeomorph (realizedSimplicialBasepoint (simplicialThreeBouquetModel n).point)
      (sphereBouquetBasepoint 3 n) := fun n =>
  match n with
  | 0 => ⟨Homeomorph.homeomorphOfUnique (SSet.toTop.obj (Δ[0] : SSet.{0})) Unit,
      Subsingleton.elim (α := Unit) _ _⟩
  | n+1 =>
    let p := (simplicialThreeBouquetModel n).point
    let q := simplicialBoundaryFourPoint.{0}
    let e : BasedHomeomorph (realizedSimplicialBasepoint (p ≫ pushout.inl p q))
        (pointedWedgePoint (realizedSimplicialBasepoint p) (realizedSimplicialBasepoint q)) :=
      ⟨TopCat.homeoOfIso (realizationWedgeIso p q), realizationWedgeIso_basepoint p q⟩
    e.trans (basedWedgeCongr (realizationThreeBouquetBasedHomeomorph n) realizedBoundaryFourBasedSphereHomeomorph)

/-- In every degree, the adjunction unit gives the integral homology
comparison for the actual finite simplicial bouquet. -/
theorem realizationThreeBouquetComparison_quasiIso (n : ℕ) :
    QuasiIso (realizationSingularComparison ℤₘ (SimplicialThreeBouquet.{0} n)) := by
  induction n with
  | zero => exact realizationSimplexComparison_quasiIso ℤₘ 0
  | succ n ih =>
    let p := (simplicialThreeBouquetModel n).point
    let q := simplicialBoundaryFourPoint.{0}
    let e := realizationThreeBouquetBasedHomeomorph n
    let f := realizedBoundaryFourBasedSphereHomeomorph
    have : CompactSpace (SSet.toTop.obj (SimplicialThreeBouquet.{0} n)) := e.toHomeomorph.symm.compactSpace
    have : T2Space (SSet.toTop.obj (SimplicialThreeBouquet.{0} n)) := e.toHomeomorph.symm.t2Space
    have : CompactSpace (SSet.toTop.obj (∂Δ[4] : SSet.{0})) := f.toHomeomorph.symm.compactSpace
    have : T2Space (SSet.toTop.obj (∂Δ[4] : SSet.{0})) := f.toHomeomorph.symm.t2Space
    exact realizationWedgeComparison_quasiIso p q
      ((sphereBouquetPointedOpenContraction 3 n).pullback e)
      ((spherePointedOpenContraction 3).pullback f)
      ih (realizationSimplexBoundaryComparison_quasiIso 4)

/-- The canonical chain comparison, transported by the actual homeomorphism
to the Euclidean three-sphere bouquet with the same number of copies. -/
def simplicialThreeBouquetEuclideanChainComparison (n : ℕ) :
    (SimplicialThreeBouquet.{0} n).chainComplex ℤₘ ⟶
      ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).obj (TopCat.of (SphereBouquet 3 n)) :=
  realizationSingularComparison ℤₘ (SimplicialThreeBouquet.{0} n) ≫
    ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map
      (TopCat.isoOfHomeo (realizationThreeBouquetBasedHomeomorph n).toHomeomorph).hom

theorem simplicialThreeBouquetEuclideanChainComparison_quasiIso (n : ℕ) :
    QuasiIso (simplicialThreeBouquetEuclideanChainComparison n) := by
  unfold simplicialThreeBouquetEuclideanChainComparison
  exact quasiIso_comp _ _ (hφ := realizationThreeBouquetComparison_quasiIso n)

/-- The integral homology isomorphism induced by the comparison with the
Euclidean bouquet. -/
def simplicialThreeBouquetEuclideanHomologyIso (n k : ℕ) :
    (SimplicialThreeBouquet.{0} n).homology ℤₘ k ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).obj (TopCat.of (SphereBouquet 3 n)) := by
  let f := homologyMap (simplicialThreeBouquetEuclideanChainComparison n) k
  have hf : IsIso f := (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    ((simplicialThreeBouquetEuclideanChainComparison_quasiIso n).quasiIsoAt k)
  exact @asIso _ _ _ _ f hf

@[simp]
theorem simplicialThreeBouquetEuclideanHomologyIso_hom (n k : ℕ) :
    (simplicialThreeBouquetEuclideanHomologyIso n k).hom =
      homologyMap (simplicialThreeBouquetEuclideanChainComparison n) k := rfl

end
end DaisyRips
