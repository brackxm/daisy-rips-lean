/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SimplexBoundarySingularComparison
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.ContinuousMap.Sigma

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity HomologicalComplex
open scoped Simplicial

namespace DaisyRips

noncomputable section

universe w v u

/-- The singular simplicial set of a topological disjoint union is the coproduct
of the singular simplicial sets of the summands. In each degree, a singular
simplex lies in a unique summand because its domain is connected and nonempty. -/
def singularSigmaCofanIsColimit {ι : Type w} (X : ι → TopCat.{w}) :
    IsColimit (TopCat.toSSet.mapCocone (TopCat.sigmaCofan X)) := by
  refine evaluationJointlyReflectsColimits _ fun d => ?_
  let F := TopCat.toSSet ⋙ (evaluation _ _).obj d
  change IsColimit (F.mapCocone (TopCat.sigmaCofan X))
  refine (isColimitMapCoconeCofanMkEquiv F X (TopCat.sigmaι X)).symm ?_
  apply Classical.choice
  rw [Cofan.nonempty_isColimit_iff_bijective_fromSigma]
  let P := StdSimplex ℝ (Fin (d.unop.len + 1))
  let : ContractibleSpace P := finiteStdSimplex_contractible d.unop.len
  let Y := TopCat.of (Σ i, X i)
  let e : (Σ i, (TopCat.toSSet.obj (X i)).obj d) ≃ (TopCat.toSSet.obj Y).obj d :=
    (Equiv.sigmaCongrRight fun i => (X i).toSSetObjEquiv d).trans
      ((ContinuousMap.sigmaCodHomeomorph P (fun i => (X i : Type w))).symm.toEquiv.trans
        (Y.toSSetObjEquiv d).symm)
  have he (p : Σ i, (TopCat.toSSet.obj (X i)).obj d) :
      (TopCat.toSSet.map (TopCat.sigmaι X p.1)).app d p.2 = e p := by
    apply (Y.toSSetObjEquiv d).injective
    change Y.toSSetObjEquiv d ((TopCat.toSSet.map (TopCat.sigmaι X p.1)).app d p.2) =
      Y.toSSetObjEquiv d ((Y.toSSetObjEquiv d).symm
        ((ContinuousMap.sigmaMk p.1).comp ((X p.1).toSSetObjEquiv d p.2)))
    rw [Equiv.apply_symm_apply]
    apply ContinuousMap.ext
    intro x
    rfl
  change Function.Bijective (fun p : Σ i, (TopCat.toSSet.obj (X i)).obj d =>
    (TopCat.toSSet.map (TopCat.sigmaι X p.1)).app d p.2)
  simpa only [he] using e.bijective

private theorem singularSet_preservesCoproducts (ι : Type w) :
    PreservesColimitsOfShape (Discrete ι) TopCat.toSSet.{w} := by
  let (X : ι → TopCat.{w}) : PreservesColimit (Discrete.functor X) TopCat.toSSet.{w} :=
    preservesColimit_of_preserves_colimit_cocone (TopCat.sigmaCofanIsColimit X)
      (singularSigmaCofanIsColimit X)
  exact preservesColimitsOfShape_of_discrete _

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

private theorem simplicialChains_preserveCoproducts (ι : Type w) (R : C) :
    PreservesColimitsOfShape (Discrete ι) ((SSet.chainComplexFunctor C).obj R) := by
  apply preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape (Discrete ι)
    ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (Opposite.op ⦋n⦌) ⋙ sigmaConst.obj R)
  infer_instance

/-- The canonical simplicial-to-singular comparison is a quasi-isomorphism
on a finite coproduct whenever it is one on each summand. -/
theorem realizationCoproductComparison_quasiIso {ι : Type w} [Finite ι] (R : C)
    (X : ι → SSet.{w})
    (hX : ∀ i, QuasiIso (realizationSingularComparison R (X i))) :
    QuasiIso (realizationSingularComparison R (∐ X)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let F := (SSet.chainComplexFunctor C).obj R
  let H := homologyFunctor C (ComplexShape.down ℕ) n
  let A := F ⋙ H
  let B := SSet.toTop ⋙ TopCat.toSSet ⋙ F ⋙ H
  let η : A ⟶ B := Functor.whiskerRight sSetTopAdj.unit (F ⋙ H)
  let : PreservesColimitsOfShape (Discrete ι) TopCat.toSSet.{w} := singularSet_preservesCoproducts ι
  let : PreservesColimitsOfShape (Discrete ι) F := simplicialChains_preserveCoproducts ι R
  change IsIso (η.app (∐ X))
  let (i : ι) : IsIso (η.app (X i)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((hX i).quasiIsoAt n)
  have h : sigmaComparison A X ≫ η.app (∐ X) =
      Limits.Sigma.map (fun i => η.app (X i)) ≫ sigmaComparison B X := by
    apply Limits.Sigma.hom_ext
    intro i
    simp only [ι_comp_sigmaComparison_assoc, Limits.Sigma.ι_map_assoc,
      ι_comp_sigmaComparison]
    exact η.naturality (Limits.Sigma.ι X i)
  have : IsIso (sigmaComparison A X ≫ η.app (∐ X)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left (sigmaComparison A X) _

/-- A finite family of standard simplices has canonical realization comparison. -/
theorem realizationSimplexCoproductComparison_quasiIso {ι : Type w} [Finite ι] (R : C)
    (dim : ι → ℕ) :
    QuasiIso (realizationSingularComparison R (∐ fun i => (Δ[dim i] : SSet.{w}))) :=
  realizationCoproductComparison_quasiIso R _ fun i => realizationSimplexComparison_quasiIso R (dim i)

/-- The same comparison holds with integral coefficients for a finite family
of standard simplex boundaries, including the empty boundary of `Δ[0]`. -/
theorem realizationBoundaryCoproductComparison_quasiIso {ι : Type} [Finite ι] (dim : ι → ℕ) :
    QuasiIso (realizationSingularComparison (ModuleCat.of ℤ ℤ)
      (∐ fun i => (∂Δ[dim i] : SSet.{0}))) :=
  realizationCoproductComparison_quasiIso _ _ fun i => realizationSimplexBoundaryComparison_quasiIso (dim i)

end
end DaisyRips
