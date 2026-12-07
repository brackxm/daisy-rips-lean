/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.AbstractComplexRelativeComparison
import DaisyRips.Homology.RelativeNormalization

open AlgebraicTopology CategoryTheory HomologicalComplex
open scoped Classical Simplicial

namespace DaisyRips

noncomputable section

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

/-- The normalization and finite realization comparisons identify genuine
normalized simplicial homology with integral singular homology. -/
def abstractComplexNormalizedHomologyIso {V : Type} [Finite V] [DecidableEq V]
    {n : ℕ} (K : AbstractSimplicialComplex V) (e : V ↪ Fin (n + 1)) (k : ℕ) :
    ((abstractComplexSubcomplex K e : SSet.{0}).normalizedChainComplex ℤₘ).homology k ≅
      integralSingularHomology k (geometricRealization K) := by
  let x := (abstractComplexSubcomplex K e : SSet.{0}).fromNormalizedChainComplex ℤₘ
  haveI : IsIso (homologyMap x k) := by
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    infer_instance
  exact asIso (homologyMap x k) ≪≫ abstractComplexSingularHomologyIso K e k

variable {V W : Type} [Finite V] [Finite W] [DecidableEq V] [DecidableEq W]
variable {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
variable (f : V ↪ W) (hf : ∀ s : Finset V, s ∈ K → s.image f ∈ L)

/-- The normalized comparison respects the homology map of an embedding. -/
theorem abstractComplexNormalizedHomologyIso_embedding_naturality {n : ℕ}
    (e : W ↪ Fin (n + 1)) (k : ℕ) :
    homologyMap (SSet.normalizedChainComplexMap
      (SSet.Subcomplex.homOfLE (abstractComplexSubcomplex_le_of_embedding f hf e)) ℤₘ) k ≫
        (abstractComplexNormalizedHomologyIso L e k).hom =
      (abstractComplexNormalizedHomologyIso K (f.trans e) k).hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj ℤₘ).map
          (TopCat.ofHom (realizationMap f hf)) := by
  let X : SSet.{0} := abstractComplexSubcomplex K (f.trans e)
  let Y : SSet.{0} := abstractComplexSubcomplex L e
  let j : X ⟶ Y := SSet.Subcomplex.homOfLE (abstractComplexSubcomplex_le_of_embedding f hf e)
  let s := ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map
    (TopCat.ofHom (realizationMap f hf))
  have h₁ : SSet.normalizedChainComplexMap j ℤₘ ≫ Y.fromNormalizedChainComplex ℤₘ =
      X.fromNormalizedChainComplex ℤₘ ≫ SSet.chainComplexMap j ℤₘ :=
    normalizedMap_fromNormalized _ _
  have h₂ : SSet.chainComplexMap j ℤₘ ≫ abstractComplexSingularComparison L e =
      abstractComplexSingularComparison K (f.trans e) ≫ s :=
    abstractComplexSingularComparison_embedding_naturality f hf e
  simp only [abstractComplexNormalizedHomologyIso, Iso.trans_hom, asIso_hom,
    abstractComplexSingularHomologyIso_hom]
  change homologyMap (SSet.normalizedChainComplexMap j ℤₘ) k ≫
      (homologyMap (Y.fromNormalizedChainComplex ℤₘ) k ≫
        homologyMap (abstractComplexSingularComparison L e) k) =
    (homologyMap (X.fromNormalizedChainComplex ℤₘ) k ≫
        homologyMap (abstractComplexSingularComparison K (f.trans e)) k) ≫ homologyMap s k
  rw [← Category.assoc, ← homologyMap_comp, h₁, homologyMap_comp, Category.assoc,
    ← homologyMap_comp, h₂, homologyMap_comp, Category.assoc]
end
end DaisyRips
