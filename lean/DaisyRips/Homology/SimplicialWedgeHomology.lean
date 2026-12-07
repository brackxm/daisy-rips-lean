/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SmallSingularChains
import DaisyRips.Homology.RelativeNormalization
import DaisyRips.Homology.SimplexAcyclic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial

universe w v u

namespace DaisyRips

/-- The actual pointed simplicial wedge is the actual pushout over the
standard point, for the two specified vertex maps. -/
noncomputable def simplicialWedge {X Y : SSet.{w}}
    (p : (Δ[0] : SSet) ⟶ X) (q : (Δ[0] : SSet) ⟶ Y) : SSet.{w} :=
  pushout p q

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

/-- Actual free simplicial chains preserve the actual pointed pushout. -/
theorem simplicialWedge_chainPushout {X Y : SSet.{w}}
    (p : (Δ[0] : SSet) ⟶ X) (q : (Δ[0] : SSet) ⟶ Y) :
    IsPushout (SSet.chainComplexMap p R) (SSet.chainComplexMap q R)
      (SSet.chainComplexMap (pushout.inl p q) R)
      (SSet.chainComplexMap (pushout.inr p q) R) := by
  let : PreservesColimitsOfShape WalkingSpan ((SSet.chainComplexFunctor C).obj R) :=
    simplicialChains_preservePushouts R
  exact (IsPushout.of_hasPushout p q).map ((SSet.chainComplexFunctor C).obj R)

/-- The genuine chain sequence C(point) → C(X)⊞C(Y) → C(X∨Y). -/
noncomputable abbrev simplicialWedge_chainShortComplex {X Y : SSet.{w}}
    (p : (Δ[0] : SSet) ⟶ X) (q : (Δ[0] : SSet) ⟶ Y) :
    ShortComplex (ChainComplex C ℕ) :=
  (simplicialWedge_chainPushout R p q).shortComplex

theorem simplicialWedge_chainShortExact {X Y : SSet.{w}}
    (p : (Δ[0] : SSet) ⟶ X) (q : (Δ[0] : SSet) ⟶ Y) :
    (simplicialWedge_chainShortComplex R p q).ShortExact where
  exact := (simplicialWedge_chainPushout R p q).exact_shortComplex
  mono_f := by
    let : Mono p := SSet.stdSimplex.isTerminalObj₀.mono_from p
    let f := SSet.chainComplexMap p R
    have hf : Mono f := simplicialChainMap_mono R p
    exact @mono_of_mono_fac (ChainComplex C ℕ) _ _ _ _
      biprod.fst (simplicialWedge_chainShortComplex R p q).f f hf (by
        simp [simplicialWedge_chainShortComplex,CommSq.shortComplex,f])
  epi_g := (simplicialWedge_chainPushout R p q).epi_shortComplex_g

/-- The actual pointed simplicial pushout has additive ordinary homology
in degrees at least two, by its genuine chain long exact sequence. -/
noncomputable def simplicialWedgeHomologyIso {X Y : SSet.{w}}
    (p : (Δ[0] : SSet) ⟶ X) (q : (Δ[0] : SSet) ⟶ Y) (k : ℕ) (hk : 2≤k) :
    (simplicialWedge p q).homology R k ≅ X.homology R k ⊞ Y.homology R k := by
  let S := simplicialWedge_chainShortComplex R p q
  have hS : S.ShortExact := simplicialWedge_chainShortExact R p q
  have hn : IsZero (S.X₁.homology k) := simplexHomology_isZero R 0 k (by omega)
  have hm : IsZero (S.X₁.homology (k-1)) := simplexHomology_isZero R 0 (k-1) (by omega)
  let g := HomologicalComplex.homologyMap S.g k
  let : Mono g := (hS.homology_exact₂ k).mono_g (hn.eq_of_src _ 0)
  let : Epi g := (hS.homology_exact₃ k (k-1) (by
    change (k-1)+1=k
    omega)).epi_f (hm.eq_of_tgt _ 0)
  let : IsIso g := isIso_of_mono_of_epi g
  let F := HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) k
  let : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryProducts F
  exact (asIso g).symm ≪≫ F.mapBiprod _ _

end DaisyRips
