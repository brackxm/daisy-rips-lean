/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SimplexSingularComparison
import DaisyRips.Homology.SingularHomologyBridge
import Mathlib.Algebra.Homology.AlternatingConst

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap

universe w v u

namespace DaisyRips

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- An actual contraction to a degree-zero complex gives an actual filler
for every positive-degree cycle map. No projectivity or additional filler
existence hypothesis is needed. -/
noncomputable def positiveCycleFillOfSingleZeroContraction
    {K : ChainComplex C ℕ} {A T : C}
    (e : _root_.HomotopyEquiv K ((ChainComplex.single₀ C).obj A))
    (n : ℕ) (hn : n≠0) (z : T ⟶ K.X n) (hz : z ≫ K.d n (n-1)=0) :
    {b : T ⟶ K.X (n+1) // b ≫ K.d (n+1) n=z} := by
  let H := e.homotopyHomInvId.symm
  refine ⟨z ≫ H.hom n (n+1),?_⟩
  have hmap : e.hom.f n=0 :=
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 A n hn).eq_of_tgt _ _
  have hp : (e.hom ≫ e.inv).f n=0 := by
    rw [HomologicalComplex.comp_f,hmap,CategoryTheory.Limits.zero_comp]
  have hc := congrArg (fun f : K.X n ⟶ K.X n=>z ≫ f) (H.comm n)
  rw [HomologicalComplex.id_f,dNext_nat K K n H.hom,
    Homotopy.prevD_chainComplex H.hom n,hp] at hc
  simpa only [Preadditive.comp_add,←Category.assoc,hz,
    CategoryTheory.Limits.zero_comp,CategoryTheory.Limits.comp_zero,
    zero_add,add_zero,Category.comp_id] using hc.symm

variable [HasCoproducts.{w} C]

/-- The actual singular chain complex of an actual contractible space is
chain homotopy equivalent to the actual point coefficient complex in degree
zero, using the library's actual point-chain contraction. -/
noncomputable def singularContractibleChainContraction (R : C) (X : TopCat.{w})
    [ContractibleSpace X] :
    _root_.HomotopyEquiv (((singularChainComplexFunctor C).obj R).obj X)
      ((ChainComplex.single₀ C).obj (∐ (fun _ : ULift.{w} Unit=>R))) := by
  let Y := ULift.{w} Unit
  have e : X ≃ₕ Y := (ContractibleSpace.hequiv_unit X).some.trans
    Homeomorph.ulift.symm.toHomotopyEquiv
  exact (singularChainHomotopyEquivOfHomotopyEquiv R e).trans
    ((_root_.HomotopyEquiv.ofIso
      (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace C R (TopCat.of Y))).trans
      (ChainComplex.alternatingConstHomotopyEquiv (∐ (fun _ : Y=>R))))

/-- The actual topological simplex has an actual singular-chain contraction.
This packages proved geometric homotopies, rather than a homology axiom. -/
noncomputable def singularSimplexChainContraction (R : C) (d : ℕ) :
    _root_.HomotopyEquiv
      (((singularChainComplexFunctor C).obj R).obj (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk d)))
      ((ChainComplex.single₀ C).obj (∐ (fun _ : ULift.{w} Unit=>R))) := by
  let : ContractibleSpace (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk d)) :=
    topologicalSimplex_contractible d
  exact singularContractibleChainContraction R (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk d))

/-- A positive cycle carried in an actual topological simplex has a chosen
actual boundary filler inside that same actual simplex's singular complex. -/
noncomputable def singularSimplexPositiveCycleFill (R : C) (d n : ℕ) (hn : n≠0)
    {T : C}
    (z : T ⟶ (((singularChainComplexFunctor C).obj R).obj
      (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk d))).X n)
    (hz : z ≫ (((singularChainComplexFunctor C).obj R).obj
      (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk d))).d n (n-1)=0) :
    {b : T ⟶ (((singularChainComplexFunctor C).obj R).obj
      (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk d))).X (n+1) //
      b ≫ (((singularChainComplexFunctor C).obj R).obj
        (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk d))).d (n+1) n=z} :=
  positiveCycleFillOfSingleZeroContraction (singularSimplexChainContraction R d) n hn z hz

/-- Postcomposing the chosen actual simplex filler along an actual singular
simplex fills the postcomposed cycle. The filler factors through that same
simplex's actual singular chain complex, retaining its geometric carrier. -/
theorem singularSimplexPositiveCycleFill_postcompose (R : C) (X : TopCat.{w})
    (d n : ℕ) (hn : n≠0)
    (σ : SimplexCategory.toTop.{w}.obj (SimplexCategory.mk d) ⟶ X) {T : C}
    (z : T ⟶ (((singularChainComplexFunctor C).obj R).obj
      (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk d))).X n)
    (hz : z ≫ (((singularChainComplexFunctor C).obj R).obj
      (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk d))).d n (n-1)=0) :
    ((singularSimplexPositiveCycleFill R d n hn z hz).val ≫
      (((singularChainComplexFunctor C).obj R).map σ).f (n+1)) ≫
        (((singularChainComplexFunctor C).obj R).obj X).d (n+1) n=
      z ≫ (((singularChainComplexFunctor C).obj R).map σ).f n := by
  rw [Category.assoc,(((singularChainComplexFunctor C).obj R).map σ).comm (n+1) n,
    ←Category.assoc,(singularSimplexPositiveCycleFill R d n hn z hz).property]

end DaisyRips
