/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homeomorph.Lemmas

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap

universe w v u

namespace DaisyRips

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

/-- An actual continuous homotopy equivalence induces an actual chain
homotopy equivalence on the library's singular chain complexes. -/
noncomputable def singularChainHomotopyEquivOfHomotopyEquiv
    (R : C) {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) :
    _root_.HomotopyEquiv
      (((singularChainComplexFunctor C).obj R).obj (TopCat.of X))
      (((singularChainComplexFunctor C).obj R).obj (TopCat.of Y)) where
  hom := ((singularChainComplexFunctor C).obj R).map (TopCat.ofHom e.toFun)
  inv := ((singularChainComplexFunctor C).obj R).map (TopCat.ofHom e.invFun)
  homotopyHomInvId := by
    let H : TopCat.Homotopy (TopCat.ofHom (e.invFun.comp e.toFun))
        (TopCat.ofHom (ContinuousMap.id X)) := e.left_inv.some
    have h := H.singularChainComplexFunctorObjMap R
    rw [TopCat.ofHom_comp,TopCat.ofHom_id] at h
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] at h
    exact h
  homotopyInvHomId := by
    let H : TopCat.Homotopy (TopCat.ofHom (e.toFun.comp e.invFun))
        (TopCat.ofHom (ContinuousMap.id Y)) := e.right_inv.some
    have h := H.singularChainComplexFunctorObjMap R
    rw [TopCat.ofHom_comp,TopCat.ofHom_id] at h
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] at h
    exact h

variable [CategoryWithHomology C]

/-- Homology transport uses the genuine singular functor and the chain
homotopies above; it assumes no sphere or wedge homology computation. -/
noncomputable def singularHomologyIsoOfHomotopyEquiv
    (R : C) (n : ℕ) {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) :
    (((singularHomologyFunctor C n).obj R).obj (TopCat.of X)) ≅
      (((singularHomologyFunctor C n).obj R).obj (TopCat.of Y)) :=
  (singularChainHomotopyEquivOfHomotopyEquiv R e).toHomologyIso n

/-- Positive singular homology of a contractible space is zero, with arbitrary
coefficients satisfying the library's structural category assumptions. The
point is lifted to the same space universe before applying the functor. -/
theorem isZero_singularHomology_of_contractible
    (R : C) (n : ℕ) (X : Type w) [TopologicalSpace X] [ContractibleSpace X]
    (hn : n≠0) :
    IsZero (((singularHomologyFunctor C n).obj R).obj (TopCat.of X)) := by
  let Y := ULift.{w} Unit
  have e : X ≃ₕ Y := (ContractibleSpace.hequiv_unit X).some.trans
    (Homeomorph.ulift.symm.toHomotopyEquiv)
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    C n R (TopCat.of Y) hn).of_iso (singularHomologyIsoOfHomotopyEquiv R n e)

/-- For a path-connected space, the actual singular H0 augmentation is an
isomorphism onto the coefficient object. -/
noncomputable def singularHomologyZeroIsoOfPathConnected
    (R : C) (X : Type w) [TopologicalSpace X] [PathConnectedSpace X] :
    (((singularHomologyFunctor C 0).obj R).obj (TopCat.of X)) ≅ R :=
  asIso ((TopCat.of X).singularHomology₀ε R)

end DaisyRips
