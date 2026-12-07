/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SubdivisionHomotopy

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe w v u

namespace DaisyRips

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  (R : C) (X : TopCat.{w}) (U V : Set X)

noncomputable def smallSubsetSpaceInclusion (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

noncomputable def subsetIntoSmallSingular (A : Set X)
    (hA : singularSubset X A ≤ smallSingularSubset X U V) :
    TopCat.toSSet.obj (TopCat.of A) ⟶ (smallSingularSubset X U V : SSet.{w}) :=
  (singularSubsetIso X A).hom ≫ SSet.Subcomplex.homOfLE hA

theorem subsetIntoSmallSingular_comp (A : Set X)
    (hA : singularSubset X A ≤ smallSingularSubset X U V) :
    subsetIntoSmallSingular X U V A hA ≫ (smallSingularSubset X U V).ι =
      TopCat.toSSet.map (smallSubsetSpaceInclusion X A) := by
  ext n s
  rfl

noncomputable def subsetIntoSmallChains (A : Set X)
    (hA : singularSubset X A ≤ smallSingularSubset X U V) :
    subdivisionSingularChains R (TopCat.of A) ⟶ smallSingularChainComplex R X U V :=
  SSet.chainComplexMap (subsetIntoSmallSingular X U V A hA) R

noncomputable abbrev smallSubdivisionInclusion :
    smallSingularChainComplex R X U V ⟶ subdivisionSingularChains R X :=
  smallSingularToAll R X U V

theorem subsetIntoSmallChains_comp (A : Set X)
    (hA : singularSubset X A ≤ smallSingularSubset X U V) :
    subsetIntoSmallChains R X U V A hA ≫ smallSubdivisionInclusion R X U V =
      subdivisionSingularMap R (smallSubsetSpaceInclusion X A) := by
  change ((SSet.chainComplexFunctor C).obj R).map (subsetIntoSmallSingular X U V A hA) ≫
    ((SSet.chainComplexFunctor C).obj R).map (smallSingularSubset X U V).ι = _
  rw [←Functor.map_comp, subsetIntoSmallSingular_comp]

theorem subsetIntoSmallChains_f_comp (A : Set X)
    (hA : singularSubset X A ≤ smallSingularSubset X U V) (n : ℕ) :
    (subsetIntoSmallChains R X U V A hA).f n ≫ (smallSubdivisionInclusion R X U V).f n =
      (subdivisionSingularMap R (smallSubsetSpaceInclusion X A)).f n := by
  exact congrArg (fun f => f.f n) (subsetIntoSmallChains_comp R X U V A hA)

theorem smallSubdivisionInclusion_f_mono (n : ℕ) :
    Mono ((smallSubdivisionInclusion R X U V).f n) := by
  change Mono ((sigmaConst.obj R).map
    ((smallSingularSubset X U V).ι.app (Opposite.op (SimplexCategory.mk n))))
  infer_instance

/-- Every actual small simplex is carried by one actual subspace U or V,
with a genuine continuous factorization of its original singular map. -/
noncomputable def smallSimplexCarrier (n : ℕ)
    (s : (smallSingularSubset X U V : SSet.{w}).obj (Opposite.op (SimplexCategory.mk n))) :
    {a : Σ A : Set X, (SimplexCategory.toTop.{w}.obj (SimplexCategory.mk n) ⟶ TopCat.of A) //
      singularSubset X a.1 ≤ smallSingularSubset X U V ∧
        a.2 ≫ smallSubsetSpaceInclusion X a.1 = s.val.down} := by
  classical
  have h := (smallSingularSubset_mem X U V _ s.val).mp s.property
  by_cases hU : ∀ t, s.val.down.hom t ∈ U
  · exact ⟨⟨U, TopCat.ofHom ⟨fun t => ⟨s.val.down.hom t, hU t⟩,
      s.val.down.hom.continuous.subtype_mk _⟩⟩, le_sup_left, rfl⟩
  · have hV : ∀ t, s.val.down.hom t ∈ V := h.resolve_left hU
    exact ⟨⟨V, TopCat.ofHom ⟨fun t => ⟨s.val.down.hom t, hV t⟩,
      s.val.down.hom.continuous.subtype_mk _⟩⟩, le_sup_right, rfl⟩

/-- Restrict an actual target-natural degree map by genuine continuous
factorization of each small simplex through one cover subspace. -/
noncomputable def restrictSmallNaturalDegree (n m : ℕ)
    (Q : ∀ Y : TopCat.{w}, (subdivisionSingularChains R Y).X n ⟶
      (subdivisionSingularChains R Y).X m) :
    (smallSingularChainComplex R X U V).X n ⟶ (smallSingularChainComplex R X U V).X m :=
  Sigma.desc (fun s =>
    let a := smallSimplexCarrier X U V n s
    (TopCat.toSSet.obj (TopCat.of a.val.1)).ιChainComplex (ULift.up a.val.2) ≫
      Q (TopCat.of a.val.1) ≫ (subsetIntoSmallChains R X U V a.val.1 a.property.1).f m)

theorem ι_restrictSmallNaturalDegree (n m : ℕ)
    (Q : ∀ Y : TopCat.{w}, (subdivisionSingularChains R Y).X n ⟶
      (subdivisionSingularChains R Y).X m)
    (s : (smallSingularSubset X U V : SSet.{w}).obj (Opposite.op (SimplexCategory.mk n))) :
    (smallSingularSubset X U V : SSet.{w}).ιChainComplex s ≫
        restrictSmallNaturalDegree R X U V n m Q =
      let a := smallSimplexCarrier X U V n s
      (TopCat.toSSet.obj (TopCat.of a.val.1)).ιChainComplex (ULift.up a.val.2) ≫
        Q (TopCat.of a.val.1) ≫ (subsetIntoSmallChains R X U V a.val.1 a.property.1).f m :=
  Sigma.ι_comp_desc _ _

/-- The restriction genuinely factors the original natural degree map
through the ACTUAL small-chain inclusion. -/
theorem restrictSmallNaturalDegree_comp (n m : ℕ)
    (Q : ∀ Y : TopCat.{w}, (subdivisionSingularChains R Y).X n ⟶
      (subdivisionSingularChains R Y).X m)
    (hQ : ∀ {Y Z : TopCat.{w}} (f : Y ⟶ Z),
      Q Y ≫ (subdivisionSingularMap R f).f m = (subdivisionSingularMap R f).f n ≫ Q Z) :
    restrictSmallNaturalDegree R X U V n m Q ≫ (smallSubdivisionInclusion R X U V).f m =
      (smallSubdivisionInclusion R X U V).f n ≫ Q X := by
  apply SSet.chainComplex_hom_ext
  intro s
  let a := smallSimplexCarrier X U V n s
  let A := a.val.1
  let σ : SimplexCategory.toTop.{w}.obj (SimplexCategory.mk n) ⟶ TopCat.of A := a.val.2
  let j := subsetIntoSmallChains R X U V A a.property.1
  let t : (TopCat.toSSet.obj (TopCat.of A)).obj (Opposite.op (SimplexCategory.mk n)) := ULift.up σ
  have hσ : (TopCat.toSSet.map (smallSubsetSpaceInclusion X A)).app
      (Opposite.op (SimplexCategory.mk n)) t = s.val := by
    apply ULift.ext
    exact a.property.2
  have hgen : (TopCat.toSSet.obj (TopCat.of A)).ιChainComplex t ≫
      (subdivisionSingularMap R (smallSubsetSpaceInclusion X A)).f n =
      (TopCat.toSSet.obj X).ιChainComplex s.val := by
    change _ ≫ (SSet.chainComplexMap (TopCat.toSSet.map (smallSubsetSpaceInclusion X A)) R).f n = _
    rw [SSet.ι_chainComplexMap_f, hσ]
  have hsmall : (smallSingularSubset X U V : SSet.{w}).ιChainComplex s ≫
      (smallSubdivisionInclusion R X U V).f n = (TopCat.toSSet.obj X).ιChainComplex s.val := by
    change _ ≫ (SSet.chainComplexMap (smallSingularSubset X U V).ι R).f n = _
    rw [SSet.ι_chainComplexMap_f]
    rfl
  rw [←Category.assoc, ι_restrictSmallNaturalDegree]
  change ((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex (ULift.up σ) ≫ Q (TopCat.of A) ≫
      j.f m) ≫ (smallSubdivisionInclusion R X U V).f m = _
  simp only [Category.assoc]
  rw [subsetIntoSmallChains_f_comp, hQ]
  change (TopCat.toSSet.obj (TopCat.of A)).ιChainComplex t ≫
      (subdivisionSingularMap R (smallSubsetSpaceInclusion X A)).f n ≫ Q X = _
  rw [←Category.assoc, hgen]
  rw [←Category.assoc, hsmall]

noncomputable def smallSignedSubdivisionDegree (n : ℕ) :
    (smallSingularChainComplex R X U V).X n ⟶ (smallSingularChainComplex R X U V).X n :=
  restrictSmallNaturalDegree R X U V n n (fun Y => signedSubdivisionDegree R Y n)

theorem smallSignedSubdivisionDegree_comp (n : ℕ) :
    smallSignedSubdivisionDegree R X U V n ≫ (smallSubdivisionInclusion R X U V).f n =
      (smallSubdivisionInclusion R X U V).f n ≫ signedSubdivisionDegree R X n :=
  restrictSmallNaturalDegree_comp R X U V n n _
    (fun {_ _} f => signedSubdivisionDegree_naturality R _ f n)

noncomputable def smallSubdivisionHomotopyDegree (n : ℕ) :
    (smallSingularChainComplex R X U V).X n ⟶ (smallSingularChainComplex R X U V).X (n+1) :=
  restrictSmallNaturalDegree R X U V n (n+1) (fun Y => subdivisionHomotopyDegree R n Y)

theorem smallSubdivisionHomotopyDegree_comp (n : ℕ) :
    smallSubdivisionHomotopyDegree R X U V n ≫ (smallSubdivisionInclusion R X U V).f (n+1) =
      (smallSubdivisionInclusion R X U V).f n ≫ subdivisionHomotopyDegree R n X :=
  restrictSmallNaturalDegree_comp R X U V n (n+1) _
    (fun {_ _} f => subdivisionHomotopyDegree_naturality R n f)

theorem smallSignedSubdivisionDegree_boundary (n : ℕ) :
    smallSignedSubdivisionDegree R X U V (n+1) ≫
        (smallSingularChainComplex R X U V).d (n+1) n =
      (smallSingularChainComplex R X U V).d (n+1) n ≫ smallSignedSubdivisionDegree R X U V n := by
  let I := smallSubdivisionInclusion R X U V
  let : Mono (I.f n) := smallSubdivisionInclusion_f_mono R X U V n
  apply (cancel_mono (I.f n)).1
  simp only [Category.assoc]
  rw [←I.comm (n+1) n, ←Category.assoc, smallSignedSubdivisionDegree_comp,
    Category.assoc, signedSubdivisionDegree_boundary]
  rw [smallSignedSubdivisionDegree_comp, ←Category.assoc, I.comm (n+1) n, Category.assoc]

/-- ACTUAL subdivision on genuine small singular chains, without requiring
openness or a cover assumption. -/
noncomputable def smallSignedSubdivisionChainMap :
    smallSingularChainComplex R X U V ⟶ smallSingularChainComplex R X U V where
  f := smallSignedSubdivisionDegree R X U V
  comm' i j hij := by
    have hi : i = j+1 := by change j+1=i at hij; omega
    subst i
    exact smallSignedSubdivisionDegree_boundary R X U V j

theorem smallSignedSubdivisionChainMap_comp :
    smallSignedSubdivisionChainMap R X U V ≫ smallSubdivisionInclusion R X U V =
      smallSubdivisionInclusion R X U V ≫ signedSubdivisionChainMap R X := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact smallSignedSubdivisionDegree_comp R X U V n

theorem smallSignedSubdivisionDegree_zero : smallSignedSubdivisionDegree R X U V 0 = 𝟙 _ := by
  let : Mono ((smallSubdivisionInclusion R X U V).f 0) := smallSubdivisionInclusion_f_mono R X U V 0
  apply (cancel_mono ((smallSubdivisionInclusion R X U V).f 0)).1
  rw [smallSignedSubdivisionDegree_comp, signedSubdivisionDegree_zero,
    Category.comp_id, Category.id_comp]

theorem smallSubdivisionHomotopyDegree_zero : smallSubdivisionHomotopyDegree R X U V 0 = 0 := by
  let : Mono ((smallSubdivisionInclusion R X U V).f 1) := smallSubdivisionInclusion_f_mono R X U V 1
  apply (cancel_mono ((smallSubdivisionInclusion R X U V).f 1)).1
  rw [smallSubdivisionHomotopyDegree_comp, subdivisionHomotopyDegree_zero, comp_zero, zero_comp]

theorem smallSubdivisionHomotopyDegree_equation (n : ℕ) :
    smallSignedSubdivisionDegree R X U V (n+1) =
      (smallSingularChainComplex R X U V).d (n+1) n ≫ smallSubdivisionHomotopyDegree R X U V n +
        smallSubdivisionHomotopyDegree R X U V (n+1) ≫
          (smallSingularChainComplex R X U V).d (n+2) (n+1) + 𝟙 _ := by
  let I := smallSubdivisionInclusion R X U V
  let : Mono (I.f (n+1)) := smallSubdivisionInclusion_f_mono R X U V (n+1)
  have hprev : ((smallSingularChainComplex R X U V).d (n+1) n ≫
      smallSubdivisionHomotopyDegree R X U V n) ≫ I.f (n+1) =
      (I.f (n+1) ≫ (subdivisionSingularChains R X).d (n+1) n) ≫
        subdivisionHomotopyDegree R n X := by
    rw [Category.assoc, smallSubdivisionHomotopyDegree_comp, ←Category.assoc, I.comm (n+1) n]
  have hnext : (smallSubdivisionHomotopyDegree R X U V (n+1) ≫
      (smallSingularChainComplex R X U V).d (n+2) (n+1)) ≫ I.f (n+1) =
      (I.f (n+1) ≫ subdivisionHomotopyDegree R (n+1) X) ≫
        (subdivisionSingularChains R X).d (n+2) (n+1) := by
    rw [Category.assoc, ←I.comm (n+2) (n+1), ←Category.assoc, smallSubdivisionHomotopyDegree_comp]
  apply (cancel_mono (I.f (n+1))).1
  rw [Preadditive.add_comp, Preadditive.add_comp, Category.id_comp,
    smallSignedSubdivisionDegree_comp, hprev, hnext]
  have h := congrArg (fun f => I.f (n+1) ≫ f) (subdivisionHomotopyDegree_equation R n X)
  simpa only [Preadditive.comp_add, Category.assoc, Category.comp_id] using h

/-- ACTUAL restricted chain homotopy on the ACTUAL small-chain complex. -/
noncomputable def smallSignedSubdivisionHomotopy :
    _root_.Homotopy (smallSignedSubdivisionChainMap R X U V)
      (𝟙 (smallSingularChainComplex R X U V)) :=
  homotopyOfSubdivisionDegreeEquations (smallSignedSubdivisionChainMap R X U V)
    (smallSubdivisionHomotopyDegree R X U V) (smallSubdivisionHomotopyDegree_zero R X U V)
    (smallSignedSubdivisionDegree_zero R X U V) (smallSubdivisionHomotopyDegree_equation R X U V)

end DaisyRips
