/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open scoped Simplicial

universe w v u

namespace DaisyRips

/-- Actual singular simplices whose entire image lies in the specified subset.
This is a subcomplex of the genuine singular simplicial set, without an
openness assumption. -/
noncomputable def singularSubset (X : TopCat.{w}) (U : Set X) : (TopCat.toSSet.obj X).Subcomplex where
  obj n := {s | ∀ t, (show SimplexCategory.toTop.obj n.unop ⟶ X from s.down).hom t ∈ U}
  map f _s hs t := hs ((SimplexCategory.toTop.map f.unop) t)

@[simp] theorem singularSubset_mem (X : TopCat.{w}) (U : Set X)
    (n : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.obj X).obj n) :
    s ∈ (singularSubset X U).obj n ↔ ∀ t, (show SimplexCategory.toTop.obj n.unop ⟶ X from s.down).hom t ∈ U := Iff.rfl

theorem singularSubset_mono (X : TopCat.{w}) {U V : Set X} (h : U ⊆ V) :
    singularSubset X U ≤ singularSubset X V := fun _ _ hs t => h (hs t)

@[simp] theorem singularSubset_inter (X : TopCat.{w}) (U V : Set X) :
    singularSubset X (U ∩ V) = singularSubset X U ⊓ singularSubset X V := by
  ext n s
  exact forall_and

@[simp] theorem singularSubset_univ (X : TopCat.{w}) :
    singularSubset X Set.univ = ⊤ := by
  ext n s
  simp [singularSubset]

/-- The genuine small singular simplices subordinate to a two-set cover.
The disjunction is outside the universal quantifier: the image must fit
inside ONE cover member, not merely inside the union. -/
noncomputable def smallSingularSubset (X : TopCat.{w}) (U V : Set X) : (TopCat.toSSet.obj X).Subcomplex :=
  singularSubset X U ⊔ singularSubset X V

@[simp] theorem smallSingularSubset_mem (X : TopCat.{w}) (U V : Set X)
    (n : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.obj X).obj n) :
    s ∈ (smallSingularSubset X U V).obj n ↔
      (∀ t, (show SimplexCategory.toTop.obj n.unop ⟶ X from s.down).hom t ∈ U) ∨ (∀ t, (show SimplexCategory.toTop.obj n.unop ⟶ X from s.down).hom t ∈ V) := Iff.rfl

theorem smallSingularSubset_le_union (X : TopCat.{w}) (U V : Set X) :
    smallSingularSubset X U V ≤ singularSubset X (U ∪ V) := by
  apply sup_le
  · exact singularSubset_mono X Set.subset_union_left
  · exact singularSubset_mono X Set.subset_union_right

/-- Singular simplices in a subset are exactly singular simplices of that
subset with its subspace topology. This is an ACTUAL simplicial isomorphism. -/
noncomputable def singularSubsetIso (X : TopCat.{w}) (U : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ≅ (singularSubset X U : SSet.{w}) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun s =>
        ⟨(TopCat.toSSet.map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)))).app n s,
          fun t => ((show SimplexCategory.toTop.obj n.unop ⟶ TopCat.of U from s.down).hom t).property⟩
      invFun := fun s => ULift.up (TopCat.ofHom
        (⟨fun t => ⟨(show SimplexCategory.toTop.obj n.unop ⟶ X from s.val.down).hom t,
          s.property t⟩,
          Continuous.subtype_mk
            (show Continuous (show SimplexCategory.toTop.obj n.unop ⟶ X from s.val.down).hom
              from (show SimplexCategory.toTop.obj n.unop ⟶ X from s.val.down).hom.continuous) _⟩))
      left_inv := by
        intro s
        apply ULift.ext
        apply TopCat.hom_ext
        ext t
        rfl
      right_inv := by
        intro s
        apply Subtype.ext
        apply ULift.ext
        apply TopCat.hom_ext
        ext t
        rfl }) (by intro n m f; ext s; rfl)

section Chains

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  (R : C)

/-- Simplicial chains preserve pushouts. This is proved degreewise from the
actual free-coproduct chains, rather than assuming an excision theorem. -/
theorem simplicialChains_preservePushouts :
    PreservesColimitsOfShape WalkingSpan ((SSet.chainComplexFunctor C).obj R) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingSpan
    ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (op ⦋n⦌) ⋙ sigmaConst.obj R)
  infer_instance

/-- The actual chains of a union of simplicial subcomplexes are the pushout
of their chains over the chains of their intersection. -/
theorem subcomplexUnion_chainPushout {X : SSet.{w}} (A B : X.Subcomplex) :
    IsPushout
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)) R)
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) R)
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)) R)
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) R) := by
  let : PreservesColimitsOfShape WalkingSpan ((SSet.chainComplexFunctor C).obj R) :=
    simplicialChains_preservePushouts R
  have sq : SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  exact sq.isPushout.map ((SSet.chainComplexFunctor C).obj R)

/-- The isomorphism identifies the subcomplex chains with ACTUAL singular
chains of the subset equipped with its subspace topology. -/
noncomputable def singularSubsetChainIso (X : TopCat.{w}) (U : Set X) :
    (((singularChainComplexFunctor C).obj R).obj (TopCat.of U)) ≅
      (singularSubset X U : SSet).chainComplex R :=
  ((SSet.chainComplexFunctor C).obj R).mapIso (singularSubsetIso X U)

/-- These are the actual free singular chains subordinate to the cover. -/
noncomputable abbrev smallSingularChainComplex (X : TopCat.{w}) (U V : Set X) :
    ChainComplex C ℕ := (smallSingularSubset X U V : SSet).chainComplex R

/-- The canonical inclusion into the actual singular chain complex. This
definition makes no quasi-isomorphism claim. -/
noncomputable def smallSingularToAll (X : TopCat.{w}) (U V : Set X) :
    smallSingularChainComplex R X U V ⟶ ((singularChainComplexFunctor C).obj R).obj X :=
  SSet.chainComplexMap (smallSingularSubset X U V).ι R

end Chains

section AbelianChains

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

theorem smallSingularToAll_mono (X : TopCat.{w}) (U V : Set X) :
    Mono (smallSingularToAll R X U V) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  change Mono ((sigmaConst.obj R).map ((smallSingularSubset X U V).ι.app (op ⦋n⦌)))
  infer_instance

/-- The short chain sequence has maps (i,-j) and (k,l); its terminal object
is the ACTUAL union subcomplex's chain complex. -/
noncomputable abbrev subcomplexUnion_chainShortComplex {X : SSet.{w}} (A B : X.Subcomplex) :
    ShortComplex (ChainComplex C ℕ) :=
  (subcomplexUnion_chainPushout R A B).shortComplex

theorem subcomplexUnion_chainShortExact {X : SSet.{w}} (A B : X.Subcomplex) :
    (subcomplexUnion_chainShortComplex R A B).ShortExact where
  exact := (subcomplexUnion_chainPushout R A B).exact_shortComplex
  mono_f := by
    let f := SSet.chainComplexMap
      (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)) R
    have hf : Mono f := by
      apply HomologicalComplex.mono_of_mono_f
      intro n
      change Mono ((sigmaConst.obj R).map
        ((SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)).app (op ⦋n⦌)))
      infer_instance
    exact @mono_of_mono_fac (ChainComplex C ℕ) _ _ _ _
      biprod.fst (subcomplexUnion_chainShortComplex R A B).f f hf (by
        simp [subcomplexUnion_chainShortComplex, CommSq.shortComplex, f])
  epi_g := (subcomplexUnion_chainPushout R A B).epi_shortComplex_g

/-- A genuine short exact chain sequence for small singular chains. Its
identification with ALL singular chains is deliberately a separate theorem
still requiring the subdivision/excision argument. -/
noncomputable abbrev smallSingular_chainShortComplex (X : TopCat.{w}) (U V : Set X) :
    ShortComplex (ChainComplex C ℕ) :=
  subcomplexUnion_chainShortComplex R (singularSubset X U) (singularSubset X V)

theorem smallSingular_chainShortExact (X : TopCat.{w}) (U V : Set X) :
    (smallSingular_chainShortComplex R X U V).ShortExact :=
  subcomplexUnion_chainShortExact R (singularSubset X U) (singularSubset X V)

noncomputable def smallSingularIntersectionChainIso (X : TopCat.{w}) (U V : Set X) :
    (((singularChainComplexFunctor C).obj R).obj (TopCat.of ↥(U ∩ V : Set X))) ≅
      (smallSingular_chainShortComplex R X U V).X₁ := by
  change (((singularChainComplexFunctor C).obj R).obj (TopCat.of ↥(U ∩ V : Set X))) ≅
    ((singularSubset X U ⊓ singularSubset X V : (TopCat.toSSet.obj X).Subcomplex) : SSet).chainComplex R
  simpa only [singularSubset_inter] using singularSubsetChainIso R X (U ∩ V)

noncomputable def smallSingularCoverMiddleIso (X : TopCat.{w}) (U V : Set X) :
    (((singularChainComplexFunctor C).obj R).obj (TopCat.of U)) ⊞
      (((singularChainComplexFunctor C).obj R).obj (TopCat.of V)) ≅
      (smallSingular_chainShortComplex R X U V).X₂ :=
  biprod.mapIso (singularSubsetChainIso R X U) (singularSubsetChainIso R X V)

noncomputable def smallSingularCoverTerminalIso (X : TopCat.{w}) (U V : Set X) :
    smallSingularChainComplex R X U V ≅ (smallSingular_chainShortComplex R X U V).X₃ :=
  Iso.refl _

/-- The concrete cover sequence with genuine singular-chain terms
C(U∩V) → C(U)⊞C(V) → C_small(X;U,V). -/
noncomputable def smallSingularCoverChainSequence (X : TopCat.{w}) (U V : Set X) :
    ShortComplex (ChainComplex C ℕ) where
  X₁ := ((singularChainComplexFunctor C).obj R).obj (TopCat.of ↥(U ∩ V : Set X))
  X₂ := (((singularChainComplexFunctor C).obj R).obj (TopCat.of U)) ⊞
    (((singularChainComplexFunctor C).obj R).obj (TopCat.of V))
  X₃ := smallSingularChainComplex R X U V
  f := (smallSingularIntersectionChainIso R X U V).hom ≫
    (smallSingular_chainShortComplex R X U V).f ≫ (smallSingularCoverMiddleIso R X U V).inv
  g := (smallSingularCoverMiddleIso R X U V).hom ≫
    (smallSingular_chainShortComplex R X U V).g ≫ (smallSingularCoverTerminalIso R X U V).inv
  zero := by
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc]
    rw [← Category.assoc (smallSingular_chainShortComplex R X U V).f
      (smallSingular_chainShortComplex R X U V).g (smallSingularCoverTerminalIso R X U V).inv,
      (smallSingular_chainShortComplex R X U V).zero]
    simp only [zero_comp, comp_zero]

noncomputable def smallSingularCoverChainSequenceIso (X : TopCat.{w}) (U V : Set X) :
    smallSingularCoverChainSequence R X U V ≅ smallSingular_chainShortComplex R X U V :=
  ShortComplex.isoMk (smallSingularIntersectionChainIso R X U V)
    (smallSingularCoverMiddleIso R X U V) (smallSingularCoverTerminalIso R X U V)
    (by simp only [smallSingularCoverChainSequence, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (by simp only [smallSingularCoverChainSequence, Category.assoc, Iso.inv_hom_id, Category.comp_id])

theorem smallSingularCoverChainSequence_shortExact (X : TopCat.{w}) (U V : Set X) :
    (smallSingularCoverChainSequence R X U V).ShortExact :=
  ShortComplex.shortExact_of_iso (smallSingularCoverChainSequenceIso R X U V).symm
    (smallSingular_chainShortExact R X U V)

/-- The homology of the middle chain term is the biproduct of the genuine
singular homology objects of the two subspaces. -/
noncomputable def smallSingularCoverMiddleHomologyIso (X : TopCat.{w}) (U V : Set X)
    (n : ℕ) :
    (smallSingularCoverChainSequence R X U V).X₂.homology n ≅
      (((singularHomologyFunctor C n).obj R).obj (TopCat.of U)) ⊞
        (((singularHomologyFunctor C n).obj R).obj (TopCat.of V)) :=
  by
    let F := HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n
    letI : PreservesBinaryBiproducts F :=
      preservesBinaryBiproducts_of_preservesBinaryProducts F
    exact F.mapBiprod _ _

/-- The connecting morphism has GENUINE singular homology of U∩V as its
target. The source is the homology of actual small singular chains. -/
noncomputable def smallSingularCoverConnecting (X : TopCat.{w}) (U V : Set X)
    (n m : ℕ) (h : m + 1 = n) :
    (smallSingularChainComplex R X U V).homology n ⟶
      (((singularHomologyFunctor C m).obj R).obj (TopCat.of ↥(U ∩ V : Set X))) :=
  (smallSingularCoverChainSequence_shortExact R X U V).δ n m (by simpa using h)

@[reassoc (attr := simp)]
theorem smallSingularCoverConnecting_comp (X : TopCat.{w}) (U V : Set X)
    (n m : ℕ) (h : m + 1 = n) :
    smallSingularCoverConnecting R X U V n m h ≫
      HomologicalComplex.homologyMap (smallSingularCoverChainSequence R X U V).f m = 0 :=
  (smallSingularCoverChainSequence_shortExact R X U V).δ_comp n m (by simpa using h)

@[reassoc (attr := simp)]
theorem comp_smallSingularCoverConnecting (X : TopCat.{w}) (U V : Set X)
    (n m : ℕ) (h : m + 1 = n) :
    HomologicalComplex.homologyMap (smallSingularCoverChainSequence R X U V).g n ≫
      smallSingularCoverConnecting R X U V n m h = 0 :=
  (smallSingularCoverChainSequence_shortExact R X U V).comp_δ n m (by simpa using h)

/-- Exactness at genuine singular homology of the intersection. -/
theorem smallSingularCover_exactAtIntersection (X : TopCat.{w}) (U V : Set X)
    (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (smallSingularCoverConnecting R X U V n m h)
      (HomologicalComplex.homologyMap (smallSingularCoverChainSequence R X U V).f m)
      (smallSingularCoverConnecting_comp R X U V n m h)).Exact :=
  (smallSingularCoverChainSequence_shortExact R X U V).homology_exact₁ n m h

/-- Exactness at the homology of ACTUAL small singular chains. -/
theorem smallSingularCover_exactAtSmall (X : TopCat.{w}) (U V : Set X)
    (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (smallSingularCoverChainSequence R X U V).g n)
      (smallSingularCoverConnecting R X U V n m h)
      (comp_smallSingularCoverConnecting R X U V n m h)).Exact :=
  (smallSingularCoverChainSequence_shortExact R X U V).homology_exact₃ n m h

/-- Exactness at the middle homology of the genuine short exact cover
sequence. No statement that small chains compute all singular homology is
used in applying the library's long-exact-sequence theorem. -/
theorem smallSingularCover_homologyExact (X : TopCat.{w}) (U V : Set X) (n : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (smallSingularCoverChainSequence R X U V).f n)
      (HomologicalComplex.homologyMap (smallSingularCoverChainSequence R X U V).g n)
      (by simp [← HomologicalComplex.homologyMap_comp])).Exact :=
  (smallSingularCoverChainSequence_shortExact R X U V).homology_exact₂ n

end AbelianChains

end DaisyRips
