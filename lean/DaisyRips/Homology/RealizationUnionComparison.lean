/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SimplexSingularComparison
import DaisyRips.Homology.SmallSingularComparison
import Mathlib.Algebra.Homology.HomologySequenceLemmas

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex

namespace DaisyRips

noncomputable section

local notation "ℤₘ" => ModuleCat.of ℤ ℤ

private theorem quasiIso_biprod_map {A B C D : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    {f : A ⟶ C} {g : B ⟶ D} (hf : QuasiIso f) (hg : QuasiIso g) :
    QuasiIso (biprod.map f g) := by
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_⟩
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
  have : IsIso (F.map f) := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hf.quasiIsoAt n)
  have : IsIso (F.map g) := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hg.quasiIsoAt n)
  have h : F.map (biprod.map f g) ≫ (F.mapBiprod C D).hom =
      (F.mapBiprod A B).hom ≫ biprod.map (F.map f) (F.map g) := by
    apply biprod.hom_ext <;>
      simp only [Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst, biprod.lift_snd,
        biprod.map_fst, biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
        ← F.map_comp, biprod.map_fst, biprod.map_snd]
  change IsIso (F.map (biprod.map f g))
  have : IsIso (F.map (biprod.map f g) ≫ (F.mapBiprod C D).hom) := by
    rw [h]
    change IsIso ((F.mapBiprod A B).hom ≫ (biprod.mapIso (asIso (F.map f)) (asIso (F.map g))).hom)
    infer_instance
  exact IsIso.of_isIso_comp_right _ (F.mapBiprod C D).hom

private def realizationComparisonToSubset (X : SSet.{0}) {Y : TopCat.{0}} {U : Set Y}
    (f : SSet.toTop.obj X ⟶ TopCat.of U) : X ⟶ singularSubset Y U :=
  sSetTopAdj.homEquiv X (TopCat.of U) f ≫ (singularSubsetIso Y U).hom

@[reassoc]
private theorem realizationComparisonToSubset_ι (X : SSet.{0}) {Y : TopCat.{0}} {U : Set Y}
    (f : SSet.toTop.obj X ⟶ TopCat.of U) :
    realizationComparisonToSubset X f ≫ (singularSubset Y U).ι =
      sSetTopAdj.homEquiv X Y (f ≫ smallSubsetSpaceInclusion Y U) := by
  rw [realizationComparisonToSubset, Category.assoc, Adjunction.homEquiv_naturality_right]
  rfl

private theorem realizationComparisonToSubset_quasiIso (X : SSet.{0}) {Y : TopCat.{0}} {U : Set Y}
    (f : SSet.toTop.obj X ⟶ TopCat.of U)
    (hX : QuasiIso (realizationSingularComparison ℤₘ X))
    (hf : QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map f)) :
    QuasiIso (SSet.chainComplexMap (realizationComparisonToSubset X f) ℤₘ) := by
  let F := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ
  change QuasiIso (F.map (realizationComparisonToSubset X f))
  rw [realizationComparisonToSubset, Adjunction.homEquiv_unit, F.map_comp, F.map_comp]
  change QuasiIso (realizationSingularComparison ℤₘ X ≫
    ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map f ≫
      (F.mapIso (singularSubsetIso Y U)).hom)
  have hIso : QuasiIso ((F.mapIso (singularSubsetIso Y U)).hom) := inferInstance
  exact quasiIso_comp _ _ (hφ := hX) (hφ' := quasiIso_comp _ _ (hφ := hf) (hφ' := hIso))

/-- The canonical realization comparison glues across a simplicial pushout
when the three corner maps are homology equivalences into an open cover
and its intersection. -/
theorem realizationPushoutComparison_quasiIso_of_openCover {I A B K : SSet.{0}}
    {iA : I ⟶ A} {iB : I ⟶ B} {jA : A ⟶ K} {jB : B ⟶ K}
    (hp : IsPushout iA iB jA jB)
    (hExact : (hp.toCommSq.map ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ)).shortComplex.ShortExact)
    {Y : TopCat.{0}} (E : SSet.toTop.obj K ≅ Y) (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (fA : SSet.toTop.obj A ⟶ TopCat.of U) (fB : SSet.toTop.obj B ⟶ TopCat.of V)
    (fI : SSet.toTop.obj I ⟶ TopCat.of (U ∩ V : Set Y))
    (hA : fA ≫ smallSubsetSpaceInclusion Y U = SSet.toTop.map jA ≫ E.hom)
    (hB : fB ≫ smallSubsetSpaceInclusion Y V = SSet.toTop.map jB ≫ E.hom)
    (hI : fI ≫ smallSubsetSpaceInclusion Y (U ∩ V) = SSet.toTop.map (iA ≫ jA) ≫ E.hom)
    (hQA : QuasiIso (realizationSingularComparison ℤₘ A))
    (hQB : QuasiIso (realizationSingularComparison ℤₘ B))
    (hQI : QuasiIso (realizationSingularComparison ℤₘ I))
    (hfA : QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map fA))
    (hfB : QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map fB))
    (hfI : QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map fI)) :
    QuasiIso (realizationSingularComparison ℤₘ K) := by
  let P := singularSubset Y U
  let Q := singularSubset Y V
  let F := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ
  let kA := (SSet.Subcomplex.homOfLE (le_sup_left : P ≤ P ⊔ Q))
  let kB := (SSet.Subcomplex.homOfLE (le_sup_right : Q ≤ P ⊔ Q))
  let lA := (SSet.Subcomplex.homOfLE (inf_le_left : P ⊓ Q ≤ P))
  let lB := (SSet.Subcomplex.homOfLE (inf_le_right : P ⊓ Q ≤ Q))
  let a := realizationComparisonToSubset A fA
  let b := realizationComparisonToSubset B fB
  let e := SSet.Subcomplex.eqToIso (singularSubset_inter Y U V)
  let c := realizationComparisonToSubset I fI ≫ e.hom
  let η := sSetTopAdj.homEquiv K Y E.hom
  have ha : a ≫ P.ι = jA ≫ η := by
    rw [realizationComparisonToSubset_ι, hA, Adjunction.homEquiv_naturality_left]
  have hb : b ≫ Q.ι = jB ≫ η := by
    rw [realizationComparisonToSubset_ι, hB, Adjunction.homEquiv_naturality_left]
  have hc : c ≫ (P ⊓ Q).ι = iA ≫ jA ≫ η := by
    change realizationComparisonToSubset _ fI ≫ e.hom ≫ (P ⊓ Q).ι = _
    rw [show e.hom ≫ (P ⊓ Q).ι = (singularSubset Y (U ∩ V)).ι from rfl,
      realizationComparisonToSubset_ι, hI, Adjunction.homEquiv_naturality_left, Category.assoc]
  have hleft : iA ≫ a = c ≫ lA := by
    apply (cancel_mono P.ι).mp
    rw [Category.assoc, ha, Category.assoc, SSet.Subcomplex.homOfLE_ι, hc]
  have hright : iB ≫ b = c ≫ lB := by
    apply (cancel_mono Q.ι).mp
    rw [Category.assoc, hb, Category.assoc, SSet.Subcomplex.homOfLE_ι, hc]
    rw [← Category.assoc, ← Category.assoc iA, hp.w]
  let d : K ⟶ (P ⊔ Q : (TopCat.toSSet.obj Y).Subcomplex) :=
    hp.desc (a ≫ kA) (b ≫ kB) (by
      rw [← Category.assoc, ← Category.assoc iB, hleft, hright, Category.assoc, Category.assoc]
      rfl)
  have hdA : jA ≫ d = a ≫ kA := hp.inl_desc _ _ _
  have hdB : jB ≫ d = b ≫ kB := hp.inr_desc _ _ _
  have hd : d ≫ (P ⊔ Q).ι = η := by
    apply hp.hom_ext
    · rw [← Category.assoc, hdA, Category.assoc, SSet.Subcomplex.homOfLE_ι, ha]
    · rw [← Category.assoc, hdB, Category.assoc, SSet.Subcomplex.homOfLE_ι, hb]
  let φ : (hp.toCommSq.map F).shortComplex ⟶ smallSingular_chainShortComplex ℤₘ Y U V :=
    ShortComplex.homMk (F.map c) (biprod.map (F.map a) (F.map b)) (F.map d) (by
      apply biprod.hom_ext
      · change (F.map c ≫ biprod.lift (F.map lA) (-F.map lB)) ≫ biprod.fst =
          (biprod.lift (F.map iA) (-F.map iB) ≫ biprod.map (F.map a) (F.map b)) ≫ biprod.fst
        simp only [Category.assoc, biprod.map_fst, biprod.lift_fst, biprod.lift_fst_assoc,
          ← F.map_comp, hleft]
      · change (F.map c ≫ biprod.lift (F.map lA) (-F.map lB)) ≫ biprod.snd =
          (biprod.lift (F.map iA) (-F.map iB) ≫ biprod.map (F.map a) (F.map b)) ≫ biprod.snd
        simp only [Category.assoc, biprod.map_snd, biprod.lift_snd, biprod.lift_snd_assoc,
          Preadditive.neg_comp, Preadditive.comp_neg, ← F.map_comp, hright]) (by
      apply biprod.hom_ext'
      · change biprod.inl ≫ biprod.map (F.map a) (F.map b) ≫ biprod.desc (F.map kA) (F.map kB) =
          biprod.inl ≫ biprod.desc (F.map jA) (F.map jB) ≫ F.map d
        simp only [biprod.inl_map_assoc, biprod.inl_desc_assoc, biprod.inl_desc, ← F.map_comp, hdA]
      · change biprod.inr ≫ biprod.map (F.map a) (F.map b) ≫ biprod.desc (F.map kA) (F.map kB) =
          biprod.inr ≫ biprod.desc (F.map jA) (F.map jB) ≫ F.map d
        simp only [biprod.inr_map_assoc, biprod.inr_desc_assoc, biprod.inr_desc, ← F.map_comp, hdB])
  have qa := realizationComparisonToSubset_quasiIso _ fA hQA hfA
  have qb := realizationComparisonToSubset_quasiIso _ fB hQB hfB
  have qi := realizationComparisonToSubset_quasiIso _ fI hQI hfI
  have qc : QuasiIso (F.map c) := by
    rw [show c = realizationComparisonToSubset _ fI ≫ e.hom from rfl, F.map_comp]
    infer_instance
  have qd : QuasiIso (F.map d) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hExact
      (smallSingular_chainShortExact ℤₘ Y U V) qc (quasiIso_biprod_map qa qb)
  have hs := smallSingularToAll_integral_quasiIso Y U V hU hV hcover
  let Sing := (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ
  have hcomp : F.map d ≫ smallSingularToAll ℤₘ Y U V =
      realizationSingularComparison ℤₘ K ≫ Sing.map E.hom := by
    change F.map d ≫ F.map (P ⊔ Q).ι = F.map (sSetTopAdj.unit.app K) ≫ F.map (TopCat.toSSet.map E.hom)
    rw [← F.map_comp, hd, ← F.map_comp, show η = _ from sSetTopAdj.homEquiv_unit K Y E.hom]
  have hIso : QuasiIso (Sing.map E.hom) := (inferInstance : QuasiIso (Sing.mapIso E).hom)
  apply (quasiIso_iff_comp_right _ _ (hφ' := hIso)).mp
  rw [← hcomp]
  exact quasiIso_comp _ _ (hφ := qd) (hφ' := hs)

/-- The canonical realization comparison glues across two simplicial subcomplexes
when their realizations and intersection map into the corresponding open cover
pieces by integral singular homology equivalences. -/
theorem realizationUnionComparison_quasiIso_of_openCover {X : SSet.{0}} (A B : X.Subcomplex)
    (U V : Set (SSet.toTop.obj ((A ⊔ B : X.Subcomplex) : SSet)))
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (fA : SSet.toTop.obj (A : SSet) ⟶ TopCat.of U)
    (fB : SSet.toTop.obj (B : SSet) ⟶ TopCat.of V)
    (fI : SSet.toTop.obj ((A ⊓ B : X.Subcomplex) : SSet) ⟶ TopCat.of (U ∩ V : Set _))
    (hA : fA ≫ smallSubsetSpaceInclusion _ U = SSet.toTop.map (SSet.Subcomplex.homOfLE le_sup_left))
    (hB : fB ≫ smallSubsetSpaceInclusion _ V = SSet.toTop.map (SSet.Subcomplex.homOfLE le_sup_right))
    (hI : fI ≫ smallSubsetSpaceInclusion _ (U ∩ V) = SSet.toTop.map (SSet.Subcomplex.homOfLE
      (inf_le_left.trans le_sup_left : A ⊓ B ≤ A ⊔ B)))
    (hQA : QuasiIso (realizationSingularComparison ℤₘ (A : SSet)))
    (hQB : QuasiIso (realizationSingularComparison ℤₘ (B : SSet)))
    (hQI : QuasiIso (realizationSingularComparison ℤₘ ((A ⊓ B : X.Subcomplex) : SSet)))
    (hfA : QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map fA))
    (hfB : QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map fB))
    (hfI : QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ℤₘ).map fI)) :
    QuasiIso (realizationSingularComparison ℤₘ ((A ⊔ B : X.Subcomplex) : SSet)) := by
  have sq : SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  exact realizationPushoutComparison_quasiIso_of_openCover sq.isPushout
    (subcomplexUnion_chainShortExact ℤₘ A B) (Iso.refl _) U V hU hV hcover fA fB fI
    (by simpa using hA) (by simpa using hB) (by simpa [SSet.Subcomplex.homOfLE_comp] using hI)
    hQA hQB hQI hfA hfB hfI

end
end DaisyRips
