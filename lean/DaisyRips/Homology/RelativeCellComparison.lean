/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.IntegralRelativeExcision

open CategoryTheory AlgebraicTopology HomologicalComplex HomologicalComplex.HomologySequence ComposableArrows

namespace DaisyRips

noncomputable section

private abbrev ZCoeff := ModuleCat.of ℤ ℤ
private abbrev SingChains := (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj ZCoeff
private abbrev PairChains := (SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ZCoeff

/-- A map into a simplicial pair is determined by its map of ambient spaces. -/
theorem simplicialPair_hom_ext_right {P Q : SSetPair.{0}} {f g : P ⟶ Q}
    (h : f.hom.right = g.hom.right) : f = g := by
  apply SSetPair.forget.map_injective
  apply Arrow.hom_ext
  · change f.hom.left = g.hom.left
    apply (cancel_mono Q.hom).mp
    have hf : f.hom.left ≫ Q.hom = P.hom ≫ f.hom.right := by
      simpa only [Functor.id_map] using f.hom.w
    have hg : g.hom.left ≫ Q.hom = P.hom ≫ g.hom.right := by
      simpa only [Functor.id_map] using g.hom.w
    rw [hf, hg, h]
  · exact h

/-- A map of topological pairs gives a quasi-isomorphism on their actual
relative singular chains if both underlying absolute chain maps do. -/
theorem integralRelativePairMap_quasiIso_of_absolute {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A : Set X} {B : Set Y} (h : Set.MapsTo f.hom A B)
    (hf : QuasiIso (SingChains.map f))
    (hsub : QuasiIso (SingChains.map (singularCoverSubspaceMap f h))) :
    QuasiIso (SSetPair.chainComplexMap (singularRelativePairMap f h) ZCoeff) := by
  let F := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj ZCoeff
  let k : (singularSubset X A : SSet) ⟶ (singularSubset Y B : SSet) :=
    (singularRelativePairMap f h).hom.left
  let j := TopCat.toSSet.map (singularCoverSubspaceMap f h)
  have he : (singularSubsetIso X A).hom ≫ k = j ≫ (singularSubsetIso Y B).hom := by
    ext n s
    rfl
  have : QuasiIso (F.map (singularSubsetIso X A).hom) := inferInstance
  have : QuasiIso (F.map (singularSubsetIso Y B).hom) := inferInstance
  have : QuasiIso (F.map j) := hsub
  have hk : QuasiIso (F.map k) := by
    apply (quasiIso_iff_comp_left (F.map (singularSubsetIso X A).hom) (F.map k)).mp
    rw [← F.map_comp, he, F.map_comp]
    infer_instance
  exact pairChainComplexMap_quasiIso _ hk hf

private theorem relativePairMap_quasiIso_of_homeomorph {X Y : TopCat.{0}}
    (e : X ≃ₜ Y) {U : Set X} {W : Set Y} (he : ∀ x, x ∈ U ↔ e x ∈ W) :
    QuasiIso (PairChains.map (singularRelativePairMap (TopCat.isoOfHomeo e).hom
      (show Set.MapsTo (TopCat.isoOfHomeo e).hom U W from fun x hx => (he x).mp hx))) := by
  let g := (TopCat.isoOfHomeo e).hom
  let hg : Set.MapsTo g.hom U W := fun x hx => (he x).mp hx
  let I : TopCat.of U ≅ TopCat.of W := TopCat.isoOfHomeo (e.subtype he)
  have heq : singularCoverSubspaceMap g hg = I.hom := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl
  apply integralRelativePairMap_quasiIso_of_absolute g hg
  · exact quasiIso_of_isIso (SingChains.mapIso (TopCat.isoOfHomeo e)).hom
  · rw [heq]
    exact quasiIso_of_isIso (SingChains.mapIso I).hom

private theorem pair_quasiIso_of_square {P Q R S : SSetPair.{0}}
    {i : P ⟶ Q} {f : Q ⟶ S} {g : P ⟶ R} {j : R ⟶ S}
    (h : i ≫ f = g ≫ j) (hi : QuasiIso (PairChains.map i))
    (hg : QuasiIso (PairChains.map g)) (hj : QuasiIso (PairChains.map j)) :
    QuasiIso (PairChains.map f) := by
  apply (quasiIso_iff_comp_left (PairChains.map i) (PairChains.map f) (hφ := hi)).mp
  rw [← PairChains.map_comp, h, PairChains.map_comp]
  exact quasiIso_comp _ _ (hφ := hg) (hφ' := hj)

private theorem pair_quasiIso_of_square' {P Q R S : SSetPair.{0}}
    {i : P ⟶ Q} {f : Q ⟶ S} {g : P ⟶ R} {j : R ⟶ S}
    (h : i ≫ f = g ≫ j) (hf : QuasiIso (PairChains.map f))
    (hg : QuasiIso (PairChains.map g)) (hj : QuasiIso (PairChains.map j)) :
    QuasiIso (PairChains.map i) := by
  apply (quasiIso_iff_comp_right (PairChains.map i) (PairChains.map f) (hφ' := hf)).mp
  rw [← PairChains.map_comp, h, PairChains.map_comp]
  exact quasiIso_comp _ _ (hφ := hg) (hφ' := hj)

set_option maxHeartbeats 1500000 in
/-- Compare relative pairs using excision after enlarging each subspace.
The map must identify the open complements used for excision and preserve
their intersections with the enlarged subspaces. -/
theorem integralRelativePairMap_quasiIso_of_openCovers {X Y : TopCat.{0}} (f : X ⟶ Y)
    {A U V : Set X} {B W Z : Set Y}
    (hAU : A ⊆ U) (hBW : B ⊆ W)
    (hAB : Set.MapsTo f.hom A B) (hUW : Set.MapsTo f.hom U W)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hW : IsOpen W) (hZ : IsOpen Z) (hWZ : W ∪ Z = Set.univ)
    (hAX : QuasiIso (SingChains.map (singularCoverSubspaceMap (𝟙 X)
      (show Set.MapsTo (𝟙 X : X ⟶ X).hom A U from hAU))))
    (hBY : QuasiIso (SingChains.map (singularCoverSubspaceMap (𝟙 Y)
      (show Set.MapsTo (𝟙 Y : Y ⟶ Y).hom B W from hBW))))
    (e : V ≃ₜ Z) (he : ∀ x : V, (e x).val = f x.val)
    (he' : ∀ x : V, x.val ∈ U ↔ (e x).val ∈ W) :
    QuasiIso (SSetPair.chainComplexMap (singularRelativePairMap f hAB) ZCoeff) := by
  let AU : Set.MapsTo (𝟙 X : X ⟶ X).hom A U := hAU
  let BW : Set.MapsTo (𝟙 Y : Y ⟶ Y).hom B W := hBW
  let a := singularRelativePairMap (𝟙 X) AU
  let b := singularRelativePairMap (𝟙 Y) BW
  let fAB := singularRelativePairMap f hAB
  let fUW := singularRelativePairMap f hUW
  let i := singularRelativeInclusion X U V
  let j := singularRelativeInclusion Y W Z
  let g : TopCat.of V ⟶ TopCat.of Z := (TopCat.isoOfHomeo e).hom
  let hG : Set.MapsTo g.hom (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' W) :=
    fun x hx => (he' x).mp hx
  let gPair := singularRelativePairMap g hG
  have qa : QuasiIso (PairChains.map a) := integralRelativePairMap_quasiIso_of_absolute _ AU
    (by infer_instance) hAX
  have qb : QuasiIso (PairChains.map b) := integralRelativePairMap_quasiIso_of_absolute _ BW
    (by infer_instance) hBY
  have qi : QuasiIso (PairChains.map i) :=
    integralRelativeOpenCoverExcision_quasiIso X U U V (fun _ hx => hx) hU hV hUV
  have qj : QuasiIso (PairChains.map j) :=
    integralRelativeOpenCoverExcision_quasiIso Y W W Z (fun _ hx => hx) hW hZ hWZ
  have qg : QuasiIso (PairChains.map gPair) :=
    relativePairMap_quasiIso_of_homeomorph (X := TopCat.of V) (Y := TopCat.of Z) e
      (U := Subtype.val ⁻¹' U) (W := Subtype.val ⁻¹' W) he'
  have htop : smallSubsetSpaceInclusion X V ≫ f = g ≫ smallSubsetSpaceInclusion Y Z := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact (he x).symm
  have comm : i ≫ fUW = gPair ≫ j := by
    apply simplicialPair_hom_ext_right
    change TopCat.toSSet.map (smallSubsetSpaceInclusion X V) ≫ TopCat.toSSet.map f =
      TopCat.toSSet.map g ≫ TopCat.toSSet.map (smallSubsetSpaceInclusion Y Z)
    simpa only [Functor.map_comp] using TopCat.toSSet.congr_map htop
  have qUW : QuasiIso (PairChains.map fUW) := pair_quasiIso_of_square comm qi qg qj
  have comm' : fAB ≫ b = a ≫ fUW := by
    apply simplicialPair_hom_ext_right
    change TopCat.toSSet.map f ≫ TopCat.toSSet.map (𝟙 Y) =
      TopCat.toSSet.map (𝟙 X) ≫ TopCat.toSSet.map f
    simp
  exact pair_quasiIso_of_square' comm' qb qa qUW

set_option backward.defeqAttrib.useBackward true in
/-- The middle map of a morphism of short exact natural chain complexes
is a quasi-isomorphism when the two outer maps are. The degree-zero
argument uses surjectivity onto the last term of the homology sequence. -/
theorem chainShortExact_middle_quasiIso {C : Type*} [Category* C] [Abelian C]
    {S₁ S₂ : ShortComplex (ChainComplex C ℕ)} (φ : S₁ ⟶ S₂)
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) [QuasiIso φ.τ₁] [QuasiIso φ.τ₃] :
    QuasiIso φ.τ₂ := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (homologyMap φ.τ₂ n) := by
    have hn : (ComplexShape.down ℕ).Rel (n + 1) n := rfl
    let ψ := (δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ h₁ h₂ (n+1) n hn)
    refine Abelian.mono_of_epi_of_mono_of_mono ψ
      (composableArrows₅_exact h₁ (n+1) n hn).δ₀.δ₀
      (composableArrows₅_exact h₂ (n+1) n hn).δ₀.δ₀ ?_ ?_ ?_
    · change Epi (homologyMap φ.τ₃ (n + 1)); infer_instance
    · change Mono (homologyMap φ.τ₁ n); infer_instance
    · change Mono (homologyMap φ.τ₃ n); infer_instance
  have : Epi (homologyMap φ.τ₂ n) := by
    cases n with
    | zero =>
      have : Epi S₁.g := h₁.epi_g
      have : Epi (homologyMap S₁.g 0) := epi_homologyMap_of_epi_of_not_rel S₁.g 0
        (by intro j hj; change j + 1 = 0 at hj; omega)
      refine Abelian.epi_of_epi_of_epi_of_epi (mapComposableArrows₂ φ 0)
        (composableArrows₂_exact h₂ 0) ?_ ?_ ?_
      · change Epi (homologyMap S₁.g 0); infer_instance
      · change Epi (homologyMap φ.τ₁ 0); infer_instance
      · change Epi (homologyMap φ.τ₃ 0); infer_instance
    | succ n =>
      have hn : (ComplexShape.down ℕ).Rel (n+1) n := rfl
      let ψ := (δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ h₁ h₂ (n+1) n hn)
      refine Abelian.epi_of_epi_of_epi_of_mono ψ
        (composableArrows₅_exact h₁ (n+1) n hn).δlast.δlast
        (composableArrows₅_exact h₂ (n+1) n hn).δlast.δlast ?_ ?_ ?_
      · change Epi (homologyMap φ.τ₁ (n + 1)); infer_instance
      · change Epi (homologyMap φ.τ₃ (n + 1)); infer_instance
      · change Mono (homologyMap φ.τ₁ n); infer_instance
  exact isIso_of_mono_of_epi _

end
end DaisyRips
