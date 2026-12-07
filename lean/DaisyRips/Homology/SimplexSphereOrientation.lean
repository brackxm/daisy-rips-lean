/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SingularStraightening
import DaisyRips.Homology.FiniteRealizationComparison
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.Algebra.Homology.Refinements

open CategoryTheory CategoryTheory.Limits Opposite ContinuousMap Convexity
open scoped Classical Simplicial

namespace DaisyRips

noncomputable section

/-- Collapse the boundary simplices of a standard simplex to the single
basepoint simplex in each degree. -/
def simplexSphere (n : ℕ) : SSet.{0} where
  obj m := (Option {z : (Δ[n] : SSet).obj m // z ∉ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m})
  map {m m'} f := TypeCat.ofHom fun u => match u with
    | .none => none
    | .some z =>
      if h : (Δ[n] : SSet).map f z.val ∉ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m'
      then some ⟨_, h⟩ else none
  map_id m := by
    ext z
    rcases z with _ | z
    · rfl
    · simp [z.prop]
  map_comp {m m' m''} f g := by
    ext z
    rcases z with _ | z
    · rfl
    · dsimp
      rw [CategoryTheory.Functor.map_comp]
      by_cases h : (Δ[n] : SSet).map f z.val ∉ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m'
      · simp [h]
      · have hk : (Δ[n] : SSet).map g ((Δ[n] : SSet).map f z.val) ∈
            (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m'' :=
          (∂Δ[n] : (Δ[n] : SSet).Subcomplex).map g (not_not.mp h)
        simp [h, hk]

/-- The quotient of the standard simplex by its boundary. -/
def simplexSphereQuotient (n : ℕ) : Δ[n] ⟶ simplexSphere n where
  app m := TypeCat.ofHom fun z =>
    if h : z ∉ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m then some ⟨z, h⟩ else none
  naturality {m m'} f := by
    ext z
    by_cases h : z ∉ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m
    · simp [h]
      rfl
    · have h' : (Δ[n] : SSet).map f z ∈ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m' :=
        (∂Δ[n] : (Δ[n] : SSet).Subcomplex).map f (not_not.mp h)
      have hz : z ∈ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m := not_not.mp h
      simp [hz, h', simplexSphere]

/-- The basepoint of the simplex sphere. -/
def simplexSpherePoint (n : ℕ) : Δ[0] ⟶ simplexSphere n := SSet.const none

private theorem simplexSpherePoint_apply (n : ℕ) (m : SimplexCategoryᵒᵖ) (z : (Δ[0] : SSet).obj m) :
    (simplexSpherePoint n).app m z = none := rfl

private theorem simplexSphereQuotient_apply_none (n : ℕ) {m : SimplexCategoryᵒᵖ}
    {z : (Δ[n] : SSet).obj m} (hz : z ∈ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m) :
    (simplexSphereQuotient n).app m z = none := dite_eq_right (not_not.mpr hz)

private theorem simplexSphereQuotient_apply_some (n : ℕ) {m : SimplexCategoryᵒᵖ}
    {z : (Δ[n] : SSet).obj m} (hz : z ∉ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m) :
    (simplexSphereQuotient n).app m z = some ⟨z, hz⟩ := dite_eq_left hz

private theorem simplexSphereQuotient_surjective (n : ℕ) (hn : 0 < n) (m : SimplexCategoryᵒᵖ) :
    Function.Surjective ((simplexSphereQuotient n).app m) := by
  rintro (_ | z)
  · let z := SSet.stdSimplex.const n 0 m
    have hz : z ∈ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m := by
      obtain ⟨⟨k⟩⟩ := m
      change SSet.stdSimplex.const n 0 (op ⦋k⦌) ∈ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj _
      rw [SSet.mem_boundary_iff_notMem_range]
      refine ⟨⟨1, by omega⟩, ?_⟩
      intro h
      obtain ⟨a, ha⟩ := h
      change (0 : Fin (n + 1)) = ⟨1, _⟩ at ha
      exact Nat.zero_ne_one (congrArg Fin.val ha)
    exact ⟨z, simplexSphereQuotient_apply_none n hz⟩
  · exact ⟨z.val, simplexSphereQuotient_apply_some n z.prop⟩

private theorem simplexSphereQuotient_epi (n : ℕ) (hn : 0 < n) : Epi (simplexSphereQuotient n) := by
  rw [NatTrans.epi_iff_epi_app]
  intro m
  rw [CategoryTheory.epi_iff_surjective]
  exact simplexSphereQuotient_surjective n hn m

private def simplexSphereBoundaryToPoint (n : ℕ) : (∂Δ[n] : SSet.{0}) ⟶ Δ[0] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- The simplex sphere has the actual quotient universal property. -/
theorem simplexSphere_isPushout (n : ℕ) :
    IsPushout (∂Δ[n].ι) (simplexSphereBoundaryToPoint n)
      (simplexSphereQuotient n) (simplexSpherePoint n) := by
  have hw : ∂Δ[n].ι ≫ simplexSphereQuotient n =
      simplexSphereBoundaryToPoint n ≫ simplexSpherePoint n := by
    ext1 m
    apply ConcreteCategory.hom_ext
    intro z
    exact simplexSphereQuotient_apply_none n z.prop
  let desc (s : PushoutCocone (∂Δ[n].ι) (simplexSphereBoundaryToPoint n)) :
      simplexSphere n ⟶ s.pt :=
    { app m := TypeCat.ofHom fun u => match u with
        | .none => s.inr.app m (SSet.stdSimplex.const 0 0 m)
        | .some z => s.inl.app m z.val
      naturality {m m'} f := by
        ext z
        rcases z with _ | z
        · exact congrArg (fun h => h (SSet.stdSimplex.const 0 0 m)) (s.inr.naturality f)
        · by_cases h : (Δ[n] : SSet).map f z.val ∉ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m'
          · simp [simplexSphere, h]
          · let z' : (∂Δ[n] : SSet).obj m' := ⟨(Δ[n] : SSet).map f z.val, not_not.mp h⟩
            have hc := congrArg (fun j : (∂Δ[n] : SSet) ⟶ s.pt => j.app m' z') s.condition
            have h' : (Δ[n] : SSet).map f z.val ∈ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m' :=
              not_not.mp h
            have hpoint : (simplexSphereBoundaryToPoint n).app m' z' =
                SSet.stdSimplex.const 0 0 m' := by
              apply SSet.stdSimplex.objEquiv.injective
              apply SimplexCategory.Hom.ext
              apply OrderHom.ext
              funext i
              exact Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm
            change s.inl.app m' z'.val =
              s.inr.app m' ((simplexSphereBoundaryToPoint n).app m' z') at hc
            rw [hpoint] at hc
            simpa [simplexSphere, h', z', ← NatTrans.naturality_apply] using hc.symm }
  refine IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.IsColimit.mk hw desc ?_ ?_ ?_)
  · intro s
    ext m z
    by_cases hz : z ∈ (∂Δ[n] : (Δ[n] : SSet).Subcomplex).obj m
    · have h := congrArg (fun h : (∂Δ[n] : SSet) ⟶ s.pt => h.app m ⟨z, hz⟩) s.condition
      change (desc s).app m ((simplexSphereQuotient n).app m z) = s.inl.app m z
      rw [simplexSphereQuotient_apply_none n hz]
      exact h.symm
    · change (desc s).app m ((simplexSphereQuotient n).app m z) = s.inl.app m z
      rw [simplexSphereQuotient_apply_some n hz]
      rfl
  · intro s
    ext m z
    exact congrArg (s.inr.app m) (SSet.stdSimplex.objEquiv.injective
      (Subsingleton.elim _ _))
  · intro s g h₁ h₂
    ext m z
    rcases z with _ | z
    · exact congrArg (fun H : Δ[0] ⟶ s.pt => H.app m (SSet.stdSimplex.const 0 0 m)) h₂
    · have h := congrArg (fun H : Δ[n] ⟶ s.pt => H.app m z.val) h₁
      change g.app m ((simplexSphereQuotient n).app m z.val) = _ at h
      rw [simplexSphereQuotient_apply_some n z.prop] at h
      exact h

private def topSimplexSphereQuotient (d : ℕ) :
    SSet.toTop.obj (Δ[d + 1] : SSet) ⟶ TopCat.of (EuclideanSphereModel (d + 1)) :=
  TopCat.ofHom ((simplexBoundarySphere d).comp
    ⟨⦋d + 1⦌.toTopHomeo, ⦋d + 1⦌.toTopHomeo.continuous⟩)

private def topSimplexSpherePoint (d : ℕ) :
    SSet.toTop.obj (Δ[0] : SSet) ⟶ TopCat.of (EuclideanSphereModel (d + 1)) :=
  TopCat.const (euclideanSphereBasepoint (d + 1))

private theorem topSimplexSphere_isPushout (d : ℕ) :
    IsPushout (SSet.toTop.map (∂Δ[d + 1].ι))
      (SSet.toTop.map (simplexSphereBoundaryToPoint (d + 1)))
      (topSimplexSphereQuotient d) (topSimplexSpherePoint d) := by
  let A := SSet.boundary.{0} (d + 1)
  let f := SSet.toTop.map A.ι
  let g := SSet.toTop.map (simplexSphereBoundaryToPoint (d + 1))
  let D := simplexBoundaryCoordinatesHomeomorph (d + 1)
  let E := SimplexCategory.toTopHomeo.{0} ⦋d + 1⦌
  have hw : f ≫ topSimplexSphereQuotient d = g ≫ topSimplexSpherePoint d := by
    apply TopCat.hom_ext
    ext z : 1
    change simplexBoundarySphere d (E (f z)) = euclideanSphereBasepoint (d + 1)
    exact simplexBoundarySphere_on_boundary d (D z).prop
  have hex (s : PushoutCocone f g) :
      ∃ (m : TopCat.of (EuclideanSphereModel (d + 1)) ⟶ s.pt),
        topSimplexSphereQuotient d ≫ m = s.inl ∧ topSimplexSpherePoint d ≫ m = s.inr := by
    let a : C(StdSimplex ℝ (Fin (d + 2)), s.pt) := s.inl.hom.comp ⟨E.symm, E.symm.continuous⟩
    let x := s.inr (default : SSet.toTop.obj (Δ[0] : SSet))
    have ha (z : StdSimplex ℝ (Fin (d + 2))) (hz : z ∈ simplexCoordinateBoundary (d + 1)) :
        a z = x := by
      let u := D.symm (⟨z, hz⟩ : simplexCoordinateBoundary (d + 1))
      have he : f u = E.symm z := by
        apply E.injective
        exact (congrArg Subtype.val (D.apply_symm_apply ⟨z, hz⟩)).trans
          (E.apply_symm_apply z).symm
      change s.inl (E.symm z) = _
      rw [← he]
      exact (congrArg (fun h : SSet.toTop.obj (A : SSet) ⟶ s.pt => h u) s.condition).trans
        (congrArg s.inr (Subsingleton.elim _ _))
    obtain ⟨m, hm, hcomp⟩ := simplexMap_exists_sphereMap d a x ha
    refine ⟨TopCat.ofHom m, ?_, ?_⟩
    · apply TopCat.hom_ext
      ext z : 1
      change m (simplexBoundarySphere d (E z)) = s.inl z
      exact (DFunLike.congr_fun hcomp (E z)).trans (congrArg s.inl (E.symm_apply_apply z))
    · apply TopCat.hom_ext
      ext z : 1
      exact hm.trans (congrArg s.inr (Subsingleton.elim _ _))
  choose desc h₁ h₂ using hex
  refine IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.IsColimit.mk hw desc h₁ h₂ ?_)
  intro s m hm _
  apply TopCat.hom_ext
  ext z : 1
  obtain ⟨a, rfl⟩ := (simplexBoundarySphere_isQuotientMap d).surjective z
  have he : topSimplexSphereQuotient d (E.symm a) = simplexBoundarySphere d a :=
    congrArg (simplexBoundarySphere d) (E.apply_symm_apply a)
  change m (simplexBoundarySphere d a) = desc s (simplexBoundarySphere d a)
  rw [← he]
  exact congrArg (fun M : SSet.toTop.obj (Δ[d + 1] : SSet) ⟶ s.pt => M (E.symm a))
    (hm.trans (h₁ s).symm)

/-- The realization of the simplex modulo its boundary is the actual
Euclidean sphere. -/
def simplexSphereRealizationIso (d : ℕ) :
    SSet.toTop.obj (simplexSphere (d + 1)) ≅ TopCat.of (EuclideanSphereModel (d + 1)) :=
  ((simplexSphere_isPushout (d + 1)).map SSet.toTop).isoIsPushout _ _
    (topSimplexSphere_isPushout d)

@[reassoc]
theorem simplexSphereRealizationIso_quotient (d : ℕ) :
    SSet.toTop.map (simplexSphereQuotient (d + 1)) ≫ (simplexSphereRealizationIso d).hom =
      topSimplexSphereQuotient d :=
  IsPushout.inl_isoIsPushout_hom _ _ ((simplexSphere_isPushout (d + 1)).map SSet.toTop)
    (topSimplexSphere_isPushout d)

@[reassoc]
theorem simplexSphereRealizationIso_point (d : ℕ) :
    SSet.toTop.map (simplexSpherePoint (d + 1)) ≫ (simplexSphereRealizationIso d).hom =
      topSimplexSpherePoint d :=
  IsPushout.inr_isoIsPushout_hom _ _ ((simplexSphere_isPushout (d + 1)).map SSet.toTop)
    (topSimplexSphere_isPushout d)


/-- The non-basepoint top simplex of the quotient. -/
def simplexSphereTop (n : ℕ) : simplexSphere n _⦋n⦌ :=
  (simplexSphereQuotient n).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))

private theorem simplexSphere_obj_eq_none {n k : ℕ} (h : k < n)
    (z : simplexSphere n _⦋k⦌) : z = none := by
  have hn : 0 < n := by omega
  obtain ⟨a, rfl⟩ := simplexSphereQuotient_surjective n hn _ z
  apply simplexSphereQuotient_apply_none
  rw [SSet.boundary_obj_eq_univ k n h]
  exact Set.mem_univ _

private theorem simplexSphere_none_degenerate (n k : ℕ) :
    (none : simplexSphere n _⦋k + 1⦌) ∈ (simplexSphere n).degenerate (k + 1) :=
  SSet.σ_mem_degenerate (X := simplexSphere n) (i := (0 : Fin (k + 1))) (x := none)

private theorem simplexSphere_hasDimensionLT (n : ℕ) (hn : 0 < n) :
    (simplexSphere n).HasDimensionLT (n + 1) := by
  let : Epi (simplexSphereQuotient n) := simplexSphereQuotient_epi n hn
  exact SSet.hasDimensionLT_of_epi (simplexSphereQuotient n) (n + 1)

private theorem id_notMem_boundary (n : ℕ) :
    SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) ∉ (SSet.boundary.{0} n).obj _ := by
  rw [SSet.mem_boundary_iff_notMem_range]
  rintro ⟨i, hi⟩
  exact hi ⟨i, rfl⟩

private theorem simplexSphereTop_ne_none (n : ℕ) : simplexSphereTop n ≠ none := by
  unfold simplexSphereTop
  rw [simplexSphereQuotient_apply_some n (id_notMem_boundary n)]
  change (Option.some _) ≠ Option.none
  exact Option.some_ne_none _

private theorem simplexSphereTop_nonDegenerate (n : ℕ) :
    simplexSphereTop n ∈ (simplexSphere n).nonDegenerate n := by
  apply (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).mpr
  rintro ⟨k, hk, f, z, hz⟩
  have he := simplexSphere_obj_eq_none hk z
  subst z
  exact simplexSphereTop_ne_none n hz.symm

private theorem simplexSphere_nonDegenerate_top {n : ℕ} (hn : 0 < n)
    {z : simplexSphere n _⦋n⦌} (hz : z ∈ (simplexSphere n).nonDegenerate n) :
    z = simplexSphereTop n := by
  obtain ⟨a, rfl⟩ := simplexSphereQuotient_surjective n hn _ z
  have ha : a ∈ (Δ[n] : SSet).nonDegenerate n := by
    apply (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).mpr
    rintro ⟨k, hk, f, b, rfl⟩
    apply (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).mp hz
    exact ⟨k, hk, f, (simplexSphereQuotient n).app _ b,
      (NatTrans.naturality_apply (simplexSphereQuotient n) f.op b).symm⟩
  have h := Set.mem_singleton_iff.mp (SSet.stdSimplex.nonDegenerate_top_dim n ▸ ha)
  exact congrArg ((simplexSphereQuotient n).app _) h

private abbrev IZ := ModuleCat.of ℤ ℤ

private theorem simplexSphereTop_normalized_isIso (n : ℕ) (hn : 0 < n) :
    IsIso ((simplexSphere n).ιNormalizedChainComplex (R := IZ) (simplexSphereTop n)) := by
  let z : (simplexSphere n).nonDegenerate n := ⟨_, simplexSphereTop_nonDegenerate n⟩
  let : Unique ((simplexSphere n).nonDegenerate n) :=
    ⟨⟨z⟩, fun a => Subtype.ext (simplexSphere_nonDegenerate_top hn a.prop)⟩
  let C := (simplexSphere n).isColimitCofanNormalizedChainComplex IZ n
  let r := Cofan.IsColimit.desc C (fun _ => 𝟙 IZ)
  have h (u : (simplexSphere n).nonDegenerate n) :
      (simplexSphere n).ιNormalizedChainComplex u.val ≫ r = 𝟙 IZ :=
    Cofan.IsColimit.fac C _ u
  refine ⟨⟨r, h z, ?_⟩⟩
  apply C.hom_ext
  rintro ⟨u⟩
  have hu : u = z := Subsingleton.elim _ _
  subst u
  change (simplexSphere n).ιNormalizedChainComplex z.val ≫ r ≫
    (simplexSphere n).ιNormalizedChainComplex z.val =
    (simplexSphere n).ιNormalizedChainComplex z.val ≫ 𝟙 _
  rw [← Category.assoc, h z, Category.id_comp, Category.comp_id]

private theorem simplexSphere_normalized_isZero_positive_below {n k : ℕ} (hk : 0 < k)
    (hkn : k < n) : IsZero (((simplexSphere n).normalizedChainComplex IZ).X k) := by
  cases k with
  | zero => omega
  | succ k =>
    have : IsEmpty ((simplexSphere n).nonDegenerate (k + 1)) := ⟨fun z => by
      have hz := simplexSphere_obj_eq_none hkn z.val
      exact (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).mp z.prop
        (hz.symm ▸ simplexSphere_none_degenerate n k)⟩
    rw [IsZero.iff_id_eq_zero]
    apply SSet.normalizedChainComplex_hom_ext
    intro x hx
    exact isEmptyElim (⟨x, hx⟩ : (simplexSphere n).nonDegenerate (k + 1))


open HomologicalComplex

private theorem simplexSphere_normalized_d_out (d : ℕ) :
    ((simplexSphere (d + 2)).normalizedChainComplex IZ).d (d + 2) (d + 1) = 0 :=
  (simplexSphere_normalized_isZero_positive_below (by omega : 0 < d + 1)
    (by omega : d + 1 < d + 2)).eq_of_tgt _ _

private theorem simplexSphere_normalized_d_in (d : ℕ) :
    ((simplexSphere (d + 2)).normalizedChainComplex IZ).d (d + 3) (d + 2) = 0 := by
  let : (simplexSphere (d + 2)).HasDimensionLT (d + 3) :=
    simplexSphere_hasDimensionLT (d + 2) (by omega)
  exact ((simplexSphere (d + 2)).isZero_normalizedChainComplex_X_of_hasDimensionLT
    IZ (d + 3) (d + 3) (by omega)).eq_of_src _ _

/-- The oriented top simplex generates the normalized integral homology
of the simplex quotient sphere in its top degree. -/
def simplexSphereNormalizedOrientation (d : ℕ) :
    IZ ≅ ((simplexSphere (d + 2)).normalizedChainComplex IZ).homology (d + 2) := by
  let K := (simplexSphere (d + 2)).normalizedChainComplex IZ
  let ι := (simplexSphere (d + 2)).ιNormalizedChainComplex (R := IZ) (simplexSphereTop (d + 2))
  let : IsIso ι := simplexSphereTop_normalized_isIso (d + 2) (by omega)
  exact asIso ι ≪≫ (K.iCyclesIso (d + 2) (d + 1) (by simp) (simplexSphere_normalized_d_out d)).symm ≪≫
    K.isoHomologyπ (d + 3) (d + 2) (by simp) (simplexSphere_normalized_d_in d)

private def simplexSphereToSingular (d : ℕ) :
    simplexSphere (d + 1) ⟶ TopCat.toSSet.obj (TopCat.of (EuclideanSphereModel (d + 1))) :=
  sSetTopAdj.homEquiv _ _ (simplexSphereRealizationIso d).hom

private theorem simplexSphereToSingular_quasiIso (d : ℕ) :
    QuasiIso (SSet.chainComplexMap (simplexSphereToSingular d) IZ) := by
  let : Epi (simplexSphereQuotient (d + 1)) := simplexSphereQuotient_epi _ (by omega)
  let : (simplexSphere (d + 1)).Finite := SSet.finite_of_epi (simplexSphereQuotient _)
  let E := simplexSphereRealizationIso d
  let F := (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj IZ
  have he : simplexSphereToSingular d = sSetTopAdj.unit.app _ ≫ TopCat.toSSet.map E.hom :=
    Adjunction.homEquiv_unit sSetTopAdj _ _ _
  change QuasiIso (F.map (simplexSphereToSingular d))
  rw [he, CategoryTheory.Functor.map_comp]
  let : QuasiIso (F.map (sSetTopAdj.unit.app (simplexSphere (d + 1)))) :=
    realizationFiniteComparison_quasiIso (simplexSphere (d + 1))
  infer_instance

private theorem simplexSphereToSingular_normalized_quasiIso (d : ℕ) :
    QuasiIso (SSet.normalizedChainComplexMap (simplexSphereToSingular d) IZ) := by
  rw [SSet.normalizedChainComplexMap]
  let : QuasiIso (SSet.chainComplexMap (simplexSphereToSingular d) IZ) :=
    simplexSphereToSingular_quasiIso d
  infer_instance

/-- The orientation of the Euclidean sphere coming from the identity
simplex, with the normalization comparison to ordinary singular homology. -/
def simplexSphereOrientationIso (d : ℕ) :
    IZ ≅ integralSingularHomology (d + 2) (EuclideanSphereModel (d + 2)) := by
  let S := TopCat.toSSet.obj (TopCat.of (EuclideanSphereModel (d + 2)))
  let h := SSet.normalizedChainComplexMap (simplexSphereToSingular (d + 1)) IZ
  let : QuasiIso h := simplexSphereToSingular_normalized_quasiIso (d + 1)
  exact simplexSphereNormalizedOrientation d ≪≫ asIso (homologyMap h (d + 2)) ≪≫
    (asIso (homologyMap (S.toNormalizedChainComplex IZ) (d + 2))).symm


private abbrev singularSSetOf (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)

/-- The singular simplex obtained by composing a sphere map with the
simplex-to-sphere quotient. -/
def singularSimplexOfSphereMap {X : Type} [TopologicalSpace X] (d : ℕ)
    (f : C(EuclideanSphereModel (d + 2), X)) : (TopCat.toSSet.obj (TopCat.of X)) _⦋d + 2⦌ :=
  ((TopCat.of X).toSSetObjEquiv (op ⦋d + 2⦌)).symm (f.comp (simplexBoundarySphere (d + 1)))

private theorem singularSimplexOfSphereMap_eq {X : Type} [TopologicalSpace X] (d : ℕ)
    (f : C(EuclideanSphereModel (d + 2), X)) :
    singularSimplexOfSphereMap d f =
      (simplexSphereToSingular (d + 1) ≫ TopCat.toSSet.map (TopCat.ofHom f)).app _
        (simplexSphereTop (d + 2)) := by
  let Z := Δ[d + 2]
  let g := topSimplexSphereQuotient (d + 1)
  let F := TopCat.ofHom f
  have he : simplexSphereQuotient (d + 2) ≫ simplexSphereToSingular (d + 1) ≫
      TopCat.toSSet.map F = sSetTopAdj.homEquiv Z (TopCat.of X) (g ≫ F) := by
    unfold simplexSphereToSingular
    rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left,
      ← Category.assoc, simplexSphereRealizationIso_quotient]
  have h := congrArg (fun m : (Δ[d + 2] : SSet) ⟶ singularSSetOf X =>
    SSet.yonedaEquiv m) he
  have htop : SSet.yonedaEquiv (simplexSphereQuotient (d + 2)) =
      simplexSphereTop (d + 2) := by
    rw [← Category.id_comp (simplexSphereQuotient (d + 2)), SSet.yonedaEquiv_comp]
    rfl
  rw [SSet.yonedaEquiv_comp, htop] at h
  refine Eq.trans ?_ h.symm
  let a := (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋d + 2⦌) : Z _⦋d + 2⦌)
  have ha : SSet.yonedaEquiv.symm a = 𝟙 Z := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact SSet.stdSimplex.objEquiv.injective (by
      rw [SSet.stdSimplex.objEquiv_yonedaEquiv_id]
      exact Equiv.apply_symm_apply _ _)
  have hd := sSetTopAdj_unit_app_app_down Z (op ⦋d + 2⦌) a
  have hh : SSet.toTopSimplex.inv.app (unop (op ⦋d + 2⦌)) ≫
      SSet.toTop.map (SSet.yonedaEquiv.symm a) = SSet.toTopSimplex.inv.app ⦋d + 2⦌ := by
    rw [ha, SSet.toTop.map_id]
    exact Category.comp_id _
  have hd := hd.trans hh
  rw [Adjunction.homEquiv_unit sSetTopAdj _ _ _]
  change singularSimplexOfSphereMap d f = (TopCat.toSSet.map (g ≫ F)).app _
    ((sSetTopAdj.unit.app Z).app _ a)
  apply ((TopCat.of X).toSSetObjEquiv _).injective
  simp only [singularSimplexOfSphereMap, Equiv.apply_symm_apply]
  ext u
  have hh := congrArg (fun m : SimplexCategory.toTop.obj ⦋d + 2⦌ ⟶ SSet.toTop.obj Z =>
    (g ≫ F) (m (ULift.up u))) hd
  refine Eq.trans ?_ hh.symm
  change _ = f ((simplexBoundarySphere (d + 1))
    (⦋d + 2⦌.toTopHomeo (SSet.toTopSimplex.inv.app ⦋d + 2⦌ (ULift.up u))))
  change _ = f ((simplexBoundarySphere (d + 1))
    (⦋d + 2⦌.toTopHomeo (⦋d + 2⦌.toTopHomeo.symm u)))
  rw [Homeomorph.apply_symm_apply]
  rfl

private def simplexSphereGeneratorCycle (d : ℕ) :
    IZ ⟶ ((simplexSphere (d + 2)).normalizedChainComplex IZ).cycles (d + 2) :=
  ((simplexSphere (d + 2)).normalizedChainComplex IZ).liftCycles
    ((simplexSphere (d + 2)).ιNormalizedChainComplex (simplexSphereTop (d + 2)))
    (d + 1) (by simp) (by rw [simplexSphere_normalized_d_out, Limits.comp_zero])

private theorem simplexSphereNormalizedOrientation_hom (d : ℕ) :
    (simplexSphereNormalizedOrientation d).hom = simplexSphereGeneratorCycle d ≫
      ((simplexSphere (d + 2)).normalizedChainComplex IZ).homologyπ (d + 2) := by
  unfold simplexSphereNormalizedOrientation
  simp only [Iso.trans_hom, asIso_hom, isoHomologyπ_hom]
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono (((simplexSphere (d + 2)).normalizedChainComplex IZ).iCycles (d + 2))).mp
  rw [Category.assoc, Iso.symm_hom, iCyclesIso_inv_hom_id, Category.comp_id, simplexSphereGeneratorCycle,
    liftCycles_i]

private def normalizedSphereMapChain {X : Type} [TopologicalSpace X] (d : ℕ)
    (f : C(EuclideanSphereModel (d + 2), X)) :
    (simplexSphere (d + 2)).normalizedChainComplex IZ ⟶ (singularSSetOf X).normalizedChainComplex IZ :=
  SSet.normalizedChainComplexMap
    (simplexSphereToSingular (d + 1) ≫ TopCat.toSSet.map (TopCat.ofHom f)) IZ

/-- The normalized singular cycle of a sphere map is carried by the
singular simplex induced by collapsing the boundary. -/
def sphereMapSimplexCycle {X : Type} [TopologicalSpace X] (d : ℕ)
    (f : C(EuclideanSphereModel (d + 2), X)) :
    IZ ⟶ ((singularSSetOf X).normalizedChainComplex IZ).cycles (d + 2) :=
  simplexSphereGeneratorCycle d ≫ cyclesMap (normalizedSphereMapChain d f) (d + 2)

@[reassoc]
theorem sphereMapSimplexCycle_iCycles {X : Type} [TopologicalSpace X] (d : ℕ)
    (f : C(EuclideanSphereModel (d + 2), X)) :
    sphereMapSimplexCycle d f ≫ ((singularSSetOf X).normalizedChainComplex IZ).iCycles (d + 2) =
      (singularSSetOf X).ιNormalizedChainComplex (singularSimplexOfSphereMap d f) := by
  rw [sphereMapSimplexCycle, Category.assoc, cyclesMap_i, ← Category.assoc,
    simplexSphereGeneratorCycle, liftCycles_i, normalizedSphereMapChain,
    SSet.ι_normalizedChainComplexMap_f, singularSimplexOfSphereMap_eq]

/-- The image of the chosen integral orientation is represented by the
normalized singular simplex obtained by collapsing the boundary. -/
theorem sphereMapSimplexCycle_orientation {X : Type} [TopologicalSpace X] (d : ℕ)
    (f : C(EuclideanSphereModel (d + 2), X)) :
    (simplexSphereOrientationIso d).hom ≫ integralSingularHomologyMap (d + 2) f ≫
        homologyMap ((singularSSetOf X).toNormalizedChainComplex IZ) (d + 2) =
      sphereMapSimplexCycle d f ≫ ((singularSSetOf X).normalizedChainComplex IZ).homologyπ (d + 2) := by
  let S := singularSSetOf (EuclideanSphereModel (d + 2))
  let T := singularSSetOf X
  let F := simplexSphereToSingular (d + 1)
  let φ := TopCat.toSSet.map (TopCat.ofHom f)
  let h := SSet.normalizedChainComplexMap F IZ
  let P := homologyMap (S.toNormalizedChainComplex IZ) (d + 2)
  let : IsIso P := inferInstanceAs (IsIso (homologyMap (S.toNormalizedChainComplex IZ) (d + 2)))
  have he : integralSingularHomologyMap (d + 2) f ≫
      homologyMap (T.toNormalizedChainComplex IZ) (d + 2) =
        P ≫ homologyMap (SSet.normalizedChainComplexMap φ IZ) (d + 2) := by
    change homologyMap (SSet.chainComplexMap φ IZ) (d + 2) ≫ _ = _
    rw [← homologyMap_comp, ← homologyMap_comp,
      SSet.toNormalizedChainComplex_normalizedChainComplexMap]
  have hn : h ≫ SSet.normalizedChainComplexMap φ IZ = normalizedSphereMapChain d f :=
    (SSet.normalizedChainComplexFunctorObj IZ).map_comp F φ |>.symm
  rw [he]
  change ((simplexSphereNormalizedOrientation d).hom ≫ homologyMap h (d + 2) ≫ inv P) ≫
    P ≫ _ = _
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, ← homologyMap_comp, hn,
    simplexSphereNormalizedOrientation_hom, Category.assoc, homologyπ_naturality, ← Category.assoc]
  rfl



/-- A sphere map that annihilates the simplex orientation gives a boundary
in the normalized singular chain complex. -/
theorem sphereMapSimplexCycle_exists_boundary {X : Type} [TopologicalSpace X] (d : ℕ)
    (f : C(EuclideanSphereModel (d + 2), X))
    (hf : integralSingularHomologyMap (d + 2) f ((simplexSphereOrientationIso d).hom 1) = 0) :
    let S := TopCat.toSSet.obj (TopCat.of X)
    let K := S.normalizedChainComplex IZ
    ∃ c : K.X (d + 3), K.d (d + 3) (d + 2) c =
      S.ιNormalizedChainComplex (R := IZ) (singularSimplexOfSphereMap d f) 1 := by
  let S := singularSSetOf X
  let K := S.normalizedChainComplex IZ
  let v := sphereMapSimplexCycle d f
  have h₀ : (simplexSphereOrientationIso d).hom ≫ integralSingularHomologyMap (d + 2) f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact hf
  have hv : v ≫ K.homologyπ (d + 2) = 0 := by
    refine (sphereMapSimplexCycle_orientation d f).symm.trans ?_
    let P : integralSingularHomology (d + 2) X ⟶ K.homology (d + 2) :=
      homologyMap (S.toNormalizedChainComplex IZ) (d + 2)
    change (simplexSphereOrientationIso d).hom ≫ integralSingularHomologyMap (d + 2) f ≫ P = 0
    rw [← Category.assoc, h₀, Limits.zero_comp]
  obtain ⟨A, p, hp, u, hu⟩ :=
    (K.comp_homologyπ_eq_zero_iff_up_to_refinements (d + 3) (d + 2) (by simp) v).mp hv
  obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective p).mp hp (1 : ℤ)
  refine ⟨u b, ?_⟩
  have he := ConcreteCategory.congr_hom (congrArg (fun h => h ≫ K.iCycles (d + 2)) hu) b
  rw [Category.assoc, Category.assoc, toCycles_i, sphereMapSimplexCycle_iCycles] at he
  change S.ιNormalizedChainComplex (R := IZ) (singularSimplexOfSphereMap d f) (p b) =
    K.d (d + 3) (d + 2) (u b) at he
  rw [hb] at he
  exact he.symm

/-- A normalized simplex in the reduced singular complex is a boundary if
its image is a boundary in the full normalized singular complex. -/
theorem reducedNormalizedSingularChains_boundary_iff {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (q : ℕ) (x : X)
    (hπ : ∀ d : ℕ, 0 < d → d < q → Subsingleton (HomotopyGroup.Pi d X x))
    (n : ℕ) :
    let S := TopCat.toSSet.obj (TopCat.of X)
    let p : S _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm x
    let R := reducedSimplicialSubcomplex (SSet.Subcomplex.ofSimplex p) q
    let K := (R : SSet).normalizedChainComplex IZ
    ∀ z : K.X n,
      (∃ c : K.X (n + 1), K.d (n + 1) n c = z) ↔
      ∃ c : (S.normalizedChainComplex IZ).X (n + 1),
        (S.normalizedChainComplex IZ).d (n + 1) n c = (SSet.normalizedChainComplexMap R.ι IZ).f n z := by
  dsimp only
  let S := singularSSetOf X
  let p : S _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm x
  let R := reducedSimplicialSubcomplex (SSet.Subcomplex.ofSimplex p) q
  let K := (R : SSet).normalizedChainComplex IZ
  let F := SSet.normalizedChainComplexFunctorObj IZ
  let I := F.map R.ι
  obtain ⟨r, hr⟩ := reducedSingularSSet_exists_retraction q x hπ
  let P := F.map r
  have hp : I ≫ P = 𝟙 K := by
    change F.map R.ι ≫ F.map r = _
    rw [← F.map_comp, hr, F.map_id]
    rfl
  intro z
  change (∃ c : K.X (n + 1), _ = z) ↔
    ∃ c : (S.normalizedChainComplex IZ).X (n + 1), _ = I.f n z
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨I.f (n + 1) c, ?_⟩
    exact (ConcreteCategory.congr_hom (I.comm (n + 1) n) c).trans (congrArg (I.f n) hc)
  · rintro ⟨c, hc⟩
    refine ⟨P.f (n + 1) c, ?_⟩
    have hi := ConcreteCategory.congr_hom (congrArg (fun F => Hom.f F n) hp) z
    exact (ConcreteCategory.congr_hom (P.comm (n + 1) n) c).trans
      ((congrArg (P.f n) hc).trans hi)


end
end DaisyRips
