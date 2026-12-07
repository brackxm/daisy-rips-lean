/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SingularHornFilling
import DaisyRips.Homology.WhiteheadReduction

open ContinuousMap Convexity
open scoped Classical Topology.Homotopy

namespace DaisyRips

noncomputable section

private def coordinateBoundarySuspensionSphere (d : ℕ) :
    ConeSuspension (simplexCoordinateBoundary (d + 1)) ≃ₜ EuclideanSphereModel (d + 1) :=
  (coneSuspensionHomeomorphCongr (simplexCoordinateBoundarySphereHomeomorph d)).trans
    (euclideanSphereSuspensionHomeomorph d)

private theorem coordinateBoundarySuspensionSphere_south (d : ℕ) :
    coordinateBoundarySuspensionSphere d (coneSuspensionSouth (simplexCoordinateBoundary (d + 1))) =
      euclideanSphereBasepoint (d + 1) := by
  simp [coordinateBoundarySuspensionSphere]

/-- Collapse the entire boundary of a positive-dimensional coordinate
simplex, obtaining the sphere of the same dimension. -/
def simplexBoundarySphere (d : ℕ) : C(StdSimplex ℝ (Fin (d + 2)), EuclideanSphereModel (d + 1)) :=
  let B := simplexCoordinateBoundary (d + 1)
  let e := (simplexCoordinateBoundaryConeHomeomorph d).symm
  let E := coordinateBoundarySuspensionSphere d
  (⟨E, E.continuous⟩ : C(_, _)).comp
    ((standardMappingConeCone (ContinuousMap.const B ())).comp ⟨e, e.continuous⟩)

theorem simplexBoundarySphere_on_boundary (d : ℕ)
    {z : StdSimplex ℝ (Fin (d + 2))} (hz : z ∈ simplexCoordinateBoundary (d + 1)) :
    simplexBoundarySphere d z = euclideanSphereBasepoint (d + 1) := by
  let E := coordinateBoundarySuspensionSphere d
  let e := simplexCoordinateBoundaryConeHomeomorph d
  let v : simplexCoordinateBoundary (d + 1) := ⟨z, hz⟩
  have he : e.symm z = intervalConeBase v := e.symm_apply_eq.mpr
    (simplexCoordinateBoundaryConeHomeomorph_base d v).symm
  change E ((standardMappingConeCone (ContinuousMap.const _ ())) (e.symm z)) = _
  rw [he]
  have h := DFunLike.congr_fun
    (attachmentPushout_boundary_commutes (ContinuousMap.const (simplexCoordinateBoundary (d+1)) ())
      intervalConeBase) v
  exact (congrArg E h.symm).trans (coordinateBoundarySuspensionSphere_south d)

variable {X : Type} [TopologicalSpace X]

/-- A singular simplex constant on its boundary factors as a based
sphere map through the collapse of the boundary. -/
theorem simplexMap_exists_sphereMap (d : ℕ) (f : C(StdSimplex ℝ (Fin (d + 2)), X))
    (x : X) (hf : ∀ z ∈ simplexCoordinateBoundary (d + 1), f z = x) :
    ∃ g : C(EuclideanSphereModel (d + 1), X), g (euclideanSphereBasepoint (d + 1)) = x ∧
      g.comp (simplexBoundarySphere d) = f := by
  let B := simplexCoordinateBoundary (d + 1)
  let e := simplexCoordinateBoundaryConeHomeomorph d
  let E := coordinateBoundarySuspensionSphere d
  let u := ContinuousMap.const Unit x
  let v := f.comp (⟨e, e.continuous⟩ : C(IntervalCone B, _))
  have h : u.comp (ContinuousMap.const B ()) = v.comp intervalConeBase := by
    ext z
    change x = f (e (intervalConeBase z))
    rw [simplexCoordinateBoundaryConeHomeomorph_base]
    exact (hf _ z.prop).symm
  let F := attachmentPushoutMap (ContinuousMap.const B ()) intervalConeBase u v h
  refine ⟨F.comp ⟨E.symm, E.symm.continuous⟩, ?_, ?_⟩
  · have hp : E.symm (euclideanSphereBasepoint (d + 1)) = coneSuspensionSouth B :=
      E.symm_apply_eq.mpr (coordinateBoundarySuspensionSphere_south d).symm
    change F (E.symm (euclideanSphereBasepoint (d + 1))) = x
    rw [hp]
    rfl
  · ext z
    change F (E.symm (E ((standardMappingConeCone (ContinuousMap.const B ())) (e.symm z)))) = f z
    rw [E.symm_apply_apply]
    exact congrArg f (e.apply_symm_apply z)

theorem simplexBoundarySphere_isQuotientMap (d : ℕ) :
    Topology.IsQuotientMap (simplexBoundarySphere d) := by
  apply Topology.IsQuotientMap.of_surjective_continuous _ (simplexBoundarySphere d).continuous
  intro z
  let E := coordinateBoundarySuspensionSphere d
  let e := simplexCoordinateBoundaryConeHomeomorph d
  suffices ∃ x : StdSimplex ℝ (Fin (d + 2)),
      E ((standardMappingConeCone (ContinuousMap.const (simplexCoordinateBoundary (d + 1)) ()))
        (e.symm x)) = E (E.symm z) from by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hx.trans (E.apply_symm_apply z)⟩
  generalize E.symm z = w
  refine Quot.inductionOn w ?_
  rintro (u | v)
  · cases u
    let x : StdSimplex ℝ (Fin (d + 2)) := StdSimplex.single 0
    have hx : x ∈ simplexCoordinateBoundary (d + 1) := ⟨1, by simp [x]⟩
    exact ⟨x, (simplexBoundarySphere_on_boundary d hx).trans
      (coordinateBoundarySuspensionSphere_south d).symm⟩
  · exact ⟨e v, congrArg (fun w => E ((standardMappingConeCone
        (ContinuousMap.const (simplexCoordinateBoundary (d + 1)) ())) w)) (e.symm_apply_apply v)⟩

/-- The nontrivial fibers of the simplex-to-sphere quotient consist of
the boundary. Continuous barycentric functions vanishing on the boundary
separate all other pairs of points. -/
theorem simplexBoundarySphere_eq_iff (d : ℕ) {x y : StdSimplex ℝ (Fin (d + 2))} :
    simplexBoundarySphere d x = simplexBoundarySphere d y ↔
      x = y ∨ x ∈ simplexCoordinateBoundary (d + 1) ∧ y ∈ simplexCoordinateBoundary (d + 1) := by
  constructor
  · intro he
    by_cases hxy : x = y
    · exact Or.inl hxy
    obtain ⟨i, hi⟩ : ∃ i, x.weights i ≠ y.weights i := by
      by_contra! h
      exact hxy (StdSimplex.ext (DFunLike.ext _ _ h))
    let m (z : StdSimplex ℝ (Fin (d + 2))) :=
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ z.weights
    have hmc : Continuous m :=
      Continuous.finset_inf'_apply _ fun j _ => StdSimplex.continuous_weights_apply ℝ j
    have hz (z : StdSimplex ℝ (Fin (d + 2))) (hz : z ∈ simplexCoordinateBoundary (d + 1)) :
        m z = 0 := by
      obtain ⟨j, hj⟩ := hz
      have hh : m z ≤ z.weights j := Finset.inf'_le _ (Finset.mem_univ j)
      exact le_antisymm (hj ▸ hh) (Finset.le_inf' _ _ fun k _ => z.weights_nonneg k)
    have hpos (z : StdSimplex ℝ (Fin (d + 2))) (hz : z ∉ simplexCoordinateBoundary (d + 1)) :
        0 < m z := by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
        ⟨0, Finset.mem_univ _⟩ z.weights
      change m z = z.weights j at hj
      rw [hj]
      exact lt_of_le_of_ne (z.weights_nonneg j) (fun h => hz ⟨j, h.symm⟩)
    have hside (z u : StdSimplex ℝ (Fin (d + 2)))
        (hu : z.weights i ≠ u.weights i) (hs : simplexBoundarySphere d z = simplexBoundarySphere d u) :
        z ∈ simplexCoordinateBoundary (d + 1) := by
      by_contra hn
      let F : C(StdSimplex ℝ (Fin (d + 2)), ℝ) :=
        ⟨fun v => min (m v) |v.weights i - u.weights i|,
          hmc.min (((StdSimplex.continuous_weights_apply ℝ i).sub continuous_const).abs)⟩
      obtain ⟨G, _, hG⟩ := simplexMap_exists_sphereMap d F 0 fun v hv => by
        change min (m v) |v.weights i - u.weights i| = 0
        rw [hz v hv, min_eq_left (abs_nonneg _)]
      have hg := congrArg G hs
      change (G.comp (simplexBoundarySphere d)) z = (G.comp (simplexBoundarySphere d)) u at hg
      rw [hG] at hg
      have hF : 0 < F z := lt_min (hpos z hn) (abs_pos.mpr (sub_ne_zero.mpr hu))
      have hFu : F u = 0 := by
        change min (m u) |u.weights i - u.weights i| = 0
        rw [sub_self, abs_zero, min_eq_right]
        exact Finset.le_inf' _ _ fun k _ => u.weights_nonneg k
      exact hF.ne' (hg.trans hFu)
    exact Or.inr ⟨hside x y hi he, hside y x hi.symm he.symm⟩
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [simplexBoundarySphere_on_boundary d hx, simplexBoundarySphere_on_boundary d hy]

/-- The vanishing positive homotopy group gives a nullhomotopy of a
singular simplex that keeps its whole boundary fixed. -/
theorem simplexMap_homotopicRel_const_of_subsingleton (d : ℕ)
    (f : C(StdSimplex ℝ (Fin (d + 2)), X)) (x : X)
    (hf : ∀ z ∈ simplexCoordinateBoundary (d + 1), f z = x)
    (hπ : Subsingleton (HomotopyGroup.Pi (d + 1) X x)) :
    f.HomotopicRel (ContinuousMap.const _ x) (simplexCoordinateBoundary (d + 1)) := by
  obtain ⟨g, hg, hgcomp⟩ := simplexMap_exists_sphereMap d f x hf
  let v := sphereMapCubeLoop g hg
  let c : GenLoop (Fin (d + 1)) X x := GenLoop.const
  have h : GenLoop.Homotopic v c := Quotient.exact (hπ.allEq (cubeLoopClass v) (cubeLoopClass c))
  obtain ⟨H⟩ := cubeLoopSphereMap_homotopicRel (Nat.succ_pos d) h
  have hc : cubeLoopSphereMap (Nat.succ_pos d) c = ContinuousMap.const _ x := by
    ext y
    obtain ⟨t, rfl⟩ := (cubeBoundarySphere_isQuotientMap (d + 1) (Nat.succ_pos d)).surjective y
    exact cubeLoopSphereMap_apply_quotient (Nat.succ_pos d) c t
  let H' := H.cast (cubeLoopSphereMap_sphereMapCubeLoop (Nat.succ_pos d) g hg) hc
  refine ⟨{ toHomotopy := (H'.toHomotopy.compContinuousMap (simplexBoundarySphere d)).cast
              hgcomp rfl
            prop' := ?_ }⟩
  intro t z hz
  change H' (t, simplexBoundarySphere d z) = f z
  rw [simplexBoundarySphere_on_boundary d hz]
  exact (H'.eq_fst t (Set.mem_singleton _)).trans (hg.trans (hf z hz).symm)

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

/-- The subcomplex of simplices whose restrictions in all dimensions below
`q` lie in a given subcomplex. For the subcomplex of a vertex this is the
usual reduction of a singular complex. -/
def reducedSimplicialSubcomplex {Y : SSet.{0}} (A : Y.Subcomplex) (q : ℕ) : Y.Subcomplex where
  obj m := { z | ∀ k : ℕ, k < q → ∀ u : ⦋k⦌ ⟶ m.unop, Y.map u.op z ∈ A.obj _ }
  map m z hz k hk v := by
    have h := hz k hk (v ≫ m.unop)
    simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp, CategoryTheory.comp_apply] using h

theorem le_reducedSimplicialSubcomplex {Y : SSet.{0}} (A : Y.Subcomplex) (q : ℕ) :
    A ≤ reducedSimplicialSubcomplex A q :=
  fun _ _ hz _ _ u => A.map u.op hz

theorem reducedSimplicialSubcomplex_obj_eq {Y : SSet.{0}} (A : Y.Subcomplex)
    {k q : ℕ} (hk : k < q) :
    (reducedSimplicialSubcomplex A q).obj (op ⦋k⦌) = A.obj _ := by
  ext s
  constructor
  · intro hs
    have h := hs k hk (𝟙 ⦋k⦌)
    simpa using h
  · exact fun hs => le_reducedSimplicialSubcomplex A q _ hs

theorem range_le_reducedSimplicialSubcomplex {U Y : SSet.{0}}
    (A : Y.Subcomplex) (q : ℕ) (f : U ⟶ Y)
    (hf : ∀ k : ℕ, k < q → ∀ z : U _⦋k⦌, f.app _ z ∈ A.obj _) :
    SSet.Subcomplex.range f ≤ reducedSimplicialSubcomplex A q := by
  intro m _ hz
  obtain ⟨z, rfl⟩ := hz
  intro k hk u
  rw [← CategoryTheory.comp_apply, ← f.naturality, CategoryTheory.comp_apply]
  exact hf k hk _

private theorem range_le_of_dimensionLT {U Y : SSet.{0}} {q : ℕ} [U.HasDimensionLT q]
    (A : Y.Subcomplex) (f : U ⟶ Y)
    (hf : ∀ k : ℕ, k < q → ∀ z : U _⦋k⦌, f.app _ z ∈ A.obj _) :
    SSet.Subcomplex.range f ≤ A := by
  rintro ⟨⟨m⟩⟩ _ ⟨z, rfl⟩
  obtain ⟨k, u, _, z, rfl⟩ := U.exists_nonDegenerate z
  have hk := U.dim_lt_of_nonDegenerate z q
  rw [← CategoryTheory.comp_apply, f.naturality, CategoryTheory.comp_apply]
  exact A.map _ (hf k hk _)

/-- Reduction preserves the Kan property when both the ambient simplicial
set and the subcomplex used for its low-dimensional faces are Kan. -/
theorem reducedSimplicialSubcomplex_kanComplex {Y : SSet.{0}} [SSet.KanComplex Y]
    (A : Y.Subcomplex) [SSet.KanComplex (A : SSet)] (q : ℕ) :
    SSet.KanComplex (reducedSimplicialSubcomplex A q : SSet) := by
  let R := reducedSimplicialSubcomplex A q
  rw [SSet.KanComplex.iff]
  intro d i f hf
  let T := SSet.horn (d + 1) i
  let g : (T : SSet) ⟶ Y := hf.desc ≫ R.ι
  suffices H : ∃ G : Δ[d + 1] ⟶ (R : SSet), T.ι ≫ G = hf.desc by
    obtain ⟨G, hG⟩ := H
    exact ⟨G, fun j hj => by
      rw [← SSet.horn.ι_ι i j hj, Category.assoc, hG]
      exact hf.ι_desc j hj⟩
  by_cases hd : d + 1 ≤ q
  · have : (T : SSet).HasDimensionLT q :=
      SSet.hasDimensionLT_of_le _ (d + 1) q hd
    have hg : SSet.Subcomplex.range g ≤ A :=
      range_le_of_dimensionLT A g fun k hk z => by
        rw [← reducedSimplicialSubcomplex_obj_eq A hk]
        exact ((hf.desc.app _ z) : R.obj _).prop
    obtain ⟨G, hG⟩ := SSet.KanComplex.hornFilling (SSet.Subcomplex.lift g hg)
    refine ⟨G ≫ SSet.Subcomplex.homOfLE (le_reducedSimplicialSubcomplex A q), ?_⟩
    rw [← cancel_mono R.ι, Category.assoc, Category.assoc, SSet.Subcomplex.homOfLE_ι,
      ← Category.assoc, ← hG, SSet.Subcomplex.lift_ι]
  · obtain ⟨G, hG⟩ := SSet.KanComplex.hornFilling g
    have hr : SSet.Subcomplex.range G ≤ R :=
      range_le_reducedSimplicialSubcomplex A q G fun k hk z => by
        have htz : z ∈ T.obj _ := by
          rw [SSet.horn_obj_eq_univ _ _ (by omega)]
          exact Set.mem_univ _
        let z' : T.obj _ := ⟨z, htz⟩
        have he : G.app _ z = g.app _ z' :=
          (congrArg (fun h : (T : SSet) ⟶ Y => h.app (op ⦋k⦌) z') hG).symm
        rw [he, ← reducedSimplicialSubcomplex_obj_eq A hk]
        exact ((hf.desc.app _ z') : R.obj _).prop
    refine ⟨SSet.Subcomplex.lift G hr, ?_⟩
    rw [← cancel_mono R.ι, Category.assoc, SSet.Subcomplex.lift_ι, ← hG]


open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open SSet.relativeCellComplexOfMono

private def simplicialCylinderDesc {ι : Type} (F : ι → SSet.{0}) {Y : SSet.{0}}
    (h : ∀ i, F i ⊗ Δ[1] ⟶ Y) : (∐ F) ⊗ Δ[1] ⟶ Y :=
  (isColimitCofanMkObjOfIsColimit (tensorRight (Δ[1] : SSet)) F (Sigma.ι F) (coproductIsCoproduct F)).desc
    (Cofan.mk Y h)

@[reassoc]
private theorem simplicialCylinderDesc_ι {ι : Type} (F : ι → SSet.{0}) {Y : SSet.{0}}
    (h : ∀ i, F i ⊗ Δ[1] ⟶ Y) (i : ι) :
    (Sigma.ι F i) ▷ Δ[1] ≫ simplicialCylinderDesc F h = h i :=
  (isColimitCofanMkObjOfIsColimit (tensorRight (Δ[1] : SSet)) F (Sigma.ι F) (coproductIsCoproduct F)).fac
    (Cofan.mk Y h) ⟨i⟩

private theorem simplicialCylinder_hom_ext {ι : Type} (F : ι → SSet.{0}) {Y : SSet.{0}}
    {f g : (∐ F) ⊗ Δ[1] ⟶ Y}
    (h : ∀ i, (Sigma.ι F i) ▷ Δ[1] ≫ f = (Sigma.ι F i) ▷ Δ[1] ≫ g) : f = g :=
  (isColimitCofanMkObjOfIsColimit (tensorRight (Δ[1] : SSet)) F (Sigma.ι F) (coproductIsCoproduct F)).hom_ext
    fun ⟨i⟩ => h i

/-- Homotopies on the cells of a relative simplicial skeleton glue to a
homotopy of the next skeleton, fixing the previous skeleton. -/
theorem kanSSet_relativeSkeleton_homotopyExtension
    {Z Y : SSet.{0}} [SSet.KanComplex Y] (R : Z.Subcomplex)
    (d : ℕ) (f : Z ⟶ Y)
    (H : Cell R.ι d → (Δ[d] ⊗ Δ[1] ⟶ Y))
    (h₀ : ∀ c, SSet.ι₀ ≫ H c = c.map ≫ f)
    (hrel : ∀ c, ∂Δ[d].ι ▷ Δ[1] ≫ H c = fst _ _ ≫ ∂Δ[d].ι ≫ c.map ≫ f) :
    ∃ G : Z ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ G = f ∧
      (SSet.skeletonOfMono R.ι d).ι ▷ Δ[1] ≫ G =
        fst _ _ ≫ (SSet.skeletonOfMono R.ι d).ι ≫ f ∧
      ∀ c : Cell R.ι d, c.map ▷ Δ[1] ≫ G = H c := by
  let i := R.ι
  let K := SSet.skeletonOfMono i d
  let L := SSet.skeletonOfMono i (d + 1)
  let T := tensorRight (Δ[1] : SSet)
  let E := (isPushout i d).map T
  let a : (K : SSet) ⊗ Δ[1] ⟶ Y := fst _ _ ≫ K.ι ≫ f
  let B := simplicialCylinderDesc (fun (_ : Cell i d) => Δ[d]) H
  have hc : T.map (t i d) ≫ a = T.map (l i d) ≫ B := by
    apply simplicialCylinder_hom_ext
    intro c
    change c.ιSigmaBoundary ▷ Δ[1] ≫ (t i d ▷ Δ[1]) ≫ a =
      c.ιSigmaBoundary ▷ Δ[1] ≫ (l i d ▷ Δ[1]) ≫ B
    calc
      _ = fst _ _ ≫ ∂Δ[d].ι ≫ c.map ≫ f := by
        dsimp only [a]
        rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc,
          c.ι_t_ι_eq_ι_l_b_ι_assoc, c.ι_b_ι_assoc]
      _ = ∂Δ[d].ι ▷ Δ[1] ≫ H c := (hrel c).symm
      _ = _ := by
        rw [← simplicialCylinderDesc_ι (fun (_ : Cell i d) => Δ[d]) H c,
          ← comp_whiskerRight_assoc, ← c.ι_l, comp_whiskerRight_assoc]
  let J := E.desc a B hc
  have hJ₀ : SSet.ι₀ ≫ J = L.ι ≫ f := by
    apply (isPushout i d).hom_ext
    · rw [← SSet.ι₀_comp_assoc, show (r i d) ▷ Δ[1] ≫ J = a from E.inl_desc _ _ _]
      simp [a, L, K]
    · apply Sigma.hom_ext
      intro c
      rw [← SSet.ι₀_comp_assoc (b i d),
        show (b i d) ▷ Δ[1] ≫ J = B from E.inr_desc _ _ _,
        ← SSet.ι₀_comp_assoc (c.ιSigmaStdSimplex), simplicialCylinderDesc_ι,
        h₀, c.ι_b_ι_assoc]
  obtain ⟨G, hG₀, hG⟩ := kanSSet_homotopyExtension L f J hJ₀
  refine ⟨G, hG₀, ?_, ?_⟩
  · rw [← show r i d ≫ L.ι = K.ι from rfl, comp_whiskerRight_assoc, hG]
    exact E.inl_desc _ _ _
  · intro c
    rw [← c.ι_b_ι, comp_whiskerRight_assoc, comp_whiskerRight_assoc, hG,
      show (b i d) ▷ Δ[1] ≫ J = B from E.inr_desc _ _ _, simplicialCylinderDesc_ι]


open CategoryTheory.Functor.LaxMonoidal

private def simplicialFamilyOfGeometric {Z : SSet.{0}} {X : TopCat.{0}}
    (F : SSet.toTop.obj Z ⊗ TopCat.I ⟶ X) :
    Z ⊗ Δ[1] ⟶ TopCat.toSSet.obj X :=
  sSetTopAdj.unit.app Z ▷ Δ[1] ≫ _ ◁ SSet.stdSimplex.toSSetObjI ≫
    μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map F

@[reassoc]
private theorem simplicialFamilyOfGeometric_precomp {W Z : SSet.{0}} {X : TopCat.{0}}
    (a : W ⟶ Z) (F : SSet.toTop.obj Z ⊗ TopCat.I ⟶ X) :
    a ▷ Δ[1] ≫ simplicialFamilyOfGeometric F =
      simplicialFamilyOfGeometric ((SSet.toTop.map a ▷ TopCat.I) ≫ F) := by
  dsimp only [simplicialFamilyOfGeometric]
  have h : a ≫ sSetTopAdj.unit.app Z =
      sSetTopAdj.unit.app W ≫ TopCat.toSSet.map (SSet.toTop.map a) := sSetTopAdj.unit.naturality a
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
    ← whisker_exchange_assoc, μ_natural_left_assoc, ← Functor.map_comp]

private theorem simplicialFamilyOfGeometric_constTime {Z : SSet.{0}} {X : TopCat.{0}}
    (F : SSet.toTop.obj Z ⟶ X) :
    simplicialFamilyOfGeometric (fst _ _ ≫ F) = fst _ _ ≫ sSetTopAdj.homEquiv _ _ F := by
  dsimp [simplicialFamilyOfGeometric]
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc,
    Category.assoc (sSetTopAdj.unit.app Z ▷ Δ[1]), Category.assoc]
  simp [Adjunction.homEquiv_unit]

/-- A relative homotopy on a realization yields a simplicial homotopy
into the singular set, with the same relative condition. -/
theorem simplicialHomotopy_of_geometricHomotopyRel {Z : SSet.{0}} {X : TopCat.{0}}
    (A : Z.Subcomplex) (f g : SSet.toTop.obj Z ⟶ X)
    (H : TopCat.Homotopy f g)
    (hH : SSet.toTop.map A.ι ▷ TopCat.I ≫ H.h = fst _ _ ≫ SSet.toTop.map A.ι ≫ f) :
    ∃ J : SSet.Homotopy (sSetTopAdj.homEquiv _ _ f) (sSetTopAdj.homEquiv _ _ g),
      A.ι ▷ Δ[1] ≫ J.h = fst _ _ ≫ A.ι ≫ sSetTopAdj.homEquiv _ _ f := by
  let J : SSet.Homotopy (sSetTopAdj.homEquiv _ _ f) (sSetTopAdj.homEquiv _ _ g) :=
    { h := simplicialFamilyOfGeometric H.h
      h₀ := by simp [simplicialFamilyOfGeometric, Adjunction.homEquiv_unit, ← Functor.map_comp]
      h₁ := by simp [simplicialFamilyOfGeometric, Adjunction.homEquiv_unit, ← Functor.map_comp]
      rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩ }
  refine ⟨J, ?_⟩
  change A.ι ▷ Δ[1] ≫ simplicialFamilyOfGeometric H.h = _
  rw [simplicialFamilyOfGeometric_precomp, hH, simplicialFamilyOfGeometric_constTime,
    Adjunction.homEquiv_naturality_left]


private theorem simplicialMap_eq_const_of_range_le {W Y : SSet.{0}}
    (f : W ⟶ Y) {y : Y _⦋0⦌}
    (h : SSet.Subcomplex.range f ≤ SSet.Subcomplex.ofSimplex y) : f = SSet.const y := by
  rw [← SSet.Subcomplex.lift_ι f h, SSet.Subcomplex.ofSimplex_ι, SSet.comp_const]

/-- If simplex maps in dimensions below `q` can be contracted while
fixing their constant boundary, the subcomplex reduced at the chosen
vertex is a simplicial retract. -/
theorem kanSSet_reduction_exists_retraction {Y : SSet.{0}} [SSet.KanComplex Y]
    (y : Y _⦋0⦌) (q : ℕ)
    (hNull : ∀ d : ℕ, d < q → ∀ f : Δ[d] ⟶ Y, ∂Δ[d].ι ≫ f = SSet.const y →
      ∃ H : Δ[d] ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = SSet.const y ∧
        ∂Δ[d].ι ▷ Δ[1] ≫ H = SSet.const y) :
    ∃ r : Y ⟶ (reducedSimplicialSubcomplex (SSet.Subcomplex.ofSimplex y) q : SSet),
      (reducedSimplicialSubcomplex (SSet.Subcomplex.ofSimplex y) q).ι ≫ r = 𝟙 _ := by
  classical
  let A := SSet.Subcomplex.ofSimplex y
  let R := reducedSimplicialSubcomplex A q
  suffices H : ∀ d ≤ q, ∃ f : Y ⟶ Y, R.ι ≫ f = R.ι ∧ (Y.skeleton d).ι ≫ f = SSet.const y by
    obtain ⟨f, hf, hsk⟩ := H q le_rfl
    have hr : SSet.Subcomplex.range f ≤ R :=
      range_le_reducedSimplicialSubcomplex A q f fun k hk z => by
        let z' : (Y.skeleton q).obj _ := ⟨z, Y.mem_skeleton z hk⟩
        have h := congrArg (fun G : (Y.skeleton q : SSet) ⟶ Y => G.app (op ⦋k⦌) z') hsk
        change f.app _ z = (SSet.const (X := (Y.skeleton q : SSet)) y).app _ z' at h
        rw [h]
        exact ⟨(SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op, rfl⟩
    refine ⟨SSet.Subcomplex.lift f hr, ?_⟩
    rw [← cancel_mono R.ι, Category.assoc, SSet.Subcomplex.lift_ι, hf, Category.id_comp]
  intro d
  induction d with
  | zero =>
    intro _
    have hb (B : Y.Subcomplex) (hB : B = ⊥) : B.ι ≫ 𝟙 Y = SSet.const y := by
      subst B
      exact Subsingleton.elim _ _
    exact ⟨𝟙 Y, Category.comp_id _, hb _ (Y.skeleton_zero)⟩
  | succ d ih =>
    intro hd
    have hdq : d < q := Nat.lt_of_succ_le hd
    obtain ⟨f, hf, hsk⟩ := ih hdq.le
    let K := SSet.skeletonOfMono R.ι d
    have incl : Y.skeleton d ≤ K := SSet.skeleton_le_skeletonOfMono R.ι d
    have rincl : R ≤ K := by simp [K, SSet.skeletonOfMono]
    have hbd (c : Cell R.ι d) : ∂Δ[d].ι ≫ c.map ≫ f = SSet.const y := by
      apply simplicialMap_eq_const_of_range_le
      apply range_le_of_dimensionLT (q := d)
      intro k hk z
      let z₀ : Y _⦋k⦌ := (∂Δ[d].ι ≫ c.map).app _ z
      let z' : (Y.skeleton d).obj _ := ⟨z₀, Y.mem_skeleton z₀ hk⟩
      have hh := congrArg (fun g : (Y.skeleton d : SSet) ⟶ Y => g.app (op ⦋k⦌) z') hsk
      change f.app _ z₀ = (SSet.const (X := (Y.skeleton d : SSet)) y).app _ z' at hh
      change f.app _ z₀ ∈ A.obj _
      rw [hh]
      exact ⟨(SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op, rfl⟩
    choose H h₀ h₁ hrel using fun c : Cell R.ι d =>
      hNull d hdq (c.map ≫ f) (hbd c)
    obtain ⟨G, _, hG, hGc⟩ := kanSSet_relativeSkeleton_homotopyExtension R d f H h₀
      (fun c => by rw [hrel, hbd, SSet.comp_const])
    let g : Y ⟶ Y := SSet.ι₁ ≫ G
    have hg : K.ι ≫ g = K.ι ≫ f := by
      dsimp only [g]
      rw [← SSet.ι₁_comp_assoc, hG, SSet.ι₁_fst_assoc]
    have restrict_eq {P : Y.Subcomplex} (hP : P ≤ K) : P.ι ≫ g = P.ι ≫ f := by
      have hh := congrArg (SSet.Subcomplex.homOfLE hP ≫ ·) hg
      simpa only [← Category.assoc, SSet.Subcomplex.homOfLE_ι] using hh
    have hgR : R.ι ≫ g = R.ι := (restrict_eq rincl).trans hf
    have hgsk : (Y.skeleton d).ι ≫ g = SSet.const y := (restrict_eq incl).trans hsk
    refine ⟨g, hgR, ?_⟩
    apply simplicialMap_eq_const_of_range_le
    rw [← SSet.Subcomplex.image_eq_range, SSet.Subcomplex.image_le_iff,
      Y.skeleton_succ, sup_le_iff, iSup_le_iff]
    refine ⟨?_, fun z => ?_⟩
    · simpa only [← SSet.Subcomplex.image_le_iff, SSet.Subcomplex.image_eq_range, hgsk] using
        (show SSet.Subcomplex.range (SSet.const (X := (Y.skeleton d : SSet)) y) ≤ A
          from by
            rintro m _ ⟨z, rfl⟩
            exact ⟨(SimplexCategory.const m.unop ⦋0⦌ 0).op, rfl⟩)
    · rw [SSet.Subcomplex.ofSimplex_le_iff]
      by_cases hz : z.val ∈ Set.range (R.ι.app _)
      · obtain ⟨u, hu⟩ := hz
        have h := congrArg (fun a : (R : SSet) ⟶ Y => a.app (op ⦋d⦌) u) hgR
        change g.app _ (R.ι.app _ u) = R.ι.app _ u at h
        rw [hu] at h
        change g.app _ z.val ∈ A.obj _
        rw [h]
        rw [← reducedSimplicialSubcomplex_obj_eq A hdq]
        exact hu ▸ u.prop
      · let c : Cell R.ι d := ⟨z.val, z.prop, hz⟩
        have he : c.map ≫ g = SSet.const y := by
          dsimp only [g]
          rw [← SSet.ι₁_comp_assoc, hGc, h₁]
        have h := congrArg (fun m : Δ[d] ⟶ Y => SSet.yonedaEquiv m) he
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply] at h
        change g.app _ z.val ∈ A.obj _
        rw [h]
        exact ⟨(SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op, rfl⟩


private theorem homEquiv_const {Z : SSet.{0}} {X : TopCat.{0}} (x : X) :
    (sSetTopAdj.homEquiv Z X) (TopCat.const x) =
      SSet.const (TopCat.toSSetObj₀Equiv.symm x) := by
  simp [Adjunction.homEquiv_unit]

set_option maxHeartbeats 600000 in
/-- The subcomplex of singular simplices with every face below degree
`q` constant at `x` is a simplicial retract if the corresponding lower
homotopy groups at `x` vanish and the target is path connected. -/
theorem reducedSingularSSet_exists_retraction [PathConnectedSpace X] (q : ℕ) (x : X)
    (hπ : ∀ d : ℕ, 0 < d → d < q → Subsingleton (HomotopyGroup.Pi d X x)) :
    let Y := TopCat.toSSet.obj (TopCat.of X)
    let p : Y _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm x
    let R := reducedSimplicialSubcomplex (SSet.Subcomplex.ofSimplex p) q
    ∃ r : Y ⟶ (R : SSet), R.ι ≫ r = 𝟙 _ := by
  dsimp only
  let T := TopCat.of X
  let Y := TopCat.toSSet.obj T
  let p : Y _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm x
  let : SSet.KanComplex Y := singularSSet_kanComplex T
  apply kanSSet_reduction_exists_retraction p q
  intro d hd f hf
  let Z := SSet.toTop.obj (Δ[d] : SSet)
  let A := SSet.boundary.{0} d
  let E := SimplexCategory.toTopHomeo.{0} ⦋d⦌
  let a := (sSetTopAdj.homEquiv Δ[d] T).symm f
  let b : Z ⟶ T := TopCat.const x
  let f' := a.hom.comp (⟨E.symm, E.symm.continuous⟩ : C(StdSimplex ℝ (Fin (d + 1)), Z))
  have ha : SSet.toTop.map A.ι ≫ a = TopCat.const x := by
    apply (sSetTopAdj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, homEquiv_const]
    exact hf
  have hf' (z : StdSimplex ℝ (Fin (d + 1))) (hz : z ∈ simplexCoordinateBoundary d) : f' z = x := by
    obtain ⟨u, hu⟩ := (simplexBoundaryCoordinates d).2.symm ▸ hz
    have hu' : SSet.toTop.map A.ι u = E.symm z := by
      apply E.injective
      exact hu.trans (E.apply_symm_apply z).symm
    rw [show f' z = a (E.symm z) from rfl, ← hu']
    exact congrArg (fun m : SSet.toTop.obj (A : SSet) ⟶ T => m u) ha
  have hcont : ∃ H : ContinuousMap.Homotopy f' (ContinuousMap.const _ x),
      ∀ t z, z ∈ simplexCoordinateBoundary d → H (t, z) = x := by
    cases d with
    | zero =>
      let : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      let P := PathConnectedSpace.somePath (f' default) x
      refine ⟨⟨⟨fun z => P z.1, P.continuous.comp continuous_fst⟩, ?_, ?_⟩, ?_⟩
      · intro z
        exact P.source.trans (congrArg f' (Subsingleton.elim _ _))
      · intro z
        exact P.target
      · rintro t z ⟨i, hi⟩
        exact (one_ne_zero ((StdSimplex.weights_apply_eq_one z i).symm.trans hi)).elim
    | succ d =>
      obtain ⟨H⟩ := simplexMap_homotopicRel_const_of_subsingleton d f' x hf'
        (hπ (d + 1) (Nat.succ_pos d) hd)
      exact ⟨H.toHomotopy, fun t z hz => (H.eq_fst t hz).trans (hf' z hz)⟩
  obtain ⟨H, Hfix⟩ := hcont
  let e : C(Z, StdSimplex ℝ (Fin (d + 1))) := ⟨E, E.continuous⟩
  let F : TopCat.Homotopy a b := (H.compContinuousMap e).cast
    (ContinuousMap.ext fun z => congrArg a (E.symm_apply_apply z)) rfl
  have hF : SSet.toTop.map A.ι ▷ TopCat.I ≫ F.h = fst _ _ ≫ SSet.toTop.map A.ι ≫ a := by
    rw [ha]
    apply TopCat.hom_ext
    ext z : 1
    change H (TopCat.I.homeomorph z.2, E (SSet.toTop.map A.ι z.1)) = x
    apply Hfix
    exact (simplexBoundaryCoordinates d).2 ▸ Set.mem_range_self z.1
  obtain ⟨J, hJ⟩ := simplicialHomotopy_of_geometricHomotopyRel A a b F hF
  refine ⟨J.h, ?_, ?_, ?_⟩
  · exact J.h₀.trans ((sSetTopAdj.homEquiv _ _).apply_symm_apply _)
  · have hb : (sSetTopAdj.homEquiv Δ[d] T) b = SSet.const p :=
      homEquiv_const (Z := Δ[d]) (X := T) x
    exact J.h₁.trans hb
  · rw [hJ, (sSetTopAdj.homEquiv _ _).apply_symm_apply _, hf, SSet.comp_const]


/-- A boundary in the reduced singular chains is detected in the full
singular chain complex. A filling in the full complex is carried back by
the chain map induced by the simplicial retraction. -/
theorem reducedSingularChains_boundary_iff [PathConnectedSpace X] (q : ℕ) (x : X)
    (hπ : ∀ d : ℕ, 0 < d → d < q → Subsingleton (HomotopyGroup.Pi d X x))
    (n : ℕ) :
    let Y := TopCat.toSSet.obj (TopCat.of X)
    let p : Y _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm x
    let R := reducedSimplicialSubcomplex (SSet.Subcomplex.ofSimplex p) q
    let Z := ModuleCat.of ℤ ℤ
    ∀ z : ((R : SSet).chainComplex Z).X n,
      (∃ c : ((R : SSet).chainComplex Z).X (n + 1), ((R : SSet).chainComplex Z).d (n + 1) n c = z) ↔
      ∃ c : (Y.chainComplex Z).X (n + 1),
        (Y.chainComplex Z).d (n + 1) n c = (SSet.chainComplexMap R.ι Z).f n z := by
  dsimp only
  let Y := TopCat.toSSet.obj (TopCat.of X)
  let p : Y _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm x
  let R := reducedSimplicialSubcomplex (SSet.Subcomplex.ofSimplex p) q
  let Z := ModuleCat.of ℤ ℤ
  let I := SSet.chainComplexMap R.ι Z
  obtain ⟨r, hr⟩ := reducedSingularSSet_exists_retraction q x hπ
  let P := SSet.chainComplexMap r Z
  have hp : I ≫ P = 𝟙 _ := by
    change ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Z).map R.ι ≫
      ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj Z).map r = _
    rw [← CategoryTheory.Functor.map_comp, hr, CategoryTheory.Functor.map_id]
  intro z
  change (∃ c : ((R : SSet).chainComplex Z).X (n + 1), _ = z) ↔
    ∃ c : (Y.chainComplex Z).X (n + 1), _ = I.f n z
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨I.f (n + 1) c, ?_⟩
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (I.comm (n + 1) n)) c
    exact h.trans (congrArg (I.f n) hc)
  · rintro ⟨c, hc⟩
    refine ⟨P.f (n + 1) c, ?_⟩
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (P.comm (n + 1) n)) c
    have hi := DFunLike.congr_fun (congrArg
      (fun F => ModuleCat.Hom.hom (HomologicalComplex.Hom.f F n)) hp) z
    exact h.trans ((congrArg (P.f n) hc).trans hi)


/-- Vanishing of a positive cube homotopy group transfers across an
unbased homotopy equivalence of simply connected targets. -/
theorem homotopyGroup_subsingleton_of_homotopyEquiv {Y : Type} [TopologicalSpace Y]
    [SimplyConnectedSpace X] {n : ℕ} (hn : 0 < n) (E : X ≃ₕ Y)
    (hY : ∀ y : Y, Subsingleton (HomotopyGroup.Pi n Y y)) (x : X) :
    Subsingleton (HomotopyGroup.Pi n X x) := by
  let c : GenLoop (Fin n) X x := GenLoop.const
  have hnull (a : GenLoop (Fin n) X x) : GenLoop.Homotopic a c := by
    let f := cubeLoopSphereMap hn a
    let g := E.toFun.comp f
    have hg : g.Nullhomotopic := sphereMap_nullhomotopic_of_subsingleton hn g (hY _)
    obtain ⟨p, hp⟩ := hg
    have h₁ : f.Homotopic (E.invFun.comp g) := by
      simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
        (E.left_inv.comp (Homotopic.refl f)).symm
    have h₂ : (E.invFun.comp g).Homotopic (ContinuousMap.const _ (E.invFun p)) :=
      (Homotopic.refl E.invFun).comp hp
    have hf : f.Homotopic (ContinuousMap.const _ x) :=
      h₁.trans (h₂.trans ⟨(PathConnectedSpace.somePath (E.invFun p) x).toHomotopyConst⟩)
    obtain ⟨H⟩ := sphereMap_homotopicRel_of_homotopic hn (cubeLoopSphereMap_apply_basepoint hn a) hf
    have ha : f.comp (cubeBoundarySphere n) = a.val :=
      ContinuousMap.ext (cubeLoopSphereMap_apply_quotient hn a)
    refine ⟨{ toHomotopy := (H.toHomotopy.compContinuousMap (cubeBoundarySphere n)).cast ha rfl
              prop' := ?_ }⟩
    intro t z hz
    change H (t, cubeBoundarySphere n z) = a z
    rw [cubeBoundarySphere_on_boundary hz]
    exact (H.eq_fst t (Set.mem_singleton _)).trans
      ((cubeLoopSphereMap_apply_basepoint hn a).trans (GenLoop.boundary a z hz).symm)
  refine ⟨fun u v => Quotient.inductionOn₂ u v fun a b => ?_⟩
  exact Quotient.sound ((hnull a).trans (hnull b).symm)


end
end DaisyRips
