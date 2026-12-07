/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.BouquetIntegralHomology
import DaisyRips.Topology.NullMapGluing
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import DaisyRips.Topology.CubeBoundarySphere

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Module Simplicial
open scoped Classical Topology.Homotopy

namespace DaisyRips

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map of integral singular homology induced by a continuous map. -/
def integralSingularHomologyMap (n : ℕ) (f : C(X, Y)) :
    integralSingularHomology n X ⟶ integralSingularHomology n Y :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)

theorem integralSingularHomologyMap_comp (n : ℕ) {Z : Type} [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    integralSingularHomologyMap n (g.comp f) =
      integralSingularHomologyMap n f ≫ integralSingularHomologyMap n g := by
  exact ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map_comp
    (TopCat.ofHom f) (TopCat.ofHom g)

theorem integralSingularHomologyMap_eq_of_homotopic (n : ℕ) {f g : C(X, Y)}
    (H : f.Homotopic g) : integralSingularHomologyMap n f = integralSingularHomologyMap n g := by
  obtain ⟨H⟩ := H
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (show TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) from H) (ModuleCat.of ℤ ℤ) n

@[simp]
theorem integralSingularHomologyMap_id (n : ℕ) :
    integralSingularHomologyMap n (ContinuousMap.id X) = 𝟙 _ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map_id (TopCat.of X)

@[simp]
theorem integralSingularHomologyMap_id_apply (n : ℕ) (u : integralSingularHomology n X) :
    integralSingularHomologyMap n (ContinuousMap.id X) u = u :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (integralSingularHomologyMap_id n)) u

@[simp]
theorem integralSingularHomologyMap_const {n : ℕ} (hn : 0 < n) (y : Y) :
    integralSingularHomologyMap n (ContinuousMap.const X y) = 0 := by
  let f : C(X, Unit) := ContinuousMap.const X ()
  let g : C(Unit, Y) := ContinuousMap.const Unit y
  change integralSingularHomologyMap n (g.comp f) = 0
  rw [integralSingularHomologyMap_comp,
    (isZero_integralSingularHomology_of_contractible n Unit hn.ne').eq_of_src
      (integralSingularHomologyMap n g) 0, Limits.comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of wedge additivity is induced by the two actual inclusions. -/
theorem pointedWedgeIntegralHomologyAdditivityIso_inv
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (p : X) (q : Y) (CX : PointedOpenContraction p) (CY : PointedOpenContraction q)
    (n : ℕ) (hn : 2 ≤ n) :
    (pointedWedgeIntegralHomologyAdditivityIso p q CX CY n hn).inv =
      biprod.desc (integralSingularHomologyMap n (pointedWedgeLeft p q))
        (integralSingularHomologyMap n (pointedWedgeRight p q)) := by
  have left : (⟨Subtype.val, continuous_subtype_val⟩ :
      C(wedgeOpenLeft p q CY, PointedWedge p q)).comp (wedgeOpenLeftSection p q CY) =
      pointedWedgeLeft p q := by
    ext z
    apply (pointedWedgeAxesHomeomorph p q).injective
    exact (pointedWedgeAxesHomeomorph p q).apply_symm_apply _
  have right : (⟨Subtype.val, continuous_subtype_val⟩ :
      C(wedgeOpenRight p q CX, PointedWedge p q)).comp (wedgeOpenRightSection p q CX) =
      pointedWedgeRight p q := by
    ext z
    apply (pointedWedgeAxesHomeomorph p q).injective
    exact (pointedWedgeAxesHomeomorph p q).apply_symm_apply _
  unfold pointedWedgeIntegralHomologyAdditivityIso
  rw [Iso.trans_inv, integralOpenCoverHomologyAdditivityIso_inv]
  apply biprod.hom_ext'
  · simp only [biprod.mapIso_inv, biprod.inl_map_assoc, integralMayerVietorisSecond,
      biprod.inl_desc]
    rw [← left, integralSingularHomologyMap_comp]
    rfl
  · simp only [biprod.mapIso_inv, biprod.inr_map_assoc, integralMayerVietorisSecond,
      biprod.inr_desc]
    rw [← right, integralSingularHomologyMap_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every map between path-connected spaces induces an isomorphism on
ordinary integral zeroth homology. -/
theorem integralSingularHomologyMap_zero_isIso
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) :
    IsIso (integralSingularHomologyMap 0 f) := by
  let R := ModuleCat.of ℤ ℤ
  let SX := TopCat.toSSet.obj (TopCat.of X)
  let SY := TopCat.toSSet.obj (TopCat.of Y)
  let g := TopCat.toSSet.map (TopCat.ofHom f)
  let v : SX _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm (Classical.arbitrary X)
  let a := (SX.chainComplex R).liftCycles (SX.ιChainComplex v) 0 (by simp) (by simp) ≫
    (SX.chainComplex R).homologyπ 0
  let b := (SY.chainComplex R).liftCycles (SY.ιChainComplex (g.app _ v)) 0 (by simp) (by simp) ≫
    (SY.chainComplex R).homologyπ 0
  have ha : a ≫ (TopCat.of X).singularHomology₀ε R = 𝟙 R :=
    SX.liftCycles_ιChainComplex_homologyπ_homology₀ε R v
  have hb : b ≫ (TopCat.of Y).singularHomology₀ε R = 𝟙 R :=
    SY.liftCycles_ιChainComplex_homologyπ_homology₀ε R (g.app _ v)
  have hc : a ≫ integralSingularHomologyMap 0 f = b := by
    change a ≫ HomologicalComplex.homologyMap (SSet.chainComplexMap g R) 0 = b
    dsimp only [a, b]
    simp [SY]
    rfl
  let : IsIso a := (isIso_comp_right_iff a ((TopCat.of X).singularHomology₀ε R)).1
    (ha ▸ inferInstanceAs (IsIso (𝟙 R)))
  let : IsIso b := (isIso_comp_right_iff b ((TopCat.of Y).singularHomology₀ε R)).1
    (hb ▸ inferInstanceAs (IsIso (𝟙 R)))
  exact (isIso_comp_left_iff a (integralSingularHomologyMap 0 f)).1
    (hc ▸ inferInstanceAs (IsIso b))

variable {n : ℕ}

/-- The based homotopy class represented by a cube loop. -/
def cubeLoopClass {x : X} (f : GenLoop (Fin n) X x) : HomotopyGroup.Pi n X x := ⟦f⟧

private theorem cubeLoopClass_mul [Nonempty (Fin n)] {x : X}
    (i : Fin n) (a b : GenLoop (Fin n) X x) :
    cubeLoopClass a * cubeLoopClass b = cubeLoopClass (GenLoop.transAt i b a) :=
  HomotopyGroup.mul_spec (i := i)

/-- The spherical Hurewicz map sends a based homotopy class to the image of
the chosen sphere orientation in integral singular homology. -/
def sphericalHurewicz (hn : 0 < n) (x : X)
    (orientation : integralSingularHomology n (EuclideanSphereModel n)) :
    HomotopyGroup.Pi n X x → integralSingularHomology n X :=
  Quotient.lift (fun f => integralSingularHomologyMap n (cubeLoopSphereMap hn f) orientation)
    (fun f g h => by
      have hh := cubeLoopSphereMap_homotopicRel hn (show GenLoop.Homotopic f g from h)
      obtain ⟨H⟩ := hh
      rw [integralSingularHomologyMap_eq_of_homotopic n ⟨H.toHomotopy⟩])

@[simp]
theorem sphericalHurewicz_sphereMap (hn : 0 < n) {x : X}
    (orientation : integralSingularHomology n (EuclideanSphereModel n))
    (f : C(EuclideanSphereModel n, X)) (hf : f (euclideanSphereBasepoint n) = x) :
    sphericalHurewicz hn x orientation (cubeLoopClass (sphereMapCubeLoop f hf)) =
      integralSingularHomologyMap n f orientation := by
  change integralSingularHomologyMap n (cubeLoopSphereMap hn (sphereMapCubeLoop f hf)) orientation = _
  rw [cubeLoopSphereMap_sphereMapCubeLoop]

private def postcomposeLoop {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y)
    (a : GenLoop (Fin n) X x) : GenLoop (Fin n) Y y :=
  ⟨f.comp a.val, fun _ ht => (congrArg f (GenLoop.boundary a _ ht)).trans hf⟩

private theorem postcomposeLoop_transAt {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y)
    (i : Fin n) (a b : GenLoop (Fin n) X x) :
    postcomposeLoop f hf (GenLoop.transAt i a b) =
      GenLoop.transAt i (postcomposeLoop f hf a) (postcomposeLoop f hf b) := by
  apply GenLoop.ext
  intro t
  change f ((GenLoop.transAt i a b) t) = _
  unfold GenLoop.transAt
  change f (if _ then a _ else b _) = if _ then f (a _) else f (b _)
  split_ifs <;> rfl

private theorem sphereMap_postcomposeLoop (hn : 0 < n) {x : X} {y : Y}
    (f : C(X, Y)) (hf : f x = y) (a : GenLoop (Fin n) X x) :
    cubeLoopSphereMap hn (postcomposeLoop f hf a) = f.comp (cubeLoopSphereMap hn a) := by
  ext z
  obtain ⟨t, rfl⟩ := (cubeBoundarySphere_isQuotientMap n hn).surjective z
  simp only [cubeLoopSphereMap_apply_quotient, ContinuousMap.comp_apply]
  rfl

theorem sphericalHurewicz_postcompose (hn : 0 < n) {x : X} {y : Y}
    (w : integralSingularHomology n (EuclideanSphereModel n))
    (f : C(X, Y)) (hf : f x = y) (a : GenLoop (Fin n) X x) :
    sphericalHurewicz hn y w (cubeLoopClass (postcomposeLoop f hf a)) =
      integralSingularHomologyMap n f (sphericalHurewicz hn x w (cubeLoopClass a)) := by
  change integralSingularHomologyMap n (cubeLoopSphereMap hn (postcomposeLoop f hf a)) w = _
  rw [sphereMap_postcomposeLoop hn, integralSingularHomologyMap_comp]
  rfl

private theorem wedgeHomology_projections_apply
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (p : X) (q : Y) (CX : PointedOpenContraction p) (CY : PointedOpenContraction q)
    (hn : 2 ≤ n) (z : integralSingularHomology n (PointedWedge p q)) :
    z = integralSingularHomologyMap n (pointedWedgeLeft p q)
          (integralSingularHomologyMap n (pointedWedgeProjectionLeft p q) z) +
        integralSingularHomologyMap n (pointedWedgeRight p q)
          (integralSingularHomologyMap n (pointedWedgeProjectionRight p q) z) := by
  let L := integralSingularHomologyMap n (pointedWedgeLeft p q)
  let R := integralSingularHomologyMap n (pointedWedgeRight p q)
  let P := integralSingularHomologyMap n (pointedWedgeProjectionLeft p q)
  let Q := integralSingularHomologyMap n (pointedWedgeProjectionRight p q)
  have LP : L ≫ P = 𝟙 _ := by
    rw [← integralSingularHomologyMap_comp]
    exact integralSingularHomologyMap_id n
  have LQ : L ≫ Q = 0 := by
    rw [← integralSingularHomologyMap_comp]
    exact integralSingularHomologyMap_const (by omega) q
  have RP : R ≫ P = 0 := by
    rw [← integralSingularHomologyMap_comp]
    exact integralSingularHomologyMap_const (by omega) p
  have RQ : R ≫ Q = 𝟙 _ := by
    rw [← integralSingularHomologyMap_comp]
    exact integralSingularHomologyMap_id n
  let e := pointedWedgeIntegralHomologyAdditivityIso p q CX CY n hn
  have he : e.inv = biprod.desc L R := pointedWedgeIntegralHomologyAdditivityIso_inv p q CX CY n hn
  have heP : e.inv ≫ P = biprod.fst := by
    rw [he]
    apply biprod.hom_ext' <;> simp [LP, RP]
  have heQ : e.inv ≫ Q = biprod.snd := by
    rw [he]
    apply biprod.hom_ext' <;> simp [LQ, RQ]
  have h : P ≫ L + Q ≫ R = 𝟙 _ := by
    apply (cancel_epi e.inv).mp
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, heP, heQ, Category.comp_id, he]
    apply biprod.hom_ext' <;> simp [Preadditive.comp_add]
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) z).symm

set_option backward.isDefEq.respectTransparency false in
/-- Concatenation of cube loops represents addition of spherical homology
classes. The pinch on the source sphere is checked against both projections. -/
theorem sphericalHurewicz_transAt (hn : 2 ≤ n) {x : X}
    (orientation : integralSingularHomology n (EuclideanSphereModel n))
    (i : Fin n) (f g : GenLoop (Fin n) X x) :
    sphericalHurewicz (by omega) x orientation (cubeLoopClass (GenLoop.transAt i f g)) =
      sphericalHurewicz (by omega) x orientation (cubeLoopClass f) +
        sphericalHurewicz (by omega) x orientation (cubeLoopClass g) := by
  let S := EuclideanSphereModel n
  let p := euclideanSphereBasepoint n
  let o := pointedWedgePoint p p
  let L := pointedWedgeLeft p p
  let R := pointedWedgeRight p p
  let P := pointedWedgeProjectionLeft p p
  let Q := pointedWedgeProjectionRight p p
  let hn' : 0 < n := by omega
  let : Nonempty (Fin n) := ⟨i⟩
  let c : GenLoop (Fin n) S p := sphereMapCubeLoop (ContinuousMap.id S) rfl
  let a : GenLoop (Fin n) (PointedWedge p p) o := postcomposeLoop L rfl c
  let b : GenLoop (Fin n) (PointedWedge p p) o := postcomposeLoop R (pointedWedge_glue p p).symm c
  let pinch : GenLoop (Fin n) (PointedWedge p p) o := GenLoop.transAt i a b
  let w := sphericalHurewicz hn' o orientation (cubeLoopClass pinch)
  have hp : integralSingularHomologyMap n P w = orientation := by
    dsimp only [w]
    rw [← sphericalHurewicz_postcompose hn' orientation P (pointedWedgeProjectionLeft_point p p) pinch]
    have he : postcomposeLoop P (pointedWedgeProjectionLeft_point p p) pinch =
        GenLoop.transAt i c GenLoop.const := by
      dsimp only [pinch]
      rw [postcomposeLoop_transAt]
      rfl
    rw [he, ← cubeLoopClass_mul i, show cubeLoopClass GenLoop.const = (1 : HomotopyGroup.Pi n S p)
      from HomotopyGroup.one_def.symm, one_mul]
    exact (sphericalHurewicz_sphereMap hn' orientation (ContinuousMap.id S) rfl).trans
      (integralSingularHomologyMap_id_apply n orientation)
  have hq : integralSingularHomologyMap n Q w = orientation := by
    dsimp only [w]
    rw [← sphericalHurewicz_postcompose hn' orientation Q (pointedWedgeProjectionRight_point p p) pinch]
    have he : postcomposeLoop Q (pointedWedgeProjectionRight_point p p) pinch =
        GenLoop.transAt i GenLoop.const c := by
      dsimp only [pinch]
      rw [postcomposeLoop_transAt]
      rfl
    rw [he, ← cubeLoopClass_mul i, show cubeLoopClass GenLoop.const = (1 : HomotopyGroup.Pi n S p)
      from HomotopyGroup.one_def.symm, mul_one]
    exact (sphericalHurewicz_sphereMap hn' orientation (ContinuousMap.id S) rfl).trans
      (integralSingularHomologyMap_id_apply n orientation)
  let F := cubeLoopSphereMap hn' f
  let G := cubeLoopSphereMap hn' g
  let hFG : F p = G p :=
    (cubeLoopSphereMap_apply_basepoint hn' f).trans (cubeLoopSphereMap_apply_basepoint hn' g).symm
  let W := pointedWedgeDesc p p F G hFG
  have hW : W o = x := cubeLoopSphereMap_apply_basepoint hn' f
  have hf : postcomposeLoop W hW a = f := by
    apply GenLoop.ext
    intro t
    exact cubeLoopSphereMap_apply_quotient hn' f t
  have hg : postcomposeLoop W hW b = g := by
    apply GenLoop.ext
    intro t
    exact cubeLoopSphereMap_apply_quotient hn' g t
  have he : postcomposeLoop W hW pinch = GenLoop.transAt i f g := by
    dsimp only [pinch]
    rw [postcomposeLoop_transAt, hf, hg]
  rw [← he, sphericalHurewicz_postcompose hn' orientation W hW pinch]
  change integralSingularHomologyMap n W w = _
  rw [wedgeHomology_projections_apply p p (spherePointedOpenContraction n)
    (spherePointedOpenContraction n) hn w, hp, hq, map_add]
  have hL : W.comp L = F := rfl
  have hR : W.comp R = G := rfl
  have happ (k : C(S, PointedWedge p p)) :
      integralSingularHomologyMap n (W.comp k) orientation =
        integralSingularHomologyMap n W (integralSingularHomologyMap n k orientation) := by
    rw [integralSingularHomologyMap_comp]
    rfl
  rw [← happ L, ← happ R, hL, hR]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- With Mathlib's multiplicative notation for homotopy groups, the
spherical Hurewicz map is a homomorphism to the multiplicatively tagged
integral homology group. -/
def sphericalHurewiczHom [Nonempty (Fin n)] (hn : 2 ≤ n) (x : X)
    (w : integralSingularHomology n (EuclideanSphereModel n)) :
    HomotopyGroup.Pi n X x →* Multiplicative (integralSingularHomology n X) := by
  let i : Fin n := ⟨0, by omega⟩
  refine MonoidHom.mk' (fun a => Multiplicative.ofAdd (sphericalHurewicz (by omega) x w a)) ?_
  intro u v
  refine Quotient.inductionOn₂ u v fun a b => ?_
  let H := sphericalHurewicz (by omega) x w
  change Multiplicative.ofAdd (H (cubeLoopClass a * cubeLoopClass b)) =
    Multiplicative.ofAdd (H (cubeLoopClass a) + H (cubeLoopClass b))
  rw [cubeLoopClass_mul i]
  exact congrArg Multiplicative.ofAdd
    ((sphericalHurewicz_transAt hn w i b a).trans (add_comm _ _))

/-- The orientation of a sphere generates its spherical Hurewicz image whenever
its top integral homology is freely generated by that orientation. -/
theorem sphere_sphericalHurewicz_surjective (hn : 2 ≤ n)
    (e : integralSingularHomology n (EuclideanSphereModel n) ≅ ModuleCat.of ℤ ℤ) :
    Function.Surjective (sphericalHurewicz (by omega) (euclideanSphereBasepoint n)
      (e.inv (1 : ℤ))) := by
  let S := EuclideanSphereModel n
  let p := euclideanSphereBasepoint n
  let w := e.inv (1 : ℤ)
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let c : HomotopyGroup.Pi n S p := cubeLoopClass (sphereMapCubeLoop (ContinuousMap.id S) rfl)
  let H := sphericalHurewiczHom hn p w
  have hc : H c = Multiplicative.ofAdd w := by
    change Multiplicative.ofAdd (sphericalHurewicz (by omega) p w c) = _
    exact congrArg Multiplicative.ofAdd
      ((sphericalHurewicz_sphereMap (by omega) w (ContinuousMap.id S) rfl).trans
        (integralSingularHomologyMap_id_apply n w))
  intro y
  let m : ℤ := e.hom y
  use c ^ m
  have h := (map_zpow H c m).trans (congrArg (· ^ m) hc)
  have hy : m • w = y := by
    change m • e.inv (1 : ℤ) = y
    rw [← map_zsmul]
    change e.inv (m * 1) = y
    rw [mul_one]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) y
  have hw : (Multiplicative.ofAdd w ^ m).toAdd = m • w := rfl
  exact (congrArg Multiplicative.toAdd h).trans (hw.trans hy)

set_option backward.isDefEq.respectTransparency false in
/-- The Hurewicz map is surjective in the sphere dimension of any finite
bouquet, using the actual homology classes of its sphere maps. -/
theorem sphereBouquet_sphericalHurewicz_surjective (hn : 2 ≤ n)
    (e : integralSingularHomology n (EuclideanSphereModel n) ≅ ModuleCat.of ℤ ℤ)
    (b : ℕ) :
    Function.Surjective (sphericalHurewicz (by omega) (sphereBouquetBasepoint n b)
      (e.inv (1 : ℤ))) := by
  let w := e.inv (1 : ℤ)
  let hn' : 0 < n := by omega
  induction b with
  | zero =>
    intro y
    let : Subsingleton (integralSingularHomology n (SphereBouquet n 0)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (isZero_integralSingularHomology_of_contractible n (SphereBouquet n 0) hn'.ne')
    exact ⟨cubeLoopClass GenLoop.const, Subsingleton.elim _ _⟩
  | succ b ih =>
    let p := sphereBouquetBasepoint n b
    let q := euclideanSphereBasepoint n
    let L := pointedWedgeLeft p q
    let R := pointedWedgeRight p q
    let P := pointedWedgeProjectionLeft p q
    let Q := pointedWedgeProjectionRight p q
    intro y
    change integralSingularHomology n (PointedWedge p q) at y
    obtain ⟨⟨a⟩, ha⟩ := ih (integralSingularHomologyMap n P y)
    obtain ⟨⟨b₀⟩, hb⟩ :=
      sphere_sphericalHurewicz_surjective hn e (integralSingularHomologyMap n Q y)
    let a' := postcomposeLoop L rfl a
    let b' := postcomposeLoop R (pointedWedge_glue p q).symm b₀
    let i : Fin n := ⟨0, hn'⟩
    refine ⟨cubeLoopClass (GenLoop.transAt i a' b'), ?_⟩
    change sphericalHurewicz hn' (pointedWedgePoint p q) w (cubeLoopClass (GenLoop.transAt i a' b')) = y
    rw [sphericalHurewicz_transAt hn]
    dsimp only [a', b']
    rw [sphericalHurewicz_postcompose, sphericalHurewicz_postcompose]
    change sphericalHurewicz hn' p w (cubeLoopClass a) = _ at ha
    change sphericalHurewicz hn' q w (cubeLoopClass b₀) = _ at hb
    rw [ha, hb]
    exact (wedgeHomology_projections_apply p q (sphereBouquetPointedOpenContraction n b)
      (spherePointedOpenContraction n) hn y).symm

/-- Transport the spherical representatives to any space equipped with a
homotopy equivalence from such a bouquet. -/
theorem sphericalHurewicz_surjective_of_bouquet (hn : 2 ≤ n)
    (e : integralSingularHomology n (EuclideanSphereModel n) ≅ ModuleCat.of ℤ ℤ)
    (b : ℕ) (E : SphereBouquet n b ≃ₕ X) :
    Function.Surjective (sphericalHurewicz (by omega) (E (sphereBouquetBasepoint n b))
      (e.inv (1 : ℤ))) := by
  intro y
  let w := e.inv (1 : ℤ)
  let y₀ := integralSingularHomologyMap n E.invFun y
  obtain ⟨⟨a⟩, ha⟩ := sphereBouquet_sphericalHurewicz_surjective hn e b y₀
  refine ⟨cubeLoopClass (postcomposeLoop E.toFun rfl a), ?_⟩
  rw [sphericalHurewicz_postcompose]
  change sphericalHurewicz (by omega) (sphereBouquetBasepoint n b) w (cubeLoopClass a) = y₀ at ha
  rw [ha]
  have h := integralSingularHomologyMap_eq_of_homotopic n E.right_inv
  rw [integralSingularHomologyMap_comp, integralSingularHomologyMap_id] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) y

/-- Embed the indexed sphere summand in a finite bouquet. -/
def sphereBouquetSummand (n : ℕ) :
    (b : ℕ) → Fin b → C(EuclideanSphereModel n, SphereBouquet n b) :=
  Nat.rec (motive := fun b => Fin b → C(EuclideanSphereModel n, SphereBouquet n b))
    (fun i => i.elim0)
    (fun b F =>
      let p := sphereBouquetBasepoint n b
      let q := euclideanSphereBasepoint n
      Fin.cases (pointedWedgeRight p q) (fun j => (pointedWedgeLeft p q).comp (F j)))

/-- A family of spheres based at the same point glues to a based bouquet
map with the prescribed restriction to every summand. -/
theorem sphereBouquet_exists_map_of_sphereMaps (b : ℕ) {x : X}
    (f : Fin b → C(EuclideanSphereModel n, X))
    (hf : ∀ i, f i (euclideanSphereBasepoint n) = x) :
    ∃ F : C(SphereBouquet n b, X), F (sphereBouquetBasepoint n b) = x ∧
      ∀ i, F.comp (sphereBouquetSummand n b i) = f i := by
  induction b with
  | zero =>
    exact ⟨ContinuousMap.const _ x, rfl, fun i => i.elim0⟩
  | succ b ih =>
    obtain ⟨F, hF, hFcomp⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    let p := sphereBouquetBasepoint n b
    let q := euclideanSphereBasepoint n
    let G := pointedWedgeDesc p q F (f 0) (hF.trans (hf 0).symm)
    refine ⟨G, hF, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact hFcomp j

set_option backward.isDefEq.respectTransparency false in
/-- A linear map out of the top homology of a finite sphere bouquet
is determined by the oriented classes of its summands. -/
theorem sphereBouquet_integralHomology_hom_ext {n : ℕ} (hn : 2 ≤ n)
    (e : integralSingularHomology n (EuclideanSphereModel n) ≅ ModuleCat.of ℤ ℤ)
    {M : Type*} [AddCommGroup M] [Module ℤ M] {b : ℕ}
    (f g : integralSingularHomology n (SphereBouquet n b) →ₗ[ℤ] M)
    (h : ∀ i, f (integralSingularHomologyMap n (sphereBouquetSummand n b i) (e.inv (1 : ℤ))) =
      g (integralSingularHomologyMap n (sphereBouquetSummand n b i) (e.inv (1 : ℤ)))) : f = g := by
  let w := e.inv (1 : ℤ)
  induction b with
  | zero =>
    let : Subsingleton (integralSingularHomology n (SphereBouquet n 0)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (isZero_integralSingularHomology_of_contractible n (SphereBouquet n 0) (by omega))
    apply LinearMap.ext
    intro z
    rw [Subsingleton.elim z 0, map_zero, map_zero]
  | succ b ih =>
    let p := sphereBouquetBasepoint n b
    let q := euclideanSphereBasepoint n
    let L := integralSingularHomologyMap n (pointedWedgeLeft p q)
    let R := integralSingularHomologyMap n (pointedWedgeRight p q)
    have hL : f.comp L.hom = g.comp L.hom := by
      apply ih
      intro i
      have hh := h i.succ
      let v := (pointedWedgeLeft p q).comp (sphereBouquetSummand n b i)
      change f (integralSingularHomologyMap n v w) = g (integralSingularHomologyMap n v w) at hh
      dsimp only [v] at hh
      rw [integralSingularHomologyMap_comp] at hh
      exact hh
    have hR : f.comp R.hom = g.comp R.hom := by
      apply LinearMap.ext
      intro z
      let m : ℤ := e.hom z
      have hz : z = m • w := by
        change z = m • e.inv (1 : ℤ)
        rw [← map_zsmul]
        change z = e.inv (m * 1)
        rw [mul_one]
        exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) z).symm
      rw [hz, map_zsmul, map_zsmul]
      exact congrArg (m • ·) (h 0)
    apply LinearMap.ext
    intro z
    rw [wedgeHomology_projections_apply p q (sphereBouquetPointedOpenContraction n b)
      (spherePointedOpenContraction n) hn z, map_add, map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun hL _) (DFunLike.congr_fun hR _)

/-- If homology classes in the target are spherical, every homomorphism
from the top homology of a finite sphere bouquet is induced by a based map. -/
theorem sphereBouquet_exists_map_realizing_homologyHom (hn : 2 ≤ n)
    (e : integralSingularHomology n (EuclideanSphereModel n) ≅ ModuleCat.of ℤ ℤ)
    (b : ℕ) {x : X} (hs : Function.Surjective (sphericalHurewicz (by omega) x (e.inv (1 : ℤ))))
    (u : integralSingularHomology n (SphereBouquet n b) ⟶ integralSingularHomology n X) :
    ∃ F : C(SphereBouquet n b, X), F (sphereBouquetBasepoint n b) = x ∧
      integralSingularHomologyMap n F = u := by
  let w := e.inv (1 : ℤ)
  choose c hc using fun i => hs (u (integralSingularHomologyMap n (sphereBouquetSummand n b i) w))
  choose a ha using fun i => Quotient.exists_rep (c i)
  let f (i : Fin b) := cubeLoopSphereMap (by omega) (a i)
  obtain ⟨F, hF, hFi⟩ := sphereBouquet_exists_map_of_sphereMaps b f
    (fun i => cubeLoopSphereMap_apply_basepoint (by omega) (a i))
  refine ⟨F, hF, ?_⟩
  apply ModuleCat.hom_injective
  apply sphereBouquet_integralHomology_hom_ext hn e
  intro i
  have he : integralSingularHomologyMap n (f i) w =
      u (integralSingularHomologyMap n (sphereBouquetSummand n b i) w) := by
    change sphericalHurewicz (by omega) x w (cubeLoopClass (a i)) = _
    exact (congrArg (sphericalHurewicz (by omega) x w) (ha i)).trans (hc i)
  rw [← hFi i, integralSingularHomologyMap_comp] at he
  exact he

/-- The bouquet map obtained by gluing based representatives of a basis
induces an isomorphism in the sphere dimension. -/
theorem sphereBouquet_exists_map_of_homologyBasis (hn : 2 ≤ n)
    (e : integralSingularHomology n (EuclideanSphereModel n) ≅ ModuleCat.of ℤ ℤ)
    (b : ℕ) (B : Basis (Fin b) ℤ (integralSingularHomology n X)) {x : X}
    (hs : Function.Surjective (sphericalHurewicz (by omega) x (e.inv (1 : ℤ)))) :
    ∃ F : C(SphereBouquet n b, X), F (sphereBouquetBasepoint n b) = x ∧
      (∀ i, integralSingularHomologyMap n (F.comp (sphereBouquetSummand n b i))
        (e.inv (1 : ℤ)) = B i) ∧ IsIso (integralSingularHomologyMap n F) := by
  let w := e.inv (1 : ℤ)
  choose c hc using fun i => hs (B i)
  choose a ha using fun i => Quotient.exists_rep (c i)
  let f (i : Fin b) := cubeLoopSphereMap (by omega) (a i)
  have he (i : Fin b) : integralSingularHomologyMap n (f i) w = B i := by
    change sphericalHurewicz (by omega) x w (cubeLoopClass (a i)) = B i
    exact (congrArg (sphericalHurewicz (by omega) x w) (ha i)).trans (hc i)
  obtain ⟨F, hF, hFi⟩ := sphereBouquet_exists_map_of_sphereMaps b f
    (fun i => cubeLoopSphereMap_apply_basepoint (by omega) (a i))
  have hi (i : Fin b) : integralSingularHomologyMap n (F.comp (sphereBouquetSummand n b i)) w =
      B i := (congrArg (fun g => integralSingularHomologyMap n g w) (hFi i)).trans (he i)
  let H := integralSingularHomologyMap n F
  refine ⟨F, hF, hi, ?_⟩
  have hsH : Function.Surjective H := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← B.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    use integralSingularHomologyMap n (sphereBouquetSummand n b i) w
    have h := hi i
    rw [integralSingularHomologyMap_comp] at h
    exact h
  let A := (sphereBouquetIntegralHomologyIsoOfSphere n n hn e b).toLinearEquiv
  let C := B.equivFun
  let T : Module.End ℤ (Fin b → ℤ) := C.toLinearMap.comp (H.hom.comp A.symm.toLinearMap)
  have hT : Function.Injective T := Module.End.injective_of_surjective_fin
    (C.surjective.comp (hsH.comp A.symm.surjective))
  have hH : Function.Injective H := by
    intro v z hvz
    apply A.injective
    apply hT
    exact congrArg C (show H (A.symm (A v)) = H (A.symm (A z)) by simpa using hvz)
  let E := (LinearEquiv.ofBijective H.hom ⟨hH, hsH⟩).toModuleIso
  exact (inferInstance : IsIso E.hom)

end
end DaisyRips
