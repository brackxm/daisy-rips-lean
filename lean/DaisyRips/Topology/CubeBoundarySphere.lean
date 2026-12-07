/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SphereBouquets
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Homotopy.HomotopyGroup

open Set Function Topology ContinuousMap Metric Module Submodule
open scoped Classical unitInterval Topology Topology.Homotopy OnePoint

namespace DaisyRips

noncomputable section

private theorem cubeBoundary_closed (n : ℕ) : IsClosed (Cube.boundary (Fin n)) := by
  have h : Cube.boundary (Fin n) = ⋃ i : Fin n, ((fun x : I^(Fin n) => x i) ⁻¹' ({0, 1} : Set I)) := by
    ext x
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)

private abbrev CubeInterior (n : ℕ) := ↥(Cube.boundary (Fin n))ᶜ

private def cubeInteriorHomeomorphOpenInterval (n : ℕ) :
    CubeInterior n ≃ₜ (Fin n → Set.Ioo (0 : ℝ) 1) where
  toFun x i := ⟨(x.val i : ℝ), by
    have hx : ¬ (x.val i = 0 ∨ x.val i = 1) := fun h => x.prop ⟨i, h⟩
    exact ⟨lt_of_le_of_ne (x.val i).prop.1 (fun h => hx (Or.inl (Subtype.ext h.symm))),
      lt_of_le_of_ne (x.val i).prop.2 (fun h => hx (Or.inr (Subtype.ext h)))⟩⟩
  invFun x := ⟨fun i => ⟨(x i).val, (x i).prop.1.le, (x i).prop.2.le⟩, by
    rintro ⟨i, h | h⟩
    · exact (x i).prop.1.ne (congrArg Subtype.val h).symm
    · exact (x i).prop.2.ne (congrArg Subtype.val h)⟩
  left_inv x := Subtype.ext (funext fun _ => Subtype.ext rfl)
  right_inv x := funext fun _ => Subtype.ext rfl
  continuous_toFun := continuous_pi fun i =>
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_pi fun i =>
    (continuous_subtype_val.comp (continuous_apply i)).subtype_mk _).subtype_mk _

private def realHomeomorphOpenUnitInterval : ℝ ≃ₜ Set.Ioo (0 : ℝ) 1 :=
  (orderIsoIooNegOneOne ℝ).toHomeomorph.trans
    { toFun := fun x => ⟨(x.val + 1) / 2, by constructor <;> linarith [x.prop.1, x.prop.2]⟩
      invFun := fun x => ⟨2 * x.val - 1, by constructor <;> linarith [x.prop.1, x.prop.2]⟩
      left_inv := fun x => Subtype.ext (by dsimp; ring)
      right_inv := fun x => Subtype.ext (by dsimp; ring)
      continuous_toFun := ((continuous_subtype_val.add continuous_const).div_const _).subtype_mk
        (fun x => by
          change (x.val + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1
          constructor <;> linarith [x.prop.1, x.prop.2])
      continuous_invFun := ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk
        (fun x => by
          change 2 * x.val - 1 ∈ Set.Ioo (-1 : ℝ) 1
          constructor <;> linarith [x.prop.1, x.prop.2]) }

private def cubeInteriorHomeomorphReal (n : ℕ) : CubeInterior n ≃ₜ (Fin n → ℝ) :=
  (cubeInteriorHomeomorphOpenInterval n).trans
    (Homeomorph.piCongrRight fun _ => realHomeomorphOpenUnitInterval.symm)

private def cubeInteriorOnePointSphere (n : ℕ) : OnePoint (CubeInterior n) ≃ₜ EuclideanSphereModel n := by
  let p := euclideanSphereBasepoint n
  have hp : ‖p.val‖ = 1 := norm_eq_of_mem_sphere p
  have hp₀ : p.val ≠ 0 := by intro h; simp [h] at hp
  letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩
  have hdim : finrank ℝ (ℝ ∙ p.val)ᗮ = n := finrank_orthogonal_span_singleton hp₀
  let e : (Fin n → ℝ) ≃L[ℝ] (ℝ ∙ p.val)ᗮ :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [hdim])).some
  exact ((cubeInteriorHomeomorphReal n).trans e.toHomeomorph).onePointCongr.trans
    (onePointHyperplaneHomeoUnitSphere hp)

private theorem cubeInteriorOnePointSphere_infty (n : ℕ) :
    cubeInteriorOnePointSphere n (∞ : OnePoint (CubeInterior n)) = euclideanSphereBasepoint n := rfl

private def cubeCollapse (n : ℕ) (x : I^(Fin n)) : OnePoint (CubeInterior n) :=
  if hx : x ∈ Cube.boundary (Fin n) then ∞ else ↑(⟨x, hx⟩ : CubeInterior n)

private theorem cubeCollapse_continuous (n : ℕ) : Continuous (cubeCollapse n) := by
  rw [continuous_def]
  intro U hU
  let S : Set (CubeInterior n) := (↑) ⁻¹' U
  have image_iff {T : Set (CubeInterior n)} {x : I^(Fin n)}
      (hx : x ∉ Cube.boundary (Fin n)) :
      x ∈ Subtype.val '' T ↔ (⟨x, hx⟩ : CubeInterior n) ∈ T := by
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact (Subtype.ext hxy : y = ⟨x, hx⟩) ▸ hy
    · intro h
      exact ⟨⟨x, hx⟩, h, rfl⟩
  have not_mem_image {T : Set (CubeInterior n)} {x : I^(Fin n)}
      (hx : x ∈ Cube.boundary (Fin n)) : x ∉ Subtype.val '' T := by
    rintro ⟨y, _, rfl⟩
    exact y.prop hx
  by_cases hu : ∞ ∈ U
  · have hc : IsCompact Sᶜ := (OnePoint.isOpen_def.mp hU).1 hu
    have pre : cubeCollapse n ⁻¹' U = (Subtype.val '' Sᶜ)ᶜ := by
      ext x
      by_cases hx : x ∈ Cube.boundary (Fin n)
      · simp [cubeCollapse, hx, hu, not_mem_image hx]
      · simp [cubeCollapse, hx, image_iff hx, S]
    rw [pre]
    exact (hc.image continuous_subtype_val).isClosed.isOpen_compl
  · have pre : cubeCollapse n ⁻¹' U = Subtype.val '' S := by
      ext x
      by_cases hx : x ∈ Cube.boundary (Fin n)
      · simp [cubeCollapse, hx, hu, not_mem_image hx]
      · simp [cubeCollapse, hx, image_iff hx, S]
    rw [pre]
    exact (cubeBoundary_closed n).isOpen_compl.isOpenMap_subtype_val _ (OnePoint.isOpen_def.mp hU).2

/-- Collapse the boundary of the closed cube to the basepoint of the sphere. -/
def cubeBoundarySphere (n : ℕ) : C(I^(Fin n), EuclideanSphereModel n) :=
  ⟨cubeInteriorOnePointSphere n ∘ cubeCollapse n,
    (cubeInteriorOnePointSphere n).continuous.comp (cubeCollapse_continuous n)⟩

theorem cubeBoundarySphere_on_boundary {n : ℕ} {x : I^(Fin n)}
    (hx : x ∈ Cube.boundary (Fin n)) : cubeBoundarySphere n x = euclideanSphereBasepoint n := by
  change cubeInteriorOnePointSphere n (cubeCollapse n x) = _
  rw [cubeCollapse, dite_eq_left hx, cubeInteriorOnePointSphere_infty]

/-- For positive dimension this is the compact Hausdorff quotient by the boundary. -/
theorem cubeBoundarySphere_isQuotientMap (n : ℕ) (hn : 0 < n) :
    IsQuotientMap (cubeBoundarySphere n) := by
  apply IsQuotientMap.of_surjective_continuous _ (cubeBoundarySphere n).continuous
  refine (cubeInteriorOnePointSphere n).surjective.comp ?_
  intro x
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨fun _ => 0, ?_⟩
    rw [cubeCollapse, dite_eq_left (show (fun _ => 0) ∈ Cube.boundary (Fin n) from
      ⟨⟨0, hn⟩, Or.inl rfl⟩)]
  | coe x =>
    refine ⟨x.val, ?_⟩
    rw [cubeCollapse, dite_eq_right (show x.val ∉ Cube.boundary (Fin n) from x.prop)]

/-- The nontrivial fibres of the cube quotient consist exactly of boundary points. -/
theorem cubeBoundarySphere_eq_iff {n : ℕ} {x y : I^(Fin n)} :
    cubeBoundarySphere n x = cubeBoundarySphere n y ↔
      x = y ∨ x ∈ Cube.boundary (Fin n) ∧ y ∈ Cube.boundary (Fin n) := by
  constructor
  · intro h
    have he := (cubeInteriorOnePointSphere n).injective h
    by_cases hx : x ∈ Cube.boundary (Fin n) <;> by_cases hy : y ∈ Cube.boundary (Fin n)
    · exact Or.inr ⟨hx, hy⟩
    · simp [cubeCollapse, hx, hy] at he
    · simp [cubeCollapse, hx, hy] at he
    · exact Or.inl (congrArg Subtype.val (by simpa [cubeCollapse, hx, hy] using he :
        (⟨x, hx⟩ : CubeInterior n) = ⟨y, hy⟩))
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [cubeBoundarySphere_on_boundary hx, cubeBoundarySphere_on_boundary hy]

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {x : X}

/-- Regard a cube loop as a based map from the sphere. -/
def cubeLoopSphereMap (hn : 0 < n) (f : GenLoop (Fin n) X x) :
    C(EuclideanSphereModel n, X) :=
  (cubeBoundarySphere_isQuotientMap n hn).lift f.val fun _ _ h => by
    rcases cubeBoundarySphere_eq_iff.mp h with rfl | ⟨ha, hb⟩
    · rfl
    · exact (GenLoop.boundary f _ ha).trans (GenLoop.boundary f _ hb).symm

@[simp]
theorem cubeLoopSphereMap_apply_quotient (hn : 0 < n) (f : GenLoop (Fin n) X x)
    (a : I^(Fin n)) : cubeLoopSphereMap hn f (cubeBoundarySphere n a) = f a := by
  have h : (cubeLoopSphereMap hn f).comp (cubeBoundarySphere n) = f.val :=
    (cubeBoundarySphere_isQuotientMap n hn).lift_comp f.val _
  exact DFunLike.congr_fun h a

@[simp]
theorem cubeLoopSphereMap_apply_basepoint (hn : 0 < n) (f : GenLoop (Fin n) X x) :
    cubeLoopSphereMap hn f (euclideanSphereBasepoint n) = x := by
  have h : (fun _ : Fin n => 0) ∈ Cube.boundary (Fin n) := ⟨⟨0, hn⟩, Or.inl rfl⟩
  rw [← cubeBoundarySphere_on_boundary h, cubeLoopSphereMap_apply_quotient]
  exact GenLoop.boundary f _ h

/-- Precomposition with the quotient regards a based sphere map as a cube loop. -/
def sphereMapCubeLoop (f : C(EuclideanSphereModel n, X))
    (hf : f (euclideanSphereBasepoint n) = x) : GenLoop (Fin n) X x :=
  ⟨f.comp (cubeBoundarySphere n), fun _ ha =>
    (congrArg f (cubeBoundarySphere_on_boundary ha)).trans hf⟩

@[simp]
theorem cubeLoopSphereMap_sphereMapCubeLoop (hn : 0 < n)
    (f : C(EuclideanSphereModel n, X)) (hf : f (euclideanSphereBasepoint n) = x) :
    cubeLoopSphereMap hn (sphereMapCubeLoop f hf) = f := by
  ext y
  obtain ⟨a, rfl⟩ := (cubeBoundarySphere_isQuotientMap n hn).surjective y
  exact cubeLoopSphereMap_apply_quotient hn _ a

/-- Relative homotopies of cube loops descend to based homotopies of sphere maps. -/
theorem cubeLoopSphereMap_homotopicRel (hn : 0 < n) {f g : GenLoop (Fin n) X x}
    (h : GenLoop.Homotopic f g) :
    (cubeLoopSphereMap hn f).HomotopicRel (cubeLoopSphereMap hn g)
      {euclideanSphereBasepoint n} := by
  obtain ⟨H⟩ := h
  let G (t : I) : GenLoop (Fin n) X x :=
    ⟨⟨fun a => H (t, a), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun a ha => (H.eq_fst t ha).trans (GenLoop.boundary f a ha)⟩
  have hG (t : I) (a : I^(Fin n)) :
      cubeLoopSphereMap hn (G t) (cubeBoundarySphere n a) = H (t, a) :=
    cubeLoopSphereMap_apply_quotient hn (G t) a
  refine ⟨{ toFun := fun p => cubeLoopSphereMap hn (G p.1) p.2
            continuous_toFun := (cubeBoundarySphere_isQuotientMap n hn).continuous_lift_prod_right ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · convert H.continuous using 1
    exact funext fun p => hG p.1 p.2
  · intro y
    obtain ⟨a, rfl⟩ := (cubeBoundarySphere_isQuotientMap n hn).surjective y
    simp [hG, H.apply_zero]
  · intro y
    obtain ⟨a, rfl⟩ := (cubeBoundarySphere_isQuotientMap n hn).surjective y
    simp [hG, H.apply_one]
  · intro t y hy
    rw [Set.mem_singleton_iff.mp hy]
    simp

private def cubeBoundaryDistance (hn : 0 < n) (z : I^(Fin n)) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i => min (z i : ℝ) (1 - (z i : ℝ))

private theorem cubeBoundaryDistance_continuous (hn : 0 < n) :
    Continuous (cubeBoundaryDistance hn) :=
  Continuous.finset_inf'_apply _ fun i _ =>
    let h := continuous_subtype_val.comp (continuous_apply i)
    h.min (continuous_const.sub h)

private theorem cubeBoundaryDistance_nonneg (hn : 0 < n) (z : I^(Fin n)) :
    0 ≤ cubeBoundaryDistance hn z :=
  Finset.le_inf' _ _ fun i _ =>
    le_min (z i).prop.1 (sub_nonneg.mpr (z i).prop.2)

private theorem cubeBoundaryDistance_eq_zero (hn : 0 < n) {z : I^(Fin n)}
    (hz : z ∈ Cube.boundary (Fin n)) : cubeBoundaryDistance hn z = 0 := by
  apply le_antisymm _ (cubeBoundaryDistance_nonneg hn z)
  obtain ⟨i, hi⟩ := hz
  have h : cubeBoundaryDistance hn z ≤ min (z i : ℝ) (1 - (z i : ℝ)) :=
    Finset.inf'_le _ (Finset.mem_univ i)
  rcases hi with h0 | h1
  · simpa [h0] using h
  · simpa [h1] using h

/-- A sphere map can move its basepoint along a prescribed path. The collar
of the cube boundary carries the path while the smaller cube carries the map. -/
theorem sphereMap_homotopy_along_basepoint_path (hn : 0 < n)
    (f : C(EuclideanSphereModel n, X)) (P : Path (f (euclideanSphereBasepoint n)) x) :
    ∃ g : C(EuclideanSphereModel n, X), ∃ H : Homotopy f g,
      ∀ t, H (t, euclideanSphereBasepoint n) = P t := by
  let halfWidth (t : I) := (t : ℝ) / 4
  let distance := cubeBoundaryDistance hn
  let shrink (t : I) (z : I^(Fin n)) : I^(Fin n) :=
    fun i => Set.projIcc 0 1 zero_le_one (((z i : ℝ) - halfWidth t) / (1 - 2 * halfWidth t))
  let ptime (t : I) (z : I^(Fin n)) :=
    Set.projIcc 0 1 zero_le_one ((t : ℝ) - 4 * distance z)
  let A (tz : I × I^(Fin n)) := P (ptime tz.1 tz.2)
  let B (tz : I × I^(Fin n)) := f (cubeBoundarySphere n (shrink tz.1 tz.2))
  have hw : Continuous halfWidth := continuous_subtype_val.div_const 4
  have hden (t : I) : 1 - 2 * halfWidth t ≠ 0 := by
    have := t.prop.2
    dsimp [halfWidth]
    linarith
  have hA : Continuous A := P.continuous.comp (continuous_projIcc.comp
    ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_const.mul ((cubeBoundaryDistance_continuous hn).comp continuous_snd))))
  have hB : Continuous B := by
    refine f.continuous.comp ((cubeBoundarySphere n).continuous.comp (continuous_pi fun i => ?_))
    have hz : Continuous (fun z : I^(Fin n) => (z i : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    have hc : Continuous (fun tz : I × I^(Fin n) => (tz.2 i : ℝ)) := hz.comp continuous_snd
    exact continuous_projIcc.comp ((hc.sub (hw.comp continuous_fst)).div
      (continuous_const.sub (continuous_const.mul (hw.comp continuous_fst)))
      (fun tz => hden tz.1))
  have hAgree (tz : I × I^(Fin n)) (ht : distance tz.2 = halfWidth tz.1) : A tz = B tz := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i => min (tz.2 i : ℝ) (1 - (tz.2 i : ℝ))
    have hb : shrink tz.1 tz.2 ∈ Cube.boundary (Fin n) := by
      refine ⟨i, ?_⟩
      have he : halfWidth tz.1 = min (tz.2 i : ℝ) (1 - (tz.2 i : ℝ)) := ht.symm.trans hi
      rcases le_total (tz.2 i : ℝ) (1 - (tz.2 i : ℝ)) with h | h
      · rw [min_eq_left h] at he
        left
        dsimp [shrink]
        rw [← he, sub_self, zero_div]
        exact Set.projIcc_of_mem zero_le_one (by simp)
      · rw [min_eq_right h] at he
        right
        have hnume : (tz.2 i : ℝ) - halfWidth tz.1 = 1 - 2 * halfWidth tz.1 := by linarith
        dsimp [shrink]
        rw [hnume, div_self (hden tz.1)]
        exact Set.projIcc_of_mem zero_le_one (by simp)
    have ha : ptime tz.1 tz.2 = 0 := by
      dsimp [ptime]
      rw [ht]
      have he : (tz.1 : ℝ) - 4 * halfWidth tz.1 = 0 := by dsimp [halfWidth]; ring
      rw [he]
      exact Set.projIcc_of_mem zero_le_one (by simp)
    exact (congrArg P ha).trans (P.source.trans
      (congrArg f (cubeBoundarySphere_on_boundary hb)).symm)
  let R (tz : I × I^(Fin n)) := if distance tz.2 ≤ halfWidth tz.1 then A tz else B tz
  have hR : Continuous R := by
    have h₁ : Continuous (fun tz : I × I^(Fin n) => distance tz.2) :=
      (cubeBoundaryDistance_continuous hn).comp continuous_snd
    have h₂ : Continuous (fun tz : I × I^(Fin n) => halfWidth tz.1) := hw.comp continuous_fst
    exact hA.if_le hB h₁ h₂ (fun tz ht => hAgree tz ht)
  have hBoundary (t : I) (z : I^(Fin n)) (hz : z ∈ Cube.boundary (Fin n)) :
      R (t, z) = P t := by
    have hh : distance z = 0 := cubeBoundaryDistance_eq_zero hn hz
    have ht : 0 ≤ halfWidth t := div_nonneg t.prop.1 (by norm_num)
    have hpt : ptime t z = t := by
      dsimp [ptime]
      rw [hh, mul_zero, sub_zero]
      exact Set.projIcc_of_mem zero_le_one t.prop
    exact (ite_eq_left (hh.symm ▸ ht)).trans (congrArg P hpt)
  let L (t : I) : GenLoop (Fin n) X (P t) :=
    ⟨⟨fun z => R (t, z), hR.comp (continuous_const.prodMk continuous_id)⟩, hBoundary t⟩
  let D (tS : I × EuclideanSphereModel n) := cubeLoopSphereMap hn (L tS.1) tS.2
  have hD (t : I) (z : I^(Fin n)) : D (t, cubeBoundarySphere n z) = R (t, z) :=
    cubeLoopSphereMap_apply_quotient hn (L t) z
  have hDc : Continuous D := (cubeBoundarySphere_isQuotientMap n hn).continuous_lift_prod_right
    (by simpa only [hD] using hR)
  let g : C(EuclideanSphereModel n, X) :=
    ⟨fun z => D (1, z), hDc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g, ⟨⟨D, hDc⟩, ?_, ?_⟩, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := (cubeBoundarySphere_isQuotientMap n hn).surjective y
    change D (0, cubeBoundarySphere n z) = f (cubeBoundarySphere n z)
    rw [hD]
    have hz : shrink 0 z = z := by
      funext i
      simp [shrink, halfWidth]
    have he := hAgree (0, z)
    by_cases h : distance z ≤ halfWidth 0
    · have hzero : halfWidth 0 = 0 := by simp [halfWidth]
      have h' : halfWidth 0 ≤ distance z := hzero.symm ▸ cubeBoundaryDistance_nonneg hn z
      rw [show R (0, z) = A (0, z) from ite_eq_left h, he (le_antisymm h h')]
      exact congrArg (fun w => f (cubeBoundarySphere n w)) hz
    · rw [show R (0, z) = B (0, z) from ite_eq_right h]
      exact congrArg (fun w => f (cubeBoundarySphere n w)) hz
  · intro y
    rfl
  · intro t
    exact cubeLoopSphereMap_apply_basepoint hn (L t)

end
end DaisyRips
