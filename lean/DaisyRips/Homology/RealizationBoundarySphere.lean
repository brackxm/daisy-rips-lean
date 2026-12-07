/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.RealizationFaceUnion
import DaisyRips.Topology.AttachmentModels
import DaisyRips.Topology.BouquetSuspension
import DaisyRips.Topology.ConeDisk
import DaisyRips.Topology.ModelMapsNull
import DaisyRips.Topology.PointedWedgeOpenCover
import DaisyRips.Topology.LineClosedCover
import DaisyRips.Topology.StarConeTopology
import DaisyRips.Topology.SphereBouquets
import Mathlib.Analysis.Convex.GaugeRescale

open Convexity Set Topology ContinuousMap CategoryTheory
open scoped Simplicial Classical

namespace DaisyRips

noncomputable section

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

private def coordinateSum (d : ℕ) : E d →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [PiLp.add_apply, Finset.sum_add_distrib]
  map_smul' a x := by simp [PiLp.smul_apply, Finset.mul_sum, smul_eq_mul]

private theorem coordinateSum_isOpenMap (d : ℕ) : IsOpenMap (coordinateSum d) := by
  apply LinearMap.isOpenMap_of_finiteDimensional
  intro a
  refine ⟨EuclideanSpace.single (0 : Fin (d+1)) a, ?_⟩
  simp [coordinateSum, EuclideanSpace.single]

private def truncatedSimplex (d : ℕ) : Set (E d) :=
  (⋂ i : Fin (d+1), (fun x : E d => x i) ⁻¹' Ici 0) ∩ (coordinateSum d) ⁻¹' Iic 1

private theorem mem_truncatedSimplex {d : ℕ} (x : E d) :
    x ∈ truncatedSimplex d ↔ (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1 := by
  simp [truncatedSimplex, coordinateSum]

private theorem truncatedSimplex_convex (d : ℕ) : Convex ℝ (truncatedSimplex d) := by
  intro x hx y hy a b ha hb hab
  rw [mem_truncatedSimplex] at hx hy ⊢
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by simpa using hab

private theorem mem_interior_truncatedSimplex {d : ℕ} (x : E d) :
    x ∈ interior (truncatedSimplex d) ↔ (∀ i, 0 < x i) ∧ (∑ i, x i) < 1 := by
  have h (i : Fin (d+1)) : interior ((fun y : E d => y i) ⁻¹' Ici (0 : ℝ)) =
      (fun y : E d => y i) ⁻¹' Ioi 0 := by
    rw [← (PiLp.isOpenMap_apply (p := 2) (fun _ : Fin (d+1) => ℝ) i).preimage_interior_eq_interior_preimage
      (PiLp.continuous_apply (p := 2) (fun _ : Fin (d+1) => ℝ) i), interior_Ici]
  have hs : interior ((coordinateSum d) ⁻¹' Iic (1 : ℝ)) = (coordinateSum d) ⁻¹' Iio 1 := by
    rw [← (coordinateSum_isOpenMap d).preimage_interior_eq_interior_preimage
      (coordinateSum d).toContinuousLinearMap.continuous, interior_Iic]
  rw [truncatedSimplex, interior_inter, interior_iInter_of_finite]
  simp only [h, hs, mem_inter_iff, mem_iInter, mem_preimage, mem_Ioi, mem_Iio]
  rfl

private theorem truncatedSimplex_interior_nonempty (d : ℕ) : (interior (truncatedSimplex d)).Nonempty := by
  let x : E d := WithLp.toLp 2 (fun _ : Fin (d+1) => (1 : ℝ) / (d+2 : ℕ))
  refine ⟨x, (mem_interior_truncatedSimplex x).mpr ⟨fun _ => by positivity, ?_⟩⟩
  change (∑ _ : Fin (d+1), (1 : ℝ) / (d+2 : ℕ)) < 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  rw [mul_one_div, div_lt_one (by positivity)]
  linarith

private def dropLast (d : ℕ) (x : StdSimplex ℝ (Fin (d+2))) : E d :=
  WithLp.toLp 2 (fun i : Fin (d+1) => x.weights i.castSucc)

private theorem dropLast_apply (d : ℕ) (x : StdSimplex ℝ (Fin (d+2))) (i : Fin (d+1)) :
    dropLast d x i = x.weights i.castSucc := rfl

private theorem continuous_dropLast (d : ℕ) : Continuous (dropLast d) := by
  change Continuous (WithLp.toLp 2 ∘ fun (x : StdSimplex ℝ (Fin (d+2))) (i : Fin (d+1)) => x.weights i.castSucc)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (d+1) => ℝ)).comp
    (continuous_pi fun i => StdSimplex.continuous_weights_apply ℝ i.castSucc)

private theorem dropLast_lastWeight (d : ℕ) (x : StdSimplex ℝ (Fin (d+2))) :
    x.weights (Fin.last (d+1)) = 1 - ∑ i, dropLast d x i := by
  have h := x.total_of_fintype
  rw [Fin.sum_univ_castSucc] at h
  simp only [dropLast_apply]
  linarith

private theorem dropLast_injective (d : ℕ) : Function.Injective (dropLast d) := by
  intro x y h
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [dropLast_lastWeight, dropLast_lastWeight, h]
  · exact congrArg (fun z : E d => z j) h

private theorem range_dropLast (d : ℕ) : Set.range (dropLast d) = truncatedSimplex d := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    apply (mem_truncatedSimplex _).mpr
    exact ⟨fun i => y.weights_nonneg i.castSucc,
      sub_nonneg.mp ((dropLast_lastWeight d y) ▸ y.weights_nonneg (Fin.last (d+1)))⟩
  · intro hx
    obtain ⟨h0,h1⟩ := (mem_truncatedSimplex x).mp hx
    let w : Fin (d+2) → ℝ := Fin.lastCases (1 - ∑ i, x i) (fun i => x i)
    let y : StdSimplex ℝ (Fin (d+2)) := by
      refine ⟨Finsupp.equivFunOnFinite.symm w, fun i => ?_, ?_⟩
      · change 0 ≤ w i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [w] using sub_nonneg.mpr h1
        · simpa [w] using h0 j
      · rw [Finsupp.sum_fintype _ _ (by simp)]
        change (∑ i, w i) = 1
        rw [Fin.sum_univ_castSucc]
        simp [w]
    refine ⟨y, ?_⟩
    ext i
    change w i.castSucc = x i
    simp [w]

private theorem truncatedSimplex_compact (d : ℕ) : IsCompact (truncatedSimplex d) := by
  rw [← range_dropLast]
  exact isCompact_range (continuous_dropLast d)

private theorem mem_frontier_dropLast_iff (d : ℕ) (x : StdSimplex ℝ (Fin (d+2))) :
    dropLast d x ∈ frontier (truncatedSimplex d) ↔ x ∈ simplexCoordinateBoundary (d+1) := by
  rw [frontier, (truncatedSimplex_compact d).isClosed.closure_eq, mem_sdiff,
    mem_interior_truncatedSimplex]
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩
  · by_contra hn
    have hp (i : Fin (d+2)) : 0 < x.weights i := by
      exact lt_of_le_of_ne (x.weights_nonneg i) (fun h => hn ⟨i, h.symm⟩)
    apply h
    refine ⟨fun i => hp i.castSucc, ?_⟩
    exact sub_pos.mp (dropLast_lastWeight d x ▸ hp (Fin.last (d+1)))
  · refine ⟨range_dropLast d ▸ Set.mem_range_self x, ?_⟩
    rintro ⟨h0, h1⟩
    obtain ⟨i, hi⟩ := h
    have hp (j : Fin (d+2)) : 0 < x.weights j := by
      refine Fin.lastCases ?_ (fun k => h0 k) j
      rw [dropLast_lastWeight]
      exact sub_pos.mpr h1
    exact (hp i).ne' hi

private theorem range_dropLast_boundary (d : ℕ) :
    Set.range (fun x : simplexCoordinateBoundary (d+1) => dropLast d x.val) = frontier (truncatedSimplex d) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact (mem_frontier_dropLast_iff d x.val).mpr x.prop
  · intro h
    have hy : y ∈ truncatedSimplex d := by
      have := frontier_subset_closure h
      rwa [(truncatedSimplex_compact d).isClosed.closure_eq] at this
    obtain ⟨x,rfl⟩ := (range_dropLast d).symm ▸ hy
    exact ⟨⟨x, (mem_frontier_dropLast_iff d x).mp h⟩, rfl⟩

private theorem simplexRadialCoordinates_exists (d : ℕ) :
    ∃ e : E d ≃ₜ E d, e '' truncatedSimplex d = EuclideanUnitDisk d ∧
      e '' frontier (truncatedSimplex d) = EuclideanSphereModel d := by
  obtain ⟨e, _, hD, hS⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (truncatedSimplex_convex d) (truncatedSimplex_interior_nonempty d) (truncatedSimplex_compact d).isBounded
  rw [(truncatedSimplex_compact d).isClosed.closure_eq] at hD
  exact ⟨e, hD, hS⟩

private def simplexRadialCoordinates (d : ℕ) : E d ≃ₜ E d :=
  (simplexRadialCoordinates_exists d).choose

/-- The coordinate simplex is a closed disk, with the same radial coordinates
on its boundary as in the boundary-to-sphere homeomorphism. -/
def simplexCoordinateDiskHomeomorph (d : ℕ) :
    StdSimplex ℝ (Fin (d + 2)) ≃ₜ EuclideanUnitDisk d := by
  let e := simplexRadialCoordinates d
  have h := ((continuous_dropLast d).isClosedEmbedding (dropLast_injective d)).isEmbedding
  refine (e.isEmbedding.comp h).toHomeomorph.trans (Homeomorph.setCongr ?_)
  rw [Set.range_comp, range_dropLast]
  exact (simplexRadialCoordinates_exists d).choose_spec.1

/-- The barycentric boundary of the `(d+1)`-simplex is homeomorphic to the
Euclidean unit `d`-sphere. Dropping the last coordinate realizes the boundary
as the frontier of the full-dimensional convex simplex. -/
def simplexCoordinateBoundarySphereHomeomorph (d : ℕ) :
    simplexCoordinateBoundary (d+1) ≃ₜ EuclideanSphereModel d := by
  let e := simplexRadialCoordinates d
  have h := ((continuous_dropLast d).isClosedEmbedding (dropLast_injective d)).isEmbedding
  let hEmb := e.isEmbedding.comp (h.comp (Topology.IsEmbedding.subtypeVal
    (p := fun x => x ∈ simplexCoordinateBoundary (d+1))))
  refine hEmb.toHomeomorph.trans (Homeomorph.setCongr ?_)
  rw [Set.range_comp]
  change e '' Set.range (fun x : simplexCoordinateBoundary (d+1) => dropLast d x.val) = _
  rw [range_dropLast_boundary]
  exact (simplexRadialCoordinates_exists d).choose_spec.2

theorem simplexCoordinateDiskHomeomorph_boundary (d : ℕ) (x : simplexCoordinateBoundary (d + 1)) :
    simplexCoordinateDiskHomeomorph d x.val =
      sphereDiskBase d (simplexCoordinateBoundarySphereHomeomorph d x) := rfl

/-- The simplex is the actual cone on its barycentric boundary, compatibly
with the inclusion of that boundary. -/
def simplexCoordinateBoundaryConeHomeomorph (d : ℕ) :
    IntervalCone (simplexCoordinateBoundary (d + 1)) ≃ₜ StdSimplex ℝ (Fin (d + 2)) := by
  let e := simplexCoordinateBoundarySphereHomeomorph d
  let f : C(simplexCoordinateBoundary (d + 1), EuclideanSphereModel d) := ⟨e, e.continuous⟩
  let g : C(EuclideanSphereModel d, simplexCoordinateBoundary (d + 1)) := ⟨e.symm, e.symm.continuous⟩
  let h : IntervalCone (simplexCoordinateBoundary (d + 1)) ≃ₜ IntervalCone (EuclideanSphereModel d) :=
    { toFun := intervalConeMap f
      invFun := intervalConeMap g
      left_inv := by
        intro z
        refine Quot.inductionOn z ?_
        rintro (⟨t, x⟩ | u)
        · exact congrArg (fun y => intervalConeCylinder (t, y)) (e.symm_apply_apply x)
        · cases u
          rfl
      right_inv := by
        intro z
        refine Quot.inductionOn z ?_
        rintro (⟨t, x⟩ | u)
        · exact congrArg (fun y => intervalConeCylinder (t, y)) (e.apply_symm_apply x)
        · cases u
          rfl
      continuous_toFun := (intervalConeMap f).continuous
      continuous_invFun := (intervalConeMap g).continuous }
  exact h.trans ((sphereConeDiskHomeomorph d).trans (simplexCoordinateDiskHomeomorph d).symm)

@[simp] theorem simplexCoordinateBoundaryConeHomeomorph_base (d : ℕ)
    (x : simplexCoordinateBoundary (d + 1)) :
    simplexCoordinateBoundaryConeHomeomorph d (intervalConeBase x) = x.val := by
  apply (simplexCoordinateDiskHomeomorph d).injective
  change simplexCoordinateDiskHomeomorph d ((simplexCoordinateDiskHomeomorph d).symm
    (sphereConeDiskHomeomorph d (intervalConeBase (simplexCoordinateBoundarySphereHomeomorph d x)))) = _
  rw [Homeomorph.apply_symm_apply, sphereConeDiskHomeomorph_base, simplexCoordinateDiskHomeomorph_boundary]

/-- The topological realization of the boundary simplicial set is an actual
Euclidean sphere. -/
def realizationSimplexBoundarySphereHomeomorph (d : ℕ) :
    SSet.toTop.obj (∂Δ[d+1] : SSet.{0}) ≃ₜ EuclideanSphereModel d :=
  (simplexBoundaryCoordinatesHomeomorph (d+1)).trans (simplexCoordinateBoundarySphereHomeomorph d)


private theorem isClosed_realizationOnFaces {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T) :
    IsClosed (Set.ofPred (fun x : geometricRealization K => P x.val.weights.support)) := by
  let I := {F : Finset V // F ∈ K ∧ P F}
  have he : Set.ofPred (fun x : geometricRealization K => P x.val.weights.support) =
      ⋃ i : I, Set.ofPred (fun x : geometricRealization K => (x.val.weights.support : Set V) ⊆ i.val) := by
    ext x
    rw [Set.mem_iUnion]
    change P x.val.weights.support ↔ ∃ i : I, (x.val.weights.support : Set V) ⊆ i.val
    exact ⟨fun h => ⟨⟨x.val.weights.support, x.prop, h⟩, Set.Subset.rfl⟩,
      fun ⟨i, hi⟩ => hP i.prop.1 i.prop.2 (Finset.coe_subset.mp hi) x.val.support_weights_nonempty⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun i => isClosed_realizedSupportSubset K i.val

/-- A face-defined subcomplex of a finite realization is compact. -/
theorem realizationOnFaces_compactSpace {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T) :
    CompactSpace (realizationOnFaces K P) := by
  let : CompactSpace (geometricRealization K) := finiteComplexRealization_compactSpace K
  exact isCompact_iff_compactSpace.mp (isClosed_realizationOnFaces K P hP).isCompact

/-- Points with support containing the support of `p` form an open
neighborhood that contracts linearly to `p` inside the same faces. -/
def realizationOnFaces_pointedOpenContraction {V : Type*} [DecidableEq V] [Fintype V]
    (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T)
    (p : realizationOnFaces K P) : PointedOpenContraction p := by
  let X := realizationOnFaces K P
  let Q : Set X := {x | p.val.val.weights.support ⊆ x.val.val.weights.support}
  have hp : p ∈ Q := Finset.Subset.rfl
  have hQ : IsOpen Q := by
    have he : Q = ⋂ v ∈ p.val.val.weights.support, Set.ofPred (fun x : X => 0 < x.val.val.weights v) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      change (∀ ⦃v⦄, v ∈ p.val.val.weights.support → v ∈ x.val.val.weights.support) ↔ _
      exact ⟨fun h v hv => lt_of_le_of_ne (x.val.val.nonneg v) (Finsupp.mem_support_iff.mp (h hv)).symm,
        fun h v hv => Finsupp.mem_support_iff.mpr (h v hv).ne'⟩
    rw [he]
    exact isOpen_biInter_finset (fun v _ => isOpen_lt continuous_const
      ((StdSimplex.continuous_weights_apply ℝ v).comp
        (continuous_subtype_val.comp continuous_subtype_val)))
  let f : C(Q, StdSimplex ℝ V) := ⟨fun x => x.val.val.val,
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  let H := simplexSegmentHomotopy f (ContinuousMap.const Q p.val.val)
  have hbd (z : unitInterval × Q) : (H z).weights.support ⊆ z.2.val.val.val.weights.support := by
    change (simplexSegment z.1 z.2.val.val.val p.val.val).weights.support ⊆ _
    exact (simplexSegment_support_subset _ _ _).trans (Finset.union_subset Finset.Subset.rfl z.2.prop)
  let F (z : unitInterval × Q) : X := ⟨⟨H z, (K.isRelLowerSet_faces z.2.val.val.prop).2
    (hbd z) (H z).support_weights_nonempty⟩, hP z.2.val.val.prop z.2.val.prop
      (hbd z) (H z).support_weights_nonempty⟩
  have hF (z : unitInterval × Q) : F z ∈ Q := by
    intro v hv
    change v ∈ (simplexSegment z.1 z.2.val.val.val p.val.val).weights.support
    have hxp : 0 < z.2.val.val.val.weights v := lt_of_le_of_ne (z.2.val.val.val.nonneg v)
      (Finsupp.mem_support_iff.mp (z.2.prop hv)).symm
    have hpp : 0 < p.val.val.weights v := lt_of_le_of_ne (p.val.val.nonneg v)
      (Finsupp.mem_support_iff.mp hv).symm
    rw [Finsupp.mem_support_iff]
    simp only [simplexSegment, StdSimplex.weights_convexCombPair, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul]
    have ht0 : 0 ≤ (z.1 : ℝ) := z.1.prop.1
    have ht1 : (z.1 : ℝ) ≤ 1 := z.1.prop.2
    by_cases hz : (z.1 : ℝ) = 0
    · simp [hz, hxp.ne']
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hxp.le)
        (mul_pos (lt_of_le_of_ne ht0 (Ne.symm hz)) hpp)).ne'
  let H' : Homotopy (ContinuousMap.id Q) (ContinuousMap.const Q ⟨p, hp⟩) :=
    { toFun := fun z => ⟨F z, hF z⟩
      continuous_toFun := ((H.continuous.subtype_mk _).subtype_mk _).subtype_mk _
      map_zero_left := fun x => Subtype.ext (Subtype.ext (Subtype.ext (H.map_zero_left x)))
      map_one_left := fun x => Subtype.ext (Subtype.ext (Subtype.ext (H.map_one_left x))) }
  refine ⟨Q, hQ, hp, H', ?_⟩
  intro t
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change simplexSegment t p.val.val p.val.val = p.val.val
  simp [simplexSegment, convexCombPair_same]


private theorem simplexFacetSupport {I V : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (e : I ↪ V) (x : StdSimplex ℝ I) : (StdSimplex.map e x).weights.support = x.weights.support.map e := by
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg x.nonneg, Finset.map_eq_image]

/-- The probability simplex labeled by the vertices of a face embeds in the
actual barycentric realization. -/
def realizationFacetInclusion {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (e : I ↪ V) (hS : Finset.univ.map e ∈ K) :
    C(StdSimplex ℝ I, geometricRealization K) :=
  ⟨fun x => ⟨StdSimplex.map e x, (K.isRelLowerSet_faces hS).2
    (simplexFacetSupport e x ▸ Finset.map_subset_map.mpr (Finset.subset_univ _))
    (StdSimplex.map e x).support_weights_nonempty⟩,
    (StdSimplex.continuous_map ℝ e).subtype_mk _⟩

/-- The support of the labeled simplex is the image of its original support. -/
theorem realizationFacetInclusion_support {I V : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq V] (K : AbstractSimplicialComplex V) (e : I ↪ V) (hS : Finset.univ.map e ∈ K)
    (x : StdSimplex ℝ I) :
    (realizationFacetInclusion K e hS x).val.weights.support = x.weights.support.map e :=
  simplexFacetSupport e x

private theorem realizationFacetInclusion_range_iff {I V : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq V] (K : AbstractSimplicialComplex V) (e : I ↪ V) (hS : Finset.univ.map e ∈ K)
    (x : geometricRealization K) : x ∈ Set.range (realizationFacetInclusion K e hS) ↔
      x.val.weights.support ⊆ Finset.univ.map e := by
  constructor
  · rintro ⟨y, rfl⟩
    exact realizationFacetInclusion_support K e hS y ▸
      Finset.map_subset_map.mpr (Finset.subset_univ _)
  · intro hx
    have hs : (x.val.weights.support : Set V) ⊆ Set.range e := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hx hv)
      exact Set.mem_range_self i
    obtain ⟨y, hy⟩ := simplexMap_exists_of_support_subset_range e e.injective x.val hs
    exact ⟨y, Subtype.ext hy⟩

private theorem realizationFacetInclusion_injective {I V : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq V] (K : AbstractSimplicialComplex V) (e : I ↪ V) (hS : Finset.univ.map e ∈ K) :
    Function.Injective (realizationFacetInclusion K e hS) := by
  intro x y he
  exact StdSimplex.ext (Finsupp.mapDomain_injective e.injective
    (congrArg (fun z : geometricRealization K => z.val.weights) he))

/-- A point is on the boundary exactly when its support is a proper face. -/
theorem simplexCoordinateBoundary_support_iff {k : ℕ} (x : StdSimplex ℝ (Fin (k + 1))) :
    x ∈ simplexCoordinateBoundary k ↔ x.weights.support ⊂ Finset.univ := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨Finset.subset_univ _, fun he => (Finsupp.notMem_support_iff.mpr hi) (he ▸ Finset.mem_univ i)⟩
  · rintro ⟨_, hn⟩
    have he : ¬ (Finset.univ : Finset (Fin (k + 1))) ⊆ x.weights.support :=
      fun h => hn (Finset.Subset.antisymm (Finset.subset_univ _) h)
    obtain ⟨i, _, hi⟩ := Finset.not_subset.mp he
    exact ⟨i, Finsupp.notMem_support_iff.mp hi⟩

/-- The labeled boundary of a simplex lands in the old realization if each
proper nonempty face belongs to it. -/
def realizationFacetBoundaryInclusion {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (P : Finset V → Prop) {d : ℕ} (e : Fin (d + 2) ↪ V)
    (hS : Finset.univ.map e ∈ K)
    (hboundary : ∀ T ⊂ Finset.univ.map e, T.Nonempty → P T) :
    C(simplexCoordinateBoundary (d + 1), realizationOnFaces K P) := by
  let i := realizationFacetInclusion K e hS
  have hb (x : simplexCoordinateBoundary (d + 1)) : P (i x.val).val.weights.support := by
    apply hboundary
    · rw [realizationFacetInclusion_support, Finset.map_ssubset_map]
      exact (simplexCoordinateBoundary_support_iff _).mp x.prop
    · exact (i x.val).val.support_weights_nonempty
  exact ⟨fun x => ⟨i x.val, hb x⟩, (i.continuous.comp continuous_subtype_val).subtype_mk hb⟩

/-- Adding a previously missing simplex along all of its boundary gives the
actual mapping cone of the boundary inclusion. -/
def realizationFacetAttachmentHomeomorph {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T)
    {d : ℕ} (e : Fin (d + 2) ↪ V) (hS : Finset.univ.map e ∈ K)
    (hboundary : ∀ T ⊂ Finset.univ.map e, T.Nonempty → P T)
    (hnew : ¬ P (Finset.univ.map e)) :
    StandardMappingCone (realizationFacetBoundaryInclusion K P e hS hboundary) ≃ₜ
      realizationOnFaces K (fun T => P T ∨ T ⊆ Finset.univ.map e) := by
  let X := realizationOnFaces K P
  let Y := realizationOnFaces K (fun T => P T ∨ T ⊆ Finset.univ.map e)
  let C := IntervalCone (simplexCoordinateBoundary (d + 1))
  let j := realizationFacetInclusion K e hS
  let b := realizationFacetBoundaryInclusion K P e hS hboundary
  let c := simplexCoordinateBoundaryConeHomeomorph d
  let i : C(X, Y) := ⟨fun x => ⟨x.val, Or.inl x.prop⟩, continuous_subtype_val.subtype_mk _⟩
  let t : C(C, Y) := ⟨fun x => ⟨j (c x), Or.inr
    ((realizationFacetInclusion_range_iff K e hS _).mp (Set.mem_range_self _))⟩,
    (j.continuous.comp c.continuous).subtype_mk _⟩
  let : CompactSpace X := isCompact_iff_compactSpace.mp (isClosed_realizationOnFaces K P hP).isCompact
  let : CompactSpace C := c.symm.compactSpace
  apply attachmentPushoutHomeomorph b intervalConeBase i t
  · apply ContinuousMap.ext
    intro x
    exact Subtype.ext (congrArg j (simplexCoordinateBoundaryConeHomeomorph_base d x).symm)
  · intro x y h
    exact Subtype.ext (congrArg (fun y : Y => y.val) h)
  · intro x y h
    exact c.injective (realizationFacetInclusion_injective K e hS (congrArg (fun y : Y => y.val) h))
  · intro y
    rcases y.prop with hy | hy
    · exact Or.inl ⟨⟨y.val, hy⟩, Subtype.ext rfl⟩
    · obtain ⟨p, hp⟩ := (realizationFacetInclusion_range_iff K e hS y.val).mpr hy
      refine Or.inr ⟨c.symm p, Subtype.ext ?_⟩
      exact (congrArg j (c.apply_symm_apply p)).trans hp
  · intro x z he
    have h := congrArg (fun y : Y => y.val) he
    change x.val = j (c z) at h
    have hsupport : x.val.val.weights.support = (c z).weights.support.map e :=
      (congrArg (fun y : geometricRealization K => y.val.weights.support) h).trans
        (realizationFacetInclusion_support K e hS _)
    have hproper : (c z).weights.support ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro hfull
      exact hnew (by simpa only [hsupport, hfull] using x.prop)
    let y : simplexCoordinateBoundary (d + 1) := ⟨c z, (simplexCoordinateBoundary_support_iff _).mpr hproper⟩
    exact ⟨y, Subtype.ext h.symm, c.injective (simplexCoordinateBoundaryConeHomeomorph_base d y)⟩


/-- A map on a face-defined subcomplex extends across a missing positive-dimensional
simplex when its restriction to the boundary is nullhomotopic. -/
theorem realizationOnFaces_extend_over_facet {V X : Type*}
    [DecidableEq V] [Finite V] [TopologicalSpace X]
    (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T)
    {d : ℕ} (e : Fin (d + 2) ↪ V) (hS : Finset.univ.map e ∈ K)
    (hboundary : ∀ T ⊂ Finset.univ.map e, T.Nonempty → P T)
    (hnew : ¬ P (Finset.univ.map e)) (f : C(realizationOnFaces K P, X))
    (hf : (f.comp (realizationFacetBoundaryInclusion K P e hS hboundary)).Nullhomotopic) :
    ∃ G : C(realizationOnFaces K (fun T => P T ∨ T ⊆ Finset.univ.map e), X),
      ∀ x : realizationOnFaces K P, G ⟨x.val, Or.inl x.prop⟩ = f x := by
  let i := realizationFacetBoundaryInclusion K P e hS hboundary
  obtain ⟨p, ⟨H⟩⟩ := hf
  let F := attachmentPushoutMap i intervalConeBase f (intervalConeDesc (f.comp i) p H) (by
    ext x
    exact (H.map_zero_left x).symm)
  let E := realizationFacetAttachmentHomeomorph K P hP e hS hboundary hnew
  refine ⟨F.comp ⟨E.symm, E.symm.continuous⟩, fun x => ?_⟩
  have he : E (standardMappingConeOld i x) = ⟨x.val, Or.inl x.prop⟩ := rfl
  change F (E.symm ⟨x.val, Or.inl x.prop⟩) = f x
  rw [← he, E.symm_apply_apply]
  rfl

/-- Adding an isolated vertex permits an arbitrary value there. -/
private theorem realizationOnFaces_extend_over_vertex {V X : Type}
    [DecidableEq V] [Finite V] [TopologicalSpace X]
    (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T)
    (v : V) (hv : ¬ P {v}) (f : C(realizationOnFaces K P, X)) (p : X) :
    ∃ G : C(realizationOnFaces K (fun T => P T ∨ T ⊆ {v}), X),
      ∀ x : realizationOnFaces K P, G ⟨x.val, Or.inl x.prop⟩ = f x := by
  let A : Set (geometricRealization K) := {x | P x.val.weights.support}
  let B : Set (geometricRealization K) := {x | x.val.weights.support ⊆ {v}}
  let hA : IsClosed A := isClosed_realizationOnFaces K P hP
  have hB : IsClosed B := by
    convert isClosed_realizedSupportSubset K ({v} : Finset V) using 1
    ext x
    exact Finset.coe_subset.symm
  let E := @topCatClosedUnion_isPushout (TopCat.of (geometricRealization K)) A B hA hB
  let u := TopCat.ofHom f
  let w := TopCat.ofHom (ContinuousMap.const B p)
  have heq : @topSetInclusion (TopCat.of (geometricRealization K)) (A ∩ B) A Set.inter_subset_left ≫ u =
      @topSetInclusion (TopCat.of (geometricRealization K)) (A ∩ B) B Set.inter_subset_right ≫ w := by
    apply TopCat.hom_ext
    ext x
    have hs : x.val.val.weights.support = {v} :=
      Finset.eq_singleton_iff_unique_mem.mpr (by
        obtain ⟨a, ha⟩ := x.val.val.support_weights_nonempty
        have hav : a = v := Finset.mem_singleton.mp (x.prop.2 ha)
        exact ⟨hav ▸ ha, fun b hb => Finset.mem_singleton.mp (x.prop.2 hb)⟩)
    exact (hv (hs ▸ x.prop.1)).elim
  refine ⟨(E.desc u w heq).hom, fun x => ?_⟩
  exact congrArg (fun g : TopCat.of A ⟶ TopCat.of X => g x) (E.inl_desc u w heq)

/-- If all sphere maps to a nonempty target are nullhomotopic, a map defined
on a subcomplex of a finite simplicial complex extends to the whole complex. -/
theorem realizationOnFaces_extend_of_sphere_null {V X : Type}
    [DecidableEq V] [Finite V] [TopologicalSpace X] [Nonempty X]
    (K : AbstractSimplicialComplex V)
    (hSphere : ∀ d (f : C(EuclideanSphereModel d, X)), f.Nullhomotopic)
    (P : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T)
    (f : C(realizationOnFaces K P, X)) :
    ∃ G : C(geometricRealization K, X),
      ∀ x : realizationOnFaces K P, G x.val = f x := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let bad (P : Finset V → Prop) : Finset (Finset V) :=
    Finset.univ.filter fun F => F ∈ K ∧ F.Nonempty ∧ ¬ P F
  have mem_bad {P : Finset V → Prop} {F : Finset V} :
      F ∈ bad P ↔ F ∈ K ∧ F.Nonempty ∧ ¬ P F := by
    simp [bad]
  suffices H : ∀ m : ℕ, ∀ P : Finset V → Prop, (bad P).card = m →
      (∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T) →
      ∀ f : C(realizationOnFaces K P, X), ∃ G : C(geometricRealization K, X),
        ∀ x : realizationOnFaces K P, G x.val = f x from H _ P rfl hP f
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P hm hP f
    by_cases hbad : (bad P).Nonempty
    · obtain ⟨S, hSbad, hmin⟩ := (bad P).exists_min_image Finset.card hbad
      have hS : S ∈ K ∧ S.Nonempty ∧ ¬ P S := mem_bad.mp hSbad
      have hproper (T : Finset V) (ht : T ⊂ S) (htn : T.Nonempty) : P T := by
        by_contra htP
        have hTB : T ∈ bad P := mem_bad.mpr
          ⟨(K.isRelLowerSet_faces hS.1).2 ht.le htn, htn, htP⟩
        exact (not_lt_of_ge (hmin T hTB)) (Finset.card_lt_card ht)
      let Q (T : Finset V) := P T ∨ T ⊆ S
      have hQ : ∀ ⦃F T⦄, F ∈ K → Q F → T ⊆ F → T.Nonempty → Q T := by
        intro F T hf hq ht htn
        exact hq.elim (fun h => Or.inl (hP hf h ht htn)) (fun h => Or.inr (ht.trans h))
      have hlt : (bad Q).card < m := by
        refine (Finset.card_lt_card ?_).trans_eq hm
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro T ht
          obtain ⟨htK, htn, hnQ⟩ := mem_bad.mp ht
          exact mem_bad.mpr ⟨htK, htn, fun hp => hnQ (Or.inl hp)⟩
        · intro heq
          exact (mem_bad.mp (heq.symm ▸ hSbad)).2.2 (Or.inr Finset.Subset.rfl)
      have hstep : ∃ G : C(realizationOnFaces K Q, X),
          ∀ x : realizationOnFaces K P, G ⟨x.val, Or.inl x.prop⟩ = f x := by
        by_cases hCard : S.card ≤ 1
        · have hs : S.card = 1 := by have := Finset.card_pos.mpr hS.2.1; omega
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs
          exact realizationOnFaces_extend_over_vertex K P hP v hS.2.2 f (Classical.arbitrary X)
        · let d := S.card - 2
          have hd : S.card = d + 2 := by dsimp [d]; omega
          let e : Fin (d + 2) ↪ V :=
            ((Fintype.equivFinOfCardEq (by simpa using hd : Fintype.card S = d + 2)).symm.toEmbedding).trans
              ⟨Subtype.val, Subtype.val_injective⟩
          have he : Finset.univ.map e = S := by
            ext v
            simp only [Finset.mem_map, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨a, rfl⟩
              exact (((Fintype.equivFinOfCardEq (by simpa using hd : Fintype.card S = d + 2)).symm) a).prop
            · intro hv
              exact ⟨(Fintype.equivFinOfCardEq (by simpa using hd : Fintype.card S = d + 2)) ⟨v, hv⟩, by
                simp [e]⟩
          let i := realizationFacetBoundaryInclusion K P e (he.symm ▸ hS.1)
            (fun T ht hn => hproper T (he ▸ ht) hn)
          have hi : (f.comp i).Nullhomotopic := by
            let E := simplexCoordinateBoundarySphereHomeomorph d
            obtain ⟨p, ⟨H⟩⟩ := hSphere d ((f.comp i).comp ⟨E.symm, E.symm.continuous⟩)
            refine ⟨p, ⟨?_⟩⟩
            convert H.compContinuousMap (⟨E, E.continuous⟩ : C(_, _)) using 1
            · ext x
              simp
            · rfl
          obtain ⟨G, hG⟩ := realizationOnFaces_extend_over_facet K P hP e
            (he.symm ▸ hS.1) (fun T ht hn => hproper T (he ▸ ht) hn) (he.symm ▸ hS.2.2) f hi
          let J : C(realizationOnFaces K Q,
              realizationOnFaces K (fun T => P T ∨ T ⊆ Finset.univ.map e)) :=
            ⟨fun x => ⟨x.val, he.symm ▸ x.prop⟩, continuous_subtype_val.subtype_mk _⟩
          exact ⟨G.comp J, hG⟩
      obtain ⟨G, hG⟩ := hstep
      obtain ⟨F, hF⟩ := ih _ hlt Q rfl hQ G
      exact ⟨F, fun x => (hF ⟨x.val, Or.inl x.prop⟩).trans (hG x)⟩
    · have hfull (x : geometricRealization K) : P x.val.weights.support := by
        by_contra h
        exact hbad ⟨_, mem_bad.mpr ⟨x.prop, x.val.support_weights_nonempty, h⟩⟩
      exact ⟨f.comp ⟨fun x => ⟨x, hfull x⟩, continuous_id.subtype_mk hfull⟩, fun x => rfl⟩

/-- Two facets can be exchanged when the part of either intermediate
realization in a common subcomplex is contractible. -/
theorem realizationFacetSwap_equiv {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) (P Q : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T)
    (hQ : ∀ ⦃F T⦄, F ∈ K → Q F → T ⊆ F → T.Nonempty → Q T)
    {d : ℕ} (e : Bool → Fin (d + 2) ↪ V)
    (hFace : ∀ i, Finset.univ.map (e i) ∈ K)
    (hCore : ∀ i, Q (Finset.univ.map (e i)))
    (hBoundary : ∀ i T, T ⊂ Finset.univ.map (e i) → T.Nonempty → P T)
    (hMissing : ∀ i, ¬ P (Finset.univ.map (e i)))
    (hContr : ∀ i, ContractibleSpace
      (realizationOnFaces K (fun F => (P F ∧ Q F) ∨ F ⊆ Finset.univ.map (e i)))) :
    Nonempty (realizationOnFaces K (fun F => P F ∨ F ⊆ Finset.univ.map (e false)) ≃ₕ
      realizationOnFaces K (fun F => P F ∨ F ⊆ Finset.univ.map (e true))) := by
  let X := realizationOnFaces K P
  let W := realizationOnFaces K (fun F => P F ∧ Q F)
  let u : C(W, X) := ⟨fun x => ⟨x.val, x.prop.1⟩, continuous_subtype_val.subtype_mk _⟩
  have hW : ∀ ⦃F T⦄, F ∈ K → P F ∧ Q F → T ⊆ F → T.Nonempty → P T ∧ Q T :=
    fun {_ _} hf hp ht htn => ⟨hP hf hp.1 ht htn, hQ hf hp.2 ht htn⟩
  have hWBoundary (i : Bool) (F : Finset V) (hF : F ⊂ Finset.univ.map (e i)) (hn : F.Nonempty) :
      P F ∧ Q F := ⟨hBoundary i F hF hn, hQ (hFace i) (hCore i) hF.le hn⟩
  let a (i : Bool) := realizationFacetBoundaryInclusion K (fun F => P F ∧ Q F) (e i) (hFace i) (hWBoundary i)
  let eW (i : Bool) := realizationFacetAttachmentHomeomorph K (fun F => P F ∧ Q F) hW (e i)
    (hFace i) (hWBoundary i) (fun h => hMissing i h.1)
  let eX (i : Bool) : StandardMappingCone (u.comp (a i)) ≃ₜ
      realizationOnFaces K (fun F => P F ∨ F ⊆ Finset.univ.map (e i)) :=
    realizationFacetAttachmentHomeomorph K P hP (e i) (hFace i) (hBoundary i) (hMissing i)
  let : CompactSpace (simplexCoordinateBoundary (d + 1)) :=
    (simplexCoordinateBoundarySphereHomeomorph d).symm.compactSpace
  let : ContractibleSpace (StandardMappingCone (a false)) := by
    let := hContr false
    exact (eW false).contractibleSpace
  let : ContractibleSpace (StandardMappingCone (a true)) := by
    let := hContr true
    exact (eW true).contractibleSpace
  obtain ⟨swap⟩ := mappingCone_swap_of_contractible (a false) (a true) u
  exact ⟨(eX false).symm.toHomotopyEquiv.trans (swap.trans (eX true).toHomotopyEquiv)⟩

/-- A map on a realization after adding a facet is nullhomotopic if it
is null on the preceding faces and on a second subcomplex containing that
facet whose intersection with the preceding faces is contractible. -/
theorem realizationFacetAttachment_nullhomotopic
    {V Y : Type*} [DecidableEq V] [Finite V] [TopologicalSpace Y]
    (K : AbstractSimplicialComplex V) (P Q : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T)
    (hQ : ∀ ⦃F T⦄, F ∈ K → Q F → T ⊆ F → T.Nonempty → Q T)
    {d : ℕ} (e : Fin (d + 2) ↪ V)
    (hFace : Finset.univ.map e ∈ K) (hCore : Q (Finset.univ.map e))
    (hBoundary : ∀ T ⊂ Finset.univ.map e, T.Nonempty → P T)
    (hMissing : ¬ P (Finset.univ.map e))
    (hCov : ∀ ⦃F⦄, F ∈ K → Q F → P F ∨ F ⊆ Finset.univ.map e)
    (hD : ContractibleSpace (realizationOnFaces K (fun F => P F ∧ Q F)))
    (f : C(realizationOnFaces K (fun F => P F ∨ F ⊆ Finset.univ.map e), Y))
    (hOld : (f.comp (⟨fun x => ⟨x.val, Or.inl x.prop⟩, continuous_subtype_val.subtype_mk _⟩ :
      C(realizationOnFaces K P, realizationOnFaces K (fun F => P F ∨ F ⊆ Finset.univ.map e)))).Nullhomotopic)
    (hNullCore : (f.comp (⟨fun x => ⟨x.val, hCov x.val.prop x.prop⟩, continuous_subtype_val.subtype_mk _⟩ :
      C(realizationOnFaces K Q, realizationOnFaces K (fun F => P F ∨ F ⊆ Finset.univ.map e)))).Nullhomotopic) :
    f.Nullhomotopic := by
  let U := Finset.univ.map e
  let X := realizationOnFaces K P
  let D := realizationOnFaces K (fun F => P F ∧ Q F)
  let Z := realizationOnFaces K (fun F => P F ∨ F ⊆ U)
  let W := realizationOnFaces K Q
  let L := realizationOnFaces K (fun F => (P F ∧ Q F) ∨ F ⊆ U)
  let i : C(X, Z) := ⟨fun x => ⟨x.val, Or.inl x.prop⟩, continuous_subtype_val.subtype_mk _⟩
  let j : C(W, Z) := ⟨fun x => ⟨x.val, hCov x.val.prop x.prop⟩, continuous_subtype_val.subtype_mk _⟩
  let u : C(D, X) := ⟨fun x => ⟨x.val, x.prop.1⟩, continuous_subtype_val.subtype_mk _⟩
  have hD' : ∀ ⦃F T⦄, F ∈ K → P F ∧ Q F → T ⊆ F → T.Nonempty → P T ∧ Q T :=
    fun {_ _} hf hp ht htn => ⟨hP hf hp.1 ht htn, hQ hf hp.2 ht htn⟩
  have hBoundary' (T : Finset V) (hT : T ⊂ U) (hne : T.Nonempty) : P T ∧ Q T :=
    ⟨hBoundary T hT hne, hQ hFace hCore hT.le hne⟩
  let b := realizationFacetBoundaryInclusion K (fun F => P F ∧ Q F) e hFace hBoundary'
  let eX : StandardMappingCone (u.comp b) ≃ₜ Z :=
    realizationFacetAttachmentHomeomorph K P hP e hFace hBoundary hMissing
  let eD : StandardMappingCone b ≃ₜ L :=
    realizationFacetAttachmentHomeomorph K (fun F => P F ∧ Q F) hD' e hFace hBoundary'
      (fun h => hMissing h.1)
  let v : C(L, W) := ⟨fun x => ⟨x.val, x.prop.elim And.right
        (fun h => hQ hFace hCore h x.val.val.support_weights_nonempty)⟩,
    continuous_subtype_val.subtype_mk _⟩
  let F := f.comp eX.toHomotopyEquiv.toFun
  have ht : F.comp (standardMappingConeOld (u.comp b)) = f.comp i := by
    ext x
    rfl
  have hc : F.comp (mappingConeTargetMap b u) = (f.comp j).comp (v.comp eD.toHomotopyEquiv.toFun) := by
    apply ContinuousMap.ext
    intro x
    refine Quot.inductionOn x ?_
    rintro (x | x) <;> apply congrArg f <;> exact Subtype.ext rfl
  let := hD
  let : CompactSpace (simplexCoordinateBoundary (d + 1)) :=
    (simplexCoordinateBoundarySphereHomeomorph d).symm.compactSpace
  have h := mappingCone_nullhomotopic_of_old_and_subcone b u F
    (by rwa [ht]) (by rw [hc]; exact hNullCore.comp_left _)
  have he : F.comp eX.symm.toHomotopyEquiv.toFun = f := by
    ext x
    exact congrArg f (eX.apply_symm_apply x)
  rw [← he]
  exact h.comp_left _

/-- Attaching a simplex of dimension `d + 1` along its entire boundary to a
mixed wedge of spheres of dimensions greater than `d` adds one sphere of
dimension `d + 1`. -/
def realizationFacetAttachmentWedgeEquiv {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T)
    {d m : ℕ} (hm : d < m) (a b : ℕ) (e : Fin (d + 2) ↪ V)
    (hS : Finset.univ.map e ∈ K) (hboundary : ∀ T ⊂ Finset.univ.map e, T.Nonempty → P T)
    (hnew : ¬ P (Finset.univ.map e))
    (eOld : realizationOnFaces K P ≃ₕ
      PointedWedge (sphereBouquetBasepoint m a) (sphereBouquetBasepoint (d + 1) b)) :
    realizationOnFaces K (fun T => P T ∨ T ⊆ Finset.univ.map e) ≃ₕ
      PointedWedge (sphereBouquetBasepoint m a) (sphereBouquetBasepoint (d + 1) (b + 1)) := by
  let B := simplexCoordinateBoundary (d + 1)
  let p := sphereBouquetBasepoint m a
  let q := sphereBouquetBasepoint (d + 1) b
  let f := realizationFacetBoundaryInclusion K P e hS hboundary
  let es := simplexCoordinateBoundarySphereHomeomorph d
  letI : LocallyCompactSpace B := es.locallyCompactSpace_iff.mpr inferInstance
  let toBoundary : C(EuclideanSphereModel d, B) := ⟨es.symm, es.symm.continuous⟩
  let fromBoundary : C(B, EuclideanSphereModel d) := ⟨es, es.continuous⟩
  let g : C(EuclideanSphereModel d, PointedWedge p q) := (eOld.toFun.comp f).comp toBoundary
  let H := Classical.choice (pointedWedge_fixedNullhomotopy_at p q
    (sphereBouquet_target_fixedNullhomotopy_at m (sphere_fixedNullhomotopy_of_lt hm) a)
    (sphereBouquet_target_fixedNullhomotopy_at (d + 1)
      (sphere_fixedNullhomotopy_of_lt (Nat.lt_succ_self d)) b) g (pointedWedgePoint p q))
  have he : g.comp fromBoundary = eOld.toFun.comp f := by
    apply ContinuousMap.ext
    intro x
    change eOld (f (es.symm (es x))) = eOld (f x)
    rw [Homeomorph.symm_apply_apply]
  let H' : Homotopy (eOld.toFun.comp f) (ContinuousMap.const B (pointedWedgePoint p q)) := by
    rw [← he]
    exact H.homotopy.compContinuousMap fromBoundary
  let eCone := mappingConeTargetNullHomotopyEquiv f eOld (pointedWedgePoint p q) H'
  let s := euclideanSphereBasepoint (d + 1)
  let esusp : BasedHomotopyEquiv (coneSuspensionSouth B) s :=
    (basedConeSuspensionHomotopyEquiv es.toHomotopyEquiv).trans
      (BasedHomotopyEquiv.ofHomeomorph ⟨euclideanSphereSuspensionHomeomorph d,
        euclideanSphereSuspensionHomeomorph_south d⟩)
  let eWedge := (basedWedgeHomotopyEquiv
    (BasedHomotopyEquiv.ofHomeomorph (BasedHomeomorph.refl (pointedWedgePoint p q))) esusp).toHomotopyEquiv
  exact (realizationFacetAttachmentHomeomorph K P hP e hS hboundary hnew).symm.toHomotopyEquiv.trans
    (eCone.trans (eWedge.trans (pointedWedgeAssocHomeomorph p q s).toHomotopyEquiv))

/-- A finite family of missing simplices of a common dimension, each with its
whole boundary already present, contributes one sphere per simplex. -/
theorem realizationFacetFamilyAttachmentWedgeEquiv {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T)
    {d m : ℕ} (hm : d < m) (a b : ℕ)
    (eOld : realizationOnFaces K P ≃ₕ
      PointedWedge (sphereBouquetBasepoint m a) (sphereBouquetBasepoint (d + 1) b))
    (F : Finset (Finset V))
    (hF : ∀ U ∈ F, U ∈ K ∧ U.card = d + 2 ∧ ¬ P U ∧ ∀ T ⊂ U, T.Nonempty → P T) :
    Nonempty (realizationOnFaces K (fun T => P T ∨ ∃ U ∈ F, T ⊆ U) ≃ₕ
      PointedWedge (sphereBouquetBasepoint m a) (sphereBouquetBasepoint (d + 1) (b + F.card))) := by
  induction F using Finset.induction_on with
  | empty =>
    have he : Set.ofPred (fun x : geometricRealization K => P x.val.weights.support) =
        Set.ofPred (fun x : geometricRealization K => P x.val.weights.support ∨
          ∃ U ∈ (∅ : Finset (Finset V)), x.val.weights.support ⊆ U) := by
      ext x
      simp
    rw [Finset.card_empty, Nat.add_zero]
    exact
      (show Nonempty (realizationOnFaces K (fun T => P T ∨ ∃ U ∈ (∅ : Finset (Finset V)), T ⊆ U) ≃ₕ
        PointedWedge (sphereBouquetBasepoint m a) (sphereBouquetBasepoint (d + 1) b)) from
          ⟨(Homeomorph.setCongr he).symm.toHomotopyEquiv.trans eOld⟩)
  | @insert U F hUF ih =>
    obtain ⟨e⟩ := ih (fun Z hz => hF Z (Finset.mem_insert_of_mem hz))
    obtain ⟨huK, huCard, hnew, hb⟩ := hF U (Finset.mem_insert_self _ _)
    let Pold (T : Finset V) := P T ∨ ∃ Z ∈ F, T ⊆ Z
    have hlower {S T : Finset V} (hs : S ∈ K) (hp : Pold S) (ht : T ⊆ S) (hne : T.Nonempty) : Pold T :=
      hp.imp (fun hs' => hP hs hs' ht hne) (fun ⟨Z, hz, hz'⟩ => ⟨Z, hz, ht.trans hz'⟩)
    have huNot : ¬ Pold U := by
      rintro (hu | ⟨Z, hZ, huZ⟩)
      · exact hnew hu
      · have hzCard := (hF Z (Finset.mem_insert_of_mem hZ)).2.1
        exact hUF (Finset.eq_of_subset_of_card_le huZ (hzCard.trans huCard.symm).le ▸ hZ)
    let label := (U.equivFinOfCardEq huCard).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    have hlabel : (Finset.univ : Finset (Fin (d + 2))).map label = U := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact ((U.equivFinOfCardEq huCard).symm i).prop
      · intro hx
        exact Finset.mem_map.mpr ⟨(U.equivFinOfCardEq huCard) ⟨x, hx⟩, Finset.mem_univ _,
          congrArg Subtype.val ((U.equivFinOfCardEq huCard).symm_apply_apply ⟨x, hx⟩)⟩
    let cut := realizationFacetAttachmentWedgeEquiv K Pold
      (fun {_ _} hs hp ht htn => hlower hs hp ht htn)
      hm a (b + F.card) label (hlabel.symm ▸ huK)
      (fun T ht hn => Or.inl (hb T (hlabel ▸ ht) hn)) (hlabel.symm ▸ huNot) e
    have hEq : Set.ofPred (fun x : geometricRealization K => P x.val.weights.support ∨
        ∃ Z ∈ insert U F, x.val.weights.support ⊆ Z) = Set.ofPred (fun x : geometricRealization K =>
        Pold x.val.weights.support ∨ x.val.weights.support ⊆ Finset.univ.map label) := by
      ext x
      simp only [Set.mem_ofPred_eq, Pold, hlabel, Finset.mem_insert, exists_eq_or_imp]
      rw [← or_assoc, or_right_comm]
    rw [Finset.card_insert_of_notMem hUF, ← Nat.add_assoc]
    exact ⟨(Homeomorph.setCongr hEq).toHomotopyEquiv.trans cut⟩


/-- Attaching finitely many distinct facets along boundaries that contract
in the original space adds one sphere per facet. -/
theorem realizationFacetFamilyAttachmentSplit {J V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hlower : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T)
    [PathConnectedSpace (realizationOnFaces K P)] (p : realizationOnFaces K P)
    (d : ℕ) (R : Finset J) (e : J → Fin (d + 2) ↪ V)
    (hface : ∀ i, Finset.univ.map (e i) ∈ K)
    (hboundary : ∀ i, ∀ T ⊂ Finset.univ.map (e i), T.Nonempty → P T)
    (hnew : ∀ i ∈ R, ¬ P (Finset.univ.map (e i)))
    (hDistinct : Set.InjOn (fun i => Finset.univ.map (e i)) R)
    (hnull : ∀ i ∈ R, (realizationFacetBoundaryInclusion K P (e i) (hface i) (hboundary i)).Nullhomotopic) :
    Nonempty (realizationOnFaces K (fun T => P T ∨ ∃ i ∈ R, T ⊆ Finset.univ.map (e i)) ≃ₕ
      PointedWedge p (sphereBouquetBasepoint (d + 1) R.card)) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    have he : Set.ofPred (fun x : geometricRealization K => P x.val.weights.support ∨
        ∃ i ∈ (∅ : Finset J), x.val.weights.support ⊆ Finset.univ.map (e i)) =
        Set.ofPred (fun x : geometricRealization K => P x.val.weights.support) := by
      ext x
      simp
    rw [Finset.card_empty]
    exact ⟨(Homeomorph.setCongr he).toHomotopyEquiv.trans
      (pointedWedgeRightUnitHomeomorph p).symm.toHomotopyEquiv⟩
  | @insert i R hi ih =>
    let Pold (T : Finset V) := P T ∨ ∃ j ∈ R, T ⊆ Finset.univ.map (e j)
    obtain ⟨old⟩ := ih (fun j hj => hnew j (Finset.mem_insert_of_mem hj))
      (hDistinct.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
      (fun j hj => hnull j (Finset.mem_insert_of_mem hj))
    let S (i : J) := Finset.univ.map (e i)
    have hPold : ∀ ⦃F T⦄, F ∈ K → Pold F → T ⊆ F → T.Nonempty → Pold T :=
      fun {_ _} hf h ht hn => h.imp (fun hp => hlower hf hp ht hn) (fun ⟨j, hj, hsub⟩ => ⟨j, hj, ht.trans hsub⟩)
    have hNot : ¬ Pold (S i) := by
      rintro (h | ⟨j, hj, hsub⟩)
      · exact hnew _ (Finset.mem_insert_self _ _) h
      · have he : S i = S j := Finset.eq_of_subset_of_card_le hsub (by simp [S])
        exact hi ((hDistinct (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) he).symm ▸ hj)
    let inc : C(realizationOnFaces K P, realizationOnFaces K Pold) :=
      ⟨fun x => ⟨x.val, Or.inl x.prop⟩, continuous_subtype_val.subtype_mk _⟩
    let hB (T : Finset V) (ht : T ⊂ S i) (hn : T.Nonempty) : Pold T :=
      Or.inl (hboundary i T ht hn)
    let f := realizationFacetBoundaryInclusion K Pold (e i) (hface i) hB
    have hf : f.Nullhomotopic :=
      (hnull _ (Finset.mem_insert_self _ _)).comp_right inc
    let q := pointedWedgePoint p (sphereBouquetBasepoint (d + 1) R.card)
    let : PathConnectedSpace (SphereBouquet (d + 1) R.card) :=
      sphereBouquet_pathConnectedSpace _ (by omega) _
    let B := simplexCoordinateBoundary (d + 1)
    let es := simplexCoordinateBoundarySphereHomeomorph d
    let : LocallyCompactSpace B := es.locallyCompactSpace_iff.mpr inferInstance
    let H := nullhomotopyToPoint (old.toFun.comp f) (hf.comp_right old.toFun) q
    let esusp : BasedHomotopyEquiv (coneSuspensionSouth B) (euclideanSphereBasepoint (d + 1)) :=
      (basedConeSuspensionHomotopyEquiv es.toHomotopyEquiv).trans
        (BasedHomotopyEquiv.ofHomeomorph ⟨euclideanSphereSuspensionHomeomorph d,
          euclideanSphereSuspensionHomeomorph_south d⟩)
    let eAdd := (realizationFacetAttachmentHomeomorph K Pold hPold (e i) (hface i) hB hNot).symm.toHomotopyEquiv.trans
      ((mappingConeTargetNullHomotopyEquiv f old q H).trans
        ((basedWedgeHomotopyEquiv (BasedHomotopyEquiv.ofHomeomorph (BasedHomeomorph.refl q))
          esusp).toHomotopyEquiv.trans
          (pointedWedgeAssocHomeomorph p (sphereBouquetBasepoint (d + 1) R.card)
            (euclideanSphereBasepoint (d + 1))).toHomotopyEquiv))
    have he : Set.ofPred (fun x : geometricRealization K => P x.val.weights.support ∨
        ∃ j ∈ insert i R, x.val.weights.support ⊆ S j) =
        Set.ofPred (fun x : geometricRealization K => Pold x.val.weights.support ∨
          x.val.weights.support ⊆ S i) := by
      ext x
      simp only [Set.mem_ofPred_eq, Pold, S, Finset.mem_insert, exists_eq_or_imp]
      rw [← or_assoc, or_right_comm]
    rw [Finset.card_insert_of_notMem hi]
    exact ⟨(Homeomorph.setCongr he).toHomotopyEquiv.trans eAdd⟩

end
end DaisyRips
