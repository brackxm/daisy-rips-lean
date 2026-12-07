/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.MappingConeWedge
import Mathlib.Topology.Category.TopCat.Sphere

open ContinuousMap Topology

namespace DaisyRips

/-- The actual Euclidean unit d-sphere, without the categorical ULift wrapper. -/
noncomputable abbrev EuclideanSphereModel (d : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- A canonical unit vector gives a specified basepoint on every sphere. -/
noncomputable def euclideanSphereBasepoint (d : ℕ) : EuclideanSphereModel d :=
  ⟨EuclideanSpace.single (0 : Fin (d + 1)) 1, by
    simp [EuclideanSpace.single, PiLp.norm_single]⟩

/-- This is exactly the standard mathlib sphere, up to its harmless ULift wrapper. -/
noncomputable def euclideanSphereTopCatHomeomorph (d : ℕ) :
    EuclideanSphereModel d ≃ₜ TopCat.sphere d := Homeomorph.ulift.symm

/-- A compact Hausdorff pointed wedge is the union of the two axes in the product. -/
noncomputable def pointedWedgeAxesHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] (p : X) (q : Y) :
    PointedWedge p q ≃ₜ {z : X × Y // z.1 = p ∨ z.2 = q} := by
  let l : C(X, {z : X × Y // z.1 = p ∨ z.2 = q}) :=
    ⟨fun x => ⟨(x, q), Or.inr rfl⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let r : C(Y, {z : X × Y // z.1 = p ∨ z.2 = q}) :=
    ⟨fun y => ⟨(p, y), Or.inl rfl⟩, (continuous_const.prodMk continuous_id).subtype_mk _⟩
  apply attachmentPushoutHomeomorph (ContinuousMap.const Unit p) (ContinuousMap.const Unit q) l r
    rfl
  · intro x x' h
    exact congrArg (fun z => z.1.1) h
  · intro y y' h
    exact congrArg (fun z => z.1.2) h
  · intro z
    rcases z.2 with hz | hz
    · exact Or.inr ⟨z.1.2, Subtype.ext (Prod.ext hz.symm rfl)⟩
    · exact Or.inl ⟨z.1.1, Subtype.ext (Prod.ext rfl hz.symm)⟩
  · intro x y h
    refine ⟨(), ?_, ?_⟩
    · exact (congrArg (fun z => z.1.1) h).symm
    · exact congrArg (fun z => z.1.2) h

instance pointedWedge_t2Space
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] (p : X) (q : Y) :
    T2Space (PointedWedge p q) := (pointedWedgeAxesHomeomorph p q).symm.t2Space

/-- Wedging a one-point space onto a pointed space changes nothing. -/
noncomputable def pointedWedgeUnitHomeomorph
    {Y : Type*} [TopologicalSpace Y] (q : Y) : PointedWedge () q ≃ₜ Y := by
  let i := ContinuousMap.const Unit ()
  let j := ContinuousMap.const Unit q
  let f : C(PointedWedge () q, Y) :=
    attachmentPushoutMap i j (ContinuousMap.const Unit q) (ContinuousMap.id Y) rfl
  refine ⟨⟨f, attachmentPushoutInr i j, ?_, ?_⟩, f.continuous, (attachmentPushoutInr i j).continuous⟩
  · intro z
    refine Quot.inductionOn z ?_
    intro z
    cases z with
    | inl u => cases u; exact (Quot.sound (AttachmentGlue.glue ())).symm
    | inr y => rfl
  · intro y
    rfl

/-- A small bundle stores an actual pointed topological space. -/
structure PointedSpaceModel where
  space : TopCat.{0}
  basepoint : space

noncomputable def pointedUnitModel : PointedSpaceModel := ⟨TopCat.of Unit, ()⟩

noncomputable def pointedSphereModel (d : ℕ) : PointedSpaceModel :=
  ⟨TopCat.of (EuclideanSphereModel d), euclideanSphereBasepoint d⟩

noncomputable def pointedWedgeModel (X Y : PointedSpaceModel) : PointedSpaceModel :=
  ⟨TopCat.of (PointedWedge X.basepoint Y.basepoint),
    attachmentPushoutInl (ContinuousMap.const Unit X.basepoint)
      (ContinuousMap.const Unit Y.basepoint) X.basepoint⟩

/-- A finite bouquet of actual Euclidean d-spheres; zero copies means a point. -/
noncomputable def sphereBouquetModel (d : ℕ) : ℕ → PointedSpaceModel
  | 0 => pointedUnitModel
  | n + 1 => pointedWedgeModel (sphereBouquetModel d n) (pointedSphereModel d)

abbrev SphereBouquet (d n : ℕ) : Type := (sphereBouquetModel d n).space

noncomputable def sphereBouquetBasepoint (d n : ℕ) : SphereBouquet d n :=
  (sphereBouquetModel d n).basepoint

instance sphereBouquet_nonempty (d n : ℕ) : Nonempty (SphereBouquet d n) :=
  ⟨sphereBouquetBasepoint d n⟩

instance sphereBouquet_compactSpace (d n : ℕ) : CompactSpace (SphereBouquet d n) := by
  induction n with
  | zero => change CompactSpace Unit; infer_instance
  | succ n ih =>
    let := ih
    change CompactSpace (PointedWedge (sphereBouquetBasepoint d n) (euclideanSphereBasepoint d))
    infer_instance

instance sphereBouquet_t2Space (d n : ℕ) : T2Space (SphereBouquet d n) := by
  induction n with
  | zero => change T2Space Unit; infer_instance
  | succ n ih =>
    let := ih
    change T2Space (PointedWedge (sphereBouquetBasepoint d n) (euclideanSphereBasepoint d))
    infer_instance

/-- The zero-bouquet convention is an actual homeomorphism to a point. -/
noncomputable def sphereBouquetZeroHomeomorph (d : ℕ) : SphereBouquet d 0 ≃ₜ Unit :=
  Homeomorph.refl _

/-- One sphere in the bouquet is homeomorphic to the actual Euclidean sphere. -/
noncomputable def sphereBouquetOneHomeomorph (d : ℕ) :
    SphereBouquet d 1 ≃ₜ EuclideanSphereModel d :=
  pointedWedgeUnitHomeomorph (euclideanSphereBasepoint d)

@[simp] theorem sphereBouquetOneHomeomorph_basepoint (d : ℕ) :
    sphereBouquetOneHomeomorph d (sphereBouquetBasepoint d 1) = euclideanSphereBasepoint d := rfl

/-- The two concrete model families intended in LocalTopologyPackage. -/
abbrev SphereBouquetTwo (n : ℕ) := SphereBouquet 2 n
abbrev SphereBouquetThree (n : ℕ) := SphereBouquet 3 n

instance sphereBouquetZero_subsingleton (d : ℕ) : Subsingleton (SphereBouquet d 0) := by
  change Subsingleton Unit
  infer_instance

instance sphereBouquetZero_contractible (d : ℕ) : ContractibleSpace (SphereBouquet d 0) := by
  change ContractibleSpace Unit
  infer_instance

/-- All maps from the zero bouquet are constant, hence nullhomotopic. -/
theorem sphereBouquet_map_from_zero_nullhomotopic (d e n : ℕ)
    (f : C(SphereBouquet d 0, SphereBouquet e n)) : f.Nullhomotopic := by
  refine ⟨f (), ?_⟩
  have hf : f = ContinuousMap.const _ (f ()) := by
    ext x
    exact congrArg f (Subsingleton.elim x ())
  rw [hf]
  exact ⟨Homotopy.refl _⟩

/-- All maps into the zero bouquet are nullhomotopic. -/
theorem sphereBouquet_map_to_zero_nullhomotopic (d e n : ℕ)
    (f : C(SphereBouquet d n, SphereBouquet e 0)) : f.Nullhomotopic := by
  exact (id_nullhomotopic (SphereBouquet e 0)).comp_left f

/-- The one-copy model agrees with mathlib's actual categorical sphere. -/
noncomputable def sphereBouquetOneTopCatHomeomorph (d : ℕ) : SphereBouquet d 1 ≃ₜ TopCat.sphere d :=
  (sphereBouquetOneHomeomorph d).trans (euclideanSphereTopCatHomeomorph d)

/-- Contractible realizations have the zero-copy concrete sphere-bouquet model. -/
theorem hasSphereBouquetModel_of_contractible
    {V : Type*} (d : ℕ) (K : AbstractSimplicialComplex V)
    [ContractibleSpace (geometricRealization K)] : HasHomotopyModel (SphereBouquet d) K := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (geometricRealization K)
  exact ⟨0, ⟨e.trans (sphereBouquetZeroHomeomorph d).symm.toHomotopyEquiv⟩⟩

/-- A realized sphere has the one-copy concrete bouquet model. -/
theorem hasSphereBouquetModel_of_sphereHomeomorph
    {V : Type*} (d : ℕ) (K : AbstractSimplicialComplex V)
    (h : geometricRealization K ≃ₜ EuclideanSphereModel d) :
    HasHomotopyModel (SphereBouquet d) K :=
  ⟨1, ⟨h.toHomotopyEquiv.trans (sphereBouquetOneHomeomorph d).symm.toHomotopyEquiv⟩⟩

/-- The zero bouquet is a point, so an empty realization has no member of this family as model. -/
theorem noSphereBouquetModel_of_empty
    {V : Type*} (d : ℕ) (K : AbstractSimplicialComplex V)
    [IsEmpty (geometricRealization K)] : ¬ HasHomotopyModel (SphereBouquet d) K := by
  rintro ⟨n, ⟨e⟩⟩
  exact isEmptyElim (e.invFun (sphereBouquetBasepoint d n))

/-- In particular, an empty graph neighborhood is not confused with the zero bouquet. -/
theorem emptyNeighborhood_noSphereBouquetModel
    {V : Type*} [DecidableEq V] (d : ℕ) (G : SimpleGraph V) :
    ¬ HasHomotopyModel (SphereBouquet d) (cliqueComplex (G.induce (∅ : Set V))) := by
  let := attachEmptyNeighborhood_isEmpty G
  exact noSphereBouquetModel_of_empty d _

/-- The concrete families feed the existing attachment theorem, with the
positive-index map-nullhomotopy input visibly retained as ModelMapsNull. -/
theorem concreteSphereBouquet_attachment_bridge
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V)
    (hN : HasHomotopyModel SphereBouquetTwo (cliqueComplex (G.induce N)))
    (hG : HasHomotopyModel SphereBouquetThree (cliqueComplex G))
    (hmaps : ModelMapsNull SphereBouquetTwo SphereBouquetThree) :
    ∃ p : geometricRealization (cliqueComplex G),
      Nonempty (geometricRealization (cliqueComplex (attachVertexGraph G N)) ≃ₕ
        PointedWedge p (coneSuspensionSouth (geometricRealization (cliqueComplex (G.induce N))))) := by
  obtain ⟨m, ⟨eN⟩⟩ := hN
  obtain ⟨n, ⟨eG⟩⟩ := hG
  exact graphAttachment_splits_of_models G N eN eG (hmaps m n)

end DaisyRips
