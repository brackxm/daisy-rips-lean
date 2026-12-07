/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.MappingConeTarget
import DaisyRips.Topology.OneBouquetSuspension

open ContinuousMap

namespace DaisyRips

/-- A nullhomotopy in a path-connected target can end at a specified point.
The path to that point is appended as an actual homotopy of constant maps. -/
noncomputable def nullhomotopyToPoint {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [PathConnectedSpace Y]
    (f : C(A,Y)) (hf : f.Nullhomotopic) (q : Y) : Homotopy f (ContinuousMap.const A q) := by
  let p := Classical.choose hf
  let H := Classical.choice (Classical.choose_spec hf)
  exact H.trans (PathConnectedSpace.somePath p q).toHomotopyConst

/-- Changing the old target and choosing the nullhomotopy endpoint happens
before splitting the cone. Thus the canonical target point needs no based
rectification of the original old-stage equivalence. -/
noncomputable def mappingConeTargetNullHomotopyEquiv {A X Y : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A,X)) (e : X ≃ₕ Y) (q : Y)
    (H : Homotopy (e.toFun.comp f) (ContinuousMap.const A q)) :
    StandardMappingCone f ≃ₕ PointedWedge q (coneSuspensionSouth A) :=
  (mappingConeTargetHomotopyEquiv f e).trans (mappingConeNullHomotopyEquiv (e.toFun.comp f) q H)

@[simp] theorem mappingConeTargetNullHomotopyEquiv_old {A X Y : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A,X)) (e : X ≃ₕ Y) (q : Y)
    (H : Homotopy (e.toFun.comp f) (ContinuousMap.const A q)) (x : X) :
    mappingConeTargetNullHomotopyEquiv f e q H (standardMappingConeOld f x)=pointedWedgeLeft q (coneSuspensionSouth A) (e x) := rfl

/-- The old point may be changed through an actual path when wedging with a
suspension. This theorem is an unbased equivalence of the glued spaces; it
does not assert stationary-point rectification of the original old space. -/
noncomputable def pointedWedgeSuspensionOldTargetEquiv {A X Y : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (p : X) (q : Y) (e : X ≃ₕ Y) (P : Path (e p) q) :
    PointedWedge p (coneSuspensionSouth A) ≃ₕ PointedWedge q (coneSuspensionSouth A) :=
  (constantMappingConeWedgeHomeomorph A X p).symm.toHomotopyEquiv.trans
    (mappingConeTargetNullHomotopyEquiv (ContinuousMap.const A p) e q P.toHomotopyConst)

@[simp] theorem pointedWedgeSuspensionOldTargetEquiv_old {A X Y : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (p : X) (q : Y) (e : X ≃ₕ Y) (P : Path (e p) q) (x : X) :
    pointedWedgeSuspensionOldTargetEquiv (A:=A) p q e P (pointedWedgeLeft p (coneSuspensionSouth A) x)=
      pointedWedgeLeft q (coneSuspensionSouth A) (e x) := rfl

/-- The canonical model-target nullhomotopy is derived from the existing
model-map principle and actual path connectedness of the concrete bouquet. -/
noncomputable def bouquetTargetNullhomotopy {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (m n : ℕ)
    (eG : X ≃ₕ SphereBouquetThree m) (eN : A ≃ₕ SphereBouquetTwo n)
    (hAB : ∀ g : C(SphereBouquetTwo n,SphereBouquetThree m),g.Nullhomotopic) :
    Homotopy (eG.toFun.comp f) (ContinuousMap.const A (sphereBouquetBasepoint 3 m)) :=
  nullhomotopyToPoint (eG.toFun.comp f)
    (nullhomotopic_of_models eN (HomotopyEquiv.refl _) hAB (eG.toFun.comp f))
    (sphereBouquetBasepoint 3 m)

/-- Model transfer for a whole mapping cone: arbitrary unbased old/link models
produce the actual canonical bouquet with the sum of sphere counts. The
old-target equivalence is transported before the split; only the suspension
factor requires the already proved stationary-point based equivalence. -/
noncomputable def mappingConeBouquetModelEquiv {A X : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f : C(A,X)) (m n : ℕ) (eG : X ≃ₕ SphereBouquetThree m) (eN : A ≃ₕ SphereBouquetTwo n)
    (hAB : ∀ g : C(SphereBouquetTwo n,SphereBouquetThree m),g.Nullhomotopic) :
    StandardMappingCone f ≃ₕ SphereBouquetThree (m+n) :=
  (mappingConeTargetNullHomotopyEquiv f eG (sphereBouquetBasepoint 3 m)
    (bouquetTargetNullhomotopy f m n eG eN hAB)).trans
      (((basedWedgeHomotopyEquiv
        (BasedHomotopyEquiv.ofHomeomorph (BasedHomeomorph.refl (sphereBouquetBasepoint 3 m)))
        (twoBouquetSuspensionModelBasedHomotopyEquiv n eN)).toHomotopyEquiv).trans
          (sphereBouquetAddHomeomorph 3 m n).toHomotopyEquiv)

/-- The forward transfer on every old-stage point is exactly its specified
unbased model map followed by the canonical summand injection and addition. -/
theorem mappingConeBouquetModelEquiv_old {A X : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X]
    (f : C(A,X)) (m n : ℕ) (eG : X ≃ₕ SphereBouquetThree m) (eN : A ≃ₕ SphereBouquetTwo n)
    (hAB : ∀ g : C(SphereBouquetTwo n,SphereBouquetThree m),g.Nullhomotopic) (x : X) :
    mappingConeBouquetModelEquiv f m n eG eN hAB (standardMappingConeOld f x)=
      sphereBouquetAddHomeomorph 3 m n
        (pointedWedgeLeft (sphereBouquetBasepoint 3 m) (sphereBouquetBasepoint 3 n) (eG x)) := rfl

/-- Actual finite graph attachment model transfer, with no extra basepoint,
rectification, point-cofibration or HEP premise. -/
noncomputable def graphAttachmentBouquetModelEquiv {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V) (m n : ℕ)
    (eG : geometricRealization (cliqueComplex G) ≃ₕ SphereBouquetThree m)
    (eN : geometricRealization (cliqueComplex (G.induce N)) ≃ₕ SphereBouquetTwo n)
    (hAB : ∀ g : C(SphereBouquetTwo n,SphereBouquetThree m),g.Nullhomotopic) :
    geometricRealization (cliqueComplex (attachVertexGraph G N)) ≃ₕ SphereBouquetThree (m+n) :=
  (graphStandardMappingConeHomeomorph G N).symm.toHomotopyEquiv.trans
    (mappingConeBouquetModelEquiv (inducedCliqueRealizationInclusion G N) m n eG eN hAB)

theorem graphAttachmentBouquetModelEquiv_old {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V) (m n : ℕ)
    (eG : geometricRealization (cliqueComplex G) ≃ₕ SphereBouquetThree m)
    (eN : geometricRealization (cliqueComplex (G.induce N)) ≃ₕ SphereBouquetTwo n)
    (hAB : ∀ g : C(SphereBouquetTwo n,SphereBouquetThree m),g.Nullhomotopic)
    (x : geometricRealization (cliqueComplex G)) :
    graphAttachmentBouquetModelEquiv G N m n eG eN hAB (attachOldRealizationInclusion G N x)=
      sphereBouquetAddHomeomorph 3 m n
        (pointedWedgeLeft (sphereBouquetBasepoint 3 m) (sphereBouquetBasepoint 3 n) (eG x)) := by
  change mappingConeBouquetModelEquiv (inducedCliqueRealizationInclusion G N) m n eG eN hAB
    ((graphStandardMappingConeHomeomorph G N).symm (attachOldRealizationInclusion G N x))=_
  have hx : (graphStandardMappingConeHomeomorph G N).symm (attachOldRealizationInclusion G N x)=
      standardMappingConeOld (inducedCliqueRealizationInclusion G N) x :=
    (congrArg (graphStandardMappingConeHomeomorph G N).symm (graphStandardMappingConeHomeomorph_old G N x)).symm.trans
      ((graphStandardMappingConeHomeomorph G N).symm_apply_apply _)
  rw [hx]
  exact mappingConeBouquetModelEquiv_old _ m n eG eN hAB x

/-- The closure premise required by a later filtration induction now follows
from the original unbased model and map-nullhomotopy premises. -/
theorem graphAttachment_hasSphereBouquetModel {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V)
    (hG : HasHomotopyModel SphereBouquetThree (cliqueComplex G))
    (hN : HasHomotopyModel SphereBouquetTwo (cliqueComplex (G.induce N)))
    (hmaps : ModelMapsNull SphereBouquetTwo SphereBouquetThree) :
    HasHomotopyModel SphereBouquetThree (cliqueComplex (attachVertexGraph G N)) := by
  obtain ⟨m,⟨eG⟩⟩ := hG
  obtain ⟨n,⟨eN⟩⟩ := hN
  exact ⟨m+n,⟨graphAttachmentBouquetModelEquiv G N m n eG eN (hmaps n m)⟩⟩

noncomputable section

/-- Switching the two pointed summands preserves the wedge point. -/
def pointedWedgeCommBasedHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (p : X) (q : Y) :
    BasedHomeomorph (pointedWedgePoint p q) (pointedWedgePoint q p) := by
  let f := pointedWedgeDesc p q (pointedWedgeRight q p) (pointedWedgeLeft q p)
    (pointedWedge_glue q p).symm
  let g := pointedWedgeDesc q p (pointedWedgeRight p q) (pointedWedgeLeft p q)
    (pointedWedge_glue p q).symm
  refine ⟨⟨⟨f, g, ?_, ?_⟩, f.continuous, g.continuous⟩, (pointedWedge_glue q p).symm⟩
  · intro x
    refine Quot.inductionOn x ?_
    intro z
    cases z <;> rfl
  · intro x
    refine Quot.inductionOn x ?_
    intro z
    cases z <;> rfl

private def pointedWedgeAssocBasedHomeomorph {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (p : X) (q : Y) (r : Z) :
    BasedHomeomorph (pointedWedgePoint (pointedWedgePoint p q) r)
      (pointedWedgePoint p (pointedWedgePoint q r)) :=
  ⟨pointedWedgeAssocHomeomorph p q r, pointedWedgeAssocHomeomorph_point p q r⟩

private def pointedWedgeInterleaveBasedHomeomorph {X Y Z W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (p : X) (q : Y) (r : Z) (t : W) :
    BasedHomeomorph (pointedWedgePoint (pointedWedgePoint p q) (pointedWedgePoint r t))
      (pointedWedgePoint (pointedWedgePoint p r) (pointedWedgePoint q t)) :=
  (pointedWedgeAssocBasedHomeomorph p q (pointedWedgePoint r t)).trans
    ((basedWedgeCongr (BasedHomeomorph.refl p)
      ((pointedWedgeAssocBasedHomeomorph q r t).symm.trans
        ((basedWedgeCongr (pointedWedgeCommBasedHomeomorph q r) (BasedHomeomorph.refl t)).trans
          (pointedWedgeAssocBasedHomeomorph r q t)))).trans
      (pointedWedgeAssocBasedHomeomorph p r (pointedWedgePoint q t)).symm)

/-- Adding two mixed bouquets adds the counts in each dimension. -/
def mixedSphereBouquetAddBasedHomeomorph (d m a b c e : ℕ) :
    BasedHomeomorph
      (pointedWedgePoint (pointedWedgePoint (sphereBouquetBasepoint d a) (sphereBouquetBasepoint m b))
        (pointedWedgePoint (sphereBouquetBasepoint d c) (sphereBouquetBasepoint m e)))
      (pointedWedgePoint (sphereBouquetBasepoint d (a + c)) (sphereBouquetBasepoint m (b + e))) :=
  (pointedWedgeInterleaveBasedHomeomorph _ _ _ _).trans
    (basedWedgeCongr (sphereBouquetAddBasedHomeomorph d a c) (sphereBouquetAddBasedHomeomorph m b e))

/-- A null attachment with a bouquet model for the link adds its suspended
sphere summands to the old bouquet. -/
def mappingConeSphereBouquetModelEquiv {A X : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X] (f : C(A, X))
    (d m n : ℕ) (eX : X ≃ₕ SphereBouquet (d + 1) m) (eA : A ≃ₕ SphereBouquet d n)
    (hf : f.Nullhomotopic) :
    StandardMappingCone f ≃ₕ SphereBouquet (d + 1) (m + n) := by
  let p := sphereBouquetBasepoint (d + 1) m
  letI : PathConnectedSpace (SphereBouquet (d + 1) m) :=
    sphereBouquet_pathConnectedSpace (d + 1) (by omega) m
  let H := nullhomotopyToPoint (eX.toFun.comp f) (hf.comp_right eX.toFun) p
  let eSusp := (basedConeSuspensionHomotopyEquiv eA).trans (sphereBouquetSuspensionBasedHomotopyEquiv d n)
  exact (mappingConeTargetNullHomotopyEquiv f eX p H).trans
    ((basedWedgeHomotopyEquiv (BasedHomotopyEquiv.ofHomeomorph (BasedHomeomorph.refl p)) eSusp).toHomotopyEquiv.trans
      (sphereBouquetAddHomeomorph (d + 1) m n).toHomotopyEquiv)

/-- A null attachment with a mixed bouquet link adds both suspended sphere
counts to the corresponding counts in the old target. -/
def mappingConeMixedBouquetModelEquiv {A X : Type*}
    [TopologicalSpace A] [LocallyCompactSpace A] [TopologicalSpace X] (f : C(A, X))
    (d m a b c e : ℕ)
    (eX : X ≃ₕ PointedWedge (sphereBouquetBasepoint (d + 1) a) (sphereBouquetBasepoint (m + 1) b))
    (eA : A ≃ₕ PointedWedge (sphereBouquetBasepoint d c) (sphereBouquetBasepoint m e))
    (hf : f.Nullhomotopic) :
    StandardMappingCone f ≃ₕ
      PointedWedge (sphereBouquetBasepoint (d + 1) (a + c)) (sphereBouquetBasepoint (m + 1) (b + e)) := by
  let p := pointedWedgePoint (sphereBouquetBasepoint (d + 1) a) (sphereBouquetBasepoint (m + 1) b)
  letI : PathConnectedSpace (SphereBouquet (d + 1) a) :=
    sphereBouquet_pathConnectedSpace (d + 1) (by omega) a
  letI : PathConnectedSpace (SphereBouquet (m + 1) b) :=
    sphereBouquet_pathConnectedSpace (m + 1) (by omega) b
  let H := nullhomotopyToPoint (eX.toFun.comp f) (hf.comp_right eX.toFun) p
  let eSusp := (basedConeSuspensionHomotopyEquiv eA).trans (mixedSphereBouquetSuspensionBasedHomotopyEquiv d m c e)
  exact (mappingConeTargetNullHomotopyEquiv f eX p H).trans
    ((basedWedgeHomotopyEquiv (BasedHomotopyEquiv.ofHomeomorph (BasedHomeomorph.refl p)) eSusp).toHomotopyEquiv.trans
      (mixedSphereBouquetAddBasedHomeomorph d.succ m.succ a b c e).toHomeomorph.toHomotopyEquiv)

end
end DaisyRips
