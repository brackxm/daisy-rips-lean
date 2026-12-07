/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.BouquetClosure

open ContinuousMap

namespace DaisyRips

/-- Move a cone height towards the tip; both height endpoints are controlled. -/
def contractConeHeight (r s : unitInterval) : unitInterval :=
  ⟨(s : ℝ) + (r : ℝ) * (1 - (s : ℝ)), by
    constructor
    · exact add_nonneg s.2.1 (mul_nonneg r.2.1 (sub_nonneg.mpr s.2.2))
    · calc
        (s : ℝ) + (r : ℝ) * (1 - (s : ℝ)) ≤ (s : ℝ) + 1 * (1 - (s : ℝ)) :=
          by linarith [mul_le_mul_of_nonneg_right r.2.2 (sub_nonneg.mpr s.2.2)]
        _ = 1 := by ring⟩

@[simp] theorem contractConeHeight_zero (s : unitInterval) : contractConeHeight 0 s = s := by
  apply Subtype.ext
  simp [contractConeHeight]

@[simp] theorem contractConeHeight_one (s : unitInterval) : contractConeHeight 1 s = 1 := by
  apply Subtype.ext
  change (s : ℝ) + 1 * (1 - (s : ℝ)) = 1
  ring

@[simp] theorem contractConeHeight_tip (r : unitInterval) : contractConeHeight r 1 = 1 := by
  apply Subtype.ext
  simp [contractConeHeight]

theorem continuous_contractConeHeight :
    Continuous (fun z : unitInterval × unitInterval => contractConeHeight z.1 z.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : unitInterval × unitInterval => (z.2 : ℝ) + (z.1 : ℝ) * (1 - (z.2 : ℝ)))
  fun_prop

/-- Every standard cone contracts to its explicit apex, even for an empty base.
No compactness or separation assumption on the base is needed. -/
noncomputable def intervalConeContraction (A : Type*) [TopologicalSpace A] :
    Homotopy (ContinuousMap.id (IntervalCone A)) (ContinuousMap.const _ (intervalConeApex A)) := by
  let h : C(unitInterval × (unitInterval × A), unitInterval × A) :=
    ⟨fun z => (contractConeHeight z.1 z.2.1, z.2.2),
      ((continuous_contractConeHeight.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))⟩
  let F := intervalConeCylinder.comp h
  let D := intervalConeFamilyDesc F (ContinuousMap.const _ (intervalConeApex A)) (by
    intro r a
    change intervalConeCylinder (contractConeHeight r 1, a) = intervalConeApex A
    rw [contractConeHeight_tip]
    exact Quot.sound (IntervalConeRel.tip a))
  refine ⟨D, ?_, ?_⟩
  · intro q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl z =>
      change intervalConeCylinder (contractConeHeight 0 z.1, z.2) = intervalConeCylinder z
      rw [contractConeHeight_zero]
    | inr u => rfl
  · intro q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl z =>
      change intervalConeCylinder (contractConeHeight 1 z.1, z.2) = intervalConeApex A
      rw [contractConeHeight_one]
      exact Quot.sound (IntervalConeRel.tip z.2)
    | inr u => rfl

theorem intervalConeContraction_apex (A : Type*) [TopologicalSpace A] (r : unitInterval) :
    intervalConeContraction A (r, intervalConeApex A) = intervalConeApex A := rfl

instance intervalCone_contractible (A : Type*) [TopologicalSpace A] : ContractibleSpace (IntervalCone A) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨intervalConeApex A, ⟨intervalConeContraction A⟩⟩

/-- The mapping cone of the identity is actually the standard cone. -/
noncomputable def mappingConeIdentityHomeomorph (A : Type*) [TopologicalSpace A] :
    StandardMappingCone (ContinuousMap.id A) ≃ₜ IntervalCone A := by
  let f := attachmentPushoutMap (ContinuousMap.id A) intervalConeBase intervalConeBase
    (ContinuousMap.id (IntervalCone A)) rfl
  let g := standardMappingConeCone (ContinuousMap.id A)
  refine ⟨⟨f, g, ?_, ?_⟩, f.continuous, g.continuous⟩
  · intro q
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl a => exact (Quot.sound (AttachmentGlue.glue a)).symm
    | inr q => rfl
  · intro q
    rfl

noncomputable def coneSuspensionUnitHomeomorph : ConeSuspension Unit ≃ₜ IntervalCone Unit := by
  have h : ContinuousMap.const Unit () = ContinuousMap.id Unit := by exact Subsingleton.elim _ _
  change StandardMappingCone (ContinuousMap.const Unit ()) ≃ₜ IntervalCone Unit
  rw [h]
  exact mappingConeIdentityHomeomorph Unit

instance coneSuspensionUnit_contractible : ContractibleSpace (ConeSuspension Unit) :=
  coneSuspensionUnitHomeomorph.contractibleSpace

/-- The zero-copy suspension comparison is proved, with no dimension-comparison premise. -/
noncomputable def sphereBouquetZeroSuspensionHomotopyEquiv (d e : ℕ) :
    ConeSuspension (SphereBouquet d 0) ≃ₕ SphereBouquet e 0 := by
  change ConeSuspension Unit ≃ₕ Unit
  exact (ContractibleSpace.hequiv_unit (ConeSuspension Unit)).some

theorem sphereBouquetZeroSuspensionHomotopyEquiv_south (d e : ℕ) :
    sphereBouquetZeroSuspensionHomotopyEquiv d e (coneSuspensionSouth (SphereBouquet d 0)) =
      sphereBouquetBasepoint e 0 := Subsingleton.elim _ _

/-- In particular, the two-to-three-dimensional bouquet suspension comparison
is certified at count zero; positive counts remain a separate theorem. -/
noncomputable def sphereBouquetTwoZeroSuspensionToThreeZero :
    ConeSuspension (SphereBouquetTwo 0) ≃ₕ SphereBouquetThree 0 :=
  sphereBouquetZeroSuspensionHomotopyEquiv 2 3

end DaisyRips
