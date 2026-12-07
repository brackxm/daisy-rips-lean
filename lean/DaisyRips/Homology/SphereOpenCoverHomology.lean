/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.PuncturedSphere
import DaisyRips.Topology.SphereSuspension
import DaisyRips.Homology.SmallSingularComparison
import DaisyRips.Homology.IntegralMayerVietoris

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap

namespace DaisyRips

theorem euclideanSphere_poles_ne (d : ℕ) :
    euclideanSphereBasepoint d ≠ euclideanSphereAntipode d := by
  intro h
  have hh := congrArg (fun x : EuclideanSphereModel d => x.val (0 : Fin (d+1))) h
  norm_num [euclideanSphereBasepoint, euclideanSphereAntipode, EuclideanSpace.single] at hh

noncomputable def sphereNorthComplement (d : ℕ) : Set (EuclideanSphereModel d) :=
  {x | x ≠ euclideanSphereBasepoint d}

noncomputable def sphereSouthComplement (d : ℕ) : Set (EuclideanSphereModel d) :=
  {x | x ≠ euclideanSphereAntipode d}

theorem sphereNorthComplement_open (d : ℕ) : IsOpen (sphereNorthComplement d) :=
  isClosed_singleton.isOpen_compl

theorem sphereSouthComplement_open (d : ℕ) : IsOpen (sphereSouthComplement d) :=
  isClosed_singleton.isOpen_compl

theorem spherePoleComplements_cover (d : ℕ) :
    sphereNorthComplement d ∪ sphereSouthComplement d = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro x
  change x ≠ euclideanSphereBasepoint d ∨ x ≠ euclideanSphereAntipode d
  by_cases hx : x = euclideanSphereBasepoint d
  · right
    intro ha
    exact euclideanSphere_poles_ne d (hx.symm.trans ha)
  · exact Or.inl hx

/-- Actual contractibility, supplied by the already constructed genuine
stereographic contraction to a retained sphere point. -/
theorem puncturedEuclideanSphere_contractible (d : ℕ) (a p : EuclideanSphereModel d)
    (hp : p ≠ a) : ContractibleSpace (PuncturedSphere d a) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  exact ⟨⟨p,hp⟩, ⟨puncturedSphereContraction d a p hp⟩⟩

theorem sphereNorthComplement_contractible (d : ℕ) :
    ContractibleSpace ↥(sphereNorthComplement d) :=
  puncturedEuclideanSphere_contractible d (euclideanSphereBasepoint d)
    (euclideanSphereAntipode d) (Ne.symm (euclideanSphere_poles_ne d))

theorem sphereSouthComplement_contractible (d : ℕ) :
    ContractibleSpace ↥(sphereSouthComplement d) :=
  puncturedEuclideanSphere_contractible d (euclideanSphereAntipode d)
    (euclideanSphereBasepoint d) (euclideanSphere_poles_ne d)

/-- In positive degrees the middle term of the actual pole-cover sequence
has zero homology: both open subspaces are genuinely contractible. -/
theorem spherePoleCover_middleHomology_isZero (d n : ℕ) (hn : n ≠ 0) :
    IsZero ((smallSingularCoverChainSequence (ModuleCat.of ℤ ℤ)
      (TopCat.of (EuclideanSphereModel d)) (sphereNorthComplement d)
      (sphereSouthComplement d)).X₂.homology n) := by
  let : ContractibleSpace ↥(sphereNorthComplement d) := sphereNorthComplement_contractible d
  let : ContractibleSpace ↥(sphereSouthComplement d) := sphereSouthComplement_contractible d
  have hU := isZero_singularHomology_of_contractible (ModuleCat.of ℤ ℤ) n
    ↥(sphereNorthComplement d) hn
  have hV := isZero_singularHomology_of_contractible (ModuleCat.of ℤ ℤ) n
    ↥(sphereSouthComplement d) hn
  exact ((biprod_isZero_iff _ _).mpr ⟨hU,hV⟩).of_iso
    (smallSingularCoverMiddleHomologyIso (ModuleCat.of ℤ ℤ)
      (TopCat.of (EuclideanSphereModel d)) (sphereNorthComplement d)
      (sphereSouthComplement d) n)

/-- The genuine integral connecting map for the two contractible pole
complements is an isomorphism whenever both middle homology degrees are
positive. This calculates no H1 base case. -/
noncomputable def spherePoleCoverHomologyIso (d n m : ℕ) (h : m+1=n)
    (hn : n ≠ 0) (hm : m ≠ 0) :
    integralCoverHomology (TopCat.of (EuclideanSphereModel d)) n ≅
      integralCoverHomology
        (TopCat.of ↥(sphereNorthComplement d ∩ sphereSouthComplement d)) m := by
  exact (smallSingularIntegralHomologyComparisonIso
      (TopCat.of (EuclideanSphereModel d)) (sphereNorthComplement d)
      (sphereSouthComplement d) (sphereNorthComplement_open d)
      (sphereSouthComplement_open d) (spherePoleComplements_cover d) n).symm.trans
    ((smallSingularCoverChainSequence_shortExact (ModuleCat.of ℤ ℤ)
      (TopCat.of (EuclideanSphereModel d)) (sphereNorthComplement d)
      (sphereSouthComplement d)).δIso n m h
        (spherePoleCover_middleHomology_isZero d n hn)
        (spherePoleCover_middleHomology_isZero d m hm))

/-- The preceding isomorphism uses the actual open-cover connecting map. -/
@[simp] theorem spherePoleCoverHomologyIso_hom (d n m : ℕ) (h : m+1=n)
    (hn : n ≠ 0) (hm : m ≠ 0) :
    (spherePoleCoverHomologyIso d n m h hn hm).hom =
      integralMayerVietorisConnecting (TopCat.of (EuclideanSphereModel d))
        (sphereNorthComplement d) (sphereSouthComplement d)
        (sphereNorthComplement_open d) (sphereSouthComplement_open d)
        (spherePoleComplements_cover d) n m h := rfl

end DaisyRips
