/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.Algebra.Homology.HomologySequenceLemmas

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial

universe w v u

namespace DaisyRips

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  (R : C)

/-- The normalized inclusion into unnormalized chains is natural. This is
proved using the actual natural Dold–Kan projector, not a new hypothesis. -/
theorem normalizedMap_fromNormalized {X Y : SSet.{w}} (f : X ⟶ Y) :
    SSet.normalizedChainComplexMap f R ≫ Y.fromNormalizedChainComplex R =
      X.fromNormalizedChainComplex R ≫ SSet.chainComplexMap f R := by
  unfold SSet.normalizedChainComplexMap
  rw [Category.assoc, Category.assoc,
    SSet.toNormalizedChainComplex_fromNormalizedChainComplex,
    SSet.chainComplexMap_PInfty]
  rw [← X.toNormalizedChainComplex_fromNormalizedChainComplex R]
  simp only [← Category.assoc, SSet.fromNormalizedChainComplex_toNormalizedChainComplex,
    Category.id_comp]

theorem simplicialChainMap_mono {X Y : SSet.{w}} (f : X ⟶ Y) [Mono f] :
    Mono (SSet.chainComplexMap f R) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  change Mono ((sigmaConst.obj R).map (f.app (Opposite.op ⦋n⦌)))
  infer_instance

/-- A monomorphism of actual simplicial sets induces a monomorphism on
actual normalized chains. -/
theorem normalizedChainMap_mono {X Y : SSet.{w}} (f : X ⟶ Y) [Mono f] :
    Mono (SSet.normalizedChainComplexMap f R) := by
  let : Mono (SSet.chainComplexMap f R) := simplicialChainMap_mono R f
  have hmono : Mono (X.fromNormalizedChainComplex R ≫ SSet.chainComplexMap f R) :=
    inferInstance
  exact @mono_of_mono_fac (ChainComplex C ℕ) _ _ _ _
    (Y.fromNormalizedChainComplex R) (SSet.normalizedChainComplexMap f R)
    (X.fromNormalizedChainComplex R ≫ SSet.chainComplexMap f R) hmono
    (normalizedMap_fromNormalized R f)

/-- The actual normalized relative chain complex is the categorical
cokernel of the normalized chain map of the pair inclusion. -/
noncomputable abbrev relativeNormalizedChainComplex (P : SSetPair.{w}) : ChainComplex C ℕ :=
  cokernel (SSet.normalizedChainComplexMap P.hom R)

noncomputable abbrev relativeNormalizedShortComplex (P : SSetPair.{w}) :
    ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.cokernelSequence (SSet.normalizedChainComplexMap P.hom R)

theorem relativeNormalized_shortExact (P : SSetPair.{w}) :
    (relativeNormalizedShortComplex R P).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := normalizedChainMap_mono R P.hom

/-- Normalization descends through the genuine relative cokernel. The
factorization equation records the actual map on the quotient. -/
noncomputable def relativeNormalizationDesc (P : SSetPair.{w}) :
    {l : P.chainComplex R ⟶ relativeNormalizedChainComplex R P //
      P.chainComplexπ R ≫ l = P.right.toNormalizedChainComplex R ≫
        cokernel.π (SSet.normalizedChainComplexMap P.hom R)} :=
  CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkChainComplex R)
    (P.right.toNormalizedChainComplex R ≫ cokernel.π (SSet.normalizedChainComplexMap P.hom R))
    (by
      calc
        _ = (SSet.chainComplexMap P.hom R ≫ P.right.toNormalizedChainComplex R) ≫
            cokernel.π (SSet.normalizedChainComplexMap P.hom R) := (Category.assoc _ _ _).symm
        _ = (P.left.toNormalizedChainComplex R ≫ SSet.normalizedChainComplexMap P.hom R) ≫
            cokernel.π (SSet.normalizedChainComplexMap P.hom R) :=
          congrArg (fun k => k ≫ cokernel.π (SSet.normalizedChainComplexMap P.hom R))
            (SSet.toNormalizedChainComplex_normalizedChainComplexMap P.hom R).symm
        _ = 0 := by simp only [Category.assoc, cokernel.condition, comp_zero])

noncomputable def relativeNormalizationMap (P : SSetPair.{w}) :
    P.chainComplex R ⟶ relativeNormalizedChainComplex R P :=
  (relativeNormalizationDesc R P).val

@[simp] theorem relativeNormalizationMap_π (P : SSetPair.{w}) :
    P.chainComplexπ R ≫ relativeNormalizationMap R P =
      P.right.toNormalizedChainComplex R ≫
        cokernel.π (SSet.normalizedChainComplexMap P.hom R) :=
  (relativeNormalizationDesc R P).property

/-- The comparison is the third map in a genuine morphism of proved short
exact chain sequences. -/
noncomputable def relativeNormalizationDiagram (P : SSetPair.{w}) :
    P.chainComplexShortComplex R ⟶ relativeNormalizedShortComplex R P :=
  ShortComplex.homMk (P.left.toNormalizedChainComplex R)
    (P.right.toNormalizedChainComplex R) (relativeNormalizationMap R P)
    (SSet.toNormalizedChainComplex_normalizedChainComplexMap P.hom R)
    (relativeNormalizationMap_π R P).symm

/-- ACTUAL relative normalization is a quasi-isomorphism. The proof applies
the library's long-exact-sequence comparison to actual absolute normalization
quasi-isomorphisms and the two proved short exact sequences. -/
theorem relativeNormalizationMap_quasiIso (P : SSetPair.{w}) :
    QuasiIso (relativeNormalizationMap R P) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (relativeNormalizationDiagram R P)
    (P.shortExact_chainComplexShortComplex R) (relativeNormalized_shortExact R P)
    (by change QuasiIso (P.left.toNormalizedChainComplex R); infer_instance)
    (by change QuasiIso (P.right.toNormalizedChainComplex R); infer_instance)

/-- Genuine ordinary relative simplicial homology is computed by the actual
normalized relative quotient, in every degree. -/
noncomputable def relativeNormalizationHomologyIso (P : SSetPair.{w}) (n : ℕ) :
    P.homology R n ≅ (relativeNormalizedChainComplex R P).homology n := by
  letI := relativeNormalizationMap_quasiIso R P
  exact asIso (HomologicalComplex.homologyMap (relativeNormalizationMap R P) n)

end DaisyRips
